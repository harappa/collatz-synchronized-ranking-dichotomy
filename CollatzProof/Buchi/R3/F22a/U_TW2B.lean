/-
Module `U_TW2B` of `R3/F22a`: the proof (shortening).
-/
import CollatzProof.Buchi.R3.F22a.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.F22a

open Collatz.Buchi

namespace UTW2B

/-- Advance the subset by reading one digit `c` (on the side of `x`; the digit on the side of `y` is arbitrary). -/
def stepS {σ : Type*} (A : DFA (Option ℕ × Option ℕ) σ) (k : ℕ) (S : Set σ) (c : ℕ) : Set σ :=
  {t | ∃ s ∈ S, ∃ d, d < k ∧ A.step s (some d, some c) = t}

lemma headPairs_snoc (ωs xs : List ℕ) (d c : ℕ) (h : ωs.length = xs.length) :
    headPairs (ωs ++ [d]) (xs ++ [c]) = headPairs ωs xs ++ [(some d, some c)] := by
  unfold headPairs
  rw [List.zip_append h, List.map_append]
  rfl

lemma SreachL_snoc {σ : Type*} (A : DFA (Option ℕ × Option ℕ) σ) (k : ℕ) {xs : List ℕ} (hxs : xs ≠ [])
    (c : ℕ) : SreachL A k (xs ++ [c]) = stepS A k (SreachL A k xs) c := by
  ext t
  constructor
  · rintro ⟨ωs, hlen, hdig, hhead, heval⟩
    have hne : ωs ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    obtain ⟨ωs', d, rfl⟩ : ∃ ωs' d, ωs = ωs' ++ [d] :=
      ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
    have hlen' : ωs'.length = xs.length := by simpa using hlen
    have hne' : ωs' ≠ [] := by
      intro h; rw [h] at hlen'; exact hxs (List.eq_nil_of_length_eq_zero hlen'.symm)
    refine ⟨A.evalFrom A.start (headPairs ωs' xs), ⟨ωs', hlen', ?_, ?_, rfl⟩, d,
      hdig d (by simp), ?_⟩
    · intro e he; exact hdig e (List.mem_append_left _ he)
    · intro h
      have := hhead hne
      rwa [List.head_append_of_ne_nil h] at this
    · rw [← heval, headPairs_snoc _ _ _ _ hlen', DFA.evalFrom_append_singleton]
  · rintro ⟨s, ⟨ωs, hlen, hdig, hhead, rfl⟩, d, hd, rfl⟩
    have hne : ωs ≠ [] := by
      intro h; rw [h] at hlen; exact hxs (List.eq_nil_of_length_eq_zero hlen.symm)
    refine ⟨ωs ++ [d], by simp [hlen], ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact hdig e h
      · rw [List.mem_singleton.mp h]; exact hd
    · intro h
      rw [List.head_append_of_ne_nil hne]; exact hhead hne
    · rw [headPairs_snoc _ _ _ _ hlen, DFA.evalFrom_append_singleton]

lemma SreachL_append_eq {σ : Type*} (A : DFA (Option ℕ × Option ℕ) σ) (k : ℕ) :
    ∀ (zs xs : List ℕ), xs ≠ [] → SreachL A k (xs ++ zs) = zs.foldl (stepS A k) (SreachL A k xs) := by
  intro zs
  induction zs with
  | nil => intro xs _; simp
  | cons c zs ih =>
    intro xs hxs
    rw [show xs ++ c :: zs = (xs ++ [c]) ++ zs by simp, ih (xs ++ [c]) (by simp), SreachL_snoc A k hxs,
      List.foldl_cons]

lemma SreachL_nonempty {σ : Type*} (A : DFA (Option ℕ × Option ℕ) σ) {k : ℕ} (hk : 2 ≤ k) {xs : List ℕ}
    (hxs : xs ≠ []) : (SreachL A k xs).Nonempty := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hxs
  refine ⟨_, 1 :: List.replicate cs.length 0, by simp, ?_, ?_, rfl⟩
  · intro d hd
    rcases List.mem_cons.mp hd with h | h
    · omega
    · rw [List.eq_of_mem_replicate h]; omega
  · intro _; simp

/-- The core of the shortening (on digit lists). -/
lemma shorten {σ : Type*} [Fintype σ] (A : DFA (Option ℕ × Option ℕ) σ) {k : ℕ} (hk : 2 ≤ k) :
    ∀ n (hs : List ℕ), hs.length = n → (hne : hs ≠ []) → TopShort.Dig k hs → hs.head hne ≠ 0 →
      ∃ hs' : List ℕ, ∃ hne' : hs' ≠ [], TopShort.Dig k hs' ∧ hs'.head hne' ≠ 0 ∧
        hs'.length ≤ 2 ^ Fintype.card σ - 1 ∧
        ∀ rest, SreachL A k (hs' ++ rest) = SreachL A k (hs ++ rest) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hs hlen hne hdig hhead
    by_cases hsmall : n ≤ 2 ^ Fintype.card σ - 1
    · exact ⟨hs, hne, hdig, hhead, by omega, fun _ => rfl⟩
    · have h2q : 1 ≤ 2 ^ Fintype.card σ := Nat.one_le_two_pow
      let f : Option (Fin (2 ^ Fintype.card σ)) → Set σ := fun o =>
        match o with
        | none => ∅
        | some i => SreachL A k (hs.take (i.1 + 1))
      have hcard : Fintype.card (Set σ) < Fintype.card (Option (Fin (2 ^ Fintype.card σ))) := by
        rw [Fintype.card_set, Fintype.card_option, Fintype.card_fin]; omega
      obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have htake_ne : ∀ i : ℕ, hs.take (i + 1) ≠ [] := by
        intro i h
        rw [List.take_eq_nil_iff] at h
        rcases h with h | h
        · omega
        · exact hne h
      -- two distinct indices `i < j` at which the subsets coincide
      have hpair : ∃ i j : ℕ, i < j ∧ j < 2 ^ Fintype.card σ ∧
          SreachL A k (hs.take (i + 1)) = SreachL A k (hs.take (j + 1)) := by
        rcases a with _ | i <;> rcases b with _ | j
        · exact absurd rfl hab
        · exfalso
          obtain ⟨t, ht⟩ := SreachL_nonempty A hk (htake_ne j.1)
          have : t ∈ (∅ : Set σ) := by
            change t ∈ f none; rw [hfab]; exact ht
          exact this
        · exfalso
          obtain ⟨t, ht⟩ := SreachL_nonempty A hk (htake_ne i.1)
          have : t ∈ (∅ : Set σ) := by
            change t ∈ f none; rw [← hfab]; exact ht
          exact this
        · have hij : i.1 ≠ j.1 := fun h => hab (by rw [Fin.ext h])
          rcases lt_or_gt_of_ne hij with h | h
          · exact ⟨i.1, j.1, h, j.2, hfab⟩
          · exact ⟨j.1, i.1, h, i.2, hfab.symm⟩
      obtain ⟨i, j, hij, hj, hS⟩ := hpair
      set a := hs.take (i + 1) with ha
      set b := (hs.drop (i + 1)).take (j - i) with hb
      set c := hs.drop (j + 1) with hc
      have hab' : hs.take (j + 1) = a ++ b := by
        rw [ha, hb, ← List.take_add, show i + 1 + (j - i) = j + 1 by omega]
      have hsplit : hs = a ++ b ++ c := by rw [← hab', hc, List.take_append_drop]
      have hlenb : b.length = j - i := by
        rw [hb, List.length_take, List.length_drop]; omega
      have hane : a ≠ [] := htake_ne i
      set hs' := a ++ c with hhs'
      have hlen' : hs'.length < n := by
        have h1 : hs.length = a.length + b.length + c.length := by
          conv_lhs => rw [hsplit]
          simp only [List.length_append]
        rw [hhs', List.length_append]; omega
      have hne' : hs' ≠ [] := by rw [hhs']; simp [hane]
      have hdig' : TopShort.Dig k hs' := by
        intro d hd
        apply hdig d
        rw [hsplit]
        rcases List.mem_append.mp hd with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h
      have hhead' : hs'.head hne' ≠ 0 := by
        have e1 : hs'.head hne' = a.head hane := List.head_append_of_ne_nil hane
        have e2 : hs.head hne = a.head hane := by
          have : hs = a ++ (b ++ c) := by rw [hsplit, List.append_assoc]
          simp only [this]
          exact List.head_append_of_ne_nil hane
        rw [e1, ← e2]; exact hhead
      obtain ⟨hs'', hne'', hdig'', hhead'', hlen'', hS''⟩ := ih _ hlen' hs' rfl hne' hdig' hhead'
      refine ⟨hs'', hne'', hdig'', hhead'', hlen'', ?_⟩
      intro rest
      rw [hS'', hhs', List.append_assoc, SreachL_append_eq A k _ _ hane, hS, hab',
        ← SreachL_append_eq A k _ _ (by simp [hane])]
      conv_rhs => rw [hsplit]
      simp only [List.append_assoc]

/-- The low digits of `(y+1)k^m - 1` are `m` copies of `k-1`, and above them are the digits of `y` (the same as `digits_pump` of `U_TW1`). -/
lemma digits_pump {k : ℕ} (hk : 2 ≤ k) (y m : ℕ) :
    Nat.digits k ((y + 1) * k ^ m - 1) = List.replicate m (k - 1) ++ Nat.digits k y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hP : 1 ≤ (y + 1) * k ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1 : (y + 1) * k ^ (m + 1) - 1 = (k - 1) + k * ((y + 1) * k ^ m - 1) := by
      rw [show (y + 1) * k ^ (m + 1) = k * ((y + 1) * k ^ m) by ring]
      set P := (y + 1) * k ^ m
      have e : k * P = k * (P - 1) + k := by
        rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right k hP)]
      omega
    rw [h1, Nat.digits_add k (by omega) _ _ (by omega) (Or.inl (by omega)), ih, List.replicate_succ,
      List.cons_append]

lemma ofDigits_replicate {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    Nat.ofDigits k (List.replicate q (k - 1)) + 1 = k ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    have : k * Nat.ofDigits k (List.replicate q (k - 1)) + k = k * k ^ q := by rw [← ih]; ring
    rw [mul_comm (k ^ q) k]
    omega

end UTW2B

open UTW2B

/-- The sequence of subsets is determined by the later digits: if $S_i = S_{i'}$, the subsets after reading the same digits are also equal. -/
theorem SreachL_append {σ : Type*} (A : DFA (Option ℕ × Option ℕ) σ) (k : ℕ) {xs ys : List ℕ} (zs : List ℕ)
    (hxs : xs ≠ []) (h : SreachL A k xs = SreachL A k (xs ++ ys)) :
    SreachL A k (xs ++ zs) = SreachL A k (xs ++ ys ++ zs) := by
  rw [SreachL_append_eq A k _ _ hxs, h, ← SreachL_append_eq A k _ _ (by simp [hxs])]

/-- **Shortening**: from an element `x` of $\mathcal E_W$ one can build an element `x'` of $\mathcal E_W$ with the same $S_L$ and at most $W + 2^q - 1$ digits
($q$ = `card σ`; cut between $S_i = S_{i'}$ within the top $L - W$ digits; there are at most $2^q - 1$ distinct nonempty subsets). -/
theorem exists_short {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (A : DFA (Option ℕ × Option ℕ) σ)
    {W x : ℕ} (hx : x ∈ EW k W) :
    ∃ x' ∈ EW k W, ell k x' ≤ W + 2 ^ Fintype.card σ - 1 ∧
      SreachL A k (TopShort.digUp k x') = SreachL A k (TopShort.digUp k x) := by
  obtain ⟨H, hH⟩ := hx.2
  have hH1 : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · rw [h0] at hH; omega
    · exact h0
  have hxform : x = (H - 1 + 1) * k ^ W - 1 := by rw [Nat.sub_add_cancel hH1, mul_comm]; omega
  have hdx : Nat.digits k x = List.replicate W (k - 1) ++ Nat.digits k (H - 1) := by
    rw [hxform, digits_pump hk]
  have hup : TopShort.digUp k x = TopShort.digUp k (H - 1) ++ List.replicate W (k - 1) := by
    unfold TopShort.digUp; rw [hdx, List.reverse_append, List.reverse_replicate]
  by_cases hH0 : H - 1 = 0
  · refine ⟨x, hx, ?_, rfl⟩
    have h2 := Nat.one_le_two_pow (n := Fintype.card σ)
    unfold ell; rw [hdx, hH0]; simp; omega
  · set hs := TopShort.digUp k (H - 1) with hhs
    have hne : hs ≠ [] := by
      rw [hhs, TopShort.digUp]; simpa using Nat.digits_ne_nil_iff_ne_zero.mpr hH0
    have hdig : TopShort.Dig k hs := by
      intro d hd
      rw [hhs, TopShort.digUp, List.mem_reverse] at hd
      exact Nat.digits_lt_base (by omega) hd
    have hhead : hs.head hne ≠ 0 := by
      have := Nat.getLast_digit_ne_zero k hH0
      rw [show hs.head hne = (Nat.digits k (H - 1)).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hH0) by
        simp [hhs, TopShort.digUp, List.head_reverse]]
      exact this
    obtain ⟨hs', hne', hdig', hhead', hlen', hS⟩ := shorten A hk _ hs rfl hne hdig hhead
    set x' := Nat.ofDigits k (List.replicate W (k - 1) ++ hs'.reverse) with hx'
    have hdx' : Nat.digits k x' = List.replicate W (k - 1) ++ hs'.reverse := by
      apply Nat.digits_ofDigits k (by omega)
      · intro d hd
        rcases List.mem_append.mp hd with h | h
        · rw [List.eq_of_mem_replicate h]; omega
        · exact hdig' d (List.mem_reverse.mp h)
      · intro h
        rw [List.getLast_append_of_ne_nil _ (by simpa using hne'), List.getLast_reverse]
        exact hhead'
    have hx'pos : 0 < x' := by
      rcases Nat.eq_zero_or_pos x' with h0 | h0
      · exfalso; rw [h0] at hdx'; simp at hdx'; exact hne' hdx'.2
      · exact h0
    refine ⟨x', ⟨hx'pos, ?_⟩, ?_, ?_⟩
    · rw [hx', Nat.ofDigits_append, List.length_replicate]
      have := ofDigits_replicate (k := k) (by omega) W
      refine ⟨1 + Nat.ofDigits k hs'.reverse, ?_⟩
      rw [mul_add, mul_one, ← this]; ring
    · have hl : (Nat.digits k x').length = W + hs'.length := by rw [hdx']; simp
      show (Nat.digits k x').length ≤ _
      rw [hl]
      have := Nat.one_le_two_pow (n := Fintype.card σ)
      omega
    · rw [hup, show TopShort.digUp k x' = hs' ++ List.replicate W (k - 1) by
        unfold TopShort.digUp; rw [hdx', List.reverse_append, List.reverse_reverse, List.reverse_replicate]]
      exact hS _

end Collatz.Buchi.R3.F22a
