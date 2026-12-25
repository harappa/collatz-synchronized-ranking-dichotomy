/-
Module `U_U5c` of H5: assembly of the family (steps 1 and 2, the first half of step 5, the injectivity of step 6, step 7 (i)) and the main theorem `H5.cnt`.
Upstream modules: `U_U0`, `U_U1b`, `U_U2`, `U_U4`, `U_U5a`, `U_U5b`.
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H5.U5c`.
-/
import CollatzProof.Buchi.R3.H5.U_U0
import CollatzProof.Buchi.R3.H5.U_U1b
import CollatzProof.Buchi.R3.H5.U_U2
import CollatzProof.Buchi.R3.H5.U_U4
import CollatzProof.Buchi.R3.H5.U_U5a
import CollatzProof.Buchi.R3.H5.U_U5b

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5.U5c

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

/-! ## The sequence of the lowest `w` digits -/

lemma wd_succ (k w ω : ℕ) : wd k (w + 1) ω = wd k w ω ++ [ω / k ^ w % k] := by
  simp [wd, List.range_succ]

lemma wd_length (k w ω : ℕ) : (wd k w ω).length = w := by simp [wd]

/-- $[\mathrm{pad}_w(\omega)] = \omega \bmod k^w$ of the written proof. -/
lemma ofDigits_wd (k w ω : ℕ) : Nat.ofDigits k (wd k w ω) = ω % k ^ w := by
  induction w with
  | zero => simp [wd, Nat.mod_one]
  | succ w ih =>
    rw [wd_succ, Nat.ofDigits_append, ih, wd_length, Nat.mod_pow_succ]
    simp [Nat.ofDigits]

lemma dig_wd {k : ℕ} (hk : 0 < k) (w ω : ℕ) : Dig k (wd k w ω) := by
  intro d hd
  simp only [wd, List.mem_map, List.mem_range] at hd
  obtain ⟨i, -, rfl⟩ := hd
  exact Nat.mod_lt _ hk

/-! ## Canonical sequences -/

lemma canon_getLast {w : List ℕ} (h : Canon w) : ∀ hne : w ≠ [], w.getLast hne ≠ 0 :=
  fun hne => h _ (List.getLast?_eq_some_getLast hne)

lemma canon_append {w z : List ℕ} (hz : z ≠ []) (h : Canon z) : Canon (w ++ z) := by
  intro d hd
  rw [List.getLast?_append, List.getLast?_eq_some_getLast hz] at hd
  simp only [Option.some_or, Option.some.injEq] at hd
  exact h d (by rw [← hd]; exact List.getLast?_eq_some_getLast hz)

/-- A canonical digit sequence can be read back by `Nat.digits`. -/
lemma digits_of_canon {k : ℕ} (hk : 1 < k) {w : List ℕ} (hD : Dig k w) (hc : Canon w) :
    Nat.digits k (Nat.ofDigits k w) = w :=
  Nat.digits_ofDigits k hk w hD (canon_getLast hc)

/-! ## Values of seeds -/

/-- $x(p,s) = [\,l\,u\,v\,\zeta f\,] = X + k^a(p + k^m(s + k^Lb))$ of the written proof. -/
lemma seed_eq (k : ℕ) (l u z : List ℕ) (m L p s : ℕ) (hp : p < k ^ m) (hs : s < k ^ L) :
    Nat.ofDigits k ((l ++ u) ++ (wd k m p ++ (wd k L s ++ z))) =
      Nat.ofDigits k (l ++ u) + k ^ (l ++ u).length * (p + k ^ m * (s + k ^ L * Nat.ofDigits k z)) := by
  rw [Nat.ofDigits_append (l1 := l ++ u), Nat.ofDigits_append (l1 := wd k m p),
    Nat.ofDigits_append (l1 := wd k L s), ofDigits_wd, ofDigits_wd,
    wd_length, wd_length, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hs]

lemma list_assoc (l u v z f : List ℕ) :
    l ++ u ++ v ++ z ++ f = (l ++ u ++ v) ++ (z ++ f) := by simp

/-! ## Orbit arithmetic -/

/-- $2^i \le 3^{\min(i, J)}2^{i - J}$. -/
lemma two_pow_le_gain (i J : ℕ) : 2 ^ i ≤ 3 ^ min i J * 2 ^ (i - J) := by
  rcases le_total i J with h | h
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
    exact Nat.pow_le_pow_left (by norm_num) i
  · rw [min_eq_right h]
    calc 2 ^ i = 2 ^ J * 2 ^ (i - J) := by rw [← pow_add, Nat.add_sub_cancel' h]
      _ ≤ 3 ^ J * 2 ^ (i - J) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) J)

/-- For $t \le e(a+m)$, the upper digit $U$ does not affect $S_t$ ($2^t \mid k^{a+m}$ and identity (1)). -/
lemma sig_seed {k e kp : ℕ} (hk : k = 2 ^ e * kp) (X a m p U t : ℕ) (ht : t ≤ e * (a + m)) :
    sig t (X + k ^ a * (p + k ^ m * U)) = sig t (X + k ^ a * p) := by
  have h2 : (2 : ℕ) ^ t * 2 ^ (e * (a + m) - t) = 2 ^ (e * (a + m)) := by
    rw [← pow_add, Nat.add_sub_cancel' ht]
  have hkam : k ^ (a + m) = 2 ^ t * 2 ^ (e * (a + m) - t) * kp ^ (a + m) := by
    rw [h2, hk, mul_pow, ← pow_mul]
  have : X + k ^ a * (p + k ^ m * U) =
      X + k ^ a * p + 2 ^ t * (2 ^ (e * (a + m) - t) * kp ^ (a + m) * U) := by
    calc X + k ^ a * (p + k ^ m * U) = X + k ^ a * p + k ^ (a + m) * U := by rw [pow_add]; ring
      _ = _ := by rw [hkam]; ring
  rw [this, sig_add_mul]

/-- The gain hypothesis (step 2): if the parity word is $1^Jw$, the hypothesis on `σ` in `constants_exist` holds. -/
lemma gain_hyp {e a J P0 : ℕ} {z : ℕ} {w : List Bool} (hw : w ∈ Wset (P0 - J)) (hJP : J + 1 ≤ P0)
    (hpw : pwL P0 (T^[e * a] z) = List.replicate J true ++ w) :
    ∀ t, e * a ≤ t → t ≤ e * a + P0 → 3 ^ min (t - e * a) J * 2 ^ (t - e * a - J) ≤ 3 ^ sig t z := by
  intro t ht1 ht2
  have hPJ : J + (P0 - J) = P0 := by omega
  have hg := gain_of_word hw (y := T^[e * a] z) (by rw [hPJ]; exact hpw) (t - e * a) (by omega)
  have hsa := sig_add (e * a) (t - e * a) z
  rw [Nat.add_sub_cancel' ht1] at hsa
  rcases le_total (t - e * a) J with h | h
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [min_eq_right h]
    exact (hg.2 h).trans (Nat.pow_le_pow_right (by norm_num)
      (show sig (t - e * a) (T^[e * a] z) ≤ sig t z by omega))

lemma mem_Wset_length {M : ℕ} {w : List Bool} (hw : w ∈ Wset M) : w.length = M := by
  simp only [Wset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hw
  obtain ⟨⟨g, rfl⟩, -⟩ := hw
  exact List.length_ofFn

end Collatz.Buchi.R3.H5.U5c

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5.U5c

universe u

/-- Steps 1–5 together: existence of the family. -/
lemma family {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hev : Even k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) (hwf : WellFounded R) (B : ℕ) :
    FamilyProp k B R := by
  obtain ⟨u, l, f, Bp, ζ, hu, hDu, hcan, hDl, hDf, hζ, hexc⟩ := exclFamily hk hN hwf
  obtain ⟨e, kp, hkp, hkeq⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h
      rw [pow_zero, one_mul] at hkeq
      subst hkeq
      exact absurd hev (Nat.not_even_iff_odd.mpr hkp)
    · exact h
  have hdiv : 2 ^ e ∣ k := ⟨kp, hkeq⟩
  have hkq : k / 2 ^ e = kp := by rw [hkeq, Nat.mul_div_cancel_left _ (by positivity)]
  have hk1 : 1 < k := by omega
  have hk0 : 0 < k := by omega
  have hlam : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have hX : Nat.ofDigits k (l ++ u) < k ^ (l ++ u).length :=
    Nat.ofDigits_lt_base_pow_length hk1 (hDl.append hDu)
  obtain ⟨t0, d0, N0, ht0, -, hmain⟩ :=
    constants_exist hk he hdiv (hkq ▸ hkp) u.length Bp (l ++ u).length B hlam
  refine ⟨t0, Bp, d0, N0, ht0, fun Nw hNw => ?_⟩
  obtain ⟨L, m, J, P0, W, hN', hm, hL, hJP, hP0, hmin, hBk, hQ4, hsize, hσ⟩ := hmain Nw hNw
  subst hN'
  -- notation of the written proof
  set X := Nat.ofDigits k (l ++ u) with hXdef
  set a := (l ++ u).length with hadef
  set t1 := a + m + L + Bp + 2 * t0 with ht1def
  -- the family of seeds
  let v : ℕ → ℕ → List ℕ := fun p s => wd k m p ++ wd k L s
  have hvD : ∀ p s, Dig k (v p s) := fun p s => (dig_wd hk0 m p).append (dig_wd hk0 L s)
  let bf : ℕ → ℕ → ℕ := fun p s => Nat.ofDigits k (ζ (v p s) ++ f)
  let xf : ℕ → ℕ → ℕ := fun p s => X + k ^ a * (p + k ^ m * (s + k ^ L * bf p s))
  have hζD : ∀ p s, Dig k (ζ (v p s) ++ f) := fun p s => ((hζ _ (hvD p s)).1).append hDf
  have hζne : ∀ p s, ζ (v p s) ++ f ≠ [] := fun p s => by
    simp [(hζ _ (hvD p s)).2.1]
  have hb : ∀ p s, bf p s < k ^ Bp := fun p s =>
    lt_of_lt_of_le (Nat.ofDigits_lt_base_pow_length hk1 (hζD p s))
      (Nat.pow_le_pow_right hk0 (hζ _ (hvD p s)).2.2.2)
  have hbpos : ∀ p s, 1 ≤ bf p s := by
    intro p s
    rcases Nat.eq_zero_or_pos (bf p s) with h | h
    · have hd := digits_of_canon hk1 (hζD p s) (hζ _ (hvD p s)).2.2.1
      have h0 : Nat.ofDigits k (ζ (v p s) ++ f) = 0 := h
      rw [h0, Nat.digits_zero] at hd
      exact absurd hd.symm (hζne p s)
    · exact h
  -- digit sequences of the seeds
  have hxrep : ∀ p s, p < k ^ m → s < k ^ L →
      xf p s = Nat.ofDigits k (l ++ u ++ v p s ++ ζ (v p s) ++ f) := by
    intro p s hp hs
    have hl : l ++ u ++ v p s ++ ζ (v p s) ++ f =
        (l ++ u) ++ (wd k m p ++ (wd k L s ++ (ζ (v p s) ++ f))) := by simp [v]
    rw [hl, seed_eq k l u _ m L p s hp hs]
  have hlenL : ∀ p s, (l ++ u ++ v p s ++ ζ (v p s) ++ f).length = a + m + L + (ζ (v p s) ++ f).length := by
    intro p s
    simp only [List.length_append, v, wd_length, a]
    omega
  have hdig : ∀ p s, p < k ^ m → s < k ^ L →
      Nat.digits k (xf p s) = l ++ u ++ v p s ++ ζ (v p s) ++ f := by
    intro p s hp hs
    rw [hxrep p s hp hs]
    refine digits_of_canon hk1 ?_ ?_
    · exact (((hDl.append hDu).append (hvD p s)).append (hζ _ (hvD p s)).1).append hDf
    · rw [list_assoc]
      exact canon_append (hζne p s) (hζ _ (hvD p s)).2.2.1
  -- the set of allowed p (step 1)
  let Wb : Finset (List Bool) := (Wset (P0 - J)).image (fun w => List.replicate J true ++ w)
  let P : Finset ℕ :=
    (Finset.range (k ^ m)).filter (fun p => pwL P0 (T^[e * a] (X + k ^ a * p)) ∈ Wb)
  have hgain : ∀ p ∈ P, ∀ t, e * a ≤ t → t ≤ e * a + P0 →
      3 ^ min (t - e * a) J * 2 ^ (t - e * a - J) ≤ 3 ^ sig t (X + k ^ a * p) := by
    intro p hp
    simp only [P, Wb, Finset.mem_filter, Finset.mem_image] at hp
    obtain ⟨-, w, hw, hweq⟩ := hp
    exact gain_hyp hw hJP hweq.symm
  -- good s (steps 3–5)
  have hs : ∀ p, ∃ s, p ∈ P → s < k ^ L ∧ ∀ t, t0 ≤ t → t ≤ t1 →
      ∃ α β : List ℕ, Nat.digits k (T^[t] (xf p s)) = α ++ u ++ β ∧ a + m + L + Bp ≤ α.length := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨hA, hB', hS⟩ := hσ (fun t => sig t (X + k ^ a * p)) (hgain p hp)
      obtain ⟨s, hsL, hs⟩ := good_s hk hkeq he hkp hu hDu hcan (X := X) (a := a) (m := m) (L := L)
        (Bp := Bp) (t0 := t0) (t1 := t1) (p := p) W (bf p) (fun s => hb p s) hL hA hB' hQ4 hS
      exact ⟨s, fun _ => ⟨hsL, hs⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose sf hsf using hs
  have hPm : ∀ p ∈ P, p < k ^ m := fun p hp => Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  refine ⟨P.image (fun p => xf p (sf p)), ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hsL, hwin⟩ := hsf p hp
    have hpm := hPm p hp
    have hζp := hζ (v p (sf p)) (hvD p (sf p))
    have hell : ell k (xf p (sf p)) = a + m + L + (ζ (v p (sf p)) ++ f).length := by
      rw [ell, hdig p (sf p) hpm hsL, hlenL]
    have hzlen : 1 ≤ (ζ (v p (sf p)) ++ f).length := List.length_pos_iff.mpr (hζne p (sf p))
    have hxge : k ^ (a + m + L) ≤ xf p (sf p) := by
      calc k ^ (a + m + L) = k ^ a * (k ^ m * (k ^ L * 1)) := by rw [pow_add, pow_add]; ring
        _ ≤ k ^ a * (k ^ m * (k ^ L * bf p (sf p))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hbpos p (sf p))))
        _ ≤ k ^ a * (p + k ^ m * (sf p + k ^ L * bf p (sf p))) :=
          Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _))
        _ ≤ xf p (sf p) := Nat.le_add_left _ _
    obtain ⟨hA, hBc, -⟩ := hσ (fun t => sig t (X + k ^ a * p)) (hgain p hp)
    have hsx : ∀ t', t' ≤ e * (a + m) → sig t' (xf p (sf p)) = sig t' (X + k ^ a * p) :=
      fun t' h => sig_seed hkeq X a m p _ t' h
    -- summary of step 2: $2^t \le 2^{ea}3^{S_t}$ ($t \le t_1$)
    have h2 : ∀ t, t ≤ t1 → 2 ^ t ≤ 2 ^ (e * a) * 3 ^ sig t (xf p (sf p)) := by
      intro t ht
      rcases le_or_gt t (e * a) with h | h
      · exact (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.le_mul_of_pos_right _ (by positivity))
      rcases le_or_gt t (e * a + P0) with h' | h'
      · have hg := hgain p hp t h.le h'
        rw [hsx t (by omega)]
        calc 2 ^ t = 2 ^ (e * a) * 2 ^ (t - e * a) := by rw [← pow_add, Nat.add_sub_cancel' h.le]
          _ ≤ 2 ^ (e * a) * (3 ^ min (t - e * a) J * 2 ^ (t - e * a - J)) :=
            Nat.mul_le_mul_left _ (two_pow_le_gain _ _)
          _ ≤ _ := Nat.mul_le_mul_left _ hg
      · have hem : e * (a + m) < t := by
          have : e * a + P0 = min t1 (e * (a + m)) := hmin
          omega
        have hBt1 := hBc t1 (by omega) le_rfl (by omega)
        have hmono := sig_mono (show e * (a + m) ≤ t by omega) (xf p (sf p))
        rw [hsx _ le_rfl] at hmono
        calc 2 ^ t ≤ 2 ^ t1 := Nat.pow_le_pow_right (by norm_num) ht
          _ ≤ 2 ^ t1 * k ^ (L + Bp + 6) := Nat.le_mul_of_pos_right _ (by positivity)
          _ ≤ 3 ^ sig (e * (a + m)) (X + k ^ a * p) := hBt1
          _ ≤ 3 ^ sig t (xf p (sf p)) := Nat.pow_le_pow_right (by norm_num) hmono
          _ ≤ 2 ^ (e * a) * 3 ^ sig t (xf p (sf p)) := Nat.le_mul_of_pos_left _ (by positivity)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · -- values (step 5): $T^t(x_p) \ge 2^{-ea}k^N > B$
      intro t ht
      obtain ⟨c, hc, -⟩ := sw_plus t (xf p (sf p))
      have key : B * 2 ^ t < 2 ^ t * T^[t] (xf p (sf p)) := by
        calc B * 2 ^ t ≤ B * (2 ^ (e * a) * 3 ^ sig t (xf p (sf p))) := Nat.mul_le_mul_left _ (h2 t ht)
          _ = B * 2 ^ (e * a) * 3 ^ sig t (xf p (sf p)) := by ring
          _ < k ^ (a + m + L) * 3 ^ sig t (xf p (sf p)) :=
            Nat.mul_lt_mul_of_pos_right hBk (by positivity)
          _ ≤ xf p (sf p) * 3 ^ sig t (xf p (sf p)) := Nat.mul_le_mul_right _ hxge
          _ = 3 ^ sig t (xf p (sf p)) * xf p (sf p) := mul_comm _ _
          _ ≤ 3 ^ sig t (xf p (sf p)) * xf p (sf p) + c := Nat.le_add_right _ _
          _ = 2 ^ t * T^[t] (xf p (sf p)) := hc.symm
      rw [mul_comm] at key
      exact Nat.lt_of_mul_lt_mul_left key
    · -- no descent (step 5, (E′))
      intro t ht0' ht1'
      obtain ⟨α, β, hd, hα⟩ := hwin t ht0' ht1'
      have hne := hexc (v p (sf p)) (hvD p (sf p)) (T^[t] (xf p (sf p))) α β hd
        (by rw [hlenL]; have := hζp.2.2.2; omega)
      rwa [← hxrep p (sf p) hpm hsL] at hne
  · -- count (step 1, injectivity of step 6, step 7 (i))
    have hinj : Set.InjOn (fun p => xf p (sf p)) P := by
      intro p hp q hq hpq
      have key : ∀ r, r < k ^ m → xf r (sf r) / k ^ a % k ^ m = r := by
        intro r hr
        simp only [xf]
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hX, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      rw [← key p (hPm p hp), ← key q (hPm q hq)]
      exact congrArg (fun y => y / k ^ a % k ^ m) hpq
    rw [Finset.card_image_of_injOn hinj]
    have hWb : Wb.card = (Wset (P0 - J)).card :=
      Finset.card_image_of_injective _ (fun w w' h => List.append_cancel_left h)
    have hWlen : ∀ w ∈ Wb, w.length = P0 := by
      intro w hw
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
      rw [List.length_append, List.length_replicate, mem_Wset_length hw']
      omega
    have hpc := parity_count hkeq hkp X a m P0 hP0 Wb hWlen
    have hbal := bal_card (P0 - J) (by omega)
    have hmul : (k / 2) ^ (a + m + L) * (a + m + L).choose (kn (a + m + L)) * ((P0 - J) * 2 ^ P0) ≤
        ((a + m + L) ^ d0 * P.card) * ((P0 - J) * 2 ^ P0) := by
      calc (k / 2) ^ (a + m + L) * (a + m + L).choose (kn (a + m + L)) * ((P0 - J) * 2 ^ P0)
            = (k / 2) ^ (a + m + L) * (a + m + L).choose (kn (a + m + L)) * (P0 - J) * 2 ^ P0 := by ring
        _ ≤ (a + m + L) ^ d0 * ((P0 - J).choose (kn (P0 - J)) * k ^ m) := hsize
        _ ≤ (a + m + L) ^ d0 * ((P0 - J) * (Wset (P0 - J)).card * k ^ m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbal)
        _ = (a + m + L) ^ d0 * ((P0 - J) * (Wb.card * k ^ m)) := by rw [hWb]; ring
        _ = (a + m + L) ^ d0 * ((P0 - J) * (P.card * 2 ^ P0)) := by rw [← hpc]
        _ = ((a + m + L) ^ d0 * P.card) * ((P0 - J) * 2 ^ P0) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (by omega) (by positivity))

/-- **Theorem `H5.cnt`**. From `family` (`U_U5c`) and `cnt_of_family` (`U_U4`). -/
theorem cnt : cnt_stmt.{u} := by
  intro τ _ k hk hev R N hN ht hwf B
  exact cnt_of_family hk hev ht (family hk hev hN hwf B)

end Collatz.Buchi.R3.H5
