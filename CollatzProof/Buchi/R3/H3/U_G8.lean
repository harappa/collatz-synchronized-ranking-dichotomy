import CollatzProof.Buchi.R3.H3.Defs
import CollatzProof.Buchi.R3.H3.U_L1
import CollatzProof.Buchi.R3.H3.U_L2
import CollatzProof.Buchi.R3.H3.U_K
import CollatzProof.Buchi.R3.H3.U_P

/-!
# Implementation `U_G8` of `R3/H3`

The lemmas are proved without `sorry`. It uses lemmas of the modules `U_L1`, `U_L2`, `U_K`, and `U_P`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H3.UG8`. Source: the proof of theorem `H3.r6g` in the written proof.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3.UG8

open Collatz.Buchi Collatz.Buchi.R3.H3 Multiset

/-- The parts are only 1 and 2. -/
def P12 (s : Multiset ℕ) : Prop := ∀ x ∈ s, x = 1 ∨ x = 2

/-- The number of odd parts. -/
def oc (s : Multiset ℕ) : ℕ := Multiset.countP (fun n => n % 2 = 1) s

theorem oc_cons (a : ℕ) (s : Multiset ℕ) : oc (a ::ₘ s) = oc s + if a % 2 = 1 then 1 else 0 := by
  unfold oc; rw [Multiset.countP_cons]

theorem oc_add (s t : Multiset ℕ) : oc (s + t) = oc s + oc t := by
  unfold oc; rw [Multiset.countP_add]

theorem oc_rep1 (m : ℕ) : oc (Multiset.replicate m 1) = m := by
  induction m with
  | zero => simp [oc]
  | succ m ih => rw [Multiset.replicate_succ, oc_cons, ih]; simp

theorem pow4_ge (m : ℕ) : 3 * m + 1 ≤ 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [pow_succ]; omega

theorem pow4_mod (t : ℕ) : 4 ^ t % 3 = 1 := by
  rw [Nat.pow_mod]; norm_num

theorem two_pow_odd (t : ℕ) : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by
  rw [pow_succ, pow_mul]; norm_num; ring

/-- The catalyst edge ($m > X_0$). -/
theorem catEdge (X0 h m : ℕ) (hm : X0 < m) :
    lamEdge X0 (Multiset.replicate m 1 + lam h) (lam (3 * h + 1)) := by
  obtain ⟨-, h2, h3⟩ := catalyst h m (by omega)
  refine ⟨_, ?_, h2, h3⟩
  have := pow4_ge m
  have : m ≤ (4 ^ m - 1) / 3 := by omega
  omega

theorem zip3 (Gs cs : List ℕ) :
    3 * (List.zipWith (fun g c => 2 ^ g * c.1) Gs (cs.map (fun c => (c, 3 * c)))).sum =
      (List.zipWith (fun g c => 2 ^ g * c.2) Gs (cs.map (fun c => (c, 3 * c)))).sum := by
  induction cs generalizing Gs with
  | nil => simp
  | cons c cs ih =>
    cases Gs with
    | nil => simp
    | cons g Gs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
      rw [mul_add, ih Gs]; ring

/-- In a separated configuration, $h$ and $3h + 1$ are split simultaneously. -/
theorem sepT (a0 : ℕ) (cs : List ℕ) :
    ∃ h, lam h = lam a0 + (cs.map lam).sum ∧
      lam (3 * h + 1) = lam (3 * a0 + 1) + (cs.map (fun c => lam (3 * c))).sum := by
  obtain ⟨Gs, -, -, h1, h2⟩ := sep_pairs a0 (3 * a0 + 1) (cs.map (fun c => (c, 3 * c))) 0
  refine ⟨a0 + (List.zipWith (fun g c => 2 ^ g * c.1) Gs (cs.map (fun c => (c, 3 * c)))).sum,
    ?_, ?_⟩
  · rw [h1, List.map_map]; rfl
  · have e : 3 * (a0 + (List.zipWith (fun g c => 2 ^ g * c.1) Gs
        (cs.map (fun c => (c, 3 * c)))).sum) + 1 = 3 * a0 + 1 +
        (List.zipWith (fun g c => 2 ^ g * c.2) Gs (cs.map (fun c => (c, 3 * c)))).sum := by
      rw [← zip3]; ring
    rw [e, h2, List.map_map]; rfl

theorem P12_sum (L : List (Multiset ℕ)) (h : ∀ s ∈ L, P12 s) : P12 L.sum := by
  induction L with
  | nil => intro x hx; simp at hx
  | cons s L ih =>
    intro x hx
    rw [List.sum_cons, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact h s List.mem_cons_self x hx
    · exact ih (fun t ht => h t (List.mem_cons_of_mem s ht)) x hx

theorem P12_rep1 (n : ℕ) : P12 (Multiset.replicate n 1) := by
  intro x hx; left; exact Multiset.eq_of_mem_replicate hx

theorem P12_add (s t : Multiset ℕ) (hs : P12 s) (ht : P12 t) : P12 (s + t) := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · exact hs x hx
  · exact ht x hx

theorem eq_of_P12 (s : Multiset ℕ) (h : P12 s) :
    s = Multiset.replicate (s.count 1) 1 + Multiset.replicate (s.count 2) 2 := by
  ext c
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases h1 : c = 1
  · subst h1; simp
  by_cases h2 : c = 2
  · subst h2; simp
  have : c ∉ s := fun hc => by rcases h c hc with h' | h' <;> contradiction
  rw [Multiset.count_eq_zero_of_notMem this]
  simp [Ne.symm h1, Ne.symm h2]

theorem inU_of_P12 (s : Multiset ℕ) (h : P12 s) (h1 : 2 ≤ s.count 1) : inU s := by
  have hs := eq_of_P12 s h
  exact ⟨s.count 1, s.count 2, by omega, by omega, hs⟩

/-- Classes that can be built from pairs and even parts (the components are multiples of 3, and λ of one third of each component has only parts 1 and 2). -/
def Good (ρ : Multiset ℕ) : Prop :=
  ∃ cs : List ℕ, (∀ c ∈ cs, c % 3 = 0 ∧ P12 (lam (c / 3))) ∧ (cs.map lam).sum = ρ

theorem good_zero : Good 0 := ⟨[], by simp, by simp⟩

theorem good_add (s t : Multiset ℕ) (hs : Good s) (ht : Good t) : Good (s + t) := by
  obtain ⟨cs, h1, h2⟩ := hs
  obtain ⟨ct, h3, h4⟩ := ht
  refine ⟨cs ++ ct, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h3 c hc
  · rw [List.map_append, List.sum_append, h2, h4]

theorem good_even (e : ℕ) (he : e % 2 = 0) (hpos : 0 < e) : Good {e} := by
  obtain ⟨u, rfl⟩ : ∃ u, e = 2 * u := ⟨e / 2, by omega⟩
  have h4 : 2 ^ (2 * u) = 4 ^ u := by rw [pow_mul]; norm_num
  refine ⟨[2 ^ (2 * u) - 1], ?_, ?_⟩
  · intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    have := pow4_mod u
    have h1 : 1 ≤ 4 ^ u := Nat.one_le_pow _ _ (by norm_num)
    refine ⟨by rw [h4]; omega, ?_⟩
    rw [h4, lam_alt]; exact P12_rep1 u
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact lam_mersenne _ (by omega)

theorem good_pair (a b : ℕ) (ha : a % 2 = 1) (hb : b % 2 = 1) : Good {a, b} := by
  obtain ⟨h1, ⟨n, h2⟩, h3⟩ := pair_quot a b (2 * a) (Nat.odd_iff.mpr ha) (Nat.odd_iff.mpr hb)
    (even_two_mul a) (by omega)
  refine ⟨[(2 ^ a - 1) + 2 ^ (a + 2 * a) * (2 ^ b - 1)], ?_, ?_⟩
  · intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    refine ⟨h1, ?_⟩
    rw [h2]
    apply P12_add
    · intro x hx; rw [Multiset.mem_singleton] at hx; right; exact hx
    · exact P12_rep1 n
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact h3 (by omega)

theorem good_of : ∀ n (ρ : Multiset ℕ), Multiset.card ρ = n → IsPart ρ → oc ρ % 2 = 0 → Good ρ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ρ hn hP hoc
    by_cases h0 : ρ = 0
    · rw [h0]; exact good_zero
    by_cases hev : ∃ e ∈ ρ, e % 2 = 0
    · obtain ⟨e, he, he2⟩ := hev
      have hρ : ρ = {e} + ρ.erase e := by rw [Multiset.singleton_add, Multiset.cons_erase he]
      have hc := Multiset.card_erase_of_mem he
      rw [Nat.pred_eq_sub_one] at hc
      have hoc' : oc ρ = oc (ρ.erase e) := by
        conv_lhs => rw [← Multiset.cons_erase he]
        rw [oc_cons, if_neg (by omega)]; rfl
      rw [hρ]
      apply good_add _ _ (good_even e he2 (hP e he))
      apply ih _ _ (ρ.erase e) rfl (fun b hb => hP b (Multiset.mem_of_mem_erase hb)) (by omega)
      have := Multiset.card_pos.mpr h0
      rw [hc, ← hn]; omega
    · push Not at hev
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
      have ha2 : a % 2 = 1 := by have := hev a ha; omega
      have hoc1 : oc ρ = oc (ρ.erase a) + 1 := by
        conv_lhs => rw [← Multiset.cons_erase ha]
        rw [oc_cons, if_pos ha2]
      have hpos : 0 < oc (ρ.erase a) := by omega
      obtain ⟨b, hb, hb2⟩ := Multiset.countP_pos.mp hpos
      have hbρ : b ∈ ρ := Multiset.mem_of_mem_erase hb
      have hoc2 : oc (ρ.erase a) = oc ((ρ.erase a).erase b) + 1 := by
        conv_lhs => rw [← Multiset.cons_erase hb]
        rw [oc_cons, if_pos hb2]
      have hρ : ρ = {a, b} + (ρ.erase a).erase b := by
        rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add,
          Multiset.cons_erase hb, Multiset.cons_erase ha]
      have hc1 := Multiset.card_erase_of_mem ha
      have hc2 := Multiset.card_erase_of_mem hb
      rw [Nat.pred_eq_sub_one] at hc1 hc2
      have := Multiset.card_pos.mpr h0
      have hne1 : ρ.erase a ≠ 0 := fun h => by rw [h] at hb; simp at hb
      have := Multiset.card_pos.mpr hne1
      rw [hρ]
      apply good_add _ _ (good_pair a b ha2 hb2)
      apply ih _ _ ((ρ.erase a).erase b) rfl
        (fun c hc => hP c (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hc))) (by omega)
      rw [hc2, hc1, ← hn]; omega

/-- The odd case: if $o(\pi)$ is odd, $\pi$ is reached by one edge from some class of $U^\ast$. -/
theorem odd_case (X0 : ℕ) (π : Multiset ℕ) (hP : IsPart π) (hoc : oc π % 2 = 1) :
    ∃ π', inU π' ∧ lamEdge X0 π' π := by
  obtain ⟨a0, ha0, ha02⟩ := Multiset.countP_pos.mp (show 0 < oc π by omega)
  have hoc' : oc π = oc (π.erase a0) + 1 := by
    conv_lhs => rw [← Multiset.cons_erase ha0]
    rw [oc_cons, if_pos ha02]
  obtain ⟨cs, hcs, hsum⟩ := good_of _ (π.erase a0) rfl
    (fun b hb => hP b (Multiset.mem_of_mem_erase hb)) (by omega)
  obtain ⟨t, rfl⟩ : ∃ t, a0 = 2 * t + 1 := ⟨a0 / 2, by omega⟩
  obtain ⟨h, h1, h2⟩ := sepT (2 * ((4 ^ t - 1) / 3)) (cs.map (fun c => c / 3))
  have e := catEdge X0 h (X0 + 2) (by omega)
  have hm := pow4_mod t
  have hp1 : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by norm_num)
  have eb : 3 * (2 * ((4 ^ t - 1) / 3)) + 1 = 2 ^ (2 * t + 1) - 1 := by
    rw [two_pow_odd]; omega
  have eT : lam (3 * h + 1) = π := by
    rw [h2, eb, lam_mersenne _ (by omega), List.map_map]
    have : (List.map ((fun c => lam (3 * c)) ∘ fun c => c / 3) cs) = cs.map lam := by
      apply List.map_congr_left
      intro c hc
      simp only [Function.comp]
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hcs c hc).1)]
    rw [this, hsum, Multiset.singleton_add, Multiset.cons_erase ha0]
  rw [eT] at e
  refine ⟨_, ?_, e⟩
  apply inU_of_P12
  · apply P12_add _ _ (P12_rep1 _)
    rw [h1, lam_two_mul, lam_alt]
    apply P12_add _ _ (P12_rep1 _)
    apply P12_sum
    intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact (hcs c' hc').2
  · rw [Multiset.count_add, Multiset.count_replicate_self]; omega

theorem lt_pow_len (a : ℕ) : (bitsL (2 ^ a - 1)).length ≤ a := by
  unfold bitsL
  rw [List.length_map, Nat.digits_length_le_iff (by norm_num)]
  have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  omega

/-- The starting point of the catalyst in the even case ($\sigma = (1^m) \uplus \lambda(h)$) and the edge $\sigma \to \pi$. -/
theorem even_case (X0 : ℕ) (π : Multiset ℕ) (hP : IsPart π) (hoc : oc π % 2 = 0)
    (h1 : 0 < oc π) :
    ∃ σ, IsPart σ ∧ oc σ % 2 = 1 ∧ lamEdge X0 σ π := by
  obtain ⟨a1, ha1, ha12⟩ := Multiset.countP_pos.mp h1
  have hoc1 : oc π = oc (π.erase a1) + 1 := by
    conv_lhs => rw [← Multiset.cons_erase ha1]
    rw [oc_cons, if_pos ha12]
  obtain ⟨a2, ha2, ha22⟩ := Multiset.countP_pos.mp (show 0 < oc (π.erase a1) by omega)
  have hoc2 : oc (π.erase a1) = oc ((π.erase a1).erase a2) + 1 := by
    conv_lhs => rw [← Multiset.cons_erase ha2]
    rw [oc_cons, if_pos ha22]
  obtain ⟨cs, hcs, hsum⟩ := good_of _ ((π.erase a1).erase a2) rfl
    (fun c hc => hP c (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hc))) (by omega)
  -- the component at position 0, c0 = B_{a1} + 2^{2 a1} B_{a2} (c0 ≡ 2 mod 3)
  set c0 := (2 ^ a1 - 1) + 2 ^ (2 * a1) * (2 ^ a2 - 1) with hc0
  have hlc0 : lam c0 = {a1, a2} := by
    rw [hc0, lam_sep, lam_mersenne _ (by omega), lam_mersenne _ (by omega)]
    · rfl
    · have := lt_pow_len a1
      rw [← lam_sum, lam_mersenne _ (by omega)]
      simp; omega
  have hm3 : c0 % 3 = 2 := by
    obtain ⟨t, rfl⟩ : ∃ t, a1 = 2 * t + 1 := ⟨a1 / 2, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, a2 = 2 * s + 1 := ⟨a2 / 2, by omega⟩
    have e1 : 2 ^ (2 * (2 * t + 1)) = 4 ^ (2 * t + 1) := by rw [pow_mul]; norm_num
    rw [hc0, two_pow_odd, two_pow_odd, e1]
    have m1 := pow4_mod t
    have m2 := pow4_mod s
    have m3 := pow4_mod (2 * t + 1)
    have p1 : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by norm_num)
    have p2 : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.add_mod, Nat.mul_mod, m3]
    have q1 : (2 * 4 ^ t - 1) % 3 = 1 := by omega
    have q2 : (2 * 4 ^ s - 1) % 3 = 1 := by omega
    rw [q1, q2]
  have hc0pos : 1 ≤ c0 := by
    have : 1 ≤ 2 ^ a1 - 1 := by
      have : 2 ≤ 2 ^ a1 := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  obtain ⟨h, eh1, eh2⟩ := sepT ((2 * c0 - 1) / 3) (cs.map (fun c => 2 * c / 3))
  have eT : lam (3 * h + 1) = π := by
    rw [eh2, show 3 * ((2 * c0 - 1) / 3) + 1 = 2 * c0 by omega, lam_two_mul, hlc0, List.map_map]
    have : (List.map ((fun c => lam (3 * c)) ∘ fun c => 2 * c / 3) cs) = cs.map lam := by
      apply List.map_congr_left
      intro c hc
      simp only [Function.comp]
      have := (hcs c hc).1
      rw [show 3 * (2 * c / 3) = 2 * c by omega, lam_two_mul]
    rw [this, hsum, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add,
      Multiset.cons_erase ha2, Multiset.cons_erase ha1]
  -- choose m so that the number of odd parts of σ is odd
  obtain ⟨m, hm1, hm2⟩ : ∃ m, X0 < m ∧ (m + oc (lam h)) % 2 = 1 := by
    by_cases hpar : (X0 + 1 + oc (lam h)) % 2 = 1
    · exact ⟨X0 + 1, by omega, hpar⟩
    · exact ⟨X0 + 2, by omega, by omega⟩
  have e := catEdge X0 h m hm1
  rw [eT] at e
  refine ⟨_, ?_, ?_, e⟩
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · rw [Multiset.eq_of_mem_replicate hx]; norm_num
    · exact lam_isPart h x hx
  · rw [oc_add, oc_rep1]; exact hm2

end Collatz.Buchi.R3.H3.UG8

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi

/-- `U_G8`: **proposition `H3.r68`** (every class of $C(X_0)$ can be reached from some class of $U^\ast$). -/
theorem r68 (X0 : ℕ) (hX : 1 ≤ X0) (π : Multiset ℕ) (h : inC X0 π) :
    ∃ π', inU π' ∧ Relation.ReflTransGen (lamEdge X0) π' π := by
  obtain ⟨hP, ⟨a, ha, hodd⟩, -⟩ := h
  have hpos : 0 < UG8.oc π :=
    Multiset.countP_pos.mpr ⟨a, ha, Nat.odd_iff.mp hodd⟩
  by_cases hpar : UG8.oc π % 2 = 1
  · obtain ⟨π', hU, e⟩ := UG8.odd_case X0 π hP hpar
    exact ⟨π', hU, Relation.ReflTransGen.single e⟩
  · obtain ⟨σ, hσP, hσ, e⟩ := UG8.even_case X0 π hP (by omega) hpos
    obtain ⟨π', hU, e'⟩ := UG8.odd_case X0 σ hσP hσ
    exact ⟨π', hU, Relation.ReflTransGen.head e' (Relation.ReflTransGen.single e)⟩

end Collatz.Buchi.R3.H3
