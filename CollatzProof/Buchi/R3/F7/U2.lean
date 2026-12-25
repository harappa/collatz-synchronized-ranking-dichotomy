import CollatzProof.Buchi.R3.F7.U0

/-!
# Module `F7.U2` of `R3/F7`

Proofs of the lemmas of module `F7.U2`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

/-- Removing the first step of the orbit: `lorb q x (i+1)` is the orbit from `brApp (q 0) x` along the label sequence `q (· + 1)`. -/
lemma u24_lorb_succ (q : ℕ → Branch) (x : ℕ) :
    ∀ i, lorb q x (i + 1) = lorb (fun j => q (j + 1)) (brApp (q 0) x) i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    show brApp (q (i + 1)) (lorb q x (i + 1)) = brApp (q (i + 1)) _
    rw [ih]

lemma u24_lprodD_succ' (L : ℕ) (q : ℕ → Branch) :
    lprodD (L + 1) q = lprodD L (fun i => q (i + 1)) * (q 0).d :=
  Finset.prod_range_succ' _ _

/-- The product of a periodic sequence (repeating by `i % L`). -/
lemma u24_prod_rep {α : Type*} [CommMonoid α] (L : ℕ) (h : ℕ → α) (K : ℕ) :
    ∏ i ∈ Finset.range (K * L), h (i % L) = (∏ i ∈ Finset.range L, h i) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    have hx' : x < L := Finset.mem_range.mp hx
    rw [mul_comm K L, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']

/-- The sum of a periodic sequence (repeating by `i % L`). -/
lemma u24_sum_rep (L : ℕ) (h : ℕ → ℤ) (K : ℕ) :
    ∑ i ∈ Finset.range (K * L), h (i % L) = (K : ℤ) * ∑ i ∈ Finset.range L, h i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range L, h ((K * L + x) % L) = ∑ i ∈ Finset.range L, h i := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx' : x < L := Finset.mem_range.mp hx
      rw [mul_comm K L, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
    rw [this]; push_cast; ring

namespace NDMap

variable (G : NDMap M)

lemma u24_cls_eq_of_modEq {x : ℕ} {s : Fin M} (h : (x : ℤ) ≡ ((s : ℕ) : ℤ) [ZMOD (M : ℤ)]) :
    G.cls x = s := by
  have h' := Int.natCast_modEq_iff.mp h
  apply Fin.ext
  show x % M = s
  rw [h']
  exact Nat.mod_eq_of_lt s.2

lemma u24_walk_tail {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (h : G.Walk (L + 1) p q) :
    G.Walk L (fun i => p (i + 1)) (fun i => q (i + 1)) := fun i hi => h (i + 1) (by omega)

/-! ## `F7.U2` Labelled cylinders (using `CopF1`) -/

/-- [`F7.U2`] The cylinder lemma, part (i): all positive integers of one class modulo `M · D(w)` follow a labelled walk. -/
lemma cyl (hcop : G.CopF1) : ∀ (L : ℕ) (p : ℕ → Fin M) (q : ℕ → Branch), G.Walk L p q →
    ∃ r : ℤ, r ≡ ((p 0 : ℕ) : ℤ) [ZMOD (M : ℤ)] ∧
      ∀ x : ℕ, 1 ≤ x → (x : ℤ) ≡ r [ZMOD ((M * lprodD L q : ℕ) : ℤ)] →
        ∀ i ≤ L, G.cls (lorb q x i) = p i := by
  intro L
  induction L with
  | zero =>
    intro p q _
    refine ⟨((p 0 : ℕ) : ℤ), Int.ModEq.refl _, ?_⟩
    intro x _ hmod i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have h1 : lprodD 0 q = 1 := by simp [lprodD]
    rw [h1, mul_one] at hmod
    simpa [lorb] using G.u24_cls_eq_of_modEq hmod
  | succ L ih =>
    intro p q hw
    obtain ⟨r', hr'0, hr'⟩ := ih (fun i => p (i + 1)) (fun i => q (i + 1)) (G.u24_walk_tail hw)
    obtain ⟨hβ, _, hedge⟩ := hw 0 (by omega)
    set β := q 0 with hβdef
    have hcopβ := hcop _ _ hβ
    obtain ⟨hd1, hdM⟩ := G.F2 _ _ hβ
    obtain ⟨c, hc⟩ := G.F3 _ _ hβ
    set D' := lprodD L (fun i => q (i + 1)) with hD'
    have hcopAD : Nat.Coprime β.A (β.d * D') := by
      apply Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right hdM hcopβ)
      rw [hD']; unfold lprodD
      apply Nat.Coprime.prod_right
      intro j hj
      have hj' : j < L := Finset.mem_range.mp hj
      obtain ⟨hqj, -, -⟩ := hw (j + 1) (by omega)
      exact Nat.Coprime.coprime_dvd_right (G.F2 _ _ hqj).2 hcopβ
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcopAD
    obtain ⟨m, hm⟩ := hdM
    have hd0 : (β.d : ℤ) ≠ 0 := by exact_mod_cast (show β.d ≠ 0 by omega)
    have hMd : M / β.d = m := by
      rw [hm]; exact Nat.mul_div_cancel_left m (by omega)
    rw [hc, Int.mul_ediv_cancel_left _ hd0, hMd] at hedge
    have hmdvd : (m : ℤ) ∣ c - r' := by
      have h1 : (m : ℤ) ∣ c - ((p 1 : ℕ) : ℤ) := Int.modEq_iff_dvd.mp hedge
      have h2 : (M : ℤ) ∣ ((p (0 + 1) : ℕ) : ℤ) - r' := Int.modEq_iff_dvd.mp hr'0
      have h3 : (m : ℤ) ∣ (M : ℤ) := ⟨β.d, by rw [hm]; push_cast; ring⟩
      have h4 := dvd_trans h3 h2
      simp only [zero_add] at h4
      have := dvd_add h1 h4
      simpa using this
    obtain ⟨τ, hτ⟩ := hmdvd
    refine ⟨((p 0 : ℕ) : ℤ) + (M : ℤ) * (u * (-τ)), ?_, ?_⟩
    · apply Int.modEq_iff_dvd.mpr
      exact ⟨-(u * (-τ)), by ring⟩
    · intro x hx hmod i hi
      have hQ : ((M * lprodD (L + 1) q : ℕ) : ℤ) = (M : ℤ) * ((D' : ℤ) * (β.d : ℤ)) := by
        rw [u24_lprodD_succ']; push_cast; ring
      rw [hQ] at hmod
      have hx0 : G.cls x = p 0 := by
        apply G.u24_cls_eq_of_modEq
        have h1 := Int.ModEq.of_mul_right _ hmod
        refine h1.trans ?_
        apply Int.modEq_iff_dvd.mpr
        exact ⟨-(u * (-τ)), by ring⟩
      obtain ⟨hsx, hsx1⟩ := G.brApp_spec hβ x hx hx0
      obtain ⟨w, hw'⟩ := Int.modEq_iff_dvd.mp hmod
      have hmod' : ((brApp β x : ℕ) : ℤ) ≡ r' [ZMOD ((M * D' : ℕ) : ℤ)] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨(β.A : ℤ) * w - τ * v, ?_⟩
        apply Int.eq_of_mul_eq_mul_left hd0
        have hm' : (M : ℤ) = β.d * m := by exact_mod_cast hm
        push_cast at huv ⊢
        linear_combination (-1 : ℤ) * hsx + (β.A : ℤ) * hw' - hc - (β.d : ℤ) * hτ
          + (M : ℤ) * τ * huv + τ * hm'
      have := hr' (brApp β x) hsx1 hmod'
      rcases i with _ | i
      · simpa [lorb] using hx0
      · rw [u24_lorb_succ]
        exact this i (by omega)

/-- A following point stays positive. -/
lemma u24_follow_pos {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (hw : G.Walk L p q) {x : ℕ}
    (hx : 1 ≤ x) (hf : ∀ i ≤ L, G.cls (lorb q x i) = p i) :
    ∀ i ≤ L, 1 ≤ lorb q x i := by
  intro i
  induction i with
  | zero => intro _; simpa [lorb] using hx
  | succ i ih =>
    intro hi
    obtain ⟨hβ, -, -⟩ := hw i (by omega)
    exact (G.brApp_spec hβ _ (ih (by omega)) (hf i (by omega))).2

/-- [`F7.U2`] The orbit of a following point is a branch path (active along the way, staying positive). -/
lemma follow_path {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (hw : G.Walk L p q) {x : ℕ}
    (hx : 1 ≤ x) (hf : ∀ i ≤ L, G.cls (lorb q x i) = p i) :
    G.Path x L (lorb q x) ∧ ∀ i ≤ L, 1 ≤ lorb q x i := by
  have hpos := G.u24_follow_pos hw hx hf
  refine ⟨⟨rfl, ?_⟩, hpos⟩
  intro i hi
  obtain ⟨hβ, -, -⟩ := hw i hi
  have hcls := hf i (by omega)
  refine ⟨⟨hpos i (by omega), ?_⟩, q i, ?_, rfl⟩
  · rw [hcls]; exact ⟨q i, hβ⟩
  · rw [hcls]; exact hβ

/-- [`F7.U2`] The cylinder lemma, part (ii): the difference of two points following the same walk is multiplied by `A/D`. -/
lemma follow_diff {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (hw : G.Walk L p q) {x x' : ℕ}
    (hx : 1 ≤ x) (hx' : 1 ≤ x') (hf : ∀ i ≤ L, G.cls (lorb q x i) = p i)
    (hf' : ∀ i ≤ L, G.cls (lorb q x' i) = p i) :
    ∀ n ≤ L, (lprodD n q : ℤ) * ((lorb q x' n : ℤ) - (lorb q x n : ℤ)) =
      (lprodA n q : ℤ) * ((x' : ℤ) - (x : ℤ)) := by
  intro n
  induction n with
  | zero => intro _; simp [lprodA, lprodD, lorb]
  | succ n ih =>
    intro hn
    obtain ⟨hβ, -, -⟩ := hw n (by omega)
    obtain ⟨e1, -⟩ := G.brApp_spec hβ _ (G.u24_follow_pos hw hx hf n (by omega)) (hf n (by omega))
    obtain ⟨e2, -⟩ := G.brApp_spec hβ _ (G.u24_follow_pos hw hx' hf' n (by omega))
      (hf' n (by omega))
    have ih' := ih (by omega)
    have hD : (lprodD (n + 1) q : ℤ) = (lprodD n q : ℤ) * (q n).d := by
      simp only [lprodD, Finset.prod_range_succ]; push_cast; rfl
    have hA : (lprodA (n + 1) q : ℤ) = (lprodA n q : ℤ) * (q n).A := by
      simp only [lprodA, Finset.prod_range_succ]; push_cast; rfl
    rw [hD, hA]
    show (lprodD n q : ℤ) * ((q n).d : ℤ) *
        ((brApp (q n) (lorb q x' n) : ℤ) - (brApp (q n) (lorb q x n) : ℤ)) = _
    linear_combination (lprodD n q : ℤ) * e2 - (lprodD n q : ℤ) * e1 + ((q n).A : ℤ) * ih'

lemma u24_mod_succ_cases (L i : ℕ) (hL : 1 ≤ L) :
    ((i % L) + 1 < L ∧ (i + 1) % L = i % L + 1) ∨ ((i % L) + 1 = L ∧ (i + 1) % L = 0) := by
  have h1 : (i + 1) % L = (i % L + 1) % L := (Nat.mod_add_mod i L 1).symm
  have h2 : i % L < L := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_ge (i % L + 1) L with h | h
  · left; refine ⟨h, ?_⟩; rw [h1]; exact Nat.mod_eq_of_lt h
  · right
    have h3 : i % L + 1 = L := by omega
    refine ⟨h3, ?_⟩; rw [h1, h3]; exact Nat.mod_self L

/-- [`F7.U2`] Repeating a cycle `K` times (vertices and labels by `i % L`) gives a walk. -/
lemma walk_rep {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (hc : G.ClosedWalk L p q) (K : ℕ) :
    G.Walk (K * L) (fun i => p (i % L)) (fun i => q (i % L)) := by
  obtain ⟨hL, hcl, hw⟩ := hc
  intro i _
  have hlt : i % L < L := Nat.mod_lt _ (by omega)
  rcases u24_mod_succ_cases L i hL with ⟨_, h⟩ | ⟨h3, h⟩
  · simp only [h]; exact hw _ hlt
  · simp only [h]
    have := hw _ hlt
    rw [h3, hcl] at this
    exact this

/-- [`F7.U2`] The product and the sum of a repetition. -/
lemma lprod_rep (L : ℕ) (q : ℕ → Branch) (K : ℕ) :
    lprodA (K * L) (fun i => q (i % L)) = lprodA L q ^ K ∧
      lprodD (K * L) (fun i => q (i % L)) = lprodD L q ^ K ∧
      lsumB (K * L) (fun i => q (i % L)) = K * lsumB L q :=
  ⟨u24_prod_rep L (fun i => (q i).A) K, u24_prod_rep L (fun i => (q i).d) K,
    u24_sum_rep L (fun i => (q i).b) K⟩

/-- [`F7.U2`] Under `CopF1`, every label of a neutral cycle has `A = d = 1`. -/
lemma coef_one_of_neutral (hcop : G.CopF1) {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (hc : G.ClosedWalk L p q) (heq : lprodA L q = lprodD L q) {i : ℕ} (hi : i < L) :
    (q i).A = 1 ∧ (q i).d = 1 := by
  obtain ⟨-, -, hw⟩ := hc
  have hcopAD : Nat.Coprime (lprodA L q) (lprodD L q) := by
    unfold lprodA lprodD
    apply Nat.Coprime.prod_left
    intro a ha
    apply Nat.Coprime.prod_right
    intro b hb
    obtain ⟨hqa, -, -⟩ := hw a (Finset.mem_range.mp ha)
    obtain ⟨hqb, -, -⟩ := hw b (Finset.mem_range.mp hb)
    exact Nat.Coprime.coprime_dvd_right (G.F2 _ _ hqb).2 (hcop _ _ hqa)
  rw [heq] at hcopAD
  have hD : lprodD L q = 1 := Nat.coprime_self _ |>.mp hcopAD
  have hA : lprodA L q = 1 := heq.trans hD
  have hmem : i ∈ Finset.range L := Finset.mem_range.mpr hi
  refine ⟨Nat.dvd_one.mp ?_, Nat.dvd_one.mp ?_⟩
  · rw [← hA]; unfold lprodA; exact Finset.dvd_prod_of_mem (fun j => (q j).A) hmem
  · rw [← hD]; unfold lprodD; exact Finset.dvd_prod_of_mem (fun j => (q j).d) hmem

end NDMap

end Collatz.Buchi.R3.F7
