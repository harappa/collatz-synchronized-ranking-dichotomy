import CollatzProof.Buchi.R3.PsiEx.Machine

/-!
# The example $\prec_\Psi$ for `H4.densSUp_stmt`

The statements are in `PsiEx/Statements.lean`. Components: the arithmetic in `PsiEx/Arith.lean`, the machine in `PsiEx/Machine.lean`.

* (a) `psi_recognized`: recognized by the 9-state machine `psiDFA` in base 3 with most-significant-digit alignment (all $y, x$).
* (b) `psi_trans`, `psi_wf`.
* (c) `psi_eprec`: the set of failures is exactly $\{n > 2 \mid n \equiv 2 \pmod 6\}$. The written proof's form is `psi_eprec_paper`.
* Summary `psi_example` ((D) outside the exceptional set $\{n \mid n \equiv 2 \pmod 6\}$, `psi_descOff`).
* Role: `not_densSUp_le` (for $q \le 6p$, `densSUp_le_stmt p q` is false; in particular `not_densSUp_le_one_sixth`).
  `densSUp_le_zero_iff`: the version with `p = 0`, `q = 1` is `H4.densSUp_stmt.{0}` itself.
* Checks and contrasts: `psi_eprec_not_udzero` (the exceptional set does not have upper density 0, consistent with `H4.densSUp_stmt`),
  `not_descOff_empty` ((D) fails if the exceptional set is empty), `lt_eprec` (for `<` the set of failures is
  $\{n > 2 \mid n \text{ odd}\}$, different from that of `psiRel`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.PsiEx

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H4

/-! ## Statements (A) -/

/-- **(a)** Recognized by a deterministic finite automaton in base 3 with most-significant-digit alignment. -/
theorem psi_recognized :
    ∃ (σ : Type) (_ : Fintype σ) (A : DFA (Option ℕ × Option ℕ) σ), RelRecognizedTop 3 psiRel A :=
  ⟨Ordering × Ordering, inferInstance, psiDFA, psi_recognized_by⟩

/-- **(b)** Transitive. -/
theorem psi_trans : ∀ x y z, psiRel x y → psiRel y z → psiRel x z :=
  fun _ _ _ h1 h2 => lt_trans h1 h2

/-- **(b)** Well-founded (the pullback of $<$). -/
theorem psi_wf : WellFounded psiRel := InvImage.wf psiP wellFounded_lt

/-- **(c)** The set of failures is exactly $\{n > 2 \mid n \equiv 2 \pmod 6\}$. -/
theorem psi_eprec : ∀ n, n ∈ EPrec psiRel ↔ 2 < n ∧ n % 6 = 2 := by
  intro n
  show (2 < n ∧ ¬ psiP (T n) < psiP n) ↔ _
  constructor
  · rintro ⟨hn, h⟩; exact ⟨hn, (psi_eprec_iff n hn).mp h⟩
  · rintro ⟨hn, h⟩; exact ⟨hn, (psi_eprec_iff n hn).mpr h⟩

/-- The written proof's form of (c): $\{n > 2 \mid n \text{ is even and } n \equiv 2 \pmod 3\}$. -/
theorem psi_eprec_paper : ∀ n, n ∈ EPrec psiRel ↔ 2 < n ∧ n % 2 = 0 ∧ n % 3 = 2 := by
  intro n; rw [psi_eprec]; omega

/-- (D): `T n ≺_Ψ n` outside the exceptional set $\{n \mid n \equiv 2 \pmod 6\}$. -/
theorem psi_descOff : DescOff psiRel {n | n % 6 = 2} := by
  intro n hn hE
  by_contra h
  exact hE ((psi_eprec n).mp ⟨hn, h⟩).2

/-- **Summary**. -/
theorem psi_example :
    (∃ (σ : Type) (_ : Fintype σ) (A : DFA (Option ℕ × Option ℕ) σ), RelRecognizedTop 3 psiRel A) ∧
      (∀ x y z, psiRel x y → psiRel y z → psiRel x z) ∧ WellFounded psiRel ∧
      (∀ n, n ∈ EPrec psiRel ↔ 2 < n ∧ n % 6 = 2) ∧ DescOff psiRel {n | n % 6 = 2} :=
  ⟨psi_recognized, psi_trans, psi_wf, psi_eprec, psi_descOff⟩

example : psi_recognized_stmt := psi_recognized
example : psi_trans_stmt := psi_trans
example : psi_wf_stmt := psi_wf
example : psi_eprec_stmt := psi_eprec
example : psi_example_stmt := psi_example

/-! ## The version of `H4.densSUp_stmt` with upper density at most `p/q` is false -/

/-- `UDLe S 0 1` is `UDZero S`. -/
theorem udle_zero_one_iff (S : Set ℕ) : UDLe S 0 1 ↔ UDZero S := by
  simp [UDLe, UDZero]

/-- The version with `p = 0`, `q = 1` is `H4.densSUp_stmt` itself (with the state type in universe 0). -/
theorem densSUp_le_zero_iff : densSUp_le_stmt 0 1 ↔ densSUp_stmt.{0} := by
  constructor
  · intro h σ _ k hk R A hA ht hw E hE
    exact h hk hA ht hw E ((udle_zero_one_iff E).mpr hE)
  · intro h σ _ k hk R A hA ht hw E hE
    exact h hk hA ht hw E ((udle_zero_one_iff E).mp hE)

/-- $\#(\{n \mid n \equiv 2 \pmod 6\} \cap [0, X)) = \lfloor (X+3)/6 \rfloor$. -/
theorem cnt_mod6 (X : ℕ) : cnt {n | n % 6 = 2} X = (X + 3) / 6 := by
  have h : ({n | n % 6 = 2} ∩ Set.Iio X : Set ℕ) =
      ↑((Finset.range X).filter (fun n => n % 6 = 2)) := by
    ext n; simp [and_comm]
  unfold cnt
  rw [h, Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
  clear h
  induction X with
  | zero => simp
  | succ X ih => rw [Nat.count_succ, ih]; split_ifs <;> omega

/-- If $q \le 6p$, the upper density of $\{n \mid n \equiv 2 \pmod 6\}$ is at most $p/q$. -/
theorem udle_mod6 (p q : ℕ) (hpq : q ≤ 6 * p) : UDLe {n | n % 6 = 2} p q := by
  intro m _
  refine ⟨3 * (m * p), fun X hX => ?_⟩
  rw [cnt_mod6]
  have h6 : 6 * ((X + 3) / 6) ≤ X + 3 := Nat.mul_div_le _ _
  calc m * q * ((X + 3) / 6) ≤ m * (6 * p) * ((X + 3) / 6) := by gcongr
    _ = m * p * (6 * ((X + 3) / 6)) := by ring
    _ ≤ m * p * (X + 3) := by gcongr
    _ = m * p * X + 3 * (m * p) := by ring
    _ ≤ m * p * X + X := Nat.add_le_add_left hX _
    _ = (m * p + 1) * X := by ring

/-- **Role**: if $q \le 6p$ (in particular $p/q = 1/6$), `H4.densSUp_stmt` with the hypothesis replaced by "upper density at most $p/q$" is false.
The counterexample is $\prec_\Psi$ in base 3 with most-significant-digit alignment and $E = \{n \mid n \equiv 2 \pmod 6\}$. The content
lies in the case $1/6 \le p/q < 1$: for $q = 0$, `UDLe` is always true, and for $q \le p$, $E = \mathbb N$ makes it trivially false.
The accompanying paper states: "if weakened to upper density at most $1/6$, the conclusion is false in base 3 with most-significant-digit alignment". -/
theorem not_densSUp_le (p q : ℕ) (hpq : q ≤ 6 * p) : ¬ densSUp_le_stmt p q := fun h =>
  h (k := 3) (by norm_num) psi_recognized_by psi_trans psi_wf {n | n % 6 = 2} (udle_mod6 p q hpq)
    psi_descOff

theorem not_densSUp_le_one_sixth : ¬ densSUp_le_stmt 1 6 := not_densSUp_le 1 6 le_rfl

/-! ## Checks and contrasts -/

/-- The exceptional set does not have upper density 0 (consistent with the conclusion `densSUp_pos_stmt` of `H4`). -/
theorem not_udzero_mod6 : ¬ UDZero {n | n % 6 = 2} := by
  intro h
  obtain ⟨X0, hX0⟩ := h 7 (by norm_num)
  have := hX0 (X0 + 15) (by omega)
  rw [cnt_mod6] at this
  omega

theorem psi_eprec_not_udzero : ¬ UDZero (EPrec psiRel) := by
  intro h
  obtain ⟨X0, hX0⟩ := h 7 (by norm_num)
  set X := X0 + 60 with hXdef
  -- $\{n \mid n \equiv 2\} \cap [0,X) \subseteq (E_\Psi \cap [0,X)) \cup \{2\}$
  have hsub : ({n | n % 6 = 2} ∩ Set.Iio X : Set ℕ) ⊆ (EPrec psiRel ∩ Set.Iio X) ∪ {2} := by
    intro n ⟨hn6, hnX⟩
    by_cases h2 : n = 2
    · right; exact h2
    · left
      have hn6' : n % 6 = 2 := hn6
      exact ⟨(psi_eprec n).mpr ⟨by omega, hn6'⟩, hnX⟩
  have hfin : (EPrec psiRel ∩ Set.Iio X).Finite := (Set.finite_Iio X).subset Set.inter_subset_right
  have hle : cnt {n | n % 6 = 2} X ≤ cnt (EPrec psiRel) X + 1 := by
    unfold cnt
    calc ({n | n % 6 = 2} ∩ Set.Iio X : Set ℕ).ncard
        ≤ ((EPrec psiRel ∩ Set.Iio X) ∪ {2}).ncard :=
          Set.ncard_le_ncard hsub (hfin.union (Set.finite_singleton 2))
      _ ≤ (EPrec psiRel ∩ Set.Iio X).ncard + ({2} : Set ℕ).ncard := Set.ncard_union_le _ _
      _ = _ := by rw [Set.ncard_singleton]
  have h7 := hX0 X (by omega)
  rw [cnt_mod6] at hle
  omega

/-- If the exceptional set is empty, (D) fails ($n = 8$). -/
theorem not_descOff_empty : ¬ DescOff psiRel ∅ := by
  intro h
  have := h 8 (by norm_num) (by simp)
  have h8 : (8 : ℕ) ∈ EPrec psiRel := (psi_eprec 8).mpr ⟨by norm_num, by norm_num⟩
  exact h8.2 this

/-- Contrast: for `<` the set of failures is $\{n > 2 \mid n \text{ is odd}\}$. -/
theorem lt_eprec : ∀ n, n ∈ EPrec (· < ·) ↔ 2 < n ∧ n % 2 = 1 := by
  intro n
  show (2 < n ∧ ¬ T n < n) ↔ _
  unfold T
  split_ifs with h <;> omega

theorem lt_eprec_ne : EPrec (· < ·) ≠ EPrec psiRel := by
  intro h
  have h3 : (3 : ℕ) ∈ EPrec (· < ·) := (lt_eprec 3).mpr ⟨by norm_num, by norm_num⟩
  rw [h, psi_eprec] at h3
  omega

/-- Small values: $P(4) = 4$ ($11_3$), $P(5) = 1$ ($12_3$), $P(8) = 0$ ($22_3$), $P(17) = 1$ ($122_3$),
$P(26) = 0$ ($222_3$). -/
example : psiP 4 = 4 := psiP_of_eq (t := 0) (by norm_num) (by norm_num)
example : psiP 5 = 1 := psiP_of_eq (t := 1) (by norm_num) (by norm_num)
example : psiP 8 = 0 := psiP_of_eq (t := 2) (by norm_num) (by norm_num)
example : psiP 17 = 1 := psiP_of_eq (t := 2) (by norm_num) (by norm_num)
example : psiP 26 = 0 := psiP_of_eq (t := 3) (by norm_num) (by norm_num)

/-- Irreflexive. -/
theorem psi_irrefl (x : ℕ) : ¬ psiRel x x := lt_irrefl _

end Collatz.Buchi.R3.PsiEx
