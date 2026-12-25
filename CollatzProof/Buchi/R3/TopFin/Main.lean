import CollatzProof.Buchi.R3.TopFin.Pump

/-!
# The proposition on finite lower sets with leading-digit alignment (all lower sets finite; root entry `paper_top_top_finite_lower_sets`)

The statement is `topFin_stmt` of `R3/TopFin/Statements.lean`. As in the proof in the second revision of the paper:
take `a ≥ 2` with `k^N (k+1) 2^a < 3^a - 1` by (e) of the lemma on elementary facts on `T` (the existing `exists_three_pow_gt`), and `z = 2^a - 1`.
By (d) of the same lemma (the existing `T_iter_mersenne` and `two_pow_le_T_iter`), the orbit stays above `2` for `a` steps and `T^a z = 3^a - 1`.
By (a) of the lemma on chains of descents (the existing `AutoWF.rel_iter_chain`; transitivity), `3^a - 1 ≺ z`. Since `↓z` is finite, the digit bound below a
finite lower set (`top_len`, `Pump.lean`) gives `3^a - 1 < k^N (k z + 1) ≤ k^N (k + 1) 2^a`, a contradiction.

**This is a component separate from the Lean route of the proposition on per-step descent with leading-digit alignment (`C.prop632` of `R3/C` (`r3_C_prop632` in `R3/Paper.lean`), the existing
`TopShort.prop_top`).** Neither irreflexivity nor well-foundedness is used (they appear neither in `#print axioms` nor in the proof term: they are not among the
hypotheses). Every base `k ≥ 2`, with no case split on the base.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.TopFin

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

/-- **The proposition on finite lower sets** (form with explicit arguments). -/
theorem top_fin {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hfin : ∀ x, {y | R y x}.Finite) :
    ¬ ∀ n, 2 < n → R (T n) n := by
  intro hdesc
  set N := Fintype.card σ
  -- (e) of the lemma on elementary facts on T
  obtain ⟨a, ha, hbig⟩ := exists_three_pow_gt (k ^ N * (k + 1))
  have h4 : 4 ≤ 2 ^ a := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  -- (d) of the lemma on elementary facts on T: `T^i z ≥ 2^a - 1 ≥ 3` (`i ≤ a`)
  have hz : ∀ i, i < a → 2 < T^[i] (2 ^ a - 1) := fun i hi => by
    have := two_pow_le_T_iter a i hi.le
    omega
  -- (a) of the lemma on chains of descents (`J = a`, `j = a`)
  have hrel : R (T^[a] (2 ^ a - 1)) (2 ^ a - 1) :=
    AutoWF.rel_iter_chain htrans hdesc _ a hz a (by omega) le_rfl
  rw [T_iter_mersenne a a le_rfl, Nat.sub_self, pow_zero, mul_one] at hrel
  -- The digit bound below a finite lower set
  have hlt : 3 ^ a - 1 < k ^ N * (k * (2 ^ a - 1) + 1) :=
    (top_len hk hA (2 ^ a - 1) (hfin _) _ hrel).2
  have hstep : k * (2 ^ a - 1) + 1 ≤ (k + 1) * 2 ^ a := by
    have h1 : k * (2 ^ a - 1) ≤ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : (k + 1) * 2 ^ a = k * 2 ^ a + 2 ^ a := by ring
    omega
  have hle : k ^ N * (k * (2 ^ a - 1) + 1) ≤ k ^ N * (k + 1) * 2 ^ a := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hstep
  exact absurd (lt_trans (lt_of_lt_of_le hlt hle) hbig) (lt_irrefl _)

/-- **The proposition on finite lower sets** (exactly as the statement `topFin_stmt`; not weakened). -/
theorem topFin : topFin_stmt.{u} := by
  intro σ _ k hk R A hA htrans hfin
  exact top_fin hk hA htrans hfin

end Collatz.Buchi.R3.TopFin
