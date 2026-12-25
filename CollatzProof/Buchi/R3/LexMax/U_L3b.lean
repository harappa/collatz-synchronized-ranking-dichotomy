/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_L3b`: the machine of LEXMAX and its number of states.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UL3b`.
Written proof: LEXMAX 4 (number of states) and "automatic" in LEXMAX 1. An explicit two-stage machine:
the stage-2 index is `normIdx` extended to all arguments by `% (2m+1)` (it agrees for `r, s < 2^m` by `normIdx_lt`),
the width is `W = Wm m = 3^m + 2^m`, the coefficients are `idxA` and `idxB` (`normA_idx`, `normB_idx`), and the threshold is `thr0`.
-/
import CollatzProof.Buchi.R3.LexMax.U_B4b
import CollatzProof.Buchi.R3.LexMax.U_L3a

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UL3b

/-- A geometric sum: $3\sum_{i<m}4^i + 1 = 4^m$. -/
lemma geom4 (m : ℕ) : 3 * (∑ i ∈ Finset.range m, 4 ^ i) + 1 = 4 ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma sum_eq_div (m : ℕ) : (∑ i ∈ Finset.range m, 4 ^ i) = (4 ^ m - 1) / 3 := by
  have := geom4 m
  omega

/-- $2m + 1 \le \binom{m+2}{2}$. -/
lemma two_mul_succ_le_choose (m : ℕ) : 2 * m + 1 ≤ Nat.choose (m + 2) 2 := by
  rw [Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  rw [show m + 2 - 1 = m + 1 by omega]
  nlinarith [Nat.le_mul_self m]

/-- The stage-2 index (`normIdx` put into `Fin` by `% (2m+1)`). -/
def lexIdx (m r s : ℕ) : Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨(normIdx m r s).1 % (2 * m + 1), Nat.mod_lt _ (by omega)⟩,
    ⟨(normIdx m r s).2 % (2 * m + 1), Nat.mod_lt _ (by omega)⟩)

/-- The coefficient `A` from the index. -/
def lexCA (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) : ℕ := idxA m ((p.1 : ℕ), (p.2 : ℕ))

/-- The coefficient `B` from the index. -/
def lexCB (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) : ℕ := idxB m ((p.1 : ℕ), (p.2 : ℕ))

lemma lexIdx_val (m r s : ℕ) (hr : r < 2 ^ m) (hs : s < 2 ^ m) :
    (((lexIdx m r s).1 : ℕ), ((lexIdx m r s).2 : ℕ)) = normIdx m r s := by
  obtain ⟨h1, h2⟩ := normIdx_lt m r s hr hs
  simp only [lexIdx, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

lemma lexCA_eq (m r s : ℕ) (hr : r < 2 ^ m) (hs : s < 2 ^ m) :
    lexCA m (lexIdx m r s) = normA m r s := by
  rw [lexCA, lexIdx_val m r s hr hs, normA_idx]

lemma lexCB_eq (m r s : ℕ) (hr : r < 2 ^ m) (hs : s < 2 ^ m) :
    lexCB m (lexIdx m r s) = normB m r s := by
  rw [lexCB, lexIdx_val m r s hr hs, normB_idx]

end UL3b

open UL3b

theorem card_LexState (m : ℕ) :
    Fintype.card (LexState m) = (∑ i ∈ Finset.range m, 4 ^ i) + (2 * m + 1) ^ 2 * (2 * Wm m + 1) := by
  rw [show Fintype.card (LexState m) =
      Fintype.card (TwoStageState m (Wm m) (Fin (2 * m + 1) × Fin (2 * m + 1))) from rfl,
    card_TwoStageState]
  simp [Fintype.card_prod, Fintype.card_fin, sq]

theorem card_LexState_le (m : ℕ) : Fintype.card (LexState m) ≤ lexBound m := by
  rw [card_LexState, lexBound, sum_eq_div]
  apply Nat.add_le_add_left
  have h1 : (2 * m + 1) ^ 2 ≤ (Nat.choose (m + 2) 2) ^ 2 :=
    Nat.pow_le_pow_left (two_mul_succ_le_choose m) 2
  have h2 : 2 * Wm m + 1 ≤ 3 ^ (m + 1) + 2 ^ m + 7 := by
    unfold Wm
    have : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
    rw [pow_succ]
    omega
  exact Nat.mul_le_mul h1 h2

theorem lexmax_machine_val (m : ℕ) (hm : 1 ≤ m) :
    ∃ M : DFA (ℕ × ℕ) (LexState m), ValRecognizedBy (lexRel m) M := by
  have h3 : (2 : ℤ) ^ m ≥ 0 := by positivity
  obtain ⟨M, hM⟩ := twoStage_val m (Wm m) hm (Fin (2 * m + 1) × Fin (2 * m + 1)) (lexIdx m)
    (lexCA m) (lexCB m) (thr0 m) (lexRel m)
    (fun r s hr hs => by
      rw [lexCA_eq m r s hr hs]
      have := normA_le m r s hr hs
      unfold Wm
      omega)
    (fun r s hr hs => by
      rw [lexCB_eq m r s hr hs]
      have := normB_le m r s hr hs
      unfold Wm
      omega)
    (fun r s hr hs => by
      obtain ⟨h1, h2⟩ := thr0_bound m r s hr hs
      unfold Wm
      push_cast
      constructor <;> linarith)
    (fun r s y x hr hs => by
      rw [lexCA_eq m r s hr hs, lexCB_eq m r s hr hs]
      exact lexRel_lift m r s y x hm hr hs)
  exact ⟨M, hM⟩

theorem lexmax_machine : lexmax_machine_stmt := by
  intro m hm
  obtain ⟨M, hM⟩ := lexmax_machine_val m hm
  exact ⟨LexState m, inferInstance, M, card_LexState_le m, pad_of_val _ M hM⟩

theorem lexmax_inO : lexmax_inO_stmt := by
  intro m hm
  obtain ⟨M, hM⟩ := lexmax_machine_val m hm
  obtain ⟨htr, -, hwf⟩ := lexmax_order m
  exact OClass_of_val (lexBound m) (lexRel m) M hM (card_LexState_le m) htr hwf

end Collatz.Buchi.R3.LexMax
