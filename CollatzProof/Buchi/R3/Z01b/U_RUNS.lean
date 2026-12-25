/-
An implementation of module `U_RUNS`.
-/
import CollatzProof.Buchi.R3.Z01b.Statements
import CollatzProof.Buchi.R3.Z01.U_Runs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-- The extraction of separators stopped midway: the list of closed separators and the current run. -/
def runsPre {Γ : Type v} [DecidableEq Γ] : Option (Γ × ℕ) → List (Option Γ) → List (RunVal Γ) × Option (Γ × ℕ)
  | cur, [] => ([], cur)
  | none, none :: w => runsPre none w
  | none, some g :: w => runsPre (some (g, 1)) w
  | some (g, l), none :: w => (RunVal.mk g l :: (runsPre none w).1, (runsPre none w).2)
  | some (g, l), some g' :: w =>
      if g' = g then runsPre (some (g, l + 1)) w
      else (RunVal.mk g l :: (runsPre (some (g', 1)) w).1, (runsPre (some (g', 1)) w).2)

/-- Close the current run. -/
def closeCur {Γ : Type v} : Option (Γ × ℕ) → List (RunVal Γ)
  | none => []
  | some (g, l) => [RunVal.mk g l]

theorem runsAux_eq_pre {Γ : Type v} [DecidableEq Γ] (cur : Option (Γ × ℕ)) (w : List (Option Γ)) :
    runsAux cur w = (runsPre cur w).1 ++ closeCur (runsPre cur w).2 := by
  induction w generalizing cur with
  | nil => rcases cur with _ | ⟨g, l⟩ <;> rfl
  | cons o w ih =>
    rcases cur with _ | ⟨g, l⟩ <;> rcases o with _ | g'
    · simp only [runsAux, runsPre]; exact ih none
    · simp only [runsAux, runsPre]; exact ih _
    · simp only [runsAux, runsPre, List.cons_append]; rw [ih none]
    · simp only [runsAux, runsPre]
      split_ifs
      · exact ih _
      · simp only [List.cons_append]; rw [ih _]

theorem runsPre_append {Γ : Type v} [DecidableEq Γ] (cur : Option (Γ × ℕ)) (w₁ w₂ : List (Option Γ)) :
    runsPre cur (w₁ ++ w₂) =
      ((runsPre cur w₁).1 ++ (runsPre (runsPre cur w₁).2 w₂).1, (runsPre (runsPre cur w₁).2 w₂).2) := by
  induction w₁ generalizing cur with
  | nil => simp [runsPre]
  | cons o w ih =>
    rcases cur with _ | ⟨g, l⟩ <;> rcases o with _ | g'
    · simp only [List.cons_append, runsPre]; exact ih none
    · simp only [List.cons_append, runsPre]; exact ih _
    · simp only [List.cons_append, runsPre, ih none]
    · simp only [List.cons_append, runsPre]
      split_ifs
      · exact ih _
      · simp only [ih _, List.cons_append]

/-- The number of a word (from the least significant digit). -/
def numOf (w : List Bool) : ℕ := w.foldr (fun b n => Nat.bit b n) 0

theorem bits_numOf (w : List Bool) (h : w.getLast? = some true) : Nat.bits (numOf w) = w := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    rcases w with _ | ⟨c, w⟩
    · simp at h
      subst h
      rfl
    · have h' : (c :: w).getLast? = some true := by
        rw [List.getLast?_cons_cons] at h; exact h
      have ih' := ih h'
      show Nat.bits (Nat.bit b (numOf (c :: w))) = b :: c :: w
      have hne : numOf (c :: w) ≠ 0 := by
        intro h0
        rw [h0, Nat.zero_bits] at ih'
        exact List.cons_ne_nil _ _ ih'.symm
      rw [Nat.bits_append_bit _ _ (fun h0 => absurd h0 hne), ih']

theorem numOf_bits (n : ℕ) : numOf (Nat.bits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [Nat.bit0_bits k (by omega)]
      show Nat.bit false (numOf (Nat.bits k)) = 2 * k
      rw [ih k (by omega), Nat.bit_val]; simp
    · rw [Nat.bit1_bits k]
      show Nat.bit true (numOf (Nat.bits k)) = 2 * k + 1
      rw [ih k (by omega), Nat.bit_val]; simp

namespace URUNS

lemma cur_le {Γ : Type v} [DecidableEq Γ] (w : List (Option Γ)) :
    ∀ (g : Γ) (l : ℕ), ∃ x ∈ (runsPre (some (g, l)) w).1 ++ closeCur (runsPre (some (g, l)) w).2,
      l ≤ x.len := by
  induction w with
  | nil => intro g l; exact ⟨RunVal.mk g l, by simp [runsPre, closeCur], le_rfl⟩
  | cons o w ih =>
    intro g l
    rcases o with _ | g'
    · exact ⟨RunVal.mk g l, by simp [runsPre], le_rfl⟩
    · simp only [runsPre]
      split_ifs
      · obtain ⟨x, hx, hl⟩ := ih g (l + 1)
        exact ⟨x, hx, by omega⟩
      · exact ⟨RunVal.mk g l, by simp, le_rfl⟩

lemma le_foldr_max (l : List ℕ) (a : ℕ) (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma F_split {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ) (w : List Bool) :
    runs (outWord M false (numOf (w ++ [true]))) =
      (runsPre none (M.outFrom M.start w)).1 ++
        ((runsPre (runsPre none (M.outFrom M.start w)).2
            (M.outFrom (M.runFrom M.start w) [true])).1 ++
          closeCur (runsPre (runsPre none (M.outFrom M.start w)).2
            (M.outFrom (M.runFrom M.start w) [true])).2) := by
  have hb : Nat.bits (numOf (w ++ [true])) = w ++ [true] := bits_numOf _ (by simp)
  unfold runs outWord wordOf
  simp only [Bool.false_eq_true, if_false, hb, outFrom_append, runsAux_eq_pre, runsPre_append,
    List.append_assoc]

end URUNS

open URUNS in
/-- The number of closed separators of a prefix is at most the number for the number with `1` appended. -/
theorem pre_count_le {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ) (w : List Bool)
    (x : RunVal Γ) :
    (((runsPre none (M.outFrom M.start w)).1 : List (RunVal Γ)) : Multiset (RunVal Γ)).count x ≤
      (F M false (numOf (w ++ [true]))).count x := by
  unfold F
  rw [F_split, Multiset.coe_count, Multiset.coe_count, List.count_append]
  exact Nat.le_add_right _ _

open URUNS in
/-- The length of the current run of a prefix is at most $\lambda$ of the number with `1` appended. -/
theorem pre_cur_le {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ) (w : List Bool)
    (g : Γ) (l : ℕ) (h : (runsPre none (M.outFrom M.start w)).2 = some (g, l)) :
    l ≤ lam M false (numOf (w ++ [true])) := by
  unfold lam
  rw [F_split, h]
  obtain ⟨x, hx, hl⟩ := cur_le (M.outFrom (M.runFrom M.start w) [true]) g l
  refine hl.trans (le_foldr_max _ _ ?_)
  exact List.mem_map.mpr ⟨x, List.mem_append_right _ hx, rfl⟩

end Collatz.Buchi.R3.Z01b
