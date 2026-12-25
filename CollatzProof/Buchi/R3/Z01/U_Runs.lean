/-
Implementation of the module `U_Runs` (no markers of unproved parts).
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.Z01.URuns`.
-/
import CollatzProof.Buchi.R3.Z01.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace URuns

section Aux
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- A segment of length `L` of the same counted letter (the form of the right-hand side of `lam_ge_iff`). -/
def HasBlock (w : List (Option Γ)) (L : ℕ) : Prop :=
  ∃ a γ, a + L ≤ w.length ∧ ∀ i, a ≤ i → i < a + L → w[i]? = some (some γ)

/-- The current run `cur` put back at the head of the word. -/
def pre : Option (Γ × ℕ) → List (Option Γ)
  | none => []
  | some (g, l) => List.replicate l (some g)

/-- The maximal length in the cutting that carries the current run `cur`. -/
def maxRun (cur : Option (Γ × ℕ)) (w : List (Option Γ)) : ℕ :=
  ((runsAux cur w).map RunVal.len).foldr max 0

omit [DecidableEq Γ] in
lemma hasBlock_nil {L : ℕ} (hL : 1 ≤ L) : ¬ HasBlock ([] : List (Option Γ)) L := by
  rintro ⟨a, γ, h, -⟩
  simp at h
  omega

omit [DecidableEq Γ] in
lemma hasBlock_none_cons {w : List (Option Γ)} {L : ℕ} (hL : 1 ≤ L) :
    HasBlock (none :: w) L ↔ HasBlock w L := by
  constructor
  · rintro ⟨a, γ, ha, h⟩
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · have := h 0 le_rfl (by omega)
      simp at this
    · refine ⟨a - 1, γ, by simp at ha; omega, fun i h1 h2 => ?_⟩
      have := h (i + 1) (by omega) (by omega)
      simpa using this
  · rintro ⟨a, γ, ha, h⟩
    refine ⟨a + 1, γ, by simp; omega, fun i h1 h2 => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simpa using h j (by omega) (by omega)

omit [DecidableEq Γ] in
/-- When what follows the run of `l` copies of `g` at the head does not start with `some g`, a segment fits in one of the two parts. -/
lemma hasBlock_split {g : Γ} {l : ℕ} {B : List (Option Γ)} (hB : B.head? ≠ some (some g))
    {L : ℕ} (hL : 1 ≤ L) :
    HasBlock (List.replicate l (some g) ++ B) L ↔ L ≤ l ∨ HasBlock B L := by
  constructor
  · rintro ⟨a, γ, ha, h⟩
    by_cases hal : a + L ≤ l
    · left; omega
    · right
      by_cases hla : l ≤ a
      · refine ⟨a - l, γ, by simp at ha; omega, fun i h1 h2 => ?_⟩
        have := h (i + l) (by omega) (by omega)
        rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)] at this
        simpa using this
      · exfalso
        have h1 := h (l - 1) (by omega) (by omega)
        have h2 := h l (by omega) (by omega)
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at h1
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self] at h2
        have hl1 : l - 1 < l := by omega
        simp only [hl1, ite_true, Option.some.injEq] at h1
        subst h1
        apply hB
        cases B with
        | nil => simp at h2
        | cons x B => simp at h2; simp [h2]
  · rintro (h | ⟨a, γ, ha, h⟩)
    · refine ⟨0, g, by simp; omega, fun i h1 h2 => ?_⟩
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp only [Nat.zero_add] at h2
      simp [h2.trans_le h]
    · refine ⟨a + l, γ, by simp; omega, fun i h1 h2 => ?_⟩
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate]
      exact h (i - l) (by omega) (by omega)

omit [DecidableEq Γ] in
@[simp] lemma len_mk (g : Γ) (l : ℕ) : RunVal.len (RunVal.mk g l) = l := rfl

lemma maxRun_nil_none : maxRun (none : Option (Γ × ℕ)) [] = 0 := by
  simp [maxRun, runsAux]

lemma maxRun_nil_some (g : Γ) (l : ℕ) : maxRun (some (g, l)) [] = l := by
  simp [maxRun, runsAux]

lemma maxRun_none_none (w : List (Option Γ)) : maxRun none (none :: w) = maxRun none w := by
  simp [maxRun, runsAux]

lemma maxRun_none_some (g : Γ) (w : List (Option Γ)) :
    maxRun none (some g :: w) = maxRun (some (g, 1)) w := by
  simp [maxRun, runsAux]

lemma maxRun_some_none (g : Γ) (l : ℕ) (w : List (Option Γ)) :
    maxRun (some (g, l)) (none :: w) = max l (maxRun none w) := by
  simp [maxRun, runsAux]

lemma maxRun_some_same (g : Γ) (l : ℕ) (w : List (Option Γ)) :
    maxRun (some (g, l)) (some g :: w) = maxRun (some (g, l + 1)) w := by
  simp [maxRun, runsAux]

lemma maxRun_some_diff {g g' : Γ} (hg : g' ≠ g) (l : ℕ) (w : List (Option Γ)) :
    maxRun (some (g, l)) (some g' :: w) = max l (maxRun (some (g', 1)) w) := by
  simp [maxRun, runsAux, hg]

/-- The generalized invariant: the form carrying the current run `cur`. -/
lemma maxRun_ge_iff (w : List (Option Γ)) : ∀ (cur : Option (Γ × ℕ)) (L : ℕ), 1 ≤ L →
    (L ≤ maxRun cur w ↔ HasBlock (pre cur ++ w) L) := by
  induction w with
  | nil =>
    intro cur L hL
    rcases cur with _ | ⟨g, l⟩
    · rw [maxRun_nil_none]
      simp only [pre, List.append_nil]
      constructor
      · intro h; omega
      · intro h; exact absurd h (hasBlock_nil hL)
    · rw [maxRun_nil_some]
      simp only [pre]
      rw [hasBlock_split (B := []) (by simp) hL]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · exact absurd h (hasBlock_nil hL)
  | cons x w ih =>
    intro cur L hL
    rcases cur with _ | ⟨g, l⟩
    · rcases x with _ | g'
      · rw [maxRun_none_none, ih none L hL]
        simp only [pre, List.nil_append]
        rw [hasBlock_none_cons hL]
      · rw [maxRun_none_some, ih (some (g', 1)) L hL]
        simp [pre]
    · rcases x with _ | g'
      · rw [maxRun_some_none, le_max_iff, ih none L hL]
        simp only [pre, List.nil_append]
        rw [hasBlock_split (B := none :: w) (by simp) hL, hasBlock_none_cons hL]
      · by_cases hg : g' = g
        · subst hg
          rw [maxRun_some_same, ih _ L hL]
          simp [pre, List.replicate_succ']
        · rw [maxRun_some_diff hg, le_max_iff, ih _ L hL]
          simp only [pre]
          rw [hasBlock_split (B := some g' :: w) (by simp [hg]) hL]
          simp

lemma runsAux_len_pos (w : List (Option Γ)) : ∀ cur : Option (Γ × ℕ),
    (∀ g l, cur = some (g, l) → 1 ≤ l) → ∀ x ∈ runsAux cur w, 1 ≤ x.len := by
  induction w with
  | nil =>
    intro cur hcur x hx
    rcases cur with _ | ⟨g, l⟩
    · simp [runsAux] at hx
    · simp [runsAux] at hx
      subst hx
      exact hcur g l rfl
  | cons y w ih =>
    intro cur hcur x hx
    rcases cur with _ | ⟨g, l⟩
    · rcases y with _ | g'
      · exact ih none (by simp) x (by simpa [runsAux] using hx)
      · exact ih (some (g', 1)) (by simp) x (by simpa [runsAux] using hx)
    · have hl := hcur g l rfl
      rcases y with _ | g'
      · simp only [runsAux, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hl
        · exact ih none (by simp) x hx
      · by_cases hg : g' = g
        · subst hg
          simp only [runsAux, ite_true] at hx
          exact ih (some (g', l + 1)) (by intro g0 l0 h; simp at h; omega) x hx
        · simp only [runsAux, hg, ite_false, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hl
          · exact ih (some (g', 1)) (by simp) x hx

omit [DecidableEq Γ] in
/-- Reading the word `w` from position `K` of an infinite input: the correspondence of states and outputs. -/
lemma shift (M : LTrans Q Γ) (s : ℕ → Bool) (w : List Bool) : ∀ K,
    (∀ j (h : j < w.length), s (K + j) = w[j]) →
    stState M s (K + w.length) = M.runFrom (stState M s K) w ∧
      ∀ j, j < w.length → (M.outFrom (stState M s K) w)[j]? = some (stOut M s (K + j)) := by
  induction w with
  | nil =>
    intro K _
    exact ⟨by simp [LTrans.runFrom], fun j hj => by simp at hj⟩
  | cons b w ih =>
    intro K hs
    have hb : s K = b := by
      have := hs 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at this
      exact this
    have hs' : ∀ j (h : j < w.length), s (K + 1 + j) = w[j] := by
      intro j h
      have := hs (j + 1) (by simp; omega)
      rw [show K + 1 + j = K + (j + 1) by omega]
      simpa using this
    obtain ⟨h1, h2⟩ := ih (K + 1) hs'
    have hst : stState M s (K + 1) = M.step (stState M s K) b := by
      simp [stState, hb]
    refine ⟨?_, ?_⟩
    · rw [show K + (b :: w).length = K + 1 + w.length by simp; omega, h1, hst]
      rfl
    · intro j hj
      rcases j with _ | j
      · simp [LTrans.outFrom, stOut, hb]
      · simp only [LTrans.outFrom, List.getElem?_cons_succ]
        rw [← hst, h2 j (by simpa using hj)]
        congr 2
        omega

end Aux

end URuns

/-! ## Module `U_Runs`: basics of runs -/

section Runs
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- A characterization of the maximal run length. -/
theorem lam_ge_iff (w : List (Option Γ)) (L : ℕ) :
    L ≤ ((runs w).map RunVal.len).foldr max 0 ↔
      L = 0 ∨ ∃ a γ, a + L ≤ w.length ∧ ∀ i, a ≤ i → i < a + L → w[i]? = some (some γ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have h := URuns.maxRun_ge_iff w none L hL
    simp only [URuns.maxRun, URuns.pre, List.nil_append] at h
    change L ≤ ((runsAux none w).map RunVal.len).foldr max 0 ↔ _
    rw [h]
    simp only [URuns.HasBlock]
    constructor
    · exact Or.inr
    · rintro (h0 | h0)
      · omega
      · exact h0

theorem runs_len_pos (w : List (Option Γ)) : ∀ x ∈ runs w, 1 ≤ x.len :=
  URuns.runsAux_len_pos w none (by simp)

theorem outFrom_length (M : LTrans Q Γ) (q : Q) (w : List Bool) :
    (M.outFrom q w).length = w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => simp [LTrans.outFrom, ih]

theorem outFrom_append (M : LTrans Q Γ) (q : Q) (w w' : List Bool) :
    M.outFrom q (w ++ w') = M.outFrom q w ++ M.outFrom (M.runFrom q w) w' := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => simp [LTrans.outFrom, LTrans.runFrom, ih]

theorem outFrom_stream (M : LTrans Q Γ) (s : ℕ → Bool) (K i : ℕ) (hi : i < K) :
    (M.outFrom M.start (List.ofFn (fun j : Fin K => s j)))[i]? = some (stOut M s i) := by
  have h := (URuns.shift M s (List.ofFn (fun j : Fin K => s j)) 0
    (by intro j hj; simp)).2 i (by simpa using hi)
  simpa [stState] using h

theorem lam_le_length (M : LTrans Q Γ) (msb : Bool) (n : ℕ) :
    lam M msb n ≤ (wordOf msb n).length := by
  rcases (lam_ge_iff (outWord M msb n) (lam M msb n)).mp le_rfl with h | ⟨a, γ, ha, -⟩
  · omega
  · rw [outWord, outFrom_length] at ha
    omega

theorem lam_eq_sup (M : LTrans Q Γ) (msb : Bool) (n : ℕ) :
    lam M msb n = ((F M msb n).map RunVal.len).sup := by
  simp only [lam, F, Multiset.map_coe, Multiset.sup_coe]
  rfl

end Runs

end Collatz.Buchi.R3.Z01
