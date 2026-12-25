/-
An implementation of module `U_FREG`.
-/
import CollatzProof.Buchi.R3.Z01b.Statements
import CollatzProof.Buchi.R3.Z01b.U_RUNS
import CollatzProof.Buchi.R3.Z01.U_Runs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-! ## Module `U_FREG` -/

namespace UFREG

variable {Q : Type u} {Γ : Type v}

/-- The letter of the value of a separator is the letter of the current run or a letter occurring in the word. -/
lemma runsAux_good [DecidableEq Γ] (good : Γ → Prop) (w : List (Option Γ)) : ∀ (cur : Option (Γ × ℕ)),
    (∀ g l, cur = some (g, l) → good g) → (∀ g, some g ∈ w → good g) →
    ∀ x ∈ runsAux cur w, ∃ g l, x = RunVal.mk g l ∧ good g := by
  induction w with
  | nil =>
    intro cur hc _ x hx
    rcases cur with _ | ⟨g, l⟩
    · simp [runsAux] at hx
    · simp only [runsAux, List.mem_singleton] at hx
      exact ⟨g, l, hx, hc g l rfl⟩
  | cons o w ih =>
    intro cur hc hw x hx
    have hw' : ∀ g, some g ∈ w → good g := fun g hg => hw g (List.mem_cons_of_mem _ hg)
    rcases cur with _ | ⟨g, l⟩ <;> rcases o with _ | g'
    · simp only [runsAux] at hx
      exact ih none (by simp) hw' x hx
    · simp only [runsAux] at hx
      refine ih (some (g', 1)) ?_ hw' x hx
      intro g₁ l₁ h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hw g' (by simp)
    · simp only [runsAux, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨g, l, rfl, hc g l rfl⟩
      · exact ih none (by simp) hw' x hx
    · simp only [runsAux] at hx
      split_ifs at hx with hgg
      · refine ih (some (g, l + 1)) ?_ hw' x hx
        intro g₁ l₁ h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact hc g l rfl
      · rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨g, l, rfl, hc g l rfl⟩
        · refine ih (some (g', 1)) ?_ hw' x hx
          intro g₁ l₁ h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          exact hw g' (by simp)

/-- A letter occurring in the output word is an output of a transition. -/
lemma out_of_mem (M : LTrans Q Γ) (g : Γ) (w : List Bool) :
    ∀ q, some g ∈ M.outFrom q w → ∃ q' b, M.out q' b = some g := by
  induction w with
  | nil => intro q h; simp [LTrans.outFrom] at h
  | cons b w ih =>
    intro q h
    simp only [LTrans.outFrom, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨q, b, h.symm⟩
    · exact ih _ h

/-- The multiset (with repetitions) of the values (of length at most `L`) that can occur. -/
noncomputable def valsMS [Fintype Q] (M : LTrans Q Γ) (L : ℕ) : Multiset (RunVal Γ) :=
  Multiset.filterMap id ((Finset.univ : Finset (Q × Bool × Fin (L + 1))).val.map
    (fun t => (M.out t.1 t.2.1).map (fun g => RunVal.mk g t.2.2.val)))

lemma mem_valsMS [Fintype Q] (M : LTrans Q Γ) (L : ℕ) (g : Γ) (l : ℕ) (q : Q) (b : Bool)
    (hq : M.out q b = some g) (hl : l ≤ L) : RunVal.mk g l ∈ valsMS M L := by
  unfold valsMS
  rw [Multiset.mem_filterMap]
  refine ⟨some (RunVal.mk g l), Multiset.mem_map.mpr ⟨(q, b, ⟨l, by omega⟩), Finset.mem_univ _, ?_⟩, rfl⟩
  simp [hq]

/-- The abstract state of a word: the state of the machine, the current run, and the multiset of closed separators (`none` once it exceeds `φ`). -/
def absSt [DecidableEq Γ] (M : LTrans Q Γ) (φ : Multiset (RunVal Γ)) (w : List Bool) :
    Q × Option (Γ × ℕ) × Option (Multiset (RunVal Γ)) :=
  (M.runFrom M.start w, (runsPre none (M.outFrom M.start w)).2,
    if (((runsPre none (M.outFrom M.start w)).1 : List (RunVal Γ)) : Multiset (RunVal Γ)) ≤ φ then
      some ((runsPre none (M.outFrom M.start w)).1 : Multiset (RunVal Γ)) else none)

/-- One step of abstract states. -/
def absStep [DecidableEq Γ] (M : LTrans Q Γ) (φ : Multiset (RunVal Γ))
    (x : Q × Option (Γ × ℕ) × Option (Multiset (RunVal Γ))) (b : Bool) :
    Q × Option (Γ × ℕ) × Option (Multiset (RunVal Γ)) :=
  (M.step x.1 b, (runsPre x.2.1 [M.out x.1 b]).2,
    match x.2.2 with
    | none => none
    | some m => if m + ((runsPre x.2.1 [M.out x.1 b]).1 : Multiset (RunVal Γ)) ≤ φ then
        some (m + ((runsPre x.2.1 [M.out x.1 b]).1 : Multiset (RunVal Γ))) else none)

lemma runFrom_snoc (M : LTrans Q Γ) (q : Q) (w : List Bool) (b : Bool) :
    M.runFrom q (w ++ [b]) = M.step (M.runFrom q w) b := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

lemma absSt_snoc [DecidableEq Γ] (M : LTrans Q Γ) (φ : Multiset (RunVal Γ)) (w : List Bool) (b : Bool) :
    absSt M φ (w ++ [b]) = absStep M φ (absSt M φ w) b := by
  unfold absSt absStep
  dsimp only
  rw [runFrom_snoc, Z01.outFrom_append, runsPre_append]
  have hout : M.outFrom (M.runFrom M.start w) [b] = [M.out (M.runFrom M.start w) b] := rfl
  rw [hout]
  generalize M.out (M.runFrom M.start w) b = o
  generalize runsPre none (M.outFrom M.start w) = r
  obtain ⟨r1, r2⟩ := r
  dsimp only
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  rw [← Multiset.coe_add]
  by_cases h : ((r1 : List (RunVal Γ)) : Multiset (RunVal Γ)) ≤ φ
  · rw [if_pos h]
    try rfl
  · rw [if_neg h]
    have h' : ¬ (((r1 : List (RunVal Γ)) : Multiset (RunVal Γ)) +
        ((runsPre r2 [o]).1 : Multiset (RunVal Γ)) ≤ φ) :=
      fun h'' => h (le_trans (Multiset.le_add_right _ _) h'')
    rw [if_neg h']
    try rfl

/-- The abstract states reached form a finite set. -/
lemma absSt_range_finite [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ) (hR : RunsBounded M)
    (φ : Multiset (RunVal Γ)) : (Set.range (absSt M φ)).Finite := by
  classical
  obtain ⟨L, hL⟩ := hR
  have hC : ({none} ∪ Set.range (fun t : Q × Bool × Fin (L + 1) =>
      (M.out t.1 t.2.1).map (fun g => (g, t.2.2.val))) : Set (Option (Γ × ℕ))).Finite :=
    (Set.finite_singleton _).union (Set.finite_range _)
  have hMo : ({none} ∪ Option.some '' ((φ.powerset.toFinset : Finset (Multiset (RunVal Γ))) :
      Set (Multiset (RunVal Γ))) : Set (Option (Multiset (RunVal Γ)))).Finite :=
    (Set.finite_singleton _).union ((Finset.finite_toSet _).image _)
  refine (Set.finite_univ.prod (hC.prod hMo)).subset ?_
  rintro _ ⟨w, rfl⟩
  simp only [Set.mem_prod]
  refine ⟨Set.mem_univ _, ?_, ?_⟩
  · show (runsPre none (M.outFrom M.start w)).2 ∈ _
    cases hcur : (runsPre none (M.outFrom M.start w)).2 with
    | none => exact Set.mem_union_left _ (Set.mem_singleton _)
    | some p =>
      obtain ⟨g, l⟩ := p
      have hl : l ≤ L := le_trans (pre_cur_le M w g l hcur) (hL _)
      have hmem : RunVal.mk g l ∈ runsAux none (M.outFrom M.start w) := by
        rw [runsAux_eq_pre, hcur, List.mem_append]
        exact Or.inr (by simp [closeCur])
      obtain ⟨g', l', hx, q', b, hq⟩ := runsAux_good (fun g => ∃ q' b, M.out q' b = some g) _ none
        (by simp) (fun g hg => out_of_mem M g _ _ hg) _ hmem
      have hg : g = g' := congrArg (fun x : RunVal Γ => Prod.fst (α := Γ) (β := ℕ) x) hx
      subst hg
      refine Set.mem_union_right _ ⟨(q', b, ⟨l, Nat.lt_succ_of_le hl⟩), ?_⟩
      show (M.out q' b).map (fun g => (g, l)) = some (g, l)
      rw [hq]
      rfl
  · show (if (((runsPre none (M.outFrom M.start w)).1 : List (RunVal Γ)) : Multiset (RunVal Γ)) ≤ φ then
      some ((runsPre none (M.outFrom M.start w)).1 : Multiset (RunVal Γ)) else none) ∈ _
    split_ifs with h
    · refine Set.mem_union_right _ ⟨_, ?_, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
      exact h
    · exact Set.mem_union_left _ (Set.mem_singleton _)

/-- The machine on abstract states (the states are the subtype of states reached). -/
def absDFA [DecidableEq Γ] (M : LTrans Q Γ) (φ : Multiset (RunVal Γ)) :
    DFA Bool (Set.range (absSt M φ)) where
  step x b := ⟨absStep M φ x.1 b, by
    obtain ⟨w, hw⟩ := x.2
    exact ⟨w ++ [b], by rw [absSt_snoc, hw]⟩⟩
  start := ⟨absSt M φ [], ⟨[], rfl⟩⟩
  accept := {x | ∃ m, x.1.2.2 = some m ∧
    m + ((closeCur x.1.2.1 : List (RunVal Γ)) : Multiset (RunVal Γ)) = φ}

lemma absDFA_eval [DecidableEq Γ] (M : LTrans Q Γ) (φ : Multiset (RunVal Γ)) (w : List Bool) :
    ((absDFA M φ).eval w).1 = absSt M φ w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [DFA.eval_append_singleton]
    show absStep M φ ((absDFA M φ).eval w).1 b = _
    rw [ih, absSt_snoc]

lemma absDFA_accepts [DecidableEq Γ] (M : LTrans Q Γ) (φ : Multiset (RunVal Γ)) (w : List Bool) :
    w ∈ (absDFA M φ).accepts ↔
      (((runsAux none (M.outFrom M.start w)) : List (RunVal Γ)) : Multiset (RunVal Γ)) = φ := by
  rw [DFA.mem_accepts]
  show (∃ m, ((absDFA M φ).eval w).1.2.2 = some m ∧
    m + ((closeCur ((absDFA M φ).eval w).1.2.1 : List (RunVal Γ)) : Multiset (RunVal Γ)) = φ) ↔ _
  rw [absDFA_eval, runsAux_eq_pre, ← Multiset.coe_add]
  unfold absSt
  dsimp only
  constructor
  · rintro ⟨m, hm, hmφ⟩
    split_ifs at hm with h
    cases hm
    exact hmφ
  · intro h
    have hle : (((runsPre none (M.outFrom M.start w)).1 : List (RunVal Γ)) : Multiset (RunVal Γ)) ≤ φ := by
      rw [← h]
      exact Multiset.le_add_right _ _
    exact ⟨_, if_pos hle, h⟩

end UFREG

theorem range_F_finite {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    (hR : RunsBounded M) (hB : AllBdd M) : (Set.range (F M false)).Finite := by
  classical
  obtain ⟨L, hL⟩ := hR
  unfold AllBdd CountBdd at hB
  choose Bf hBf using hB
  have hmem : ∀ n, ∀ x ∈ F M false n, x ∈ UFREG.valsMS M L := by
    intro n x hx
    have hx' : x ∈ runsAux none (M.outFrom M.start (wordOf false n)) := by
      unfold F outWord runs at hx
      exact Multiset.mem_coe.mp hx
    obtain ⟨g, l, rfl, ⟨q', b, hq⟩⟩ := UFREG.runsAux_good (fun g => ∃ q' b, M.out q' b = some g) _ none
      (by simp) (fun g hg => UFREG.out_of_mem M g _ _ hg) x hx'
    have hlen : (RunVal.mk g l).len ≤ L := by
      have h1 := hL n
      rw [Z01.lam_eq_sup] at h1
      exact le_trans (Multiset.le_sup (Multiset.mem_map_of_mem _ hx)) h1
    exact UFREG.mem_valsMS M L g l q' b hq hlen
  have hle : ∀ n, F M false n ≤ ((UFREG.valsMS M L).map Bf).sup • UFREG.valsMS M L := by
    intro n
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul]
    by_cases ha : a ∈ F M false n
    · have haS := hmem n a ha
      have h1 : 1 ≤ (UFREG.valsMS M L).count a := Multiset.count_pos.mpr haS
      have h2 : Bf a ≤ ((UFREG.valsMS M L).map Bf).sup := Multiset.le_sup (Multiset.mem_map_of_mem Bf haS)
      have h3 := hBf a n
      calc (F M false n).count a ≤ Bf a := h3
        _ ≤ ((UFREG.valsMS M L).map Bf).sup := h2
        _ = ((UFREG.valsMS M L).map Bf).sup * 1 := (mul_one _).symm
        _ ≤ ((UFREG.valsMS M L).map Bf).sup * (UFREG.valsMS M L).count a := Nat.mul_le_mul_left _ h1
    · rw [Multiset.count_eq_zero.mpr ha]
      exact Nat.zero_le _
  apply Set.Finite.subset (Multiset.powerset (((UFREG.valsMS M L).map Bf).sup • UFREG.valsMS M L)).toFinset.finite_toSet
  rintro _ ⟨n, rfl⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
  exact hle n

theorem fiber_dfa {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    (hR : RunsBounded M) (hB : AllBdd M) (φ : Multiset (RunVal Γ)) :
    ∃ (σ : Type) (_ : Fintype σ) (D : DFA Bool σ), ∀ x, F M false x = φ ↔ Nat.bits x ∈ D.accepts := by
  have : Fintype (Set.range (UFREG.absSt M φ)) := (UFREG.absSt_range_finite M hR φ).fintype
  refine ⟨Fin (Fintype.card (Set.range (UFREG.absSt M φ))), inferInstance,
    DFA.reindex (Fintype.equivFin _) (UFREG.absDFA M φ), fun x => ?_⟩
  rw [DFA.accepts_reindex]
  exact (UFREG.absDFA_accepts M φ (Nat.bits x)).symm

end Collatz.Buchi.R3.Z01b
