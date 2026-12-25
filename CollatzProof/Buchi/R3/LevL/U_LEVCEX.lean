/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_LEVCEX`.
Proves `levC12_false_holds` (proposition `LevL.lev_stmt` (c) with only (C1)(C2) of the written proof is false; the counterexample of remark 4 at the head of
`Statements.lean`), without `sorry`.
Counterexample: alphabet `Bool`,
$D = \Sigma^*$ (a 1-state machine); the convolution is letter 0 on the common length; when $b$ is longer, the tail is letter 1 if the numbers of `true` and
`false` in the tail are equal and letter 2 otherwise; when $a$ is longer, the tail is letter 2. $\mathcal A$ is the 3-state machine accepting $1^+$,
$\prec = \{(\varepsilon, y) : y \ne \varepsilon,\ \#_{\mathrm{true}} y = \#_{\mathrm{false}} y\}$, and
$G_1 = \{y \ne \varepsilon : \#_{\mathrm{true}} y = \#_{\mathrm{false}} y\}$ is not regular (pigeonhole on
$\mathrm{false}^{i+1}\mathrm{true}^{i+1}$). The auxiliary lemmas are in the namespace `ULEVCEX`.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace ULEVCEX

/-- The convolution of the counterexample: 0 (= e) on the common length; when b is longer, the tail is 1 (= c) if the numbers of true and false in the tail are
equal, and 2 (= d) otherwise; when a is longer, the tail is 2 (= d). -/
def ce (a b : List Bool) : List (Fin 3) :=
  List.replicate (min a.length b.length) 0 ++
    (if a.length < b.length then
      List.replicate (b.length - a.length)
        (if (b.drop a.length).count true = (b.drop a.length).count false then 1 else 2)
    else List.replicate (a.length - b.length) 2)

theorem ce_C1 : ConvC1 ce := by
  intro a b
  simp only [ce, List.length_append, List.length_replicate]
  split_ifs <;> simp only [List.length_replicate] <;> omega

theorem ce_self (v u : List Bool) (h : v.length = u.length) : ce v u = List.replicate u.length 0 := by
  simp [ce, h]

theorem ce_C2 : ConvC2 ce := by
  intro v u a b h
  rw [ce_self v u h]
  simp only [ce, List.length_append, h]
  have hmin : min (u.length + a.length) (u.length + b.length) = u.length + min a.length b.length := by
    omega
  have hdrop : (u ++ b).drop (u.length + a.length) = b.drop a.length := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
  rw [hmin, List.replicate_add, List.append_assoc, hdrop]
  refine congrArg (List.replicate u.length 0 ++ ·) (congrArg (List.replicate _ 0 ++ ·) ?_)
  by_cases hab : a.length < b.length
  · rw [if_pos (by omega : u.length + a.length < u.length + b.length), if_pos hab]
    congr 1; omega
  · rw [if_neg (by omega : ¬ (u.length + a.length < u.length + b.length)), if_neg hab]
    congr 1; omega

/-- The 3-state machine accepting $c^+$ (0: initial, 1: read c, 2: dead). -/
def cPlus : DFA (Fin 3) (Fin 3) where
  step q x := if q ≠ 2 ∧ x = 1 then 1 else 2
  start := 0
  accept := {1}

theorem cPlus_evalFrom : ∀ (w : List (Fin 3)) (q : Fin 3),
    cPlus.evalFrom q w = 1 ↔ (q ≠ 2 ∧ (∀ x ∈ w, x = 1) ∧ (q = 1 ∨ w ≠ [])) := by
  intro w
  induction w with
  | nil => intro q; fin_cases q <;> simp
  | cons x w ih =>
    intro q
    rw [DFA.evalFrom_cons, ih]
    fin_cases q <;> fin_cases x <;> simp [cPlus]

theorem cPlus_accepts (w : List (Fin 3)) : w ∈ cPlus.accepts ↔ w ≠ [] ∧ ∀ x ∈ w, x = 1 := by
  show cPlus.evalFrom 0 w ∈ ({1} : Set (Fin 3)) ↔ _
  rw [Set.mem_singleton_iff, cPlus_evalFrom]
  simp [cPlus]
  tauto

theorem ce_acc (a b : List Bool) :
    ce a b ∈ cPlus.accepts ↔ a = [] ∧ b ≠ [] ∧ b.count true = b.count false := by
  rw [cPlus_accepts]
  rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨y, b⟩
  · simp [ce]
  · simp only [ce, List.length_nil, List.length_cons, Nat.zero_min, List.replicate_zero, List.nil_append,
      Nat.zero_lt_succ, if_true, List.drop_zero, Nat.sub_zero]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨by simp, List.cons_ne_nil _ _, ?_⟩
      by_contra hc
      have := h 2 (by rw [if_neg hc]; exact List.mem_replicate.2 ⟨by simp, rfl⟩)
      exact absurd this (by decide)
    · rintro ⟨-, -, hc⟩
      refine ⟨by simp, fun z hz => ?_⟩
      rw [if_pos hc] at hz
      exact (List.mem_replicate.1 hz).2
  · simp only [ce, List.length_nil, List.length_cons, Nat.min_zero, List.replicate_zero, List.nil_append]
    simp only [show ¬ (a.length + 1 < 0) by omega, if_false]
    constructor
    · rintro ⟨-, h⟩
      have := h 2 (List.mem_replicate.2 ⟨by simp, rfl⟩)
      exact absurd this (by decide)
    · rintro ⟨h, -⟩; exact absurd h (List.cons_ne_nil _ _)
  · constructor
    · rintro ⟨-, h⟩
      have := h 0 (by
        simp only [ce, List.length_cons]
        exact List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩))
      exact absurd this (by decide)
    · rintro ⟨h, -⟩; exact absurd h (List.cons_ne_nil _ _)

/-- The 1-state machine accepting all words ($D = \Sigma^*$). -/
def allD : DFA Bool Unit where
  step _ _ := ()
  start := ()
  accept := Set.univ

theorem allD_mem (u : List Bool) : u ∈ allD.accepts := by
  rw [DFA.mem_accepts]; trivial

def Rce (a b : List Bool) : Prop := ce a b ∈ cPlus.accepts

theorem Rce_iff (a b : List Bool) : Rce a b ↔ a = [] ∧ b ≠ [] ∧ b.count true = b.count false := ce_acc a b

theorem wf_Rce : WellFounded (RD allD.accepts Rce) := by
  refine ⟨fun y => ⟨y, fun x hx => ⟨x, fun z hz => ?_⟩⟩⟩
  have h1 := (Rce_iff _ _).1 hx
  have h2 := (Rce_iff _ _).1 hz
  exact (h2.2.1 h1.1).elim

theorem rk_ge_one_iff (u : List Bool) (hu : u ∈ allD.accepts) :
    1 ≤ rk (RD allD.accepts Rce) wf_Rce ⟨u, hu⟩ ↔ (u ≠ [] ∧ u.count true = u.count false) := by
  unfold rk
  rw [WellFounded.rank_eq]
  constructor
  · intro h
    by_contra hne
    have hemp : IsEmpty {b // RD allD.accepts Rce b ⟨u, hu⟩} := by
      refine ⟨fun ⟨b, hb⟩ => hne ?_⟩
      have := (Rce_iff _ _).1 hb
      exact ⟨this.2.1, this.2.2⟩
    rw [ciSup_of_empty] at h
    exact absurd h (by simp)
  · rintro ⟨h1, h2⟩
    have hb : RD allD.accepts Rce ⟨[], allD_mem []⟩ ⟨u, hu⟩ := (Rce_iff _ _).2 ⟨rfl, h1, h2⟩
    refine le_trans ?_ (Ordinal.le_iSup _ (⟨⟨[], allD_mem []⟩, hb⟩ :
      {b // RD allD.accepts Rce b ⟨u, hu⟩}))
    exact Order.one_le_iff_pos.2 (Order.bot_lt_succ _ |>.trans_le' (by simp))

theorem not_regular_eq : ¬ Language.IsRegular
    ({u : List Bool | u ≠ [] ∧ u.count true = u.count false} : Language Bool) := by
  rintro ⟨σ, hσ, M, hM⟩
  have hmem : ∀ w, w ∈ M.accepts ↔ (w ≠ [] ∧ w.count true = w.count false) := by
    intro w; rw [hM]; rfl
  let f : Fin (Fintype.card σ + 1) → σ := fun n => M.eval (List.replicate (n + 1) false)
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hi : List.replicate (i + 1) false ++ List.replicate (i + 1) true ∈ M.accepts :=
    (hmem _).2 ⟨by simp, by simp [List.count_replicate]⟩
  have hj : List.replicate (j + 1) false ++ List.replicate (i + 1) true ∈ M.accepts := by
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hi ⊢
    have : M.evalFrom M.start (List.replicate (j + 1) false) =
        M.evalFrom M.start (List.replicate (i + 1) false) := hf.symm
    rw [this]; exact hi
  have := ((hmem _).1 hj).2
  simp [List.count_replicate] at this
  exact hij (Fin.ext (by omega))

end ULEVCEX

open ULEVCEX

/-- The counterexample of remark 4 at the head of `Statements.lean`. -/
theorem levC12_false_holds : levC12_false_stmt := by
  refine ⟨ce, ce_C1, ce_C2, Unit, Fin 3, inferInstance, inferInstance, allD, cPlus, Rce,
    fun a b _ _ => Iff.rfl, ?_, ?_, wf_Rce, ?_⟩
  · intro a b c _ _ _ h1 h2
    exact absurd ((Rce_iff _ _).1 h1).2.1 (by simpa using ((Rce_iff _ _).1 h2).1)
  · intro a _ h
    have := (Rce_iff _ _).1 h
    exact this.2.1 this.1
  · intro hreg
    apply not_regular_eq
    have hset : ({u : List Bool | u ≠ [] ∧ u.count true = u.count false} : Language Bool) =
        {u : List Bool | ∃ hu : u ∈ allD.accepts, 1 ≤ rk (RD allD.accepts Rce) wf_Rce ⟨u, hu⟩} := by
      ext u
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h; exact ⟨allD_mem u, (rk_ge_one_iff u (allD_mem u)).2 h⟩
      · rintro ⟨hu, h⟩; exact (rk_ge_one_iff u hu).1 h
    rw [hset]; exact hreg

end Collatz.Buchi.R3.LevL
