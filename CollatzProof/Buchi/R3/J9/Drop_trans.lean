import CollatzProof.Buchi.R3.Paper2

/-!
# `J9` (a)(b): the forms with transitivity (and the strict weak order of F5) dropped are false if the Collatz conjecture is true

The statements with the hypothesis dropped are `…_noTrans_stmt` and `F5_noSW_stmt`, and each is shown incompatible with `CollatzConj`.
The tool is `R_T` of `F34` (`y ≺ x :⟺ x > 2 ∧ y = T x`): automatic in every base $k \ge 2$ with least-significant-digit and leading-digit alignment
(`orderRecLow`, `orderRecTop`), and well-founded ⟺ the conjecture (`orderWF`). It is not transitive.

Direction of the conclusion: "the dropped form ⟹ the conjecture is false". Hence proving a dropped form includes refuting the conjecture, and
refuting a dropped form follows from the conjecture.
A refutation not assuming the conjecture has not been obtained for the four statements `densS`, `densSUp`, `r6blk`, `r6bar` with transitivity dropped.
The two forms of F5 are false without assuming the conjecture: `F5_noSW_stmt` contains `F5_noIncomp_stmt`, so
`J9.NegLex.not_F5_noSW`; and `F5_noTrans_stmt` is refuted by `J9.NegF5.not_F5_noTrans` (base 2, two components).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.J9

open Collatz.Buchi Collatz.Buchi.R3

universe u v

/-! ## Lifting the universe of the state type -/

/-- The machine with its state type lifted to `ULift`. -/
def liftDFA {α : Type} {σ : Type} (M : DFA α σ) : DFA α (ULift.{u} σ) where
  step q a := ULift.up (M.step q.down a)
  start := ULift.up M.start
  accept := {q | q.down ∈ M.accept}

lemma liftDFA_evalFrom {α : Type} {σ : Type} (M : DFA α σ) :
    ∀ (w : List α) (q : σ), (liftDFA.{u} M).evalFrom (ULift.up q) w = ULift.up (M.evalFrom q w) := by
  intro w
  induction w with
  | nil => intro q; rfl
  | cons a w ih => intro q; exact ih (M.step q a)

lemma liftDFA_accepts {α : Type} {σ : Type} (M : DFA α σ) (w : List α) :
    w ∈ (liftDFA.{u} M).accepts ↔ w ∈ M.accepts := by
  rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval]
  show (liftDFA.{u} M).evalFrom (ULift.up M.start) w ∈ (liftDFA.{u} M).accept ↔ _
  rw [liftDFA_evalFrom]
  rfl

lemma lift_rec {σ : Type} {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}
    (h : RelRecognizedBy k R N) : RelRecognizedBy k R (liftDFA.{u} N) :=
  fun y x => (liftDFA_accepts N _).trans (h y x)

lemma lift_recTop {σ : Type} {k : ℕ} {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}
    (h : TopShort.RelRecognizedTop k R A) : TopShort.RelRecognizedTop k R (liftDFA.{u} A) :=
  fun y x => (liftDFA_accepts A _).trans (h y x)

/-! ## Parts: `R_T` -/

lemma rt_wf (hc : F34.CollatzConj) : WellFounded F34.RT :=
  (F34.orderWF : WellFounded F34.RT ↔ F34.CollatzConj).mpr hc

lemma rt_desc (n : ℕ) (hn : 2 < n) : F34.RT (T n) n := ⟨hn, rfl⟩

/-! ## (a) `H4.densS` and `H4.densSUp` with transitivity dropped -/

/-- The form of `H4.densS_stmt` with only transitivity `(∀ x y z, R x y → R y z → R x z)` dropped. -/
def densS_noTrans_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      WellFounded R → ∀ E : Set ℕ, H4.UDZero E → ¬ H4.DescOff R E

/-- The form of `H4.densSUp_stmt` with only transitivity dropped. -/
def densSUp_noTrans_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      WellFounded R → ∀ E : Set ℕ, H4.UDZero E → ¬ H4.DescOff R E

theorem densS_noTrans_not_conj : densS_noTrans_stmt.{u} → ¬ F34.CollatzConj := by
  intro h hc
  obtain ⟨σ, hσ, N, hN⟩ := F34.orderRecLow 2 le_rfl
  exact h (σ := ULift.{u} σ) le_rfl (lift_rec hN) (rt_wf hc) ∅ H4.udzero_empty
    (fun n hn _ => rt_desc n hn)

theorem densSUp_noTrans_not_conj : densSUp_noTrans_stmt.{u} → ¬ F34.CollatzConj := by
  intro h hc
  obtain ⟨σ, hσ, A, hA⟩ := F34.orderRecTop 2 le_rfl
  exact h (σ := ULift.{u} σ) le_rfl (lift_recTop hA) (rt_wf hc) ∅ H4.udzero_empty
    (fun n hn _ => rt_desc n hn)

/-! ## (a) `H3.r6blk` and `H3.r6bar` with transitivity dropped -/

/-- The form of `H3.r6blk_stmt` with only transitivity dropped. -/
def r6blk_noTrans_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      WellFounded R →
      ∀ {P : Type v} [PartialOrder P] (F : ℕ → P) (X0 : ℕ),
        ¬ ∀ x, X0 < x →
          (F (H3.runs (T x)) < F (H3.runs x) ∨ (F (H3.runs (T x)) = F (H3.runs x) ∧ R (T x) x))

/-- The form of `H3.r6bar_stmt` with only transitivity dropped. -/
def r6bar_noTrans_stmt : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      WellFounded R →
      ∀ {P : Type v} [PartialOrder P] (F : Multiset ℕ → P) (X0 : ℕ),
        ¬ ∀ x, X0 < x →
          (F (H3.lam (T x)) < F (H3.lam x) ∨ (F (H3.lam (T x)) = F (H3.lam x) ∧ R (T x) x))

theorem r6blk_noTrans_not_conj : r6blk_noTrans_stmt.{u, v} → ¬ F34.CollatzConj := by
  intro h hc
  obtain ⟨σ, hσ, N, hN⟩ := F34.orderRecLow 2 le_rfl
  refine h (τ := ULift.{u} σ) le_rfl (lift_rec hN) (rt_wf hc) (P := PUnit.{v + 1})
    (fun _ => PUnit.unit) 2 ?_
  intro x hx
  exact Or.inr ⟨rfl, rt_desc x hx⟩

theorem r6bar_noTrans_not_conj : r6bar_noTrans_stmt.{u, v} → ¬ F34.CollatzConj := by
  intro h hc
  obtain ⟨σ, hσ, N, hN⟩ := F34.orderRecLow 2 le_rfl
  have hN' : RelRecognizedBy (2 ^ 1) F34.RT (liftDFA.{u} N) := by
    rw [pow_one]; exact lift_rec hN
  refine h (τ := ULift.{u} σ) le_rfl hN' (rt_wf hc) (P := PUnit.{v + 1})
    (fun _ => PUnit.unit) 2 ?_
  intro x hx
  exact Or.inr ⟨rfl, rt_desc x hx⟩

/-! ## (b) F5 with the strict weak order dropped (the components only automatic and well-founded) -/

/-- The form of `H2.F5_stmt` with `IsStrictWeak` (transitivity and transitivity of incomparability) dropped. -/
def F5_noSW_stmt : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → ∀ R : Fin m → ℕ → ℕ → Prop,
    (∀ i, F34.l4_Rec k (R i)) → (∀ i, WellFounded (R i)) →
      ¬ ∀ n : ℕ, 2 < n → H2.lexProd R (T n) n

theorem F5_noSW_not_conj : F5_noSW_stmt → ¬ F34.CollatzConj := by
  intro h hc
  refine h 2 1 le_rfl (fun _ => F34.RT) (fun _ => F34.orderRecLow 2 le_rfl) (fun _ => rt_wf hc) ?_
  intro n hn
  refine ⟨0, rt_desc n hn, ?_⟩
  intro j hj
  exact absurd hj (by simp)

/-- For reference: the form of F5 with only the transitivity part of `IsStrictWeak` dropped (transitivity of incomparability kept).
This form is not settled here. `R_T` does not satisfy transitivity of incomparability (`rt_not_incompTrans` below). -/
def F5_noTrans_stmt : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → ∀ R : Fin m → ℕ → ℕ → Prop,
    (∀ i, F34.l4_Rec k (R i)) →
    (∀ i, ∀ x y z, ¬ R i x y → ¬ R i y x → ¬ R i y z → ¬ R i z y → ¬ R i x z ∧ ¬ R i z x) →
    (∀ i, WellFounded (R i)) →
      ¬ ∀ n : ℕ, 2 < n → H2.lexProd R (T n) n

/-- `R_T` does not satisfy transitivity of incomparability (`3 ~ 100`, `100 ~ 5`, but `T 3 = 5`). -/
theorem rt_not_incompTrans :
    ¬ ∀ x y z, ¬ F34.RT x y → ¬ F34.RT y x → ¬ F34.RT y z → ¬ F34.RT z y →
      ¬ F34.RT x z ∧ ¬ F34.RT z x := by
  intro h
  have h1 := h 5 100 3 (by simp [F34.RT, T]) (by simp [F34.RT, T]) (by simp [F34.RT, T])
    (by simp [F34.RT, T])
  exact h1.1 (by simp [F34.RT, T])

/-- From well-foundedness alone: if `z ≺ y ≺ x`, then not `x ≺ z` (a cycle of three contradicts well-foundedness).
Hence `z ≺ x`, or `z` and `x` are incomparable. Adding transitivity of incomparability still does not give transitivity
(`z ≺ x`). -/
theorem wf_no_back {R : ℕ → ℕ → Prop} (hwf : WellFounded R) {x y z : ℕ}
    (hzy : R z y) (hyx : R y x) : ¬ R x z := by
  intro hxz
  -- The cycle of three `x → z → y → x` contradicts well-foundedness
  have : ∀ a, Acc R a → a = x ∨ a = y ∨ a = z → False := by
    intro a ha
    induction ha with
    | intro a _ ih =>
      rintro (rfl | rfl | rfl)
      · exact ih _ hyx (Or.inr (Or.inl rfl))
      · exact ih _ hzy (Or.inr (Or.inr rfl))
      · exact ih _ hxz (Or.inl rfl)
  exact this x (hwf.apply x) (Or.inl rfl)

end Collatz.Buchi.R3.J9

#print axioms Collatz.Buchi.R3.J9.densS_noTrans_not_conj
#print axioms Collatz.Buchi.R3.J9.densSUp_noTrans_not_conj
#print axioms Collatz.Buchi.R3.J9.r6blk_noTrans_not_conj
#print axioms Collatz.Buchi.R3.J9.r6bar_noTrans_not_conj
#print axioms Collatz.Buchi.R3.J9.F5_noSW_not_conj
#print axioms Collatz.Buchi.R3.J9.rt_not_incompTrans
#print axioms Collatz.Buchi.R3.J9.wf_no_back
