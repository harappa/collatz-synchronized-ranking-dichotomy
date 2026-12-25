import CollatzProof.Buchi.R3.QStar.Statements
import CollatzProof.Buchi.R3.H2.U_A1

/-!
# Common lemmas for the upper bounds on $q^*(N, r)$

* `rec_of_sem`: given a meaning `Sem s y x` for each state (whether the automaton accepts when the remaining word is the minimal-padding word of `(y, x)`),
  if one shows agreement on the empty word and invariance under reading one digit (`Sem s y x ↔ Sem (step s (y % 2, x % 2)) (y / 2) (x / 2)`),
  then by induction on digits, acceptance of `evalFrom s (encPair 2 y x)` agrees with `Sem s y x`.
* `qcond_of_order`: a DFA recognizing a relation `R` that is irreflexive and transitive everywhere satisfies condition (ii) for every `N` and `r ≥ 1`,
  for a map that descends at every step above `B` ("the restriction of a global order is directly a solution" in the written argument).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.QStar

open Collatz.Buchi

/-- Induction on digits (base 2, from the lowest digit, minimal padding). -/
theorem rec_of_sem {σ : Type*} (D : DFA (ℕ × ℕ) σ) (Sem : σ → ℕ → ℕ → Prop)
    (h0 : ∀ s, s ∈ D.accept ↔ Sem s 0 0)
    (hstep : ∀ s y x, (y ≠ 0 ∨ x ≠ 0) →
      (Sem s y x ↔ Sem (D.step s (y % 2, x % 2)) (y / 2) (x / 2))) :
    ∀ s y x, D.evalFrom s (encPair 2 y x) ∈ D.accept ↔ Sem s y x := by
  intro s y x
  induction h : y + x using Nat.strong_induction_on generalizing s y x with
  | _ m ih =>
    by_cases hz : y = 0 ∧ x = 0
    · obtain ⟨rfl, rfl⟩ := hz
      rw [R3.H2.encPair_zero_zero, DFA.evalFrom_nil]
      exact h0 s
    · have hne : y ≠ 0 ∨ x ≠ 0 := by omega
      rw [R3.H2.encPair_cons (le_refl 2) y x hne, DFA.evalFrom_cons]
      rw [ih (y / 2 + x / 2) (by omega) _ _ _ rfl]
      exact (hstep s y x hne).symm

/-- If the initial state of `Sem` is `R`, then `D` recognizes `R`. -/
theorem relRec_of_sem {σ : Type*} (D : DFA (ℕ × ℕ) σ) (Sem : σ → ℕ → ℕ → Prop)
    (R : ℕ → ℕ → Prop) (hstart : ∀ y x, Sem D.start y x ↔ R y x)
    (h0 : ∀ s, s ∈ D.accept ↔ Sem s 0 0)
    (hstep : ∀ s y x, (y ≠ 0 ∨ x ≠ 0) →
      (Sem s y x ↔ Sem (D.step s (y % 2, x % 2)) (y / 2) (x / 2))) :
    RelRecognizedBy 2 R D := by
  intro y x
  rw [DFA.mem_accepts]
  exact (rec_of_sem D Sem h0 hstep D.start y x).trans (hstart y x)

/-- The restriction of a global order is a solution of condition (ii). -/
theorem qcond_of_order {σ : Type*} {F : ℕ → ℕ} {k B N r : ℕ} {D : DFA (ℕ × ℕ) σ}
    {R : ℕ → ℕ → Prop} (hD : RelRecognizedBy k R D) (hirr : ∀ x, ¬ R x x)
    (htr : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, B < n → R (F n) n) (hr : 1 ≤ r) :
    QCond F k B N r D := by
  have e : ∀ y x, relOf k D y x ↔ R y x := hD
  refine ⟨fun x _ => by rw [e]; exact hirr x, fun x _ y _ z _ h1 h2 => ?_, fun n hn => ?_⟩
  · rw [e] at h1 h2 ⊢
    exact htr _ _ _ h1 h2
  · refine ⟨1, le_refl _, hr, ?_⟩
    rw [e]
    simpa using hdesc n hn.1

/-- From one global order, the strong form to be proved. -/
theorem qAll_of_order {F : ℕ → ℕ} {q : ℕ} (D : DFA (ℕ × ℕ) (Fin q)) (R : ℕ → ℕ → Prop)
    (hD : RelRecognizedBy 2 R D) (hirr : ∀ x, ¬ R x x)
    (htr : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 3 ≤ n → R (F n) n) :
    qAll_stmt F q :=
  ⟨D, fun _ _ _ hB hr => qcond_of_order hD hirr htr (fun n hn => hdesc n (by omega)) hr⟩

/-- From the strong form, the equivalent form. -/
theorem qUnif_of_qAll {F : ℕ → ℕ} {q : ℕ} (h : qAll_stmt F q) : qUnif_stmt F q := by
  obtain ⟨D, hD⟩ := h
  exact fun r hr => ⟨D, fun N => hD 2 N r (le_refl 2) hr⟩

/-- From the equivalent form, the form of the written argument (the easy direction). -/
theorem qStarLe_of_qUnif {F : ℕ → ℕ} {q : ℕ} (h : qUnif_stmt F q) : qStarLe_stmt F q := by
  intro r hr N
  obtain ⟨D, hD⟩ := h r hr
  exact ⟨q, le_refl q, D, hD N⟩

/-- From the form of the written argument, `qStar ≤ q`. -/
theorem qStar_le_of_exists {F : ℕ → ℕ} {k B N r q : ℕ}
    (h : ∃ q' : ℕ, q' ≤ q ∧ ∃ D : DFA (ℕ × ℕ) (Fin q'), QCond F k B N r D) :
    qStar F k B N r ≤ q := by
  obtain ⟨q', hq', hD⟩ := h
  exact (Nat.sInf_le hD).trans hq'

/-- From the form of the written argument, `qStar F 2 2 N r ≤ q` for each `r ≥ 1` and `N`. -/
theorem qStar_le_of_qStarLe {F : ℕ → ℕ} {q : ℕ} (h : qStarLe_stmt F q) :
    ∀ r : ℕ, 1 ≤ r → ∀ N : ℕ, qStar F 2 2 N r ≤ q :=
  fun r hr N => qStar_le_of_exists (h r hr N)

end Collatz.Buchi.R3.QStar
