import CollatzProof.Buchi.R3.J9.Drop_trans
import CollatzProof.Buchi.R3.J9.Drop_F5incomp
import CollatzProof.Buchi.R3.J9.Drop_lexwf
import CollatzProof.Buchi.R3.J9.Drop_pow2
import CollatzProof.Buchi.R3.J9.Drop_r6g
import CollatzProof.Buchi.R3.J9.Opt5

/-!
# A supplement to `J9`: refutations, not assuming the conjecture, of hypotheses that cannot be dropped

These proofs accompany the statements of `J9`.

* `not_F5_noSW`: the form of F5 with the strict weak order dropped entirely (`J9.F5_noSW_stmt`) is false without assuming the conjecture.
  It reduces to `J9.not_F5_noIncomp` via `J9.F5_noSW_stmt → J9.F5_noIncomp_stmt`.
* `not_lexPreWF_noTrans`: for the form of the lexicographic product lemma with only transitivity of the components dropped (**keeping automaticity of the components, transitivity of
  incomparability and well-foundedness**), the well-foundedness part of the conclusion is false. `J9.lexPre_noTrans_fails` refutes a form with automaticity
  dropped as well, so the evidence that "the lexicographic product lemma fails without transitivity" is this one. It shows and uses that the components `J9.L0`, `J9.L1` are automatic
  in base 2 (`rec_L0`, `rec_L1`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.J9.NegLex

open Collatz.Buchi Collatz.Buchi.R3 Collatz.Buchi.TopShort Collatz.SyncDicho

/-! ## 5. The form of F5 with the strict weak order dropped entirely is false without assuming the conjecture -/

theorem not_F5_noSW : ¬ J9.F5_noSW_stmt := fun h =>
  J9.not_F5_noIncomp (fun k m hk R hR _ hwf => h k m hk R hR hwf)

/-! ## 6. The lexicographic product lemma with only transitivity dropped (automaticity, transitivity of incomparability and well-foundedness kept) -/

/-- `H2.lexPre_stmt` with only transitivity of the components dropped (components: automatic, transitivity of incomparability, well-founded). -/
def lexPre_noTrans_stmt : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → ∀ R : Fin m → ℕ → ℕ → Prop,
    (∀ i, F34.l4_Rec k (R i)) → (∀ i, J9.IncompTrans (R i)) → (∀ i, WellFounded (R i)) →
      F34.l4_Rec k (H2.lexProd R) ∧ (∀ x y z, H2.lexProd R x y → H2.lexProd R y z → H2.lexProd R x z) ∧
        WellFounded (H2.lexProd R)

example : lexPre_noTrans_stmt → H2.lexPre_stmt := by
  intro h k m hk R hR hsw hwf
  exact h k m hk R hR (fun i => (hsw i).2) hwf

lemma rec_ymod (Q s : ℕ) (hQ : 1 ≤ Q) (hs : s < Q) : F34.l4_Rec 2 (fun y _ => y % Q = s) :=
  H2.l4_rec_swap (F34.l4_rec_mod le_rfl hQ s hs)

lemma rec_xmod (Q s : ℕ) (hQ : 1 ≤ Q) (hs : s < Q) : F34.l4_Rec 2 (fun _ x => x % Q = s) :=
  F34.l4_rec_mod le_rfl hQ s hs

lemma rec_lt : F34.l4_Rec 2 (fun y x => y < x) := ⟨Fin 2, inferInstance, ltDFA, lt_relRecognized le_rfl⟩

lemma rec_eqc (c : ℕ) : F34.l4_Rec 2 (fun y x => y = x + c) :=
  F34.l4_rec_congr (fun y x => by constructor <;> intro h <;> omega) (F34.l4_rec_lin le_rfl 1 1 0 c)

lemma rec_L1 : F34.l4_Rec 2 J9.L1 :=
  F34.l4_rec_congr (fun y x => Iff.rfl) (F34.l4_rec_and (rec_ymod 2 1 (by omega) (by omega))
    (rec_xmod 2 0 (by omega) (by omega)))

lemma rec_L0 : F34.l4_Rec 2 J9.L0 := by
  -- Write `cl y ≠ cl x` via `y % 4`, `x % 4`, and `rk y < rk x` via parities and linear expressions.
  have hPy : F34.l4_Rec 2 (fun y _ => y % 4 = 2 ∨ y % 4 = 3) :=
    F34.l4_rec_or (rec_ymod 4 2 (by omega) (by omega)) (rec_ymod 4 3 (by omega) (by omega))
  have hPx : F34.l4_Rec 2 (fun _ x => x % 4 = 2 ∨ x % 4 = 3) :=
    F34.l4_rec_or (rec_xmod 4 2 (by omega) (by omega)) (rec_xmod 4 3 (by omega) (by omega))
  have hcl := F34.l4_rec_or (F34.l4_rec_and hPy (F34.l4_rec_not hPx))
    (F34.l4_rec_and (F34.l4_rec_not hPy) hPx)
  have hy0 := rec_ymod 2 0 (by omega) (by omega)
  have hy1 := rec_ymod 2 1 (by omega) (by omega)
  have hx0 := rec_xmod 2 0 (by omega) (by omega)
  have hx1 := rec_xmod 2 1 (by omega) (by omega)
  -- Even-even and odd-odd: `y < x`. Even-odd: `y < x + 2`. Odd-even: `y + 2 < x`.
  have hA := F34.l4_rec_and (F34.l4_rec_and hy0 hx0) rec_lt
  have hB := F34.l4_rec_and (F34.l4_rec_and hy1 hx1) rec_lt
  have hC := F34.l4_rec_and (F34.l4_rec_and hy0 hx1)
    (F34.l4_rec_or rec_lt (F34.l4_rec_or (rec_eqc 0) (rec_eqc 1)))
  have hD := F34.l4_rec_and (F34.l4_rec_and hy1 hx0)
    (F34.l4_rec_and rec_lt (F34.l4_rec_and
      (F34.l4_rec_not (H2.l4_rec_swap (rec_eqc 1) : F34.l4_Rec 2 (fun y x => x = y + 1)))
      (F34.l4_rec_not (H2.l4_rec_swap (rec_eqc 2) : F34.l4_Rec 2 (fun y x => x = y + 2)))))
  have hrk := F34.l4_rec_or hA (F34.l4_rec_or hB (F34.l4_rec_or hC hD))
  refine F34.l4_rec_congr (fun y x => ?_) (F34.l4_rec_and hcl hrk)
  simp only [J9.L0, J9.rk, J9.cl]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · omega
    · split_ifs at * <;> omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · omega
    · split_ifs at * <;> omega

/-- The form of the lexicographic product lemma with only transitivity dropped (automaticity kept) is false. -/
theorem not_lexPre_noTrans : ¬ lexPre_noTrans_stmt := by
  intro h
  have hrec : ∀ i : Fin 2, F34.l4_Rec 2 (J9.LR i) := by
    intro i; fin_cases i
    · exact rec_L0
    · exact rec_L1
  have hinc : ∀ i : Fin 2, J9.IncompTrans (J9.LR i) := by
    intro i; fin_cases i
    · exact J9.L0_incompTrans
    · exact J9.L1_incompTrans
  have hwf : ∀ i : Fin 2, WellFounded (J9.LR i) := by
    intro i; fin_cases i
    · exact J9.L0_wf
    · exact J9.L1_wf
  exact J9.lex_not_wf (h 2 2 le_rfl J9.LR hrec hinc hwf).2.2


/-- The lexicographic product lemma's conclusion, well-foundedness part only, under hypotheses without transitivity (automatic, transitivity of incomparability, well-founded). -/
def lexPreWF_noTrans_stmt : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → ∀ R : Fin m → ℕ → ℕ → Prop,
    (∀ i, F34.l4_Rec k (R i)) → (∀ i, J9.IncompTrans (R i)) → (∀ i, WellFounded (R i)) →
      WellFounded (H2.lexProd R)

/-- The transitivity part of the conclusion fails trivially with a single component (`m = 1`, `L0`). -/
example : ¬ lexPre_noTrans_stmt := by
  intro h
  have := (h 2 1 le_rfl (fun _ => J9.L0) (fun _ => rec_L0) (fun _ => J9.L0_incompTrans)
    (fun _ => J9.L0_wf)).2.1
  apply J9.L0_not_trans
  intro x y z h1 h2
  obtain ⟨i, hi, -⟩ := this x y z ⟨0, h1, fun j hj => absurd hj (by simp)⟩ ⟨0, h2, fun j hj => absurd hj (by simp)⟩
  exact hi

/-- The well-foundedness part also fails (two components, base 2, automaticity kept). -/
theorem not_lexPreWF_noTrans : ¬ lexPreWF_noTrans_stmt := by
  intro h
  have hrec : ∀ i : Fin 2, F34.l4_Rec 2 (J9.LR i) := by
    intro i; fin_cases i
    · exact rec_L0
    · exact rec_L1
  have hinc : ∀ i : Fin 2, J9.IncompTrans (J9.LR i) := by
    intro i; fin_cases i
    · exact J9.L0_incompTrans
    · exact J9.L1_incompTrans
  have hwf : ∀ i : Fin 2, WellFounded (J9.LR i) := by
    intro i; fin_cases i
    · exact J9.L0_wf
    · exact J9.L1_wf
  exact J9.lex_not_wf (h 2 2 le_rfl J9.LR hrec hinc hwf)

end Collatz.Buchi.R3.J9.NegLex
