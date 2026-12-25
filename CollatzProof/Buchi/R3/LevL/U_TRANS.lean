/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_TRANS`.
Not in the written proof.

For the map $g_{280}$, the one-step relation $R := \{(g(x), x) : x > 49\}$ is
* automatic in base 2 with least-significant-digit alignment: the linear equations $2y + c_1 = A x + c_2$ per class $x \bmod 8$ and $x > 49$ (`l4_rec_*`),
* $g(x) \mathrel R x$ at every step for $x > 49$ (by definition),
* not transitive: $76 \mathrel R 150 \mathrel R 100$ but $g(100) = 150 \ne 76$,
* well-founded: $R \subseteq {\prec_{280}}$ (the descent of `t280_order` of the module `U_T280B`) and well-foundedness of $\prec_{280}$ (also `t280_order`),
* of height $\le \omega$: each point has at most one $R$-predecessor ($g(x)$ only), so the ranks are finite.

The descent and well-foundedness are taken from `t280_order`.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_L12
import CollatzProof.Buchi.R3.LevL.U_T280A
import CollatzProof.Buchi.R3.LevL.U_T280B

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UTRANS

/-- The map with branches `br280`. -/
def g280 : FMap (2 ^ 3) where
  br := fun s => some (br280 s)
  two_le := by norm_num
  F1 := by
    intro s β h
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> decide
  F2 := by
    intro s β h
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> decide
  F3 := by
    intro s β h
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> decide
  F4 := by
    intro s β h x hx hxs
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> simp [br280, A280, b280] at hxs ⊢ <;> omega

/-- The constants of the linear formula: $2g(x) + c_1 = A x + c_2$ ($b = c_2 - c_1$). -/
def c1 (s : ℕ) : ℕ := [4, 0, 0, 3, 0, 0, 0, 3].getD s 0
/-- The constants of the linear formula (the partner of `c1`). -/
def c2 (s : ℕ) : ℕ := [0, 7, 2, 0, 0, 3, 2, 0].getD s 0

/-- For $x > 49$, $2g_{280}(x) + c_1 = A x + c_2$ (class $x \bmod 8$). -/
lemma step_spec (x : ℕ) (hx : 49 < x) :
    2 * g280.step x + c1 (x % 8) = A280 (x % 8) * x + c2 (x % 8) := by
  have h8 : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  simp only [FMap.step, g280, FMap.cls, br280]
  interval_cases hs : x % 8 <;> simp [A280, b280, c1, c2] <;> omega

/-- For $x > 49$, $y = g_{280}(x) \iff 2y + c_1 = A x + c_2$. -/
lemma step_eq (x : ℕ) (hx : 49 < x) (y : ℕ) :
    y = g280.step x ↔ 2 * y + c1 (x % 8) = A280 (x % 8) * x + c2 (x % 8) := by
  constructor
  · rintro rfl; exact step_spec x hx
  · intro h; have := step_spec x hx; omega

/-- The one-step relation is automatic in base 2 with least-significant-digit alignment (a disjunction of the linear equations per class, and $x > 49$). -/
lemma rec_stepRel : R3.F34.l4_Rec 2 (stepRel g280 49) := by
  have hb := R3.F34.l4_rec_bigor (k := 2)
    (fun s y x => x % 8 = s ∧ 2 * y + c1 s = A280 s * x + c2 s) 8
    (fun s hs => R3.F34.l4_rec_and (R3.F34.l4_rec_mod le_rfl (by norm_num) s hs)
      (R3.F34.l4_rec_lin le_rfl 2 (A280 s) (c1 s) (c2 s)))
  have hx := R3.F34.l4_rec_xpred (k := 2) le_rfl (fun x => 49 < x) 50 (fun x hx => by omega)
  refine R3.F34.l4_rec_congr (fun y x => ?_) (R3.F34.l4_rec_and hx hb)
  simp only [stepRel]
  constructor
  · rintro ⟨h1, s, hs, rfl, h2⟩
    exact ⟨h1, (step_eq x h1 y).2 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, x % 8, Nat.mod_lt _ (by norm_num), rfl, (step_eq x h1 y).1 h2⟩

/-- Not transitive: $g(100) = 150$, $g(150) = 76$, $76 \ne g(100)$. -/
lemma not_trans_stepRel :
    ¬ (∀ x y z, stepRel g280 49 x y → stepRel g280 49 y z → stepRel g280 49 x z) := by
  intro h
  have h100 : g280.step 100 = 150 := by simp [FMap.step, g280, FMap.cls, br280, A280, b280]
  have h150 : g280.step 150 = 76 := by simp [FMap.step, g280, FMap.cls, br280, A280, b280]
  have := h 76 150 100 ⟨by norm_num, h150.symm⟩ ⟨by norm_num, h100.symm⟩
  rw [stepRel, h100] at this
  omega

end UTRANS

/-- Transitivity cannot be dropped (`transNeeded_stmt`). -/
theorem transNeeded_holds : transNeeded_stmt := by
  obtain ⟨-, -, hdesc, -, hwf0, -⟩ := t280_order UTRANS.g280 (fun s => rfl)
  refine ⟨UTRANS.g280, fun s => rfl, UTRANS.rec_stepRel, fun x hx => ⟨hx, rfl⟩,
    UTRANS.not_trans_stepRel, ?_⟩
  have hwf : WellFounded (stepRel UTRANS.g280 49) :=
    Subrelation.wf (fun {y x} h => by obtain ⟨hx, rfl⟩ := h; exact hdesc x hx) hwf0
  refine ⟨hwf, ht_le_of_rk_lt _ hwf _ (fun x => ?_)⟩
  induction x using hwf.induction with
  | _ x ih =>
    by_cases hx : 49 < x
    · have h1 := ih (UTRANS.g280.step x) ⟨hx, rfl⟩
      have hle : rk (stepRel UTRANS.g280 49) hwf x ≤
          Order.succ (rk (stepRel UTRANS.g280 49) hwf (UTRANS.g280.step x)) := by
        unfold rk
        rw [WellFounded.rank_eq]
        refine Ordinal.iSup_le (fun b => ?_)
        obtain ⟨b, -, rfl⟩ := b
        exact le_rfl
      refine lt_of_le_of_lt hle ?_
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 h1
      rw [hk, Order.succ_eq_add_one]
      exact_mod_cast Ordinal.natCast_lt_omega0 (k + 1)
    · have hle : rk (stepRel UTRANS.g280 49) hwf x ≤ 0 := by
        unfold rk
        rw [WellFounded.rank_eq]
        refine Ordinal.iSup_le (fun b => ?_)
        exact absurd b.2.1 hx
      exact lt_of_le_of_lt hle Ordinal.omega0_pos

end Collatz.Buchi.R3.LevL
