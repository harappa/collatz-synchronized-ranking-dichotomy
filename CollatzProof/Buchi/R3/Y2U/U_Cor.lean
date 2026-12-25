/-
Implementation of module `U_Cor` of `R3/Y2U` (theorem `Y2U.y2u`).


Source: the corollaries `Y2U.corU1`–`Y2U.corU3` of the written proof
(the one line $\mathcal E_D \subseteq \prec$ is added by `firstLong_rel`).

Outline:
* `far_rec`: $F_{D'} = \{(y, x) \mid D'(x+1) \le y\}$ is $\neg(1 \cdot y + 0 < D' x + D')$. `H1.rec_lin_lt` (in every base) and
  `F34.l4_rec_not`, `F34.l4_rec_congr`.
* `corU1`: `D := max 3 (max_l k_l^{N_l+2})`.
* `corU2`: $R'_l := F_{D'} \cap R_l$ (`F34.l4_rec_and`), `D := max (max 3 D') (max_l k_l^{N'_l+2})`. The covering uses
  `FirstLong D y x` ⇒ `R y x` (`firstLong_rel`), farness from `D ≥ D'`, and the `↔` of the hypothesis.
* `corU3`: for each `i`, choose `A i` (base 2) if the hypothesis on the side of `A i` holds, and `B i` (base 3) otherwise (classical logic), and pass to `corU2`.
  Equality on the far part: `R y x` ⇒ `∃ i, A i y x ∧ B i y x` ⇒ the chosen factor; far in the chosen factor ⇒ `R y x` by the hypothesis of the chosen side.
-/
import CollatzProof.Buchi.R3.Y2U.U_Main
import CollatzProof.Buchi.R3.H1.U_U10

set_option autoImplicit false

namespace Collatz.Buchi.R3.Y2U

open Collatz.Buchi

universe u

/-- $F_{D'}$ is automatic in every base (`H1.rec_lin_lt` and `F34.l4_rec_not`). -/
theorem far_rec {k : ℕ} (hk : 2 ≤ k) (D' : ℕ) :
    R3.F34.l4_Rec k (fun y x => D' * (x + 1) ≤ y) := by
  refine R3.F34.l4_rec_congr (fun y x => ?_) (R3.F34.l4_rec_not (R3.H1.rec_lin_lt hk 1 D' 0 D'))
  simp only [one_mul, add_zero, mul_add, mul_one]
  omega

/-- **Corollary `Y2U.corU1`**. -/
theorem corU1 : corU1_stmt := by
  intro ι _ k hk RS hRS R hR ⟨htrans, hwf, hdesc⟩
  choose σ hσ N hN using hRS
  have h : y2u_stmt.{0} := y2u.{0}
  refine h (ι := ι) (τ := σ) (k := k) hk (RS := RS) (N := N) hN htrans hwf hdesc
    (fun l y x hyx => (hR y x).mpr ⟨l, hyx⟩)
    (max 3 (Finset.univ.sup fun l => k l ^ (Fintype.card (σ l) + 2)))
    (fun l => le_trans (Finset.le_sup (f := fun l => k l ^ (Fintype.card (σ l) + 2))
      (Finset.mem_univ l)) (le_max_right _ _))
    (fun y x hyx => (hR y x).mp (firstLong_rel (le_max_left _ _) htrans hdesc hyx))

/-- **Corollary `Y2U.corU2`**. -/
theorem corU2 : corU2_stmt := by
  intro ι _ k hk RS hRS R D' hR ⟨htrans, hwf, hdesc⟩
  have hRS' : ∀ l, R3.F34.l4_Rec (k l) (fun y x => D' * (x + 1) ≤ y ∧ RS l y x) :=
    fun l => R3.F34.l4_rec_and (far_rec (hk l) D') (hRS l)
  choose σ hσ N hN using hRS'
  have h : y2u_stmt.{0} := y2u.{0}
  refine h (ι := ι) (τ := σ) (k := k) hk
    (RS := fun l y x => D' * (x + 1) ≤ y ∧ RS l y x) (N := N) hN htrans hwf hdesc
    (fun l y x hyx => (hR y x hyx.1).mpr ⟨l, hyx.2⟩)
    (max (max 3 D') (Finset.univ.sup fun l => k l ^ (Fintype.card (σ l) + 2)))
    (fun l => le_trans (Finset.le_sup (f := fun l => k l ^ (Fintype.card (σ l) + 2))
      (Finset.mem_univ l)) (le_max_right _ _)) ?_
  intro y x hyx
  have h3 : 3 ≤ max (max 3 D') (Finset.univ.sup fun l => k l ^ (Fintype.card (σ l) + 2)) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hD' : D' ≤ max (max 3 D') (Finset.univ.sup fun l => k l ^ (Fintype.card (σ l) + 2)) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hRyx := firstLong_rel h3 htrans hdesc hyx
  have hfar : D' * (x + 1) ≤ y := by
    obtain ⟨j, hj, hlong, -⟩ := hyx
    rw [hj]
    exact le_trans (Nat.mul_le_mul_right _ hD') hlong
  obtain ⟨l, hl⟩ := (hR y x hfar).mp hRyx
  exact ⟨l, hfar, hl⟩

/-- **Corollary `Y2U.corU3`**. -/
theorem corU3 : corU3_stmt := by
  intro ι _ A B hA hB R D' hR hside hbar
  classical
  -- the hypothesis on the side of `A i`
  let P : ι → Prop := fun i => ∀ y x, D' * (x + 1) ≤ y → A i y x → R y x
  refine corU2 (ι := ι) (k := fun i => if P i then 2 else 3)
    (RS := fun i => if P i then A i else B i) ?_ ?_ (R := R) D' ?_ hbar
  · intro i
    split_ifs <;> omega
  · intro i
    split_ifs
    · exact hA i
    · exact hB i
  · intro y x hfar
    constructor
    · intro hyx
      obtain ⟨i, hAi, hBi⟩ := (hR y x).mp hyx
      refine ⟨i, ?_⟩
      split_ifs
      · exact hAi
      · exact hBi
    · rintro ⟨i, hi⟩
      split_ifs at hi with hPi
      · exact hPi y x hfar hi
      · rcases hside i with hAs | hBs
        · exact (hPi hAs).elim
        · exact hBs y x hfar hi

end Collatz.Buchi.R3.Y2U
