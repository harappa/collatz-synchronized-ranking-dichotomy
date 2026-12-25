/-
Implementation of module `U_ADD` of `R3/F28a`.


Source: the combination for `R3/F28a` (theorem `TransCh.transCh`; `F28a.gAut_stmt` and `F28a.gPow_stmt`; `F28a.transChEx_stmt` and the remark on width;
`F28a.chainDioInh_stmt`, `F28a.chain3T_stmt`, `F28a.chain23_stmt`, `F28a.chain4T_stmt`; `F28a.transChSA_stmt`).
* `addCells_thm` (fixed $D$): automatic relations and sets of powers become good relations (`gAut_thm`, `gPow_thm`);
  cells given by conditions on each pair, the cells of `F28a.transChEx_stmt`, and relations of bounded width become chain-sparse (`pairCell_chainSparse`, `exCell_chainSparse`,
  `width_chainSparse_thm`); the index types are bundled with `⊕` and passed to the base theorem `transCh`. The part $x < x_*$ of the cells of `F28a.transChEx_stmt` is
  added to $X_0$.
* `addCellsSA_thm` (form with $D_0$): reduced to corollary `F28a.transChSA_stmt` (`transChSA_thm`). Instead of re-choosing $D = 9\cdot2^s$ as in the proof of `F28a.transChSA_stmt`,
  the main theorem of `F28a.transChSA_stmt` is used as it is: for an automatic relation $RA_l$,
  $RA_l \cap F_{D_l}$ with $D_l := k_l^{N_l+2}$ becomes a good relation, and the rest $RA_l \cap F_{D_0} \setminus F_{D_l}$ is put into
  the band $\{D_0(x+1) \le y < D_l(x+1)\}$ (of $D_0$-geometric width at most $D_l$). The cells of `F28a.transChEx_stmt` are
  passed as cells of type (GW2\*) (the first type of `PairCellIf`) ($\mathcal C^\flat$ with its part $x \ge x_*$; the rest goes into $X_0$).
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_GOOD
import CollatzProof.Buchi.R3.F28a.U_EX
import CollatzProof.Buchi.R3.F28a.U_CELLS
import CollatzProof.Buchi.R3.F28a.U_TCSA
import CollatzProof.Buchi.R3.F28a.U_SAPOW
import CollatzProof.Buchi.R3.TransCh.U_TransCh

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a.UADD

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh
open Collatz.Buchi.R3.F28a

/-- (GW2\*) is a condition on each pair, so it is inherited by subsets. -/
theorem condGW2s_mono {D a : ℕ} {b : ℝ} {H H' : ℕ → ℕ → Prop} (h : CondGW2s D a b H)
    (hsub : ∀ y x, H' y x → H y x) : CondGW2s D a b H' :=
  fun y x hH' hF => h y x (hsub y x hH') hF

/-- A subset of one of the five cells of `F28a.transChEx_stmt`, restricted to $x \ge x_*$, is a cell given by a condition on each pair of type (GW2\*)
($x_* = 0$ except for $\mathcal C^\flat$). -/
theorem exCell_pairCell (hM : MatveevCor23Hyp) {D : ℕ} (hD : 8 ≤ D) {H : ℕ → ℕ → Prop} (hH : ExCell H) :
    ∃ xs : ℕ, PairCellIf D (fun _ => True) (fun y x => H y x ∧ xs ≤ x) := by
  obtain ⟨h1, h2, h3, h4⟩ := transChExCells_thm D hD
  rcases hH with h | h | h | h | h
  · exact ⟨0, Or.inl ⟨1, 1, le_rfl, zero_le_one, trivial,
      h1 (fun y x => H y x ∧ 0 ≤ x) (fun y x hyx => h y x hyx.1)⟩⟩
  · exact ⟨0, Or.inl ⟨3, 1, by norm_num, zero_le_one, trivial,
      h2 (fun y x => H y x ∧ 0 ≤ x) (fun y x hyx => h y x hyx.1)⟩⟩
  · exact ⟨0, Or.inl ⟨1, 1, le_rfl, zero_le_one, trivial,
      h3 (fun y x => H y x ∧ 0 ≤ x) (fun y x hyx => h y x hyx.1)⟩⟩
  · exact ⟨0, Or.inl ⟨1, 1, le_rfl, zero_le_one, trivial,
      h4 (fun y x => H y x ∧ 0 ≤ x) (fun y x hyx => h y x hyx.1)⟩⟩
  · obtain ⟨⟨xs, hxs⟩, hflat⟩ := cFlat_thm hM
    exact ⟨xs, Or.inl ⟨1, 1, le_rfl, zero_le_one, trivial,
      condGW2s_mono (hflat D hD xs hxs) (fun y x hyx => ⟨h y x hyx.1, hyx.2⟩)⟩⟩

/-- The band $\{(y, x) \mid D_0(x+1) \le y < D'(x+1)\}$ has $D_0$-geometric width at most $D'$
(the $i$-th term of a $D_0$-separated sequence is at least $D_0^{i+1}(x+1)$, so a sequence of length $w$ has $2^w \le D_0^w < D'$). -/
theorem band_width {D0 : ℕ} (hD0 : 2 ≤ D0) (Dp : ℕ) :
    GeomWidthLe D0 Dp (fun y x => FD D0 y x ∧ y < Dp * (x + 1)) := by
  intro x w yy hF hsep
  by_contra hlt
  push Not at hlt
  have hgrow : ∀ i, i < w → D0 ^ (i + 1) * (x + 1) ≤ yy i := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := (hF 0 hi).1
      unfold FD at this
      simpa using this
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hsep i hi
      calc D0 ^ (i + 1 + 1) * (x + 1) = D0 * (D0 ^ (i + 1) * (x + 1)) := by ring
        _ ≤ D0 * yy i := Nat.mul_le_mul_left D0 h1
        _ ≤ D0 * (yy i + 1) := Nat.mul_le_mul_left D0 (Nat.le_succ _)
        _ ≤ yy (i + 1) := h2
  have hw1 : w - 1 < w := by omega
  have h1 := hgrow (w - 1) hw1
  have h2 := (hF (w - 1) hw1).2
  rw [show w - 1 + 1 = w by omega] at h1
  have h3 : D0 ^ w < Dp := by
    by_contra hge
    push Not at hge
    have : Dp * (x + 1) ≤ D0 ^ w * (x + 1) := Nat.mul_le_mul_right _ hge
    omega
  have h4 : 2 ^ w ≤ D0 ^ w := Nat.pow_le_pow_left hD0 w
  have h5 : w < 2 ^ w := Nat.lt_two_pow_self
  omega

end Collatz.Buchi.R3.F28a.UADD

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

theorem addCells_thm : addCells_stmt.{v} := by
  intro hM R hB D hD ιG ιA ιP ιH ιC ιE ιW iG iA iP iH iC iE iW G E K hG τ iτ k hk RA N hRec hRA hkD
    ap hap H φ hH Hc hHc He hHe Wc Wd hWc S hS X0 hcov
  classical
  -- good relations: automatic relations (`F28a.gAut_stmt`) and sets of powers (`F28a.gPow_stmt`)
  have hAut : ∀ l, ∃ Kc : ℕ, Good R (k l ^ Fintype.card (τ l)) Kc (fun y x => RA l y x ∧ FD D y x) :=
    fun l => gAut_thm hB (hk l) (hRec l) (hRA l) D (hkD l)
  choose KA hKA using hAut
  have hPow : ∀ j, ∃ Ka : ℕ, Good R 1 Ka (fun y _ => ∃ m : ℕ, y = ap j * 2 ^ m) :=
    fun j => gPow_thm hB.2.1 hB.2.2 (ap j) (hap j)
  choose KP hKP using hPow
  -- chain-sparse: cells given by conditions on each pair, the cells of `F28a.transChEx_stmt` ($x \ge x_*$), relations of bounded width
  have hCs : ∀ i, ∃ ψ : ℕ → ℝ, ChainSparse D ψ (Hc i) := fun i => pairCell_chainSparse hM hD (hHc i)
  choose φC hφC using hCs
  have hEs : ∀ i, ∃ (xs : ℕ) (ψ : ℕ → ℝ), ChainSparse D ψ (fun y x => He i y x ∧ xs ≤ x) :=
    fun i => exCell_chainSparse hM hD (hHe i)
  choose xsE φE hφE using hEs
  have hWs : ∀ i, ChainSparse D (fun _ => (Wd i : ℝ)) (Wc i) :=
    fun i => width_chainSparse_thm D (Wd i) (Wc i) (hWc i)
  -- bundling
  let G' : ιG ⊕ (ιA ⊕ ιP) → ℕ → ℕ → Prop :=
    Sum.elim G (Sum.elim (fun l y x => RA l y x ∧ FD D y x) (fun j y _ => ∃ m : ℕ, y = ap j * 2 ^ m))
  let E' : ιG ⊕ (ιA ⊕ ιP) → ℕ := Sum.elim E (Sum.elim (fun l => k l ^ Fintype.card (τ l)) (fun _ => 1))
  let K' : ιG ⊕ (ιA ⊕ ιP) → ℕ := Sum.elim K (Sum.elim KA KP)
  have hG' : ∀ l, Good R (E' l) (K' l) (G' l) := by
    rintro (l | l | j)
    · exact hG l
    · exact hKA l
    · exact hKP j
  let H' : ιH ⊕ (ιC ⊕ (ιE ⊕ ιW)) → ℕ → ℕ → Prop :=
    Sum.elim H (Sum.elim Hc (Sum.elim (fun i y x => He i y x ∧ xsE i ≤ x) Wc))
  let φ' : ιH ⊕ (ιC ⊕ (ιE ⊕ ιW)) → ℕ → ℝ :=
    Sum.elim φ (Sum.elim φC (Sum.elim φE (fun i _ => (Wd i : ℝ))))
  have hH' : ∀ i, ChainSparse D (φ' i) (H' i) := by
    rintro (i | i | i | i)
    · exact hH i
    · exact hφC i
    · exact hφE i
    · exact hWs i
  let X0' : Finset ℕ := X0 ∪ Finset.univ.biUnion (fun i => Finset.range (xsE i))
  apply transCh hB D hD G' E' K' hG' H' φ' hH' S hS X0'
  intro y x hR hF
  rcases hcov y x hR hF with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨j, hj⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | h | h
  · exact Or.inl ⟨Sum.inl l, hl⟩
  · exact Or.inl ⟨Sum.inr (Sum.inl l), hl, hF⟩
  · exact Or.inl ⟨Sum.inr (Sum.inr j), hj⟩
  · exact Or.inr (Or.inl ⟨Sum.inl i, hi⟩)
  · exact Or.inr (Or.inl ⟨Sum.inr (Sum.inl i), hi⟩)
  · by_cases hx : xsE i ≤ x
    · exact Or.inr (Or.inl ⟨Sum.inr (Sum.inr (Sum.inl i)), hi, hx⟩)
    · refine Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ ?_)))
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩
  · exact Or.inr (Or.inl ⟨Sum.inr (Sum.inr (Sum.inr i)), hi⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ h)))

theorem addCellsSA_thm : addCellsSA_stmt.{v} := by
  intro hM R hB D0 hD0 ιG ιA ιP ιC ιE ιW ιS iG iA iP iC iE iW iS G E K hG τ iτ k hk RA N hRec hRA
    ap hap Hc hHc He hHe Wc Wd hWc lam hlam Rs bs hbs hRs X0 hcov
  classical
  -- automatic relations: good relations with $D_l := k_l^{N_l+2}$ (`F28a.gAut_stmt`)
  let DA : ιA → ℕ := fun l => k l ^ (Fintype.card (τ l) + 2)
  have hAut : ∀ l, ∃ Kc : ℕ, Good R (k l ^ Fintype.card (τ l)) Kc (fun y x => RA l y x ∧ FD (DA l) y x) :=
    fun l => gAut_thm hB (hk l) (hRec l) (hRA l) (DA l) le_rfl
  choose KA hKA using hAut
  have hPow : ∀ j, ∃ Ka : ℕ, Good R 1 Ka (fun y _ => ∃ m : ℕ, y = ap j * 2 ^ m) :=
    fun j => gPow_thm hB.2.1 hB.2.2 (ap j) (hap j)
  choose KP hKP using hPow
  -- the cells of `F28a.transChEx_stmt` as cells of type (GW2\*) ($x \ge x_*$)
  have hEs : ∀ i, ∃ xs : ℕ, PairCellIf D0 (fun _ => True) (fun y x => He i y x ∧ xs ≤ x) :=
    fun i => UADD.exCell_pairCell hM hD0 (hHe i)
  choose xsE hxsE using hEs
  -- bundling
  let G' : ιG ⊕ (ιA ⊕ ιP) → ℕ → ℕ → Prop :=
    Sum.elim G (Sum.elim (fun l y x => RA l y x ∧ FD (DA l) y x) (fun j y _ => ∃ m : ℕ, y = ap j * 2 ^ m))
  let E' : ιG ⊕ (ιA ⊕ ιP) → ℕ := Sum.elim E (Sum.elim (fun l => k l ^ Fintype.card (τ l)) (fun _ => 1))
  let K' : ιG ⊕ (ιA ⊕ ιP) → ℕ := Sum.elim K (Sum.elim KA KP)
  have hG' : ∀ l, Good R (E' l) (K' l) (G' l) := by
    rintro (l | l | j)
    · exact hG l
    · exact hKA l
    · exact hKP j
  let H' : ιC ⊕ ιE → ℕ → ℕ → Prop := Sum.elim Hc (fun i y x => He i y x ∧ xsE i ≤ x)
  have hH' : ∀ i, PairCellIf D0 (fun _ => True) (H' i) := by
    rintro (i | i)
    · exact hHc i
    · exact hxsE i
  let Wc' : ιW ⊕ ιA → ℕ → ℕ → Prop := Sum.elim Wc (fun l y x => FD D0 y x ∧ y < DA l * (x + 1))
  let Wd' : ιW ⊕ ιA → ℕ := Sum.elim Wd DA
  have hWc' : ∀ i, GeomWidthLe D0 (Wd' i) (Wc' i) := by
    rintro (i | l)
    · exact hWc i
    · exact UADD.band_width (by omega) (DA l)
  let X0' : Finset ℕ := X0 ∪ Finset.univ.biUnion (fun i => Finset.range (xsE i))
  apply transChSA_thm hM hB D0 hD0 G' E' K' hG' H' hH' Wc' Wd' hWc' lam hlam Rs bs hbs hRs X0'
  intro y x hR hF
  rcases hcov y x hR hF with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨j, hj⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨j, hj⟩ | h
  · exact Or.inl ⟨Sum.inl l, hl⟩
  · by_cases hDA : FD (DA l) y x
    · exact Or.inl ⟨Sum.inr (Sum.inl l), hl, hDA⟩
    · refine Or.inr (Or.inr (Or.inl ⟨Sum.inr l, hF, ?_⟩))
      unfold FD at hDA
      push Not at hDA
      exact hDA
  · exact Or.inl ⟨Sum.inr (Sum.inr j), hj⟩
  · exact Or.inr (Or.inl ⟨Sum.inl i, hi⟩)
  · by_cases hx : xsE i ≤ x
    · exact Or.inr (Or.inl ⟨Sum.inr i, hi, hx⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ ?_))))
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩
  · exact Or.inr (Or.inr (Or.inl ⟨Sum.inl i, hi⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ h))))

end Collatz.Buchi.R3.F28a
