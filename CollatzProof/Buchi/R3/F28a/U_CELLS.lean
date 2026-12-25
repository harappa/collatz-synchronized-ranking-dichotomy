/-
Implementation of module `U_CELLS` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: the remark after the definition of chain-sparse in the written proof (bounded width implies chain-sparse), and the cell forms of the lemmas.
It uses `chainDio_cell_thm` (module `U_EX`), `chainDioInh_cell_thm` (module `U_DIO2B`), `chain3T_thm` (module `U_3T`),
`chain23_thm` (module `U_23`), `chain4T_thm` (module `U_4T`), and `chainDioInhP_cell_thm`, `chain3TP_thm`,
`chain23P_thm` of `ChainDio.Main`. The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28a.UCELLS`.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_EX
import CollatzProof.Buchi.R3.F28a.U_DIO2B
import CollatzProof.Buchi.R3.F28a.U_3T
import CollatzProof.Buchi.R3.F28a.U_23
import CollatzProof.Buchi.R3.F28a.U_4T
import CollatzProof.Buchi.R3.ChainDio.Main
import CollatzProof.Buchi.R3.TransCh.U_Count
import CollatzProof.Buchi.R3.TransCh.U_ChainB

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace UCELLS

/-- One step of a chain: $y_{j+1} \ge D(y_j + 1)$ (the lower bound of `FirstLong`). -/
theorem chain_step {D x t : ℕ} {y : ℕ → ℕ} (hc : IsChain D x t y) {j : ℕ} (hj : j < t) :
    D * (y j + 1) ≤ y (j + 1) := by
  obtain ⟨i, hi, hle, -⟩ := hc.2 j hj
  rw [hi]
  exact hle

/-- If $D \ge 1$, the points of a chain are nondecreasing. -/
theorem chain_mono {D x t : ℕ} {y : ℕ → ℕ} (hD : 1 ≤ D) (hc : IsChain D x t y) {k : ℕ} :
    ∀ k', k ≤ k' → k' ≤ t → y k ≤ y k' := by
  intro k' hkk
  induction k', hkk using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ n hn ih =>
    intro hn'
    have h1 := chain_step hc (show n < t by omega)
    have h2 : y n + 1 ≤ D * (y n + 1) := Nat.le_mul_of_pos_left _ hD
    have h3 := ih (by omega)
    omega

/-- The points of a chain are $D$-separated: if $k < k' \le t$, then $D(y_k + 1) \le y_{k'}$ (this also holds for $D = 0$). -/
theorem chain_sep {D x t : ℕ} {y : ℕ → ℕ} (hc : IsChain D x t y) {k k' : ℕ}
    (hkk : k < k') (hk' : k' ≤ t) : D * (y k + 1) ≤ y k' := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · exact le_trans (chain_step hc (by omega)) (chain_mono hD hc k' (by omega) hk')

end UCELLS

open UCELLS

theorem width_chainSparse_thm : width_chainSparse_stmt := by
  intro D W F hW
  refine ⟨fun _ => Nat.cast_nonneg _, tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
  intro x t y _ hc s hs hF
  -- the sequence $z$ listing $s$ in increasing order is a $D$-separated sequence in the fiber $F_x$
  let e := s.orderEmbOfFin rfl
  let z : ℕ → ℕ := fun i => if h : i < s.card then y (e ⟨i, h⟩) else 0
  have hmem : ∀ i (h : i < s.card), e ⟨i, h⟩ ∈ s := fun i h => s.orderEmbOfFin_mem rfl _
  have hw := hW x s.card z ?_ ?_
  · show (s.card : ℝ) ≤ W
    exact_mod_cast hw
  · intro i hi
    simp only [z, hi, ↓reduceDIte]
    exact hF _ (hmem i hi)
  · intro i hi
    have hi0 : i < s.card := by omega
    simp only [z, hi, hi0, ↓reduceDIte]
    have hlt : e ⟨i, hi0⟩ < e ⟨i + 1, hi⟩ := e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
    have hle : e ⟨i + 1, hi⟩ ≤ t := (Finset.mem_Icc.1 (hs (hmem _ hi))).2
    exact chain_sep hc hlt hle

/-- Cells given by conditions on each pair, of the eight types ($b \le D/2$), are chain-sparse: by `chainDioInhP_cell`, `chain3TP`, `chain23P`
(`ChainDio.Main`) and by `chainDio_cell_thm`, `chainDioInh_cell_thm`, `chain3T_thm`, `chain23_thm`, `chain4T_thm` of `R3/F28a`. -/
theorem pairCell_chainSparse (hM : MatveevCor23Hyp) {D : ℕ} (hD : 8 ≤ D) {H : ℕ → ℕ → Prop}
    (h : PairCellIf D (fun b => b ≤ (D : ℝ) / 2) H) : ∃ φ : ℕ → ℝ, ChainSparse D φ H := by
  rcases h with ⟨a, b, ha, hb0, hb, hc⟩ | ⟨a, b, γ, c', ha, hb0, hb, hγ, hc', hc⟩ |
    ⟨a, b, c, α, β, ha, hb0, hb, hc0, hα, hβ, hc⟩ | ⟨a, b, c, α, β, ha, hb0, hb, hc0, hα, hβ, hc⟩ |
    ⟨a, b, c, ha, hb0, hb, hc0, hc⟩ | ⟨a, b, γ, c', ha, hb0, hb, hγ, hc', hc⟩ |
    ⟨a, b, c, α, β, ha, hb0, hb, hc0, hα, hβ, hc⟩ | ⟨a, b, c, α, β, ha, hb0, hb, hc0, hα, hβ, hc⟩
  · exact ⟨_, chainDio_cell_thm hM D a b hD ha hb0 hb H hc⟩
  · exact ⟨_, chainDioInh_cell_thm hM D a b γ c' hD ha hb0 hb hγ hc' H hc⟩
  · exact ⟨_, chain3T_thm hM D a b c α β hD ha hb0 hb hc0 hα hβ H hc⟩
  · exact ⟨_, chain23_thm hM D a b c α β hD ha hb0 hb hc0 hα hβ H hc⟩
  · exact ⟨_, chain4T_thm hM D a b c hD ha hb0 hb hc0 H hc⟩
  · exact ⟨_, ChainDio.chainDioInhP_cell_thm hM D a b γ c' hD ha hb0 hb hγ hc' H hc⟩
  · exact ⟨_, ChainDio.chain3TP_thm hM D a b c α β hD ha hb0 hb hc0 hα hβ H hc⟩
  · exact ⟨_, ChainDio.chain23P_thm hM D a b c α β hD ha hb0 hb hc0 hα hβ H hc⟩

end Collatz.Buchi.R3.F28a
