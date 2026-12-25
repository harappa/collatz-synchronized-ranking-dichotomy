/-
Implementation of module `U_TCSA` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: the proof of corollary `F28a.transChSA_stmt` and the family corollary of `F28a.saPow_stmt` in the written proof.
The proof is as in the written proof: assuming a covering, take $D := 9\cdot2^s$ with $D \ge \max(D_0, 100, 100\max_jb'_j, \max_iB_i)$ ($B_i := 2b_i$ from
`pairCell_bound`; since the index types are finite, the maximum is bounded by the sum). Since $F_D \subseteq F_{D_0}$, the same union covers $\prec \cap F_D$.
- Good relations: the definition does not depend on $D$.
- Cells given by conditions on each pair: the conditions for $D_0$ are inherited by $D$ and $b_i \le D/2$ (`pairCell_bound`), so they are $D$-chain-sparse by `pairCell_chainSparse` (module `U_CELLS`).
- Relations of bounded width: $D$-separated implies $D_0$-separated (`geomWidth_mono`), so they are $D$-chain-sparse with a constant rate by `width_chainSparse_thm` (module `U_CELLS`).
- Relations near one class: $b'_j(x+1) \le y/100$ and $y \ge 100$ put them into $S_{\{\lambda\}}$ ($\varepsilon = 0.01$, $y_0 = 100$) (`nearClass_saset`), and
  $S_{\{\lambda\}}$ is self-avoiding for $D$ by `saPowEx_thm` and `saPow_thm` (module `U_SAPOW`).
The two chain-sparse families are combined into one with the index type `ιH ⊕ ιW` and passed to theorem `TransCh.transCh` (`transCh` of the base, with $D$).
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_CELLS
import CollatzProof.Buchi.R3.F28a.U_SAPOW
import CollatzProof.Buchi.R3.TransCh.U_TransCh
import CollatzProof.Buchi.R3.TransCh.U_Count

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace UTCSA

/-- If $D_0 \le D$, then $F_D \subseteq F_{D_0}$. -/
theorem fd_mono {D0 D y x : ℕ} (hD : D0 ≤ D) (h : FD D y x) : FD D0 y x :=
  le_trans (Nat.mul_le_mul_right _ hD) h

end UTCSA

open UTCSA

/-- A cell satisfying a condition on each pair for $D_0$ takes the form with $b \le D/2$ for $D \ge \max(D_0, B)$ ($B := 2b$). -/
theorem pairCell_bound {D0 : ℕ} {H : ℕ → ℕ → Prop} (h : PairCellIf D0 (fun _ => True) H) :
    ∃ B : ℝ, ∀ D : ℕ, D0 ≤ D → B ≤ (D : ℝ) → PairCellIf D (fun b => b ≤ (D : ℝ) / 2) H := by
  rcases h with ⟨a, b, ha, hb, -, hc⟩ | ⟨a, b, γ, c', ha, hb, -, hγ, hc', hc⟩ |
      ⟨a, b, c, α, β, ha, hb, -, hc0, hα, hβ, hc⟩ | ⟨a, b, c, α, β, ha, hb, -, hc0, hα, hβ, hc⟩ |
      ⟨a, b, c, ha, hb, -, hc0, hc⟩ | ⟨a, b, γ, c', ha, hb, -, hγ, hc', hc⟩ |
      ⟨a, b, c, α, β, ha, hb, -, hc0, hα, hβ, hc⟩ | ⟨a, b, c, α, β, ha, hb, -, hc0, hα, hβ, hc⟩
  all_goals refine ⟨2 * b, fun D hD hB => ?_⟩
  · exact Or.inl ⟨a, b, ha, hb, by linarith, fun y x hH hF => hc y x hH (fd_mono hD hF)⟩
  · exact Or.inr (Or.inl ⟨a, b, γ, c', ha, hb, by linarith, hγ, hc',
      fun y x hH hF => hc y x hH (fd_mono hD hF)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, c, α, β, ha, hb, by linarith, hc0, hα, hβ,
      fun y x hH hF => hc y x hH (fd_mono hD hF)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, α, β, ha, hb, by linarith, hc0, hα, hβ,
      fun y x hH hF => hc y x hH (fd_mono hD hF)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, ha, hb, by linarith, hc0,
      fun y x hH hF => hc y x hH (fd_mono hD hF)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, γ, c', ha, hb, by linarith, hγ, hc',
      fun y x hH hF => hc y x hH (fd_mono hD hF)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, α, β, ha, hb,
      by linarith, hc0, hα, hβ, fun y x hH hF => hc y x hH (fd_mono hD hF)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, c, α, β, ha, hb,
      by linarith, hc0, hα, hβ, fun y x hH hF => hc y x hH (fd_mono hD hF)⟩))))))

/-- The geometric width is monotone in $D$ ($D$-separated implies $D_0$-separated). -/
theorem geomWidth_mono {D0 D W : ℕ} {F : ℕ → ℕ → Prop} (hD : D0 ≤ D) (h : GeomWidthLe D0 W F) :
    GeomWidthLe D W F := by
  intro x w y hF hsep
  exact h x w y hF (fun i hi => le_trans (Nat.mul_le_mul_right _ hD) (hsep i hi))

set_option linter.unusedVariables false in
/-- A relation near one class lies in $S_{\{\lambda\}}$ ($\varepsilon = 0.01$, $y_0 = 100$) on $F_D$ for $D \ge \max(100, 100b)$.
(The hypothesis `hb` is kept in the type. The proof does not use it: if $b < 0$, `h` simply does not hold.) -/
theorem nearClass_saset {D : ℕ} {lam b : ℝ} (hb : 0 ≤ b) (hD : 100 ≤ D) (hDb : 100 * b ≤ (D : ℝ))
    {y x m : ℕ} (hy : FD D y x) (h : |(y : ℝ) - lam * (2 : ℝ) ^ m| ≤ b * (x + 1)) :
    SAset (1 / 100) 100 {lam} y := by
  have hy0 : D * (x + 1) ≤ y := hy
  have hy' : (D : ℝ) * ((x : ℝ) + 1) ≤ y := by exact_mod_cast hy0
  have hD' : (100 : ℝ) ≤ D := by exact_mod_cast hD
  have hx : (1 : ℝ) ≤ (x : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) x
    linarith
  refine ⟨?_, lam, Finset.mem_singleton_self lam, m, ?_⟩
  · nlinarith
  · have h100 : 100 * (b * ((x : ℝ) + 1)) ≤ (D : ℝ) * ((x : ℝ) + 1) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hDb (by linarith)
    linarith

theorem transChSA_thm : transChSA_stmt := by
  intro hM R hB D0 hD0 ιG ιH ιW ιS _ _ _ _ G E K hG H hH Wc Wd hW lam hlam Rs bs hbs hRs X0 hcov
  classical
  -- $B_i$ for each $H_i$ (`pairCell_bound`)
  choose Bf hBf using fun i => pairCell_bound (hH i)
  -- take $D := 9\cdot2^N$ with $N$ at least $\sum_i\lvert B_i\rvert + \sum_j100b'_j + D_0 + 100$
  obtain ⟨N, hN⟩ := exists_nat_ge ((∑ i, |Bf i|) + (∑ j, 100 * bs j) + (D0 : ℝ) + 100)
  set D : ℕ := 9 * 2 ^ N with hDdef
  have hND : N < D := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    omega
  have hNDr : (N : ℝ) < D := by exact_mod_cast hND
  have hsumB : 0 ≤ ∑ i, |Bf i| := Finset.sum_nonneg (fun i _ => abs_nonneg (Bf i))
  have hsumb : 0 ≤ ∑ j, 100 * bs j := Finset.sum_nonneg (fun j _ => by have := hbs j; linarith)
  have hD8 : 8 ≤ D := by
    have : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    omega
  have hD0D : D0 ≤ D := by
    have : (D0 : ℝ) < D := by linarith
    exact_mod_cast this.le
  have hD100 : 100 ≤ D := by
    have : (100 : ℝ) < D := by linarith
    exact_mod_cast this.le
  have hBi : ∀ i, Bf i ≤ (D : ℝ) := by
    intro i
    have h1 : |Bf i| ≤ ∑ i, |Bf i| :=
      Finset.single_le_sum (f := fun i => |Bf i|) (fun i _ => abs_nonneg (Bf i)) (Finset.mem_univ i)
    have h2 := le_abs_self (Bf i)
    linarith
  have hbj : ∀ j, 100 * bs j ≤ (D : ℝ) := by
    intro j
    have h1 : 100 * bs j ≤ ∑ j, 100 * bs j :=
      Finset.single_le_sum (f := fun j => 100 * bs j) (fun j _ => by have := hbs j; linarith)
        (Finset.mem_univ j)
    linarith
  -- the cells given by conditions on each pair are $D$-chain-sparse
  have hHs : ∀ i, ∃ φ : ℕ → ℝ, ChainSparse D φ (H i) :=
    fun i => pairCell_chainSparse hM hD8 (hBf i D hD0D (hBi i))
  choose φH hφH using hHs
  -- the relations of bounded width are $D$-chain-sparse with a constant rate
  have hWs : ∀ i, ChainSparse D (fun _ => (Wd i : ℝ)) (Wc i) :=
    fun i => width_chainSparse_thm D (Wd i) (Wc i) (geomWidth_mono hD0D (hW i))
  -- $S_{\{\lambda\}}$ is self-avoiding for $D$
  have hlamA : ∀ a ∈ ({lam} : Finset ℝ), 0 < a := by
    intro a ha
    rw [Finset.mem_singleton] at ha
    rw [ha]
    exact hlam
  have hSA : SelfAvoid D (SAset (1 / 100) 100 {lam}) :=
    saPow_thm D hD8 (1 / 100) 100 (by norm_num) (by norm_num) (by norm_num) {lam} hlamA
      (saPowEx_thm N lam (1 / 100) 100 hlam (by norm_num) le_rfl le_rfl)
  -- theorem `TransCh.transCh` (with $D$)
  refine transCh hB D hD8 G E K hG (Sum.elim H Wc) (Sum.elim φH (fun i _ => (Wd i : ℝ))) ?_
    (SAset (1 / 100) 100 {lam}) hSA X0 ?_
  · rintro (i | i)
    · exact hφH i
    · exact hWs i
  · intro y x hR hF
    have hF0 : FD D0 y x := fd_mono hD0D hF
    rcases hcov y x hR hF0 with h | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨j, hj⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨Sum.inl i, hi⟩)
    · exact Or.inr (Or.inl ⟨Sum.inr i, hi⟩)
    · obtain ⟨m, hm⟩ := hRs j y x hj hF0
      exact Or.inr (Or.inr (Or.inl (nearClass_saset (hbs j) hD100 (hbj j) hF hm)))
    · exact Or.inr (Or.inr (Or.inr h))

end Collatz.Buchi.R3.F28a
