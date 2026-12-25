/-
Module `U_LP` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (group (ii)): the combinatorial form of Corollary `R5N.r5Lp` (rational vertices, and
algebraic vertices assuming the case of logarithms of primes of Baker's theorem).

Route (as in the written proof): let $g \in \mathcal O$. By the combinatorial form of `R5N.r5F1*` (`r5F1C`)
there is a maximal point $x$ of $f\cdot$ on `FreqSetC`, and the maximum value is $\log\gamma = 0$ (`log_gam_eq_zero`).
Since $f \cdot y = \ell(\vec\phi(y))$ (`dotR_fvec_eq_ell`), $\ell \le 0$ holds on $\mathcal U$ (`USetC`), and
$\ell(\vec\phi(x)) = 0$. As $\mathcal U = \mathrm{conv}\,F$ and $\ell$ is linear, there is $v \in F$ with $\ell(v) \ge 0$
(Mathlib's `ConvexOn.exists_ge_of_mem_convexHull`), and $v \in \mathcal U$ gives $\ell(v) = 0$. The coordinates
of $v$ are rational (algebraic) and 0 outside $\{0\} \cup \mathcal P$ (`uSetC_supp`), so $v = 0$ (`ell_rat_eq_zero`,
`ell_alg_eq_zero`). Then there is $y \in$ `FreqSetC` with $0 = \vec\phi(y)$, and $f \cdot y = \ell(0) = 0$, so $y$ is
also a maximal point, contradicting $\vec u(y) \ne 0$ of the combinatorial form of part 1 of Proposition `R5N.r5L_*` (`r5L_1C`).
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_CVX
import CollatzProof.Buchi.R3.R5N.U_FREQ
import CollatzProof.Buchi.R3.R5N.U_NF
import CollatzProof.Buchi.R3.R5N.U_FACT1
import CollatzProof.Buchi.R3.R5N.U_FACT2
import CollatzProof.Buchi.R3.R5N.U_L1

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

/-- The points of $\mathcal U$ are 0 outside the coordinates $\{0\} \cup \mathcal P$, and the maximum of $\ell$ is $\log\gamma$. -/
theorem uSetC_supp {p K M' : ℕ} (G : P2Map p K M') (y : ℕ → ℝ) (hy : y ∈ USetC G) :
    ∀ i, i ≠ 0 → i ∉ PSet G → y i = 0 := by
  obtain ⟨x, -, rfl⟩ := hy
  intro i hi0 hi
  simp only [phiLin]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [phiVec_eq_zero_of_notMem G s i hi0 hi]
  simp

namespace ULP

/-- $\ell$ (`ellFun`) as a linear map on `ℕ → ℝ`. -/
noncomputable def ellLin {p K M' : ℕ} (G : P2Map p K M') : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun := ellFun G
  map_add' y z := by
    simp only [ellFun, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c y := by
    simp only [ellFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun P _ => by ring

/-- The value of $\ell$ at a point of a convex hull is at most its value at some generator (the version on `ℕ → ℝ`). -/
lemma exists_ell_ge {p K M' : ℕ} (G : P2Map p K M') (F : Set (ℕ → ℝ)) (w : ℕ → ℝ)
    (hw : w ∈ convexHull ℝ F) : ∃ v ∈ F, ellFun G w ≤ ellFun G v :=
  ((ellLin G).convexOn convex_univ).exists_ge_of_mem_convexHull (Set.subset_univ _) hw

lemma ellFun_zero {p K M' : ℕ} (G : P2Map p K M') : ellFun G 0 = 0 := by
  simp [ellFun]

/-- The core shared by the two forms of Corollary `R5N.r5Lp`: if $g \in \mathcal O$ and `USetC` $= \mathrm{conv}\,F$ ($F$ a finite set), and the only point of $F$
with coordinates 0 outside $\{0\} \cup \mathcal P$ and $\ell = 0$ is 0, then contradiction. -/
lemma core {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (F : Finset (ℕ → ℝ))
    (hF : USetC G = convexHull ℝ (F : Set (ℕ → ℝ)))
    (hz : ∀ v ∈ F, (∀ i, i ≠ 0 → i ∉ PSet G → v i = 0) → ellFun G v = 0 → v = 0) : False := by
  obtain ⟨⟨x, hx⟩, hval⟩ := r5F1C p K M' G
  have hx0 : dotR (fvec G) x = 0 := by rw [hval x hx, log_gam_eq_zero G hO]
  -- $\ell \le 0$ on $\mathcal U$.
  have hle : ∀ w ∈ USetC G, ellFun G w ≤ 0 := by
    rintro w ⟨y, hy, rfl⟩
    rw [← dotR_fvec_eq_ell, ← hx0]
    exact hx.2 y hy
  have hmem : phiLin G x ∈ convexHull ℝ (F : Set (ℕ → ℝ)) := by
    rw [← hF]
    exact ⟨x, hx.1, rfl⟩
  obtain ⟨v, hvF, hv⟩ := exists_ell_ge G _ _ hmem
  have hvU : v ∈ USetC G := by
    rw [hF]
    exact subset_convexHull ℝ _ hvF
  have hv0 : ellFun G v = 0 := by
    have h1 := hle v hvU
    rw [← dotR_fvec_eq_ell, hx0] at hv
    linarith
  have hv' : v = 0 := hz v hvF (uSetC_supp G v hvU) hv0
  rw [hv'] at hvU
  obtain ⟨y, hy, hy0⟩ := hvU
  have hymax : IsMaxFreqC G y := by
    refine ⟨hy, fun z hz => ?_⟩
    rw [dotR_fvec_eq_ell G y, hy0, ellFun_zero, ← hx0]
    exact hx.2 z hz
  obtain ⟨⟨P, -, hne⟩, -⟩ := r5L_1C p K M' G y hO hymax
  exact hne (by rw [hy0]; rfl)

end ULP

theorem r5LpC : r5LpC_stmt := by
  intro p K M' G hR hO
  obtain ⟨F, hFq, hF⟩ := hR
  exact ULP.core G hO F hF fun v hv hsupp h0 => ell_rat_eq_zero G v (hFq v hv) hsupp h0

theorem r5Lp_algC : r5Lp_algC_stmt := by
  intro p K M' G hB hA hO
  obtain ⟨F, hFa, hF⟩ := hA
  exact ULP.core G hO F hF fun v hv hsupp h0 => ell_alg_eq_zero G hB v (hFa v hv) hsupp h0

end Collatz.Buchi.R3.R5N
