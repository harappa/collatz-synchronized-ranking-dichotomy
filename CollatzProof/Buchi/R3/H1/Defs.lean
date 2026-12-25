import CollatzProof.Buchi.R3.H1.Statements
import CollatzProof.Buchi.R3.F7.Main
import CollatzProof.Buchi.R3.F34.Order

/-!
# Shared definitions of `R3/H1` (no `sorry`)

Definitions shared by the implementations `U_*.lean`. The statements are in `Statements.lean`.
A change in how the proof is written (no effect on the statements): the $\log$ and $e^{\phi}$ of the written proof
are replaced by the rational weights $w_L(n) = \lambda_L(n)h(n_L)/r^L$ ($e^{-\delta} \to r$, $e^{-\delta_0} \to q_0$).
The record times are defined by $\tau_{l+1} := \tau_l + \sigma(n_{\tau_l} \bmod p^K)$ (agreement with the written proof's definition is `isRecord_iff` in `U_U5.lean`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace PMap

variable {p K : ℕ} (G : PMap p K)

lemma pK_pos (G : PMap p K) : 0 < p ^ K := pow_pos G.prime.pos K

lemma two_le_pK (G : PMap p K) : 2 ≤ p ^ K := by
  have hp := G.prime.two_le
  have hK := G.one_le_K
  calc 2 ≤ p := hp
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ K := Nat.pow_le_pow_right (by omega) hK

/-! ## Record times (`U_U5.lean`) -/

/-- The record times $\tau_l(n)$: $\tau_0 = 0$, $\tau_{l+1} = \tau_l + \sigma(n_{\tau_l} \bmod p^K)$. -/
noncomputable def recT (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => recT n l + G.sig (G.cls (G.step^[recT n l] n))

/-- $S = \max_c\sigma(c)$. -/
noncomputable def Sbig : ℕ := Finset.univ.sup G.sig

/-! ## The maximum of the weights (`U_U6a.lean`, `U_U6b.lean`) -/

/-- $E^{\times} = \max_c\max_{L \le \sigma(c)}\lambda_L(c)$ (the $e^E$ of the written proof). -/
noncomputable def Emax : ℚ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, G.pK_pos⟩⟩) fun c : Fin (p ^ K) =>
    (Finset.range (G.sig c + 1)).sup' Finset.nonempty_range_add_one fun L => G.lam (G.rep c) L

/-- The weight $w_L(n) = \lambda_L(n)h(n_L)/r^L$ (the $e^{Z_L(n) + \delta L}$ of the written proof). -/
noncomputable def wt (h : Fin (p ^ K) → ℕ) (r : ℚ) (n L : ℕ) : ℚ :=
  G.lam n L * (h (G.cls (G.step^[L] n)) : ℚ) / r ^ L

/-- $\psi(n) = \max_{0 \le L \le \tau_j(n)} w_L(n)$ (the $e^{\phi(n)}$ of the written proof). -/
noncomputable def psi (h : Fin (p ^ K) → ℕ) (r : ℚ) (j n : ℕ) : ℚ :=
  (Finset.range (G.recT n j + 1)).sup' Finset.nonempty_range_add_one (G.wt h r n)

/-- The bundle of hypotheses of the construction (the rational version of the choices of $h$, $\delta_0$, $\delta$, $j$ in the written proof).
`overflow` replaces the estimate $-\tfrac{j-1}{2}\delta_0 + E + \Delta\eta \le 0$ of the "overflowing interval" in the written proof. -/
structure PotHyp (h : Fin (p ^ K) → ℕ) (r q0 : ℚ) (j : ℕ) : Prop where
  hall : G.AllSigmaFin
  h1 : ∀ c, 1 ≤ h c
  r0 : 0 < r
  r1 : r < 1
  q0nn : 0 ≤ q0
  edge : ∀ u, 1 ≤ u → G.lam u (G.sig (G.cls u)) * (h (G.cls (G.retMap u)) : ℚ) ≤ q0 * (h (G.cls u) : ℚ)
  overflow : q0 ^ j * G.Emax * ((Finset.univ.sup h : ℕ) : ℚ) ≤ r ^ ((j + 1) * G.Sbig)
  j1 : 1 ≤ j

/-! ## Refinement (`U_U7.lean`) -/

/-- Refinement to the modulus $p^J$ ($J \ge K$): a single-valued map in $\mathcal F^-(p^J)$ (the branch of a class $s$ is the branch of $s \bmod p^K$). -/
def refine (J : ℕ) (hJ : K ≤ J) : NDMap (p ^ J) where
  br s := {G.fineBr J s}
  two_le := le_trans G.two_le_pK (Nat.pow_le_pow_right G.prime.pos hJ)
  F1 s β hβ := by
    rw [Finset.mem_singleton] at hβ
    subst hβ
    exact (G.G1 _).1
  F2 s β hβ := by
    rw [Finset.mem_singleton] at hβ
    subst hβ
    obtain ⟨h1, hd⟩ := G.F2 (G.cls (s : ℕ))
    exact ⟨h1, hd.trans (pow_dvd_pow p hJ)⟩
  F3 s β hβ := by
    rw [Finset.mem_singleton] at hβ
    subst hβ
    have h3 := G.F3 (G.cls (s : ℕ))
    have hd : ((G.br (G.cls (s : ℕ))).d : ℤ) ∣ ((p ^ K : ℕ) : ℤ) := by
      exact_mod_cast (G.F2 (G.cls (s : ℕ))).2
    have hdec : ((s : ℕ) : ℤ) = (((s : ℕ) % p ^ K : ℕ) : ℤ) + ((p ^ K : ℕ) : ℤ) * (((s : ℕ) / p ^ K : ℕ) : ℤ) := by
      have := Nat.mod_add_div (s : ℕ) (p ^ K)
      exact_mod_cast this.symm
    have hcls : ((G.cls (s : ℕ) : Fin (p ^ K)) : ℕ) = (s : ℕ) % p ^ K := rfl
    rw [hcls] at h3
    unfold fineBr
    rw [hdec]
    have : ((G.br (G.cls (s : ℕ))).A : ℤ) * ((((s : ℕ) % p ^ K : ℕ) : ℤ) +
        ((p ^ K : ℕ) : ℤ) * (((s : ℕ) / p ^ K : ℕ) : ℤ)) + (G.br (G.cls (s : ℕ))).b =
        (((G.br (G.cls (s : ℕ))).A : ℤ) * (((s : ℕ) % p ^ K : ℕ) : ℤ) + (G.br (G.cls (s : ℕ))).b) +
        ((p ^ K : ℕ) : ℤ) * (((G.br (G.cls (s : ℕ))).A : ℤ) * (((s : ℕ) / p ^ K : ℕ) : ℤ)) := by ring
    rw [this]
    exact dvd_add h3 (dvd_mul_of_dvd_left hd _)
  F4 s β hβ x hx hxs := by
    rw [Finset.mem_singleton] at hβ
    subst hβ
    have hmod : x % p ^ K = ((G.cls (s : ℕ) : Fin (p ^ K)) : ℕ) := by
      show x % p ^ K = (s : ℕ) % p ^ K
      rw [← hxs, Nat.mod_mod_of_dvd x (pow_dvd_pow p hJ)]
    exact G.F4 _ x hx hmod

end PMap

end Collatz.Buchi.R3.H1
