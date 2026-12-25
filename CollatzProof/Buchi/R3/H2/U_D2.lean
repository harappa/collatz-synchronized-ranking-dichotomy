import CollatzProof.Buchi.R3.H2.Defs
import CollatzProof.Buchi.R3.H2.U_D1a
import CollatzProof.Buchi.R3.H2.U_D1b

/-!
# Implementation of module `U_D2`: step 4 and assembly for Proposition `prop:pow2-mult`

`assembly` and `prop74`. Upstream are `U_D1a` (`psi_orbit_pos`) and `U_D1b`
(`segment`). Internal lemmas are in `Collatz.Buchi.R3.H2.UD2`.

Difference from the paper (only in how the proof is written): the paper splits the orbit at the cut times $t_j$ and
shows $m_j \le \max(n,\Delta)$ by induction on `j`. Here we fix $X \ge \Delta$ and show "if $1 \le u \le X$ then $\psi^i(u) \le AX+B$" by
strong induction on `i` (after the first return $\sigma \ge 1$, $\psi^\sigma(u) \le X$ reduces it to $i-\sigma < i$). $C = A(1+\Delta)+B$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho Collatz.Buchi.R3.F34

namespace UD2

theorem iter_pos (ψ : ℕ → ℕ) (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ ψ n) (u : ℕ) (hu : 1 ≤ u) :
    ∀ i : ℕ, 1 ≤ ψ^[i] u := by
  intro i
  induction i with
  | zero => simpa using hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hpos _ ih

/-- The core of step 4: if $X \ge \Delta$, the orbits of $1 \le u \le X$ are bounded by $AX+B$. -/
theorem bounded_below (ψ : ℕ → ℕ) (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ ψ n) (A B Δ : ℕ)
    (hseg : ∀ u : ℕ, 1 ≤ u →
      (∃ σ : ℕ, 1 ≤ σ ∧ (∀ i, i ≤ σ → ψ^[i] u ≤ A * u + B) ∧ 2 * ψ^[σ] u ≤ u + Δ) ∨
        (∀ i : ℕ, ψ^[i] u ≤ A * u + B))
    (X : ℕ) (hX : Δ ≤ X) : ∀ i u : ℕ, 1 ≤ u → u ≤ X → ψ^[i] u ≤ A * X + B := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u hu huX
    have hAu : A * u + B ≤ A * X + B := by
      have := Nat.mul_le_mul_left A huX
      omega
    rcases hseg u hu with ⟨σ, hσ1, hb, hΔ⟩ | hall
    · by_cases hi : i ≤ σ
      · exact le_trans (hb i hi) hAu
      · push Not at hi
        have hsplit : ψ^[i] u = ψ^[i - σ] (ψ^[σ] u) := by
          rw [← Function.iterate_add_apply]
          congr 1
          omega
        rw [hsplit]
        have hp := iter_pos ψ hpos u hu σ
        exact ih (i - σ) (by omega) _ hp (by omega)
    · exact le_trans (hall i) hAu

end UD2

open UD2 in
/-- **Step 4**: the abstract assembly (it does not use the form of the map). -/
theorem assembly (ψ : ℕ → ℕ) (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ ψ n) (A B Δ : ℕ)
    (hseg : ∀ u : ℕ, 1 ≤ u →
      (∃ σ : ℕ, 1 ≤ σ ∧ (∀ i, i ≤ σ → ψ^[i] u ≤ A * u + B) ∧ 2 * ψ^[σ] u ≤ u + Δ) ∨
        (∀ i : ℕ, ψ^[i] u ≤ A * u + B)) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ, ψ^[i] n ≤ C * (n + 1) := by
  refine ⟨A * (1 + Δ) + B, fun n hn i => ?_⟩
  have h := bounded_below ψ hpos A B Δ hseg (n + Δ) (by omega) i n hn (by omega)
  have h1 : A * (n + Δ) ≤ A * (1 + Δ) * (n + 1) := by
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith
  have h2 : B ≤ B * (n + 1) := Nat.le_mul_of_pos_right B (by omega)
  calc ψ^[i] n ≤ A * (n + Δ) + B := h
    _ ≤ A * (1 + Δ) * (n + 1) + B * (n + 1) := by omega
    _ = (A * (1 + Δ) + B) * (n + 1) := by ring

theorem prop74 : prop74_stmt := by
  intro K e β hK hpos hbdd
  obtain ⟨A, B, Δ, hseg⟩ := segment K e β hK hpos hbdd
  have hpos' : ∀ n : ℕ, 1 ≤ n → 1 ≤ psiMap K e β n := by
    intro n hn
    simpa using (psi_orbit_pos K e β hpos n hn 1).1
  exact assembly (psiMap K e β) hpos' A B Δ hseg

end Collatz.Buchi.R3.H2
