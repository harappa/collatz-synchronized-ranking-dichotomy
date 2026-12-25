/-
Implementation of module `U_Core` of the base theorem `TransCh.transCh`.
Upstream it imports module `U_Exc`.
Written proof: the skeleton of the proof of theorem `TransCh.transCh` (fixing $K_0$ and $C'$,
well-founded induction along $\prec$ showing $\mathrm{Exc}_{C'}$ for all $x$, and finally the orbit of $2^a - 1$), and the proof of Theorem `TransCh.transCh`.
Existing lemmas used: `AutoWF2e.orbit_bdd` (orbits are bounded under well-foundedness and descent at every step), `T_iter_mersenne`, `exists_three_pow_gt` (`LemmaB`).
Upstream lemma used: `exc_of_chain` (module `U_Exc`).
Differences from the written proof: the written proof's $E := \max(1, E_1, \dots, E_r)$ and $K := \max(0, K_1, \dots, K_r)$ are replaced by the sums $\sum_l E_l$, $\sum_l K_l$
(each term is at most the sum, so they play the same role, and they are 0 for empty index sets), and $(2D)^{B+1}$ is added to $C'$ (since the type allows $E = 0$; the
hypothesis `hC2` of module `U_Exc`). Transitivity and $D \ge 8$ are not used here (`exc_of_chain` needs only $D \ge 1$; transitivity is used on the counting side, in the chain lemma of module `U_ChainB`).
-/
import CollatzProof.Buchi.R3.TransCh.Statements
import CollatzProof.Buchi.R3.TransCh.U_Exc

set_option autoImplicit false

namespace Collatz.Buchi.R3.TransCh.UCore

open Collatz.Buchi

/-- The orbits of the points of a finite set $X_0$ are uniformly bounded (from well-foundedness and descent at every step; the written proof's $K_0$). -/
theorem orbit_bdd_finset {R : ℕ → ℕ → Prop} (hwf : WellFounded R) (hdesc : ∀ n, 2 < n → R (T n) n)
    (X0 : Finset ℕ) : ∃ K0, ∀ z ∈ X0, ∀ n, T^[n] z ≤ K0 := by
  choose M hM using Collatz.Buchi.AutoWF2e.orbit_bdd hwf hdesc
  exact ⟨X0.sup M, fun z hz n => (hM z n).trans (Finset.le_sup (f := M) hz)⟩

/-- $\mathrm{Exc}_C$ does not hold for all $x$ (the orbit of $2^a - 1$ reaches $3^a - 1 > C2^a$). -/
theorem not_all_exc (C : ℕ) : ¬ ∀ x, Y2U.Exc C x := by
  intro h
  obtain ⟨a, -, hbig⟩ := Collatz.Buchi.exists_three_pow_gt C
  have hx := h (2 ^ a - 1) a
  rw [Collatz.Buchi.T_iter_mersenne a a le_rfl, Nat.sub_self, pow_zero, mul_one,
    Nat.sub_add_cancel (Nat.one_le_two_pow)] at hx
  omega

end Collatz.Buchi.R3.TransCh.UCore

namespace Collatz.Buchi.R3.TransCh

open Collatz.Buchi

/-- The core of the proof of `TransCh.transCh` (with the counting step removed): if every chain of an $x \notin X_0$ has, among its first $B+1$ points,
a point in a good relation, then contradiction. `TransCh.transCh`, `F28a.transChM_stmt`, `F28b.rbBar` and `F28a.transChSA_stmt` of the paper only derive this hypothesis `hcov`
by their respective countings (it is reused by the other results). -/
theorem transCh_core {R : ℕ → ℕ → Prop} (hB : Y2U.Barrier R) {D : ℕ} (hD : 8 ≤ D)
    {ιG : Type} [Fintype ιG] (G : ιG → ℕ → ℕ → Prop) (E K : ιG → ℕ)
    (hG : ∀ l, Good R (E l) (K l) (G l)) (X0 : Finset ℕ) (B : ℕ)
    (hcov : ∀ x, x ∉ X0 → ∀ y : ℕ → ℕ, IsChain D x (B + 1) y →
      ∃ k, 1 ≤ k ∧ k ≤ B + 1 ∧ ∃ l, G l (y k) x) : False := by
  obtain ⟨-, hwf, hdesc⟩ := hB
  obtain ⟨K0, hK0⟩ := UCore.orbit_bdd_finset hwf hdesc X0
  -- Sums (each at least its terms) instead of the written proof's $E$, $K$
  set Es : ℕ := ∑ l, E l with hEs
  set Ks : ℕ := ∑ l, K l with hKs
  have hEl : ∀ l, E l ≤ Es := fun l =>
    Finset.single_le_sum (f := E) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  have hKl : ∀ l, K l ≤ Ks := fun l =>
    Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  -- The written proof's $C' = E(2D)^{B+1} + K + K_0$ with $(2D)^{B+1}$ added
  set C' : ℕ := Es * (2 * D) ^ (B + 1) + Ks + K0 + (2 * D) ^ (B + 1) with hC'
  apply UCore.not_all_exc C'
  -- Well-founded induction along $\prec$: $\mathrm{Exc}_{C'}(x)$ for every $x$
  intro x
  induction x using hwf.induction with
  | _ x ih =>
    by_cases hx : x ∈ X0
    · intro i
      have h1 := hK0 x hx i
      have h2 : C' ≤ C' * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · refine exc_of_chain (by omega) x B Es Ks C' (by omega) (by omega)
        (fun y => ∃ l, G l y x) ?_ (hcov x hx)
      rintro k y - - - ⟨l, hl⟩ n
      have hb := hG l C' x ih (y k) hl n
      have h1 : E l * (y k + 1) ≤ Es * (y k + 1) := Nat.mul_le_mul_right _ (hEl l)
      have h2 := hKl l
      omega

end Collatz.Buchi.R3.TransCh
