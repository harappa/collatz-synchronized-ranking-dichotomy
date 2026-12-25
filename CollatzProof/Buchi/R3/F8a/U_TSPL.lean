/-
Module `U_TSPL` of `R3/F8a`: cutting at positions from the top.
The word parts of (i) and (iii) of the written proof's top-splice lemma.
-/
import CollatzProof.Buchi.R3.F8a.Defs
import CollatzProof.Buchi.R3.F3.U_SPL

set_option autoImplicit false

namespace Collatz.Buchi.R3.F8a

open Collatz.Buchi Collatz.Buchi.R3.F22a Collatz.Buchi.R3.F3

/-- The written proof's top-splice lemma (i): $\mathrm{dig}^{\uparrow}(o'_t)$ is the list $\mathrm{dig}^{\uparrow}(o_t)$ with the entries $[\lambda_1, \lambda_2)$ removed
($1 \le \lambda_1 \le \lambda_2 \le \ell_k(n)$). -/
theorem digUp_spT {k l1 l2 n : ℕ} (hk : 2 ≤ k) (h1 : 1 ≤ l1) (h12 : l1 ≤ l2) (h2 : l2 ≤ ell k n) :
    TopShort.digUp k (spT k l1 l2 n) = (TopShort.digUp k n).take l1 ++ (TopShort.digUp k n).drop l2 := by
  have hd := digits_sp (k := k) (i := ell k n - l2) (j := ell k n - l1) (n := n) hk (by omega) (by omega)
  unfold spT TopShort.digUp
  rw [hd, List.reverse_append, List.take_reverse, List.drop_reverse]
  have hl : (Nat.digits k n).length = ell k n := rfl
  rw [hl]

theorem ell_spT {k l1 l2 n : ℕ} (hk : 2 ≤ k) (h1 : 1 ≤ l1) (h12 : l1 ≤ l2) (h2 : l2 ≤ ell k n) :
    ell k (spT k l1 l2 n) + (l2 - l1) = ell k n := by
  have := ell_sp (k := k) (i := ell k n - l2) (j := ell k n - l1) (n := n) hk (by omega) (by omega)
  unfold spT
  omega

theorem spT_pos {k l1 l2 n : ℕ} (hk : 2 ≤ k) (h1 : 1 ≤ l1) (h12 : l1 ≤ l2) (h2 : l2 ≤ ell k n) :
    0 < spT k l1 l2 n :=
  sp_pos (k := k) (i := ell k n - l2) (j := ell k n - l1) (n := n) hk (by omega) (by omega)

/-- The word part of the written proof's top-splice lemma (iii): the letters $[\lambda_1, \lambda_2)$ drop out of the leading-digit-aligned word
($\lambda_2 \le \min(\ell_k(y), \ell_k(x))$). -/
theorem encTop_spT {k l1 l2 y x : ℕ} (hk : 2 ≤ k) (h1 : 1 ≤ l1) (h12 : l1 ≤ l2) (hy : l2 ≤ ell k y)
    (hx : l2 ≤ ell k x) :
    ∃ w1 w2 w3, TopShort.encTop k y x = w1 ++ w2 ++ w3 ∧ w1.length = l1 ∧ w2.length = l2 - l1 ∧
      TopShort.encTop k (spT k l1 l2 y) (spT k l1 l2 x) = w1 ++ w3 := by
  rw [encTop_eq_encG, encTop_eq_encG, digUp_spT hk h1 h12 hy, digUp_spT hk h1 h12 hx]
  have hly : (TopShort.digUp k y).length = ell k y := by simp [TopShort.digUp, ell]
  have hlx : (TopShort.digUp k x).length = ell k x := by simp [TopShort.digUp, ell]
  exact encG_splice h12 (by omega) (by omega)

end Collatz.Buchi.R3.F8a
