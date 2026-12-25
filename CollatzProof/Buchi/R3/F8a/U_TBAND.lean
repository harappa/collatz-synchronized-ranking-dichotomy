/-
Module `U_TBAND` of `R3/F8a` (the assembly of theorem `F8a.topband`, and corollary `F8a.topwait`).
-/
import CollatzProof.Buchi.R3.F8a.U_TPIG
import CollatzProof.Buchi.R3.F8a.U_TPOS
import CollatzProof.Buchi.R3.F3.U_LLOG

set_option autoImplicit false

namespace Collatz.Buchi.R3.F8a

open Collatz.Buchi Collatz.Buchi.R3.F22a Collatz.Buchi.R3.F3

universe u

/-- **Theorem `F8a.topband`**. The proof uses `compress` (minimizing $\ell_k(x)$), shared with `R3/F3`, and takes a different route from the cutting steps of the written proof
(minimizing $m(x)$) (this does not affect the statement). -/
theorem topband : topband_stmt.{u} := by
  intro σ _ k hk R A hA ht hw B r K hr hK
  obtain ⟨x0, hx0, hd0⟩ := stage0T hk hA ht hw (k ^ K) r hr
  have hK1 : 1 ≤ K := by omega
  obtain ⟨x, hQ, hb⟩ := compress (Q := fun x => ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x)
    (L := Ltop k (Fintype.card σ) r) hk hK1
    (fun x hm hQ => by
      obtain ⟨x', J, hJ1, hJL, hl, hR⟩ := top_step hk hA (x := x) (r := r)
        (fun t ht => by have := hm t ht; have : 1 ≤ K := hK1; omega)
      exact ⟨x', J, fun d h1 h2 hR' => hQ d h1 h2 ((hR d h1 h2).mp hR'), hJ1, hJL, hl⟩)
    (fun t ht => ell_ge_of_lt hk (hx0 t ht)) hd0
  exact ⟨x, ⟨hr, fun t ht => lt_of_ell hk (le_trans hK (hb t ht).1), hQ⟩, hb⟩

theorem topbandRec : topbandRec_stmt.{u} := topbandRec_of_topband topband

theorem four_le_M {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) : 4 ≤ (2 * k + 2) * N :=
  le_trans (show 4 ≤ 2 * k + 2 by omega) (Nat.le_mul_of_pos_right _ hN)

/-- **Corollary `F8a.topwait`**. -/
theorem topwait : topwait_stmt.{u} := by
  intro σ _ k hk R A hA ht hw B n hn
  exact wait_of_band (four_le_M hk (card_pos_of_dfa A))
    (fun r K hr hK => topband hk hA ht hw B r K hr hK) n hn

theorem topwaitRec : topwaitRec_stmt.{u} := topwaitRec_of_topwait topwait

/-- **A reformulation of corollary `F8a.topwait`**. -/
theorem topwaitLog : topwaitLog_stmt.{u} := by
  intro σ _ k hk R A hA ht hw c hc B
  refine log_of_wait (M := (2 * k + 2) * Fintype.card σ) (four_le_M hk (card_pos_of_dfa A))
    (fun n hn => ?_) c (by push_cast; exact hc)
  exact wait_of_band (four_le_M hk (card_pos_of_dfa A))
    (fun r K hr hK => topband hk hA ht hw B r K hr hK) n hn

/-- **The $x$-form of corollary `F8a.topwait`** (an additional corollary, not in the written proof of `F8a.topband`). -/
theorem topwaitLogLog : topwaitLogLog_stmt.{u} := by
  intro σ _ k hk R A hA ht hw c hc B X
  exact loglog_of_log hk (fun c hc => topwaitLog hk hA ht hw c hc B) c hc X

end Collatz.Buchi.R3.F8a
