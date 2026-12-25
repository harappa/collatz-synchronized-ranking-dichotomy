import CollatzProof.Buchi.R3.H1.U_U3

/-!
# `R3/H1`, module `U_U4`

The easy links of the chain ((a″)⇒(a′)⇒(a)⇒(b)⇒(c$_R$)).
(a)⇒(b) is `ab_gen_exists` of `R3/F7` (any partial map, with domain the positive integers), (a″)⇒(a′) is
`SyncDicho.classAffine_recognizable`, and (b)⇒(c$_R$) is `return_iterate` with `SyncDicho.FMap.condB_to_condC`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace PMap

variable {p K : ℕ} (G : PMap p K)

lemma condA_to_condB : G.CondA → G.CondB := by
  rintro ⟨k, hk, Φ, hrec, hfib, F, hdesc⟩
  obtain ⟨C, hC⟩ := ab_gen_exists {n | 1 ≤ n} G.step k Φ F hk hrec hfib
    (fun n hn hnF => hdesc n hn hnF)
  exact ⟨C, fun n j hn => hC n j hn fun i _ => G.iterate_pos n i hn⟩

lemma condA_to_condR : G.CondA → G.CondR := by
  rintro ⟨k, -, Φ, -, -, F, hdesc⟩
  exact ⟨Φ, F, hdesc⟩

lemma condA''At_to_condA' (J : ℕ) : G.CondA''At J → G.CondA' := by
  rintro ⟨a, c, hfib, F, hdesc⟩ k hk
  exact ⟨G.classAffJ J a c, classAffine_recognizable (pow_pos G.prime.pos J) hk a c, hfib, F, hdesc⟩

lemma condA'_to_condA : G.CondA' → G.CondA := fun h => ⟨2, le_rfl, h 2 le_rfl⟩

/-- (b)⇒(c$_R$): $R^i = g^t$, and the proposition `prop:dicho-bc` (`condB_to_condC`) applied to $g_R$. -/
lemma condB_to_condC_R (hall : G.AllSigmaFin) (gR : FMap (p ^ K)) (hR : G.IsReturnMap gR) :
    G.CondB → gR.CondC := by
  rintro ⟨C, hC⟩
  apply FMap.condB_to_condC
  refine ⟨C, fun n j hn _ => ?_⟩
  obtain ⟨t, ht⟩ := G.return_iterate gR hR n j hn
  rw [ht]
  exact hC n t hn

end PMap

end Collatz.Buchi.R3.H1
