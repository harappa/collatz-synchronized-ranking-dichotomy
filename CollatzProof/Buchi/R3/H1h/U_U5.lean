/-
Module `U_U5` of H1h (the main theorem with halting classes).
The easy links and the reduction to H1.

Outline of the proof:
* (a) ⇒ (b): F7's `ab_gen_exists` (an arbitrary partial map; the domain $D$ is the set of active points, and the map is one step of the identity completion).
* (a″) ⇒ (a′): `SyncDicho.classAffine_recognizable` (an arbitrary modulus). Both the modulus $p^J$ and a modulus $M'$ that is a multiple of $p^K$.
* (b) ⇒ (c$_R$): `return_iterate` of `U_U2` ($R^i(n) = g^t(n)$, active points in between) and `SyncDicho.FMap.condB_to_condC`.
* (b) ⇒ (a′) ∧ (a″) and (a) ⇒ contraction: take a shrinking completion by `exists_good_comp` of `U_U4` (every class has $\sigma < \infty$, and (b)),
  apply H1's `lemma2`, `y5_1_2`, `y5_1_3` to the completion, and transfer back to $G$ by `*_of_comp` of `U_U3`.
-/
import CollatzProof.Buchi.R3.H1h.Defs
import CollatzProof.Buchi.R3.H1h.U_U0
import CollatzProof.Buchi.R3.H1h.U_U1
import CollatzProof.Buchi.R3.H1h.U_U2
import CollatzProof.Buchi.R3.H1h.U_U3
import CollatzProof.Buchi.R3.H1h.U_U4

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

/-! ## `U_U5` The easy links -/

lemma condA_to_condB : G.CondA → G.CondB := by
  rintro ⟨k, hk, Φ, hrec, hfib, F, hdesc⟩
  obtain ⟨C, hC⟩ := ab_gen_exists {n | G.Active n} G.full.step k Φ F hk hrec hfib
    (fun n hn hnF => hdesc n hn hnF)
  exact ⟨C, fun n j hn hj => hC n j hn hj⟩

lemma condA_to_condR : G.CondA → G.CondR := by
  rintro ⟨k, -, Φ, -, -, F, hdesc⟩
  exact ⟨Φ, F, hdesc⟩

lemma condA''At_to_condA' (J : ℕ) : G.CondA''At J → G.CondA' := by
  rintro ⟨a, c, hfib, F, hdesc⟩ k hk
  exact ⟨G.full.classAffJ J a c, classAffine_recognizable (pow_pos G.prime.pos J) hk a c, hfib, F, hdesc⟩

lemma condA'_to_condA : G.CondA' → G.CondA := fun h => ⟨2, le_rfl, h 2 le_rfl⟩

/-- (a″) modulo $p^J$ ($J \ge K$) is (a″) for a general modulus. -/
lemma condA''At_to_mod (J : ℕ) (hJ : K ≤ J) : G.CondA''At J → G.CondA''Mod := by
  rintro ⟨a, c, hfib, F, hdesc⟩
  exact ⟨p ^ J, pow_pos G.prime.pos J, pow_dvd_pow p hJ, a, c, hfib, F, hdesc⟩

/-- (a″) for a general modulus ⇒ (a′) (`classAffine_recognizable` is for an arbitrary modulus). -/
lemma condA''Mod_to_condA' : G.CondA''Mod → G.CondA' := by
  rintro ⟨M', hM, -, a, c, hfib, F, hdesc⟩ k hk
  exact ⟨_, classAffine_recognizable hM hk a c, hfib, F, hdesc⟩

lemma condB_to_condC_R (gR : FMap (p ^ K)) (hR : G.IsReturnMap gR) : G.CondB → gR.CondC := by
  rintro ⟨C, hC⟩
  apply FMap.condB_to_condC
  refine ⟨C, fun n j hn hact => ?_⟩
  obtain ⟨t, ht, hpre⟩ := G.return_iterate gR hR n j hn hact
  rw [ht]
  exact hC n t hn hpre

/-- (b) ⇒ (a′) ∧ (a″) (apply H1's `y5_1_2` to the completion and transfer back). -/
lemma condB_to_condA'_A'' (hρ : G.AllRhoFin) : G.CondB → G.CondA' ∧ G.CondA'' := by
  intro hB
  obtain ⟨K', hK, hall, hB'⟩ := G.exists_good_comp hρ hB
  obtain ⟨gR, hR, -⟩ := Collatz.Buchi.R3.H1.lemma2 p K' (G.comp K' hK) hall
  have h := Collatz.Buchi.R3.H1.y5_1_2 p K' (G.comp K' hK) hall gR hR
  have hA : (G.comp K' hK).CondA := h.2.2.1.2 hB'
  obtain ⟨J, hJ⟩ := h.2.1.1 hA
  exact ⟨G.condA'_of_comp K' hK (h.1.1 hA), J, G.condA''At_of_comp K' hK J hJ⟩

/-- (a) ⇒ $\Gamma_{p^J}(g)$ is contracting for some $J \ge K$ (apply H1's `y5_1_3` to the completion and transfer back). -/
lemma condA_to_fine (hρ : G.AllRhoFin) : G.CondA → ∃ J, K ≤ J ∧ G.FineContracting J := by
  intro hA
  obtain ⟨K', hK, hall, hB'⟩ := G.exists_good_comp hρ (G.condA_to_condB hA)
  obtain ⟨gR, hR, -⟩ := Collatz.Buchi.R3.H1.lemma2 p K' (G.comp K' hK) hall
  have hA' : (G.comp K' hK).CondA :=
    (Collatz.Buchi.R3.H1.y5_1_2 p K' (G.comp K' hK) hall gR hR).2.2.1.2 hB'
  obtain ⟨J, hKJ, hf⟩ := (Collatz.Buchi.R3.H1.y5_1_3 p K' (G.comp K' hK)).2.2.1.1 hA'
  exact ⟨J, le_trans hK hKJ, G.fine_of_comp K' hK J hKJ hf⟩

end PMapH

end Collatz.Buchi.R3.H1h
