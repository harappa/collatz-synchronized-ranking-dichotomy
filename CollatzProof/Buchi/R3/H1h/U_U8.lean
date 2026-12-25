/-
Module `U_U8` of H1h (the main theorem with halting classes).
Assembly (parts 2–4 of the main theorem).

Outline of the proof (the shape of `y5_1_2`, `y5_1_3`, `y5_1_4` in H1's `U_U8.lean`):
* `y5_1_2` (every $\rho < \infty$): (a) ⇒ (b) (`U_U5`) ⇒ (c$_R$) (`U_U5`) ⇒ (b) (`U_U6`) ⇒ (a′) ∧ (a″) (`U_U5`, applying H1 to the completion)
  ⇒ (a). (a) ⇒ $\Gamma_{p^J}$ is contracting for some $J \ge K$ (`U_U5`) ⇒ (a″) modulo $p^J$ (`U_U7`) ⇒ `CondA''Mod` (`U_U5`, $J \ge K$)
  ⇒ (a′) (`U_U5`) ⇒ (a).
* `y5_1_3`: (a) ⇒ (R) (`U_U5`) ⇒ no nonnegative loop (part 1 of the theorem, `U_U1`) ⇒ every $\rho < \infty$ (contrapositive of the equivalence in part 1 of the theorem).
  A return map exists (`lemma2` of `U_U2`), and (c$_R$) holds for every one. Conversely, (c$_R$) ⇒ (b) (`U_U6`) ⇒ (a′) ⇒ (a), and
  contraction ⇒ (a″) (`U_U7`) ⇒ (a′) ⇒ (a).
* `y5_1_4`: (i) if every $\rho < \infty$, take as $T$ the maximum over the classes of the witnessing times; otherwise take as $T$ the length of a loop
  (part 1 of the theorem). (ii) Part 1 of the theorem. (iii) H1's `noExpanding_bounded` (the general form for `FMap` allowing halting classes).
-/
import CollatzProof.Buchi.R3.H1h.Defs
import CollatzProof.Buchi.R3.H1h.U_U0
import CollatzProof.Buchi.R3.H1h.U_U1
import CollatzProof.Buchi.R3.H1h.U_U2
import CollatzProof.Buchi.R3.H1h.U_U3
import CollatzProof.Buchi.R3.H1h.U_U4
import CollatzProof.Buchi.R3.H1h.U_U5
import CollatzProof.Buchi.R3.H1h.U_U6
import CollatzProof.Buchi.R3.H1h.U_U7

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

namespace UU8

variable {p K : ℕ} (G : PMapH p K)

/-- If there is no nonnegative loop, then $\rho < \infty$ for every class (contrapositive of the equivalence in part 1 of the theorem). -/
lemma allRhoFin_of_noLoop (h : ∀ c t, ¬ G.NonnegLoop c t) : G.AllRhoFin := by
  intro c
  by_contra hc
  obtain ⟨c', t, hl⟩ := (y5_1_1 p K G).1.1 ⟨c, hc⟩
  exact h c' t hl

/-- (a) ⇒ there is no nonnegative loop ((a) ⇒ (R), and part 1 of the theorem). -/
lemma noLoop_of_condA (hA : G.CondA) : ∀ c t, ¬ G.NonnegLoop c t := by
  intro c t hl
  exact (y5_1_1 p K G).2 ((y5_1_1 p K G).1.2 ⟨c, t, hl⟩) (G.condA_to_condR hA)

/-- Under every $\rho < \infty$, (b) ⇒ (a). -/
lemma condA_of_condB (hρ : G.AllRhoFin) (hB : G.CondB) : G.CondA :=
  G.condA'_to_condA (G.condB_to_condA'_A'' hρ hB).1

/-- Contraction of $\Gamma_{p^J}$ modulo $p^J$ ($J \ge K$) ⇒ (a). -/
lemma condA_of_fine (J : ℕ) (hJ : K ≤ J) (hf : G.FineContracting J) : G.CondA :=
  G.condA'_to_condA (G.condA''At_to_condA' J (G.fine_to_condA'' J hJ hf))

/-- (a″) ⇒ (a). -/
lemma condA_of_condA'' (h : G.CondA'') : G.CondA := by
  obtain ⟨J, hJ⟩ := h
  exact G.condA'_to_condA (G.condA''At_to_condA' J hJ)

/-- Under every $\rho < \infty$, (a) ⇒ `CondA''Mod` (contraction ⇒ (a″) modulo $p^J$, $J \ge K$). -/
lemma condA''Mod_of_condA (hρ : G.AllRhoFin) (hA : G.CondA) : G.CondA''Mod := by
  obtain ⟨J, hJ, hf⟩ := G.condA_to_fine hρ hA
  exact G.condA''At_to_mod J hJ (G.fine_to_condA'' J hJ hf)

end UU8

/-! ## `U_U8` Assembly -/

theorem y5_1_2 : y5_1_2_stmt := by
  intro p K G hρ gR hR
  have hAB : G.CondA → G.CondB := G.condA_to_condB
  have hBA : G.CondB → G.CondA := UU8.condA_of_condB G hρ
  have hBC : G.CondB → gR.CondC := G.condB_to_condC_R gR hR
  have hCB : gR.CondC → G.CondB := G.condC_R_to_condB hρ gR hR
  have hBA'A'' : G.CondB → G.CondA' ∧ G.CondA'' := G.condB_to_condA'_A'' hρ
  have hA'A : G.CondA' → G.CondA := G.condA'_to_condA
  refine ⟨⟨fun h => (hBA'A'' (hAB h)).1, hA'A⟩, ⟨fun h => (hBA'A'' (hAB h)).2, UU8.condA_of_condA'' G⟩,
    ⟨UU8.condA''Mod_of_condA G hρ, fun h => hA'A (G.condA''Mod_to_condA' h)⟩, ⟨hAB, hBA⟩,
    ⟨fun h => hBC (hAB h), fun h => hBA (hCB h)⟩⟩

theorem y5_1_3 : y5_1_3_stmt := by
  intro p K G
  -- (a) ⇒ no nonnegative loop ⇒ every ρ < ∞
  have hAρ : G.CondA → G.AllRhoFin := fun hA => UU8.allRhoFin_of_noLoop G (UU8.noLoop_of_condA G hA)
  -- (a) ⇒ (c_R) for every return map
  have hA_all : G.CondA → ∀ gR : FMap (p ^ K), G.IsReturnMap gR → gR.CondC :=
    fun hA gR hR => G.condB_to_condC_R gR hR (G.condA_to_condB hA)
  -- no loop ∧ (c_R) (for some return map) ⇒ (a)
  have hC_A : ∀ gR : FMap (p ^ K), G.IsReturnMap gR → (∀ c t, ¬ G.NonnegLoop c t) → gR.CondC → G.CondA := by
    intro gR hR hnl hC
    have hρ := UU8.allRhoFin_of_noLoop G hnl
    exact UU8.condA_of_condB G hρ (G.condC_R_to_condB hρ gR hR hC)
  refine ⟨⟨fun hA => ?_, G.condA'_to_condA⟩, ⟨fun hA => ?_, UU8.condA_of_condA'' G⟩,
    ⟨fun hA => UU8.condA''Mod_of_condA G (hAρ hA) hA, fun h => G.condA'_to_condA (G.condA''Mod_to_condA' h)⟩,
    ⟨fun hA => G.condA_to_fine (hAρ hA) hA, fun ⟨J, hJ, hf⟩ => UU8.condA_of_fine G J hJ hf⟩,
    ⟨fun hA => ?_, fun ⟨hnl, gR, hR, hC⟩ => hC_A gR hR hnl hC⟩,
    ⟨fun hA => ⟨UU8.noLoop_of_condA G hA, hA_all hA⟩, fun ⟨hnl, hall⟩ => ?_⟩⟩
  · exact (G.condB_to_condA'_A'' (hAρ hA) (G.condA_to_condB hA)).1
  · exact (G.condB_to_condA'_A'' (hAρ hA) (G.condA_to_condB hA)).2
  · obtain ⟨gR, hR, -⟩ := lemma2 p K G (hAρ hA)
    exact ⟨UU8.noLoop_of_condA G hA, gR, hR, hA_all hA gR hR⟩
  · obtain ⟨gR, hR, -⟩ := lemma2 p K G (UU8.allRhoFin_of_noLoop G hnl)
    exact hC_A gR hR hnl (hall gR hR)

theorem y5_1_4 : y5_1_4_stmt := by
  intro p K G
  refine ⟨?_, ?_, fun gR => noExpanding_bounded gR⟩
  · by_cases hρ : G.AllRhoFin
    · classical
      refine ⟨Finset.univ.sup fun c => Classical.choose (hρ c), Or.inl fun c => ?_⟩
      exact ⟨Classical.choose (hρ c),
        Finset.le_sup (f := fun c => Classical.choose (hρ c)) (Finset.mem_univ c), Classical.choose_spec (hρ c)⟩
    · unfold PMapH.AllRhoFin at hρ
      push Not at hρ
      obtain ⟨c', t, h⟩ := (y5_1_1 p K G).1.1 hρ
      exact ⟨t, Or.inr ⟨c', t, le_rfl, h⟩⟩
  · rintro ⟨hρ, c, t, h⟩
    obtain ⟨c', hc'⟩ := (y5_1_1 p K G).1.2 ⟨c, t, h⟩
    exact hc' (hρ c')

end Collatz.Buchi.R3.H1h
