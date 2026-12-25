/-
The module `U_E2` of `R3/R5E`.
Proves the six theorems listed below (assembly), without `sorry`.

* `O_paper_thm`: `r5I_O` of `R5A` ($\mathcal O \Rightarrow \gamma = 1$), `r5C_1` ($\gamma < 1 \Leftrightarrow$ (FG)), `r5C_4` (evidence ⇒ $\gamma > 1$).
* `halts_iff_thm`: `r5A_dec` of `R5A` (`TreeCheck` ⇒ the tree is finite; the tree is finite ⇒ `TreeCheck sigMax`).
* `e2_1_thm`: `sofic_of_InHk` (`U_SOF2`), `freqSet_eq_hull` (`U_POLY2`), `wordFreq_rat`, `uSet_polytope` (`U_POLY1`), `notO_of_sofic` (`U_F2`).
* `e2_3_thm`: (a) ⇔ (FG) by cases on $\neg\mathcal O$ (if the tree is finite, the last item of `r5A`; if (FG), `r5B_4`; if a neutral loop, `r5B_1` and (a) ⇒
  (R); if an expanding loop or an expanding cycle of $R_{\le S_0}$, `r5B_2`, `r5B_3`). The third item is `gam_lt_one_iff_cycles` (`U_GR2.lean`) and `r5C_1`.
* `e2_4_thm`: if $d' = 1$, there is no violating state. If $e = 0$, then $\iota \le 0$, the level does not increase, and the height is always 0.
* `e5_3_thm`: the last item of `e2_1_thm`.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_SOF2
import CollatzProof.Buchi.R3.R5E.U_POLY2
import CollatzProof.Buchi.R3.R5E.U_F2
import CollatzProof.Buchi.R3.R5E.U_GR2
import CollatzProof.Buchi.R3.R5A.U_U13

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UE2

/-- (a) ⇒ (R): a synchronous ranking is a ranking that decreases at every step. -/
lemma condR_of_condA {p K M' : ℕ} (G : P2Map p K M') (h : G.CondA) : G.CondR := by
  obtain ⟨k, -, Φ, -, -, F, hF⟩ := h
  exact ⟨Φ, F, hF⟩

/-- Outside $\mathcal O$: the tree is finite, or (FG), or one of the three kinds of evidence of `r5B_*`. -/
lemma notO_cases {p K M' : ℕ} (G : P2Map p K M') (h : ¬ G.InO) :
    G.TreeFinite ∨ (∃ N, G.FG N) ∨ G.NeutralLoop ∨ G.ExpLoop ∨ G.ExpTrunc := by
  unfold P2Map.InO at h
  tauto

/-- Outside $\mathcal O$, (a) ⇔ (FG) for some $N$. -/
lemma condA_iff_FG_of_notO {p K M' : ℕ} (G : P2Map p K M') (h : ¬ G.InO) : G.CondA ↔ ∃ N, G.FG N := by
  constructor
  · intro hA
    rcases notO_cases G h with hT | hF | hN | hE | hX
    · exact ((Collatz.Buchi.R3.R5A.r5A p K M' G hT).2.2.2.2.2.2).mp hA
    · exact hF
    · exact absurd (condR_of_condA G hA) (Collatz.Buchi.R3.R5A.r5B_1 p K M' G hN)
    · exact absurd hA (Collatz.Buchi.R3.R5A.r5B_2 p K M' G hE).2.1
    · exact absurd hA (Collatz.Buchi.R3.R5A.r5B_3 p K M' G hX).2.1
  · rintro ⟨N, hN⟩
    exact (Collatz.Buchi.R3.R5A.r5B_4 p K M' G N hN).2.1

/-- Outside $\mathcal O$, (a) ⇔ $\gamma < 1$. -/
lemma condA_iff_gam_of_notO {p K M' : ℕ} (G : P2Map p K M') (h : ¬ G.InO) : G.CondA ↔ G.gam < 1 :=
  (condA_iff_FG_of_notO G h).trans (Collatz.Buchi.R3.R5A.r5C_1 p K M' G).symm

/-- If $\iota \le 0$, the level of a word decreases monotonically. -/
lemma levSeq_antitone {p K M' : ℕ} (G : P2Map p K M') (hι : ∀ s, G.iota s ≤ 0)
    (ω : ℕ → Fin (p ^ K * M')) : Antitone (levSeq G ω) := by
  refine antitone_nat_of_succ_le fun l => ?_
  simp only [levSeq, Finset.sum_range_succ]
  linarith [hι (ω l)]

/-- If $\iota \le 0$, the height is always 0. -/
lemma htSeq_eq_zero {p K M' : ℕ} (G : P2Map p K M') (hι : ∀ s, G.iota s ≤ 0)
    (ω : ℕ → Fin (p ^ K * M')) (l : ℕ) : htSeq G ω l = 0 := by
  unfold htSeq
  rw [Int.toNat_eq_zero, sub_nonpos]
  refine Finset.le_inf' _ _ fun i hi => levSeq_antitone G hι ω ?_
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

end UE2

theorem O_paper_thm : O_paper_stmt := by
  intro p K M' G
  constructor
  · intro hO
    exact ⟨hO.1, Collatz.Buchi.R3.R5A.r5I_O p K M' G hO, hO.2.2.1⟩
  · rintro ⟨hT, hg, hN⟩
    refine ⟨hT, fun hF => ?_, hN, fun hE => ?_, fun hX => ?_⟩
    · have := (Collatz.Buchi.R3.R5A.r5C_1 p K M' G).mpr hF
      rw [hg] at this
      exact lt_irrefl _ this
    · have := Collatz.Buchi.R3.R5A.r5C_4 p K M' G (Or.inl hE)
      rw [hg] at this
      exact lt_irrefl _ this
    · have := Collatz.Buchi.R3.R5A.r5C_4 p K M' G (Or.inr hX)
      rw [hg] at this
      exact lt_irrefl _ this

theorem halts_iff_thm : halts_iff_stmt := by
  intro p K M' G
  have hdec := Collatz.Buchi.R3.R5A.r5A_dec p K M' G
  constructor
  · intro h hO
    obtain ⟨hT, hF, hN, hE, hX⟩ := hO
    rcases h with ⟨T, hTc⟩ | hF' | hN' | hE' | hX'
    · exact hT (hdec.2.1 T hTc)
    · exact hF hF'
    · exact hN hN'
    · exact hE hE'
    · exact hX hX'
  · intro h
    rcases UE2.notO_cases G h with hT | hF | hN | hE | hX
    · exact Or.inl ⟨G.sigMax, (hdec.2.2.2.1 hT).1⟩
    · exact Or.inr (Or.inl hF)
    · exact Or.inr (Or.inr (Or.inl hN))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hE)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hX)))

theorem e2_1_thm : e2_1_stmt := by
  intro p K M' G k hk
  obtain ⟨V, E, hE⟩ := sofic_of_InHk G k hk
  obtain ⟨F, hF, hFS⟩ := freqSet_eq_hull G V E hE
  have hpoly : RatPolytope (FreqSet G) := ⟨F, fun φ hφ s => by
    obtain ⟨L, v, w, -, -, rfl⟩ := hF φ hφ
    exact wordFreq_rat w L s, hFS⟩
  exact ⟨⟨V, E, hE⟩, hpoly, uSet_polytope G hpoly, notO_of_sofic G ⟨V, E, hE⟩⟩

theorem e2_3_thm : e2_3_stmt := by
  intro p K M' G k hk
  have hnO : ¬ G.InO := (e2_1_thm p K M' G k hk).2.2.2
  obtain ⟨V, E, hE⟩ := sofic_of_InHk G k hk
  refine ⟨(halts_iff_thm p K M' G).mpr hnO, UE2.condA_iff_FG_of_notO G hnO, V, E, hE, ?_⟩
  rw [UE2.condA_iff_gam_of_notO G hnO, gam_lt_one_iff_cycles G V E hE]
  constructor
  · intro h L hL1 hLV v w hv0 hw
    exact h L v w hLV ⟨hL1, hv0, hw⟩
  · rintro h L v w hLV ⟨hL1, hv0, hw⟩
    exact h L hL1 hLV v w hv0 hw

theorem e2_4_thm : e2_4_stmt := by
  intro p K M' G
  refine ⟨fun hd x _ l hl => absurd hl (by rw [hd]; exact lt_irrefl 1), fun he x _ l _ => ?_⟩
  have hι : ∀ s, G.iota s ≤ 0 := fun s => by
    unfold P2Map.iota
    rw [he s]
    simp
  simp [ht, UE2.htSeq_eq_zero G hι]

theorem e5_3_thm : e5_3_stmt := fun p K M' G k hk => (e2_1_thm p K M' G k hk).2.2.2

end Collatz.Buchi.R3.R5E
