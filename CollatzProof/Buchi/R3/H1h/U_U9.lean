/-
Module `U_U9` of H1h (the main theorem with halting classes).
Bridge to the case where every class is active (H1).

Outline of the proof: `G.toH.full = G` holds by definition (`rfl`). For `toH`, the active points are exactly the positive points (`toH_active`), an orbit starting
at a positive point is always active (`toH_actPre`), and there are no points of halting classes (`toH_not_isHalt`). Hence `RhoFin` is `SigmaFin`, and
each condition becomes the condition of H1 read at positive points instead of active points. Lemmas of the other modules are not used.
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.H1h.UU9`.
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
import CollatzProof.Buchi.R3.H1h.U_U8

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

namespace UU9

variable {p K : ℕ} (G : PMap p K)

lemma toH_full : G.toH.full = G := rfl

/-- The active points of `toH` are exactly the positive points. -/
lemma toH_active (x : ℕ) : G.toH.Active x ↔ 1 ≤ x :=
  ⟨fun h => h.1, fun hx => ⟨hx, rfl⟩⟩

/-- For `toH`, an orbit starting at a positive point is always active. -/
lemma toH_actPre (u s : ℕ) (hu : 1 ≤ u) : G.toH.ActPre u s :=
  fun i _ => (toH_active G _).2 (G.iterate_pos u i hu)

/-- `toH` has no points of halting classes. -/
lemma toH_not_isHalt (x : ℕ) : ¬ G.toH.IsHalt x := by
  intro h
  exact Option.some_ne_none _ h

lemma toH_rhoFin (c : Fin (p ^ K)) : G.toH.RhoFin c ↔ G.SigmaFin c := by
  constructor
  · rintro ⟨s, ⟨hs1, -, hs⟩ | ⟨-, hh⟩⟩
    · exact ⟨s, hs1, hs⟩
    · exact absurd hh (toH_not_isHalt G _)
  · rintro ⟨s, hs1, hs⟩
    exact ⟨s, Or.inl ⟨hs1, toH_actPre G _ _ (G.rep_pos c), hs⟩⟩

lemma toH_retCls (c : Fin (p ^ K)) : G.toH.RetCls c ↔ G.SigmaFin c := by
  constructor
  · rintro ⟨s, hs1, -, hs⟩
    exact ⟨s, hs1, hs⟩
  · rintro ⟨s, hs1, hs⟩
    exact ⟨s, hs1, toH_actPre G _ _ (G.rep_pos c), hs⟩

lemma toH_syncRank (k : ℕ) : G.toH.SyncRank k ↔ G.SyncRank k := by
  constructor
  · rintro ⟨Φ, hk, hfin, F, hF⟩
    exact ⟨Φ, hk, hfin, F, fun n hn hnF => hF n ((toH_active G n).2 hn) hnF⟩
  · rintro ⟨Φ, hk, hfin, F, hF⟩
    exact ⟨Φ, hk, hfin, F, fun n hn hnF => hF n ((toH_active G n).1 hn) hnF⟩

lemma toH_condA''At (J : ℕ) : G.toH.CondA''At J ↔ G.CondA''At J := by
  constructor
  · rintro ⟨a, c, hfin, F, hF⟩
    exact ⟨a, c, hfin, F, fun n hn hnF => hF n ((toH_active G n).2 hn) hnF⟩
  · rintro ⟨a, c, hfin, F, hF⟩
    exact ⟨a, c, hfin, F, fun n hn hnF => hF n ((toH_active G n).1 hn) hnF⟩

lemma toH_realEdge (J : ℕ) (s t : Fin (p ^ J)) : G.toH.RealEdge J s t ↔ G.RealEdge J s t := by
  constructor
  · rintro ⟨x, hx, hs, ht⟩
    exact ⟨x, (toH_active G x).1 hx, hs, ht⟩
  · rintro ⟨x, hx, hs, ht⟩
    exact ⟨x, (toH_active G x).2 hx, hs, ht⟩

lemma toH_fineClosedWalk (J L : ℕ) (q : ℕ → Fin (p ^ J)) :
    G.toH.FineClosedWalk J L q ↔ G.FineClosedWalk J L q := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => (toH_realEdge G J _ _).1 (h3 i hi)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => (toH_realEdge G J _ _).2 (h3 i hi)⟩

end UU9

/-! ## `U_U9` Bridge -/

theorem bridge : bridge_stmt := by
  intro p K G
  have hA : G.toH.CondA ↔ G.CondA := by
    constructor
    · rintro ⟨k, hk, h⟩
      exact ⟨k, hk, (UU9.toH_syncRank G k).1 h⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨k, hk, (UU9.toH_syncRank G k).2 h⟩
  have hA' : G.toH.CondA' ↔ G.CondA' := by
    constructor
    · intro h k hk
      exact (UU9.toH_syncRank G k).1 (h k hk)
    · intro h k hk
      exact (UU9.toH_syncRank G k).2 (h k hk)
  have hA'' : G.toH.CondA'' ↔ G.CondA'' := by
    constructor
    · rintro ⟨J, h⟩
      exact ⟨J, (UU9.toH_condA''At G J).1 h⟩
    · rintro ⟨J, h⟩
      exact ⟨J, (UU9.toH_condA''At G J).2 h⟩
  have hB : G.toH.CondB ↔ G.CondB := by
    constructor
    · rintro ⟨C, hC⟩
      exact ⟨C, fun n j hn => hC n j hn (UU9.toH_actPre G n j hn)⟩
    · rintro ⟨C, hC⟩
      exact ⟨C, fun n j hn _ => hC n j hn⟩
  have hR : G.toH.CondR ↔ G.CondR := by
    constructor
    · rintro ⟨Φ, F, hF⟩
      exact ⟨Φ, F, fun n hn hnF => hF n ((UU9.toH_active G n).2 hn) hnF⟩
    · rintro ⟨Φ, F, hF⟩
      exact ⟨Φ, F, fun n hn hnF => hF n ((UU9.toH_active G n).1 hn) hnF⟩
  have hFine : ∀ J, G.toH.FineContracting J ↔ G.FineContracting J := by
    intro J
    constructor
    · intro h L q hq
      exact h L q ((UU9.toH_fineClosedWalk G J L q).2 hq)
    · intro h L q hq
      exact h L q ((UU9.toH_fineClosedWalk G J L q).1 hq)
  refine ⟨UU9.toH_full G, ?_, UU9.toH_rhoFin G, ?_, hA, hA', UU9.toH_condA''At G, hA'', hB, hR, hFine⟩
  · exact ⟨fun h c => (UU9.toH_rhoFin G c).1 (h c), fun h c => (UU9.toH_rhoFin G c).2 (h c)⟩
  · intro c t
    exact ⟨fun h => h.1, fun h => ⟨h, UU9.toH_actPre G _ _ (G.rep_pos c)⟩⟩

theorem bridge_return : bridge_return_stmt := by
  intro p K G hall gR
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun c => (h1 c).2 ((UU9.toH_retCls G c).2 (hall c)),
      fun u hu => h2 u hu ((UU9.toH_retCls G _).2 (hall _))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun c => ⟨fun _ => (UU9.toH_retCls G c).2 (hall c), fun _ => h1 c⟩,
      fun u hu _ => h2 u hu⟩

end Collatz.Buchi.R3.H1h
