/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_BAUT`.
Written proof: the end of the part on the automaticity of the order of BAND.

Outline: the disjunction over the $M^2$ cases $(y \bmod M, x \bmod M) = (s, t)$ (built as in `Q5ORD.rel_rec`). The clause of each case,
`UBAUT.pairRel D s t`, is (O1) to (O4), where
* the comparisons of bands and types are constants determined by $s, t$ alone (`UBAUT.rec_const`),
* (O2) is `rec_nu2_lt` together with the fact that $x$ is not a periodic point, $\nu_2(D_n x - \mathrm{Num}_t) \ne \top$
  (the negation of `rec_nu2_eq`, since `nu2A 0 0 y = ⊤`; `UBAUT.rec_notTop`),
* (O3) is `rec_nu2_lt_len` of the module `U_AUTD`,
* (O4) is `R3.H1.rec_lin_lt`.
The classes are read by `R3.F34.l4_rec_mod` (right band) and `R3.H1.UU10.rec_swap` (left band).
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_AUTD

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UBAUT

/-- The clause for each pair of classes $(s, t)$ ((O1) to (O4), with $y \bmod M$, $x \bmod M$ of `BandData.rel` set to $s$, $t$). -/
def pairRel (D : BandData) (s t y x : ℕ) : Prop :=
  D.bd s < D.bd t ∨
    (D.bd s = D.bd t ∧
      ((D.isE s = true ∧ D.isE t = true ∧ nu2A D.Dn (D.Num s) y < nu2A D.Dn (D.Num t) x ∧
          nu2A D.Dn (D.Num t) x ≠ ⊤) ∨
        (D.isE s = true ∧ D.isE t = false ∧
          nu2A D.Dn (D.Num s) y < ((R3.H2.bitLen (D.p t * x) + D.K : ℕ) : ℕ∞)) ∨
        (D.isE s = false ∧ D.isE t = false ∧ D.p s * y < D.p t * x)))

/-- A constant predicate. -/
lemma rec_const (P : Prop) : R3.F34.l4_Rec 2 (fun _ _ => P) := by
  by_cases hP : P
  · exact R3.F34.l4_rec_congr (fun y x => by simp [hP])
      (R3.F34.l4_rec_not (R3.F34.l4_rec_false 2))
  · exact R3.F34.l4_rec_congr (fun y x => by simp [hP]) (R3.F34.l4_rec_false 2)

/-- $x$ is not a periodic point: $\nu_2(dx - n) \ne \top$. -/
lemma rec_notTop (d : ℕ) (n : ℤ) : R3.F34.l4_Rec 2 (fun _ x => nu2A d n x ≠ ⊤) := by
  have h := R3.F34.l4_rec_not (rec_nu2_eq 0 d 0 n)
  refine R3.F34.l4_rec_congr (fun y x => ?_) h
  have h0 : nu2A 0 0 y = ⊤ := by simp [nu2A]
  rw [h0, ne_eq, eq_comm]

lemma rec_pairRel (D : BandData) (s t : ℕ) : R3.F34.l4_Rec 2 (pairRel D s t) := by
  have hk : (2 : ℕ) ≤ 2 := le_rfl
  have hO2 : R3.F34.l4_Rec 2 (fun y x => D.isE s = true ∧ D.isE t = true ∧
      nu2A D.Dn (D.Num s) y < nu2A D.Dn (D.Num t) x ∧ nu2A D.Dn (D.Num t) x ≠ ⊤) :=
    R3.F34.l4_rec_and (rec_const _) (R3.F34.l4_rec_and (rec_const _)
      (R3.F34.l4_rec_and (rec_nu2_lt _ _ _ _) (rec_notTop _ _)))
  have hO3 : R3.F34.l4_Rec 2 (fun y x => D.isE s = true ∧ D.isE t = false ∧
      nu2A D.Dn (D.Num s) y < ((R3.H2.bitLen (D.p t * x) + D.K : ℕ) : ℕ∞)) :=
    R3.F34.l4_rec_and (rec_const _) (R3.F34.l4_rec_and (rec_const _)
      (rec_nu2_lt_len D.Dn (D.Num s) (D.p t) D.K))
  have hlin : R3.F34.l4_Rec 2 (fun y x => D.p s * y < D.p t * x) :=
    R3.F34.l4_rec_congr (fun y x => by simp) (R3.H1.rec_lin_lt hk (D.p s) (D.p t) 0 0)
  have hO4 : R3.F34.l4_Rec 2 (fun y x => D.isE s = false ∧ D.isE t = false ∧ D.p s * y < D.p t * x) :=
    R3.F34.l4_rec_and (rec_const _) (R3.F34.l4_rec_and (rec_const _) hlin)
  exact R3.F34.l4_rec_or (rec_const _)
    (R3.F34.l4_rec_and (rec_const _) (R3.F34.l4_rec_or hO2 (R3.F34.l4_rec_or hO3 hO4)))

end UBAUT

/-- The band order is automatic in base 2 with least-significant-digit alignment (for any data). (c) is by `rec_nu2_lt` and `rec_nu2_eq`, and
(d) by `rec_nu2_lt_len`. -/
theorem BandData.rel_rec (D : BandData) (hM : 1 ≤ D.M) : R3.F34.l4_Rec 2 D.rel := by
  have hk : (2 : ℕ) ≤ 2 := le_rfl
  have hinner : ∀ t, t < D.M → R3.F34.l4_Rec 2 (fun y x => ∃ s, s < D.M ∧
      (y % D.M = s ∧ (x % D.M = t ∧ UBAUT.pairRel D s t y x))) := by
    intro t ht
    refine R3.F34.l4_rec_bigor (fun s y x => y % D.M = s ∧ (x % D.M = t ∧ UBAUT.pairRel D s t y x))
      D.M (fun s hs => ?_)
    exact R3.F34.l4_rec_and (R3.H1.UU10.rec_swap (R3.F34.l4_rec_mod hk hM s hs))
      (R3.F34.l4_rec_and (R3.F34.l4_rec_mod hk hM t ht) (UBAUT.rec_pairRel D s t))
  have h := R3.F34.l4_rec_bigor (k := 2) (fun t y x => ∃ s, s < D.M ∧
      (y % D.M = s ∧ (x % D.M = t ∧ UBAUT.pairRel D s t y x))) D.M hinner
  refine R3.F34.l4_rec_congr (fun y x => ?_) h
  have hyM : y % D.M < D.M := Nat.mod_lt _ (by omega)
  have hxM : x % D.M < D.M := Nat.mod_lt _ (by omega)
  have hiff : D.rel y x ↔ UBAUT.pairRel D (y % D.M) (x % D.M) y x := Iff.rfl
  rw [hiff]
  constructor
  · rintro ⟨t, -, s, -, rfl, rfl, h⟩; exact h
  · intro h; exact ⟨x % D.M, hxM, y % D.M, hyM, rfl, rfl, h⟩

end Collatz.Buchi.R3.LevL
