/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_BEDGE`.
Written proof: the definition of bands and the edge lemmas in the part on proposition `LevL.band_stmt`.
`exists_weightN` follows the route of `restrictNE` and `potential`.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_CONG

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UBEDGE

variable {M : ℕ} (g : FMap M)

theorem sc_refl (s : Fin M) : SameComp g s s := ⟨.refl, .refl⟩

theorem sc_symm {s t : Fin M} (h : SameComp g s t) : SameComp g t s := ⟨h.2, h.1⟩

theorem sc_trans {s t u : Fin M} (h1 : SameComp g s t) (h2 : SameComp g t u) : SameComp g s u :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- The vertices of a chain are distinct, so its length is at most $M$. -/
theorem chainFrom_le {s : Fin M} {k : ℕ} (h : ChainFrom g s k) : k ≤ M := by
  obtain ⟨c, -, -, hc⟩ := h
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hc i j hlt).2 (by rw [hij]; exact sc_refl g _)
    · exact (hc j i hlt).2 (by rw [hij]; exact sc_refl g _)
  simpa using Fintype.card_le_of_injective c hinj

theorem chainFrom_zero (s : Fin M) : ChainFrom g s 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem eAt_spec (s : Fin M) : ChainFrom g s (eAt g s) := by
  classical
  unfold eAt
  exact Nat.findGreatest_spec (Nat.zero_le M) (chainFrom_zero g s)

theorem le_eAt {s : Fin M} {k : ℕ} (h : ChainFrom g s k) : k ≤ eAt g s := by
  classical
  unfold eAt
  exact Nat.le_findGreatest (chainFrom_le g h) h

theorem chainFrom_of_reach {s t : Fin M} {k : ℕ} (hst : Reach g s t) (h : ChainFrom g t k) :
    ChainFrom g s k := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, fun i => hst.trans (h2 i), h3⟩

theorem eAt_le_of_reach {s t : Fin M} (h : Reach g s t) : eAt g t ≤ eAt g s :=
  le_eAt g (chainFrom_of_reach g h (eAt_spec g t))

end UBEDGE

open UBEDGE

theorem eAt_le_of_edge {M : ℕ} (g : FMap M) {s t : Fin M} (h : g.Edge s t) : eAt g t ≤ eAt g s :=
  eAt_le_of_reach g (Relation.ReflTransGen.single h)

theorem eAt_lt_of_exit {M : ℕ} (g : FMap M) {s t : Fin M} (hs : IsEXP1 g s) (h : g.Edge s t)
    (hst : ¬ SameComp g s t) : eAt g t < eAt g s := by
  obtain ⟨c, h1, h2, h3⟩ := eAt_spec g t
  have hst' : Reach g s t := Relation.ReflTransGen.single h
  have hch : ChainFrom g s (eAt g t + 1) := by
    refine ⟨Fin.cons s c, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hs
      | succ i => simpa using h1 i
    · intro i
      induction i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact Relation.ReflTransGen.refl
      | succ i => simp only [Fin.cons_succ]; exact hst'.trans (h2 i)
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact ⟨hst'.trans (h2 j), fun hsc => hst ⟨hst', (h2 j).trans hsc.2⟩⟩
      | succ i =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          simp only [Fin.cons_succ]
          exact h3 i j (Fin.succ_lt_succ_iff.1 hij)
  exact Nat.lt_of_succ_le (le_eAt g hch)

theorem eAt_congr {M : ℕ} (g : FMap M) {s t : Fin M} (h : SameComp g s t) : eAt g s = eAt g t :=
  le_antisymm (eAt_le_of_reach g h.2) (eAt_le_of_reach g h.1)

theorem eAt_le_eStar {M : ℕ} (g : FMap M) (s : Fin M) : eAt g s ≤ eStar g := by
  classical
  obtain ⟨c, h1, -, h3⟩ := eAt_spec g s
  have hch : ChainEXP1 g (eAt g s) := ⟨c, h1, h3⟩
  unfold eStar
  exact Nat.le_findGreatest (chainFrom_le g (eAt_spec g s)) hch

theorem isEXP1_congr {M : ℕ} (g : FMap M) {s t : Fin M} (h : SameComp g s t) : IsEXP1 g s ↔ IsEXP1 g t := by
  have key : ∀ {s t : Fin M}, SameComp g s t → IsEXP1 g s → IsEXP1 g t := by
    intro s t h hs
    obtain ⟨⟨L, p, hp, hsp⟩, hu⟩ := hs
    refine ⟨⟨L, p, hp, sc_trans g (sc_symm g h) hsp⟩, fun u t₁ t₂ hu' h1 h2 e1 e2 => ?_⟩
    exact hu u t₁ t₂ (sc_trans g hu' (sc_symm g h)) (sc_trans g h1 (sc_symm g h))
      (sc_trans g h2 (sc_symm g h)) e1 e2
  exact ⟨key h, key (sc_symm g h)⟩

theorem expComp_iff_isEXP1 {M : ℕ} (g : FMap M) (hI : ¬ HasINF g) (s : Fin M) : ExpComp g s ↔ IsEXP1 g s := by
  constructor
  · intro hE
    refine ⟨hE, fun u t₁ t₂ hu h1 h2 e1 e2 => ?_⟩
    by_contra hne
    obtain ⟨L, p, hp, hsp⟩ := hE
    exact hI ⟨L, p, hp, u, t₁, t₂, sc_trans g hu hsp, sc_trans g h1 hsp,
      sc_trans g h2 hsp, hne, e1, e2⟩
  · exact fun h => h.1

theorem exists_weightN {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (hI : ¬ HasINF g) :
    ∃ a : Fin (2 ^ m) → ℕ, (∀ s, 1 ≤ a s) ∧
      ∀ s t, g.Edge s t → ¬ IsEXP1 g s → ¬ IsEXP1 g t → g.coefA s * a t < 2 * a s := by
  have hd2 : ∀ s β, g.br s = some β → β.d = 2 := by
    intro s β hβ
    obtain ⟨β', h1, h2⟩ := hd s
    rw [hβ] at h1
    rw [Option.some.inj h1]; exact h2
  have hn : (restrictNE g).NoNeutral := by
    apply FMap.noNeutral_of_two_le_d
    intro s β hβ
    by_cases hs : ExpComp g s
    · rw [restrictNE_br_exp g hs] at hβ; cases hβ
    · rw [restrictNE_br_of g hs] at hβ; rw [hd2 s β hβ]
  obtain ⟨a, ha1, ha⟩ := (restrictNE g).potential (restrictNE_noExp g) hn
  refine ⟨a, ha1, fun s t he hs ht => ?_⟩
  have hs' : ¬ ExpComp g s := fun h => hs ((expComp_iff_isEXP1 g hI s).1 h)
  have ht' : ¬ ExpComp g t := fun h => ht ((expComp_iff_isEXP1 g hI t).1 h)
  obtain ⟨β, hβ, -⟩ := id he
  have h := ha s t β (by rw [restrictNE_br_of g hs']; exact hβ) (edge_restrictNE g he hs' ht')
  rw [g.coefA_of hβ]
  rw [hd2 s β hβ] at h
  exact h

end Collatz.Buchi.R3.LevL
