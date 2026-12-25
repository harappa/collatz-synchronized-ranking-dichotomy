/-
Module `U_U3` of H1h (the main theorem with halting classes).
One step and the level of the shrinking completion `G.comp K' hK` (`Defs.lean`), and transfer of the conditions to $G$
(a Lean route not in the written proof: the completion agrees with $g$ at active points, so conditions for the completion give conditions for $G$).
(The hypothesis `1 ≤ x` of `comp_step_halt` is not used in the proof.)
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.H1h.UU3`.
-/
import CollatzProof.Buchi.R3.H1h.Defs
import CollatzProof.Buchi.R3.H1h.U_U0
import CollatzProof.Buchi.R3.H1h.U_U1
import CollatzProof.Buchi.R3.H1h.U_U2

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

namespace UU3

variable {p K : ℕ} (G : PMapH p K) (K' : ℕ) (hK : K ≤ K')

/-- The class $\bmod p^K$ of the class $x \bmod p^{K'}$ of the completion is the class of $x$. -/
lemma comp_cls_eq (x : ℕ) : G.full.cls (((G.comp K' hK).cls x : Fin (p ^ K')) : ℕ) = G.full.cls x :=
  PMap.UU7.cls_modJ G.full K' hK x

/-- At a point of an active class, the branch of the completion is the original branch. -/
lemma comp_br_some (x : ℕ) {β : Branch} (h : G.br (G.full.cls x) = some β) :
    (G.comp K' hK).br ((G.comp K' hK).cls x) = β := by
  show G.compBr K' ((G.comp K' hK).cls x) = β
  unfold PMapH.compBr
  rw [comp_cls_eq G K' hK x, h]

/-- At a point of a halting class, the branch of the completion is $(1, p^{K'} - (x \bmod p^{K'}), p^{K'})$. -/
lemma comp_br_none (x : ℕ) (h : G.IsHalt x) :
    (G.comp K' hK).br ((G.comp K' hK).cls x) =
      ⟨1, ((p ^ K' : ℕ) : ℤ) - ((x % p ^ K' : ℕ) : ℤ), p ^ K'⟩ := by
  unfold PMapH.IsHalt at h
  show G.compBr K' ((G.comp K' hK).cls x) = _
  unfold PMapH.compBr
  rw [comp_cls_eq G K' hK x, h]
  rfl

/-- At an active point, the level of the branch of the completion is the level of the original branch. -/
lemma comp_iota_active (x : ℕ) (hx : G.Active x) :
    (G.comp K' hK).iota ((G.comp K' hK).cls x) = G.full.iota (G.full.cls x) := by
  obtain ⟨-, hs⟩ := hx
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hs
  simp only [PMap.iota, comp_br_some G K' hK x hβ, G.full_br_some hβ]

/-- Classes modulo $p^J$ do not depend on the map. -/
lemma comp_clsJ (J x : ℕ) : (G.comp K' hK).clsJ J x = G.full.clsJ J x := rfl

/-- Linear forms per class modulo $p^J$ do not depend on the map. -/
lemma comp_classAffJ (J : ℕ) (a c : Fin (p ^ J) → ℕ) :
    (G.comp K' hK).classAffJ J a c = G.full.classAffJ J a c := rfl

/-- A synchronous rank in base $k$ transfers from the completion to $G$. -/
lemma syncRank_of_comp (k : ℕ) (h : (G.comp K' hK).SyncRank k) : G.SyncRank k := by
  obtain ⟨Φ, hrec, hfin, F, hF⟩ := h
  refine ⟨Φ, hrec, hfin, F, fun n hn hnF => ?_⟩
  have e : (G.comp K' hK).step n = G.full.step n := by
    obtain ⟨-, hs⟩ := hn
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hs
    simp only [PMap.step, comp_br_some G K' hK n hβ, G.full_br_some hβ]
  rw [← e]
  exact hF n hn.1 hnF

/-- Branches of the finer modulus: at the class modulo $p^J$ ($K \le J$) of an active point $x$, the branch of the completion is the branch of the identity completion. -/
lemma comp_fineBr (J : ℕ) (hJ : K ≤ J) (x : ℕ) (hx : G.Active x) :
    (G.comp K' hK).fineBr J (G.full.clsJ J x) = G.full.fineBr J (G.full.clsJ J x) := by
  obtain ⟨-, hs⟩ := hx
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hs
  have hc : G.full.cls (((G.full.clsJ J x : Fin (p ^ J)) : ℕ)) = G.full.cls x :=
    PMap.UU7.cls_modJ G.full J hJ x
  have hβ' : G.br (G.full.cls (((G.full.clsJ J x : Fin (p ^ J)) : ℕ))) = some β := by rw [hc]; exact hβ
  show (G.comp K' hK).br ((G.comp K' hK).cls ((G.full.clsJ J x : Fin (p ^ J)) : ℕ)) =
    G.full.br (G.full.cls ((G.full.clsJ J x : Fin (p ^ J)) : ℕ))
  rw [comp_br_some G K' hK _ hβ', G.full_br_some hβ']

end UU3

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

variable (K' : ℕ) (hK : K ≤ K')

lemma comp_step_active (x : ℕ) (hx : G.Active x) : (G.comp K' hK).step x = G.full.step x := by
  obtain ⟨-, hs⟩ := hx
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hs
  simp only [PMap.step, UU3.comp_br_some G K' hK x hβ, G.full_br_some hβ]

lemma comp_step_halt (x : ℕ) (hx : 1 ≤ x) (h : G.IsHalt x) : (G.comp K' hK).step x = x / p ^ K' + 1 := by
  have hb := UU3.comp_br_none G K' hK x h
  have hP : 0 < p ^ K' := pow_pos G.prime.pos K'
  have hdec : (x : ℤ) = ((p ^ K' : ℕ) : ℤ) * ((x / p ^ K' : ℕ) : ℤ) + ((x % p ^ K' : ℕ) : ℤ) := by
    have := Nat.div_add_mod x (p ^ K')
    exact_mod_cast this.symm
  have e : ((1 : ℕ) : ℤ) * (x : ℤ) + (((p ^ K' : ℕ) : ℤ) - ((x % p ^ K' : ℕ) : ℤ)) =
      ((p ^ K' : ℕ) : ℤ) * (((x / p ^ K' : ℕ) : ℤ) + 1) := by rw [hdec]; ring
  have hP' : ((p ^ K' : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  simp only [PMap.step, hb, brApp]
  rw [e, Int.mul_ediv_cancel_left _ hP']
  generalize x / p ^ K' = q
  omega

lemma comp_iota_halt (x : ℕ) (h : G.IsHalt x) : (G.comp K' hK).iota ((G.comp K' hK).cls x) = -(K' : ℤ) := by
  have hb := UU3.comp_br_none G K' hK x h
  have := Fact.mk G.prime
  simp [PMap.iota, hb]

lemma comp_iterate (u s : ℕ) (h : G.ActPre u s) (i : ℕ) (hi : i ≤ s) :
    (G.comp K' hK).step^[i] u = G.full.step^[i] u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    exact G.comp_step_active K' hK _ (h i (by omega))

lemma comp_lev (u s : ℕ) (h : G.ActPre u s) (i : ℕ) (hi : i ≤ s) :
    (G.comp K' hK).lev u i = G.full.lev u i := by
  unfold PMap.lev
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l < s := lt_of_lt_of_le (Finset.mem_range.mp hl) hi
  rw [G.comp_iterate K' hK u s h l hl'.le]
  exact UU3.comp_iota_active G K' hK _ (h l hl')

lemma condA_of_comp : (G.comp K' hK).CondA → G.CondA := by
  rintro ⟨k, hk, h⟩
  exact ⟨k, hk, UU3.syncRank_of_comp G K' hK k h⟩

lemma condA'_of_comp : (G.comp K' hK).CondA' → G.CondA' :=
  fun h k hk => UU3.syncRank_of_comp G K' hK k (h k hk)

lemma condA''At_of_comp (J : ℕ) : (G.comp K' hK).CondA''At J → G.CondA''At J := by
  rintro ⟨a, c, hfin, F, hF⟩
  refine ⟨a, c, ?_, F, fun n hn hnF => ?_⟩
  · intro v
    rw [← UU3.comp_classAffJ G K' hK J a c]
    exact hfin v
  · rw [← UU3.comp_classAffJ G K' hK J a c, ← G.comp_step_active K' hK n hn]
    exact hF n hn.1 hnF

lemma condB_of_comp : (G.comp K' hK).CondB → G.CondB := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun n j hn hact => ?_⟩
  rw [← G.comp_iterate K' hK n j hact j le_rfl]
  exact hC n j hn

lemma condR_of_comp : (G.comp K' hK).CondR → G.CondR := by
  rintro ⟨Φ, F, hF⟩
  refine ⟨Φ, F, fun n hn hnF => ?_⟩
  rw [← G.comp_step_active K' hK n hn]
  exact hF n hn.1 hnF

/-- Contraction of $\Gamma_{p^J}$ of the completion transfers to $G$ (realized edges of $G$ are realized edges of the completion, with the same weights). -/
lemma fine_of_comp (J : ℕ) (hJ : K' ≤ J) : (G.comp K' hK).FineContracting J → G.FineContracting J := by
  intro hfc L q hw
  obtain ⟨hL, hq, hedge⟩ := hw
  have hKJ : K ≤ J := le_trans hK hJ
  -- each vertex `q i` (`i < L`) is the class of an active point
  have hpt : ∀ i < L, ∃ x, G.Active x ∧ G.full.clsJ J x = q i := by
    intro i hi
    obtain ⟨x, hx, hxs, -⟩ := hedge i hi
    exact ⟨x, hx, hxs⟩
  have hw' : (G.comp K' hK).FineClosedWalk J L q := by
    refine ⟨hL, hq, fun i hi => ?_⟩
    obtain ⟨x, hx, hxs, hxt⟩ := hedge i hi
    refine ⟨x, hx.1, ?_, ?_⟩
    · rw [UU3.comp_clsJ G K' hK J x]; exact hxs
    · rw [UU3.comp_clsJ G K' hK J _, G.comp_step_active K' hK x hx]; exact hxt
  have hbr : ∀ i ∈ Finset.range L, (G.comp K' hK).fineBr J (q i) = G.full.fineBr J (q i) := by
    intro i hi
    obtain ⟨x, hx, hxs⟩ := hpt i (Finset.mem_range.mp hi)
    rw [← hxs]
    exact UU3.comp_fineBr G K' hK J hKJ x hx
  have hA : (G.comp K' hK).finePA J L q = G.full.finePA J L q := by
    unfold PMap.finePA
    exact Finset.prod_congr rfl fun i hi => by rw [hbr i hi]
  have hD : (G.comp K' hK).finePD J L q = G.full.finePD J L q := by
    unfold PMap.finePD
    exact Finset.prod_congr rfl fun i hi => by rw [hbr i hi]
  have := hfc L q hw'
  rw [hA, hD] at this
  exact this

end PMapH

end Collatz.Buchi.R3.H1h
