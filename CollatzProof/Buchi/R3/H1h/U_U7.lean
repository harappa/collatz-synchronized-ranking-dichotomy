/-
Module `U_U7` of H1h (the main theorem with halting classes).
The fields F1–F4 of `refineH` carry the proofs.
The converse direction for the finer modulus ("for some $J \ge K$, $\Gamma_{p^J}(g)$ has neither an expanding nor a neutral cycle" ⇒ (a″)).

Outline of the proof:
* `refineH`: the branches of a class $s$ modulo $p^J$ are the singleton of the branch of $s \bmod p^K$ if that class is active, and the empty set if it is halt. The fields follow from the fields of $G$ and
  $d \mid p^K \mid p^J$, $s = (s \bmod p^K) + p^K\lfloor s/p^K\rfloor$ (the same shape as the proof of `comp` in `Defs.lean`).
* `refineH_edge_iff`: apply H1's `realEdge_iff` to the identity completion `G.full`. That the label `G.full.fineBr J s` of a rule edge belongs to the branches of the refinement
  means that the class $s \bmod p^K$ is active, and then the congruence is the same as for the rule edges of H1's refinement. The point $x$ of a realized edge is in the class $s$, hence
  an active point. Activity of the target is the same as the second conjunct of `NDMap.Edge` (the set of branches of the refinement is nonempty).
* `fine_to_condA''`: the labels of a closed walk of the refinement are branches of the refinement (single-valued), and the edges are realized edges of H1h. There is neither an expanding nor a neutral cycle, so
  F7's `ca_gen` gives (a″) for the refinement, and `refineH_condA''` (one step at an active point is `Next` of the refinement) brings it back.
-/
import CollatzProof.Buchi.R3.H1h.Defs
import CollatzProof.Buchi.R3.H1h.U_U0
import CollatzProof.Buchi.R3.H1h.U_U1
import CollatzProof.Buchi.R3.H1h.U_U2
import CollatzProof.Buchi.R3.H1h.U_U3
import CollatzProof.Buchi.R3.H1h.U_U4
import CollatzProof.Buchi.R3.H1h.U_U5
import CollatzProof.Buchi.R3.H1h.U_U6

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

namespace UU7

variable {p K : ℕ} (G : PMapH p K)

/-- Case split on the values of the branches of the refinement: if the branch of the class $s \bmod p^K$ is `some β`, only $\beta$; if `none`, empty. -/
lemma mem_match (s : ℕ) (β : Branch) :
    β ∈ (match G.br (G.full.cls s) with
      | some β => ({β} : Finset Branch)
      | none => ∅) ↔ G.br (G.full.cls s) = some β := by
  rcases h : G.br (G.full.cls s) with _ | β'
  · simp
  · simp [eq_comm]

/-- For any $x$, the active branch $\beta$ of the class $x \bmod p^K$ satisfies $d \mid Ax + b$. -/
lemma dvd_any (x : ℕ) (β : Branch) (h : G.br (G.full.cls x) = some β) :
    (β.d : ℤ) ∣ (β.A : ℤ) * (x : ℤ) + β.b := by
  have h3 := G.F3 _ β h
  have hd : (β.d : ℤ) ∣ ((p ^ K : ℕ) : ℤ) := by exact_mod_cast (G.F2 _ β h).2
  have hcls : ((G.full.cls x : Fin (p ^ K)) : ℕ) = x % p ^ K := rfl
  rw [hcls] at h3
  have hdec : (x : ℤ) = ((x % p ^ K : ℕ) : ℤ) + ((p ^ K : ℕ) : ℤ) * ((x / p ^ K : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div x (p ^ K)).symm
  rw [hdec]
  have e : (β.A : ℤ) * (((x % p ^ K : ℕ) : ℤ) + ((p ^ K : ℕ) : ℤ) * ((x / p ^ K : ℕ) : ℤ)) + β.b =
      ((β.A : ℤ) * ((x % p ^ K : ℕ) : ℤ) + β.b) + ((p ^ K : ℕ) : ℤ) * ((β.A : ℤ) * ((x / p ^ K : ℕ) : ℤ)) := by
    ring
  rw [e]
  exact dvd_add h3 (dvd_mul_of_dvd_left hd _)

end UU7

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

/-! ## `U_U7` The converse direction for the finer modulus -/

/-- Refinement to the modulus $p^J$ ($J \ge K$): the `NDMap` with one branch on active classes and the empty set on halting classes. -/
def refineH (J : ℕ) (hJ : K ≤ J) : NDMap (p ^ J) where
  br s := match G.br (G.full.cls (s : ℕ)) with
    | some β => {β}
    | none => ∅
  two_le := le_trans G.full.two_le_pK (Nat.pow_le_pow_right G.prime.pos hJ)
  F1 := by
    intro s β hβ
    exact (G.G1 _ β ((UU7.mem_match G (s : ℕ) β).mp hβ)).1
  F2 := by
    intro s β hβ
    obtain ⟨h1, h2⟩ := G.F2 _ β ((UU7.mem_match G (s : ℕ) β).mp hβ)
    exact ⟨h1, h2.trans (pow_dvd_pow p hJ)⟩
  F3 := by
    intro s β hβ
    exact UU7.dvd_any G (s : ℕ) β ((UU7.mem_match G (s : ℕ) β).mp hβ)
  F4 := by
    intro s β hβ x hx hxs
    have hmod : x % p ^ K = ((G.full.cls (s : ℕ) : Fin (p ^ K)) : ℕ) := by
      show x % p ^ K = (s : ℕ) % p ^ K
      rw [← hxs, Nat.mod_mod_of_dvd x (pow_dvd_pow p hJ)]
    exact G.F4 _ β ((UU7.mem_match G (s : ℕ) β).mp hβ) x hx hmod

end PMapH

namespace UU7

variable {p K : ℕ} (G : PMapH p K)

lemma mem_br (J : ℕ) (hJ : K ≤ J) (s : Fin (p ^ J)) (β : Branch) :
    β ∈ (G.refineH J hJ).br s ↔ G.br (G.full.cls (s : ℕ)) = some β :=
  mem_match G (s : ℕ) β

lemma nonempty_br (J : ℕ) (hJ : K ≤ J) (s : Fin (p ^ J)) :
    ((G.refineH J hJ).br s).Nonempty ↔ G.ActiveCls (G.full.cls (s : ℕ)) := by
  constructor
  · rintro ⟨β, hβ⟩
    have h := (mem_br G J hJ s β).mp hβ
    show (G.br (G.full.cls (s : ℕ))).isSome
    rw [h]
    rfl
  · intro h
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp h
    exact ⟨β, (mem_br G J hJ s β).mpr hβ⟩

end UU7

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

lemma refineH_det (J : ℕ) (hJ : K ≤ J) : (G.refineH J hJ).Det := by
  intro s
  rcases h : G.br (G.full.cls (s : ℕ)) with _ | β
  · have : (G.refineH J hJ).br s = ∅ := by
      ext β'
      rw [UU7.mem_br G J hJ s β', h]
      simp
    rw [this]
    simp
  · have : (G.refineH J hJ).br s = {β} := by
      ext β'
      rw [UU7.mem_br G J hJ s β', h, Finset.mem_singleton]
      exact ⟨fun e => (Option.some_injective _ e).symm, fun e => by rw [e]⟩
    rw [this]
    simp

/-- Rule edge of the refinement ⟺ realized edge with an active target (apply H1's `realEdge_iff` to `G.full` and add activity; uses (G1)). -/
lemma refineH_edge_iff (J : ℕ) (hJ : K ≤ J) (s t : Fin (p ^ J)) :
    (G.refineH J hJ).Edge s (G.full.fineBr J s) t ↔ G.RealEdge J s t ∧ G.ActiveCls (G.full.cls (t : ℕ)) := by
  constructor
  · rintro ⟨hmem, hactt, hmod⟩
    have hs : G.br (G.full.cls (s : ℕ)) = some (G.full.fineBr J s) := (UU7.mem_br G J hJ s _).mp hmem
    have hrefE : (G.full.refine J hJ).Edge s (G.full.fineBr J s) t :=
      ⟨Finset.mem_singleton_self _, Finset.singleton_nonempty _, hmod⟩
    obtain ⟨x, hx1, hxs, hxt⟩ := (G.full.realEdge_iff J hJ s t).mpr hrefE
    have hcx : G.full.cls x = G.full.cls (s : ℕ) := by
      subst hxs
      exact (PMap.UU7.cls_modJ G.full J hJ x).symm
    refine ⟨⟨x, ⟨hx1, ?_⟩, hxs, hxt⟩, (UU7.nonempty_br G J hJ t).mp hactt⟩
    show (G.br (G.full.cls x)).isSome
    rw [hcx, hs]
    rfl
  · rintro ⟨⟨x, ⟨hx1, hxa⟩, hxs, hxt⟩, hactt⟩
    have hcx : G.full.cls x = G.full.cls (s : ℕ) := by
      subst hxs
      exact (PMap.UU7.cls_modJ G.full J hJ x).symm
    have hrefE : (G.full.refine J hJ).Edge s (G.full.fineBr J s) t :=
      (G.full.realEdge_iff J hJ s t).mp ⟨x, hx1, hxs, hxt⟩
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hxa
    rw [hcx] at hβ
    have hfb : G.full.fineBr J s = β := G.full_br_some hβ
    refine ⟨(UU7.mem_br G J hJ s _).mpr (by rw [hfb]; exact hβ), (UU7.nonempty_br G J hJ t).mpr hactt,
      hrefE.2.2⟩

lemma refineH_condA'' (J : ℕ) (hJ : K ≤ J) : (G.refineH J hJ).CondA'' → G.CondA''At J := by
  rintro ⟨a, c, hfib, F, hF⟩
  refine ⟨a, c, fun v => hfib v, F, ?_⟩
  intro n hn hnF
  obtain ⟨hn1, hcls⟩ := hn
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hcls
  have hcn : G.full.cls ((((G.refineH J hJ).cls n : Fin (p ^ J)) : ℕ)) = G.full.cls n :=
    PMap.UU7.cls_modJ G.full J hJ n
  have hmem : β ∈ (G.refineH J hJ).br ((G.refineH J hJ).cls n) := by
    rw [UU7.mem_br G J hJ _ β, hcn]
    exact hβ
  have hnext : (G.refineH J hJ).Next n (G.full.step n) := by
    refine ⟨⟨hn1, β, hmem⟩, β, hmem, ?_⟩
    show brApp (G.full.br (G.full.cls n)) n = brApp β n
    rw [G.full_br_some hβ]
  exact hF n (G.full.step n) hnF hnext

lemma fine_to_condA'' (J : ℕ) (hJ : K ≤ J) : G.FineContracting J → G.CondA''At J := by
  intro hfc
  have hcw : ∀ L (pp : ℕ → Fin (p ^ J)) (q : ℕ → Branch), (G.refineH J hJ).ClosedWalk L pp q →
      lprodA L q < lprodD L q := by
    rintro L pp q ⟨hL, hcl, hw⟩
    have hq : ∀ i < L, q i = G.full.fineBr J (pp i) := by
      intro i hi
      have h := (UU7.mem_br G J hJ (pp i) (q i)).mp (hw i hi).1
      exact (G.full_br_some h).symm
    have hfw : G.FineClosedWalk J L pp := by
      refine ⟨hL, hcl, fun i hi => ?_⟩
      have he := hw i hi
      rw [hq i hi] at he
      exact ((G.refineH_edge_iff J hJ _ _).mp he).1
    have hA : lprodA L q = G.full.finePA J L pp :=
      Finset.prod_congr rfl (fun i hi => by rw [hq i (Finset.mem_range.mp hi)])
    have hD : lprodD L q = G.full.finePD J L pp :=
      Finset.prod_congr rfl (fun i hi => by rw [hq i (Finset.mem_range.mp hi)])
    rw [hA, hD]
    exact hfc L pp hfw
  have hNE : (G.refineH J hJ).NoExpanding := fun L pp q h => (hcw L pp q h).le
  have hNN : (G.refineH J hJ).NoNeutral := fun L pp q h => (hcw L pp q h).ne
  exact G.refineH_condA'' J hJ (ca_gen _ _ (G.refineH_det J hJ) hNE hNN).1

end PMapH

end Collatz.Buchi.R3.H1h
