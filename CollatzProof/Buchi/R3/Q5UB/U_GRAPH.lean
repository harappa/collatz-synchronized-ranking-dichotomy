import CollatzProof.Buchi.R3.Q5UB.Defs

/-!
# Implementation of the module `U_GRAPH` of `R3/Q5UB`

Declarations:

* `cyc_of_edge_comp`: from an edge $s \to t$ inside a component ($t$ in the same component as $s$), a closed walk through $s$
  ($s \to t \to \dots \to s$, of length $\ge 1$).
* `lev_order`: $\prec_{\mathrm{lev}}$ is the same relation as the order of `OrdData` of `R3/Q5ORD` (with `isExp` the constant `false` and `a` the
  constant 1, so $\kappa(x) = x$). Hence `rel_rec` (base 2, least-significant-digit alignment) and `rel_order` (irreflexive, transitive, trichotomous, well-founded) transfer.
  `LevAdm` is not imposed on the numbering `lev`.
* `levAdm_exists`: the numbering of `exists_level` of `R3/Q5ORD` is `LevAdm` as it is.

The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.Q5UB.UGRAPH`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

namespace UGRAPH

/-- Turn reachability (`ReflTransGen`) into a walk with vertices indexed by `ℕ`. -/
lemma walk_of_reach {M : ℕ} (g : FMap M) {a b : Fin M} (h : Reach g a b) :
    ∃ (L : ℕ) (q : ℕ → Fin M), q 0 = a ∧ q L = b ∧ g.Walk L q := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => b, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @head a c hac _ ih =>
    obtain ⟨L, q, hq0, hqL, hw⟩ := ih
    refine ⟨L + 1, fun i => Nat.casesOn (motive := fun _ => Fin M) i a (fun j => q j), rfl, hqL, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [hq0] using hac
    | succ j => exact hw j (by omega)

/-- The data of the order of `R3/Q5ORD` with the numbering `lev` extended to `ℕ` ($\kappa(x) = x$). -/
def levData (m : ℕ) (lev : Fin (2 ^ m) → ℕ) : OrdData :=
  ⟨2 ^ m, fun r => if h : r < 2 ^ m then lev ⟨r, h⟩ else 0, fun _ => false, fun _ => 1, 0, fun _ => 0⟩

lemma levData_lv (m : ℕ) (g : FMap (2 ^ m)) (lev : Fin (2 ^ m) → ℕ) (x : ℕ) :
    (levData m lev).lv (x % (levData m lev).M) = lev (g.cls x) := by
  have h : x % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  show (if h : x % 2 ^ m < 2 ^ m then lev ⟨x % 2 ^ m, h⟩ else 0) = lev (g.cls x)
  split_ifs
  rfl

/-- $\prec_{\mathrm{lev}}$ is the order of `levData` itself. -/
lemma levRel_eq (m : ℕ) (g : FMap (2 ^ m)) (lev : Fin (2 ^ m) → ℕ) :
    levRel g lev = (levData m lev).rel := by
  funext y x
  apply propext
  have hk : ∀ w : ℕ, (levData m lev).kappa w = ((w : ℕ) : ℕ∞) := by
    intro w
    simp [OrdData.kappa, levData]
  simp only [levRel, OrdData.rel, OrdData.key, Prod.Lex.toLex_lt_toLex, hk, levData_lv m g lev,
    Nat.cast_lt, Nat.cast_inj]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩
  · rintro (h | ⟨h1, h2 | ⟨h3, h4⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd h4 (by omega)

end UGRAPH

open UGRAPH

/-- If there is an edge inside a component, the component contains a cycle. -/
theorem cyc_of_edge_comp {M : ℕ} (g : FMap M) {s t : Fin M} (he : g.Edge s t)
    (hst : SameComp g s t) : CycComp g s := by
  obtain ⟨L, q, hq0, hqL, hw⟩ := walk_of_reach g hst.2
  refine ⟨L + 1, fun i => Nat.casesOn (motive := fun _ => Fin M) i s (fun j => q j),
    ⟨by omega, hqL, ?_⟩, ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩⟩
  intro i hi
  cases i with
  | zero => simpa [hq0] using he
  | succ j => exact hw j (by omega)

theorem lev_order : lev_order_stmt := by
  intro m g lev
  rw [levRel_eq m g lev]
  have hM : 1 ≤ (levData m lev).M := Nat.one_le_two_pow
  obtain ⟨h1, h2, h3, h4⟩ := rel_order (levData m lev)
  exact ⟨rel_rec (levData m lev) hM (fun _ _ _ _ _ => rfl), h1, h2, h3, h4⟩

theorem levAdm_exists : levAdm_exists_stmt := by
  intro M g
  obtain ⟨lv, hcomp, hedge⟩ := exists_level g
  exact ⟨lv, hedge, fun s t _ h => (hcomp s t).mpr h.symm⟩

end Collatz.Buchi.R3.Q5UB
