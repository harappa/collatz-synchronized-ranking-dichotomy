/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_LEV0`.
Proves three lemmas (pieces of the same class have the same height / the decomposition of $\downarrow u$ into pieces / there are
finitely many short elements), without `sorry`. Written proof: the lemma of this module.
The isomorphism $vw \mapsto v'w$ comes from the concatenation lemma of
`convL` (for $\lvert v\rvert = \lvert u\rvert$, `convL f (v ++ w) (u ++ z) = convL f v u ++ convL f w z`)
and `DFA.evalFrom_of_append`. The equality of heights is `rk_iso` of the module `U_RANK`. The auxiliary lemmas are in the namespace `ULEV0`.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import Mathlib.Data.Set.Finite.List

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace ULEV0

theorem zipPad_append {X : Type} : ∀ (a c b d : List X), a.length = c.length →
    zipPad (a ++ b) (c ++ d) = zipPad a c ++ zipPad b d
  | [], [], b, d, _ => by simp [zipPad]
  | x :: a, y :: c, b, d, h => by
    simp only [List.cons_append, zipPad]
    rw [zipPad_append a c b d (by simpa using h)]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem convL_append {X Γ : Type} (f : Option X × Option X → Γ) (a c b d : List X) (h : a.length = c.length) :
    convL f (a ++ b) (c ++ d) = convL f a c ++ convL f b d := by
  simp [convL, zipPad_append a c b d h]

theorem ht_eq_of_equiv {X Y : Type} (R : X → X → Prop) (S : Y → Y → Prop) (hR : WellFounded R)
    (hS : WellFounded S) (e : X ≃ Y) (he : ∀ a b, R a b ↔ S (e a) (e b)) : ht R hR = ht S hS := by
  apply le_antisymm
  · exact ht_le_of_rk_lt R hR _ fun x => by rw [← rk_iso R S hR hS e he x]; exact rk_lt_ht S hS _
  · refine ht_le_of_rk_lt S hS _ fun y => ?_
    have := rk_iso R S hR hS e he (e.symm y)
    rw [Equiv.apply_symm_apply] at this
    rw [this]; exact rk_lt_ht R hR _

variable {X Γ SD Q : Type} (f : Option X × Option X → Γ) (𝒟 : DFA X SD) (𝒜 : DFA Γ Q)
  (R : List X → List X → Prop)

/-- If the classes agree, replacing the head does not change the three conditions. -/
theorem transfer (hA : AutoStruct f 𝒟 𝒜 R) {u v u' v' : List X} (hu : u ∈ 𝒟.accepts) (hu' : u' ∈ 𝒟.accepts)
    (hv : v.length = u.length) (hv' : v'.length = u'.length)
    (hc : pieceCls f 𝒟 𝒜 u v = pieceCls f 𝒟 𝒜 u' v') :
    (∀ w, v ++ w ∈ 𝒟.accepts → v' ++ w ∈ 𝒟.accepts) ∧
    (∀ w, v ++ w ∈ 𝒟.accepts → v' ++ w ∈ 𝒟.accepts → R (v ++ w) u → R (v' ++ w) u') ∧
    (∀ w z, v ++ w ∈ 𝒟.accepts → v ++ z ∈ 𝒟.accepts → v' ++ w ∈ 𝒟.accepts → v' ++ z ∈ 𝒟.accepts →
      (R (v ++ w) (v ++ z) ↔ R (v' ++ w) (v' ++ z))) := by
  simp only [pieceCls, Prod.mk.injEq] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun w hw => ?_, fun w hw hw' hR => ?_, fun w z hw hz hw' hz' => ?_⟩
  · rw [DFA.mem_accepts] at hw ⊢
    unfold DFA.eval at hw ⊢ h1
    rw [DFA.evalFrom_of_append] at hw ⊢
    rw [← h1]; exact hw
  · have e1 := convL_append f v u w [] hv
    have e2 := convL_append f v' u' w [] hv'
    rw [List.append_nil] at e1 e2
    have hm := (hA.1 _ _ hw hu).2 hR
    apply (hA.1 _ _ hw' hu').1
    rw [DFA.mem_accepts] at hm ⊢
    unfold DFA.eval at hm ⊢ h2
    rw [e1, DFA.evalFrom_of_append] at hm
    rw [e2, DFA.evalFrom_of_append, ← h2]
    exact hm
  · have e1 := convL_append f v v w z rfl
    have e2 := convL_append f v' v' w z rfl
    rw [← hA.1 _ _ hw hz, ← hA.1 _ _ hw' hz', DFA.mem_accepts, DFA.mem_accepts]
    unfold DFA.eval at h3 ⊢
    rw [e1, e2, DFA.evalFrom_of_append, DFA.evalFrom_of_append, h3]

theorem eq_append_drop {v l : List X} (h : v <+: l) : l = v ++ l.drop v.length :=
  (List.prefix_iff_eq_append.1 h).symm

/-- The map replacing the head. -/
noncomputable def pieceMap (hA : AutoStruct f 𝒟 𝒜 R) {u v u' v' : List X} (hu : u ∈ 𝒟.accepts)
    (hu' : u' ∈ 𝒟.accepts) (hv : v.length = u.length) (hv' : v'.length = u'.length)
    (hc : pieceCls f 𝒟 𝒜 u v = pieceCls f 𝒟 𝒜 u' v') (x : piece 𝒟.accepts R u v) :
    piece 𝒟.accepts R u' v' :=
  have hl := eq_append_drop x.2.1
  have hx : v ++ x.1.1.drop v.length ∈ 𝒟.accepts := hl ▸ x.1.2
  have hx' := (transfer f 𝒟 𝒜 R hA hu hu' hv hv' hc).1 _ hx
  ⟨⟨v' ++ x.1.1.drop v.length, hx'⟩, List.prefix_append _ _,
    (transfer f 𝒟 𝒜 R hA hu hu' hv hv' hc).2.1 _ hx hx' (hl ▸ x.2.2)⟩

theorem pieceMap_val (hA : AutoStruct f 𝒟 𝒜 R) {u v u' v' : List X} (hu : u ∈ 𝒟.accepts)
    (hu' : u' ∈ 𝒟.accepts) (hv : v.length = u.length) (hv' : v'.length = u'.length)
    (hc : pieceCls f 𝒟 𝒜 u v = pieceCls f 𝒟 𝒜 u' v') (x : piece 𝒟.accepts R u v) :
    (pieceMap f 𝒟 𝒜 R hA hu hu' hv hv' hc x).1.1 = v' ++ x.1.1.drop v.length := rfl

end ULEV0

open ULEV0

theorem piece_ht_congr {X Γ SD Q : Type} [Fintype X] [Fintype SD] [Fintype Q] (f : Option X × Option X → Γ)
    (𝒟 : DFA X SD) (𝒜 : DFA Γ Q) (R : List X → List X → Prop) (hA : AutoStruct f 𝒟 𝒜 R)
    (hwf : WellFounded (RD 𝒟.accepts R)) (u v u' v' : List X) (hu : u ∈ 𝒟.accepts) (hu' : u' ∈ 𝒟.accepts)
    (hv : v.length = u.length) (hv' : v'.length = u'.length)
    (hc : pieceCls f 𝒟 𝒜 u v = pieceCls f 𝒟 𝒜 u' v') :
    htOn (RD 𝒟.accepts R) hwf (piece 𝒟.accepts R u v) = htOn (RD 𝒟.accepts R) hwf (piece 𝒟.accepts R u' v') := by
  let φ := pieceMap f 𝒟 𝒜 R hA hu hu' hv hv' hc
  let ψ := pieceMap f 𝒟 𝒜 R hA hu' hu hv' hv hc.symm
  have hφψ : ∀ x, ψ (φ x) = x := by
    intro x
    apply Subtype.ext; apply Subtype.ext
    show v ++ (v' ++ x.1.1.drop v.length).drop v'.length = x.1.1
    rw [List.drop_left]; exact (eq_append_drop x.2.1).symm
  have hψφ : ∀ x, φ (ψ x) = x := by
    intro x
    apply Subtype.ext; apply Subtype.ext
    show v' ++ (v ++ x.1.1.drop v'.length).drop v.length = x.1.1
    rw [List.drop_left]; exact (eq_append_drop x.2.1).symm
  let e : piece 𝒟.accepts R u v ≃ piece 𝒟.accepts R u' v' := ⟨φ, ψ, hφψ, hψφ⟩
  have he : ∀ a b, restr (RD 𝒟.accepts R) (piece 𝒟.accepts R u v) a b ↔
      restr (RD 𝒟.accepts R) (piece 𝒟.accepts R u' v') (e a) (e b) := by
    intro a b
    show R a.1.1 b.1.1 ↔ R (v' ++ a.1.1.drop v.length) (v' ++ b.1.1.drop v.length)
    have ha := eq_append_drop a.2.1
    have hb := eq_append_drop b.2.1
    have ha' : v ++ a.1.1.drop v.length ∈ 𝒟.accepts := ha ▸ a.1.2
    have hb' : v ++ b.1.1.drop v.length ∈ 𝒟.accepts := hb ▸ b.1.2
    have h3 := (transfer f 𝒟 𝒜 R hA hu hu' hv hv' hc).2.2 _ _ ha' hb' (φ a).1.2 (φ b).1.2
    rw [← h3]
    conv_lhs => rw [ha, hb]
  exact ht_eq_of_equiv _ _ _ _ e he

theorem below_subset_pieces {X : Type} [Fintype X] (D : Language X) (R : List X → List X → Prop)
    (u : List X) :
    {x : {x // x ∈ D} | R x.1 u} ⊆
      {x : {x // x ∈ D} | R x.1 u ∧ x.1.length < u.length} ∪
        ⋃ v : {v : List X // v.length = u.length}, piece D R u v.1 := by
  intro x hx
  by_cases hlt : x.1.length < u.length
  · exact Or.inl ⟨hx, hlt⟩
  · right
    refine Set.mem_iUnion.2 ⟨⟨x.1.take u.length, by simp; omega⟩, List.take_prefix _ _, hx⟩

theorem below_short_finite {X : Type} [Fintype X] (D : Language X) (R : List X → List X → Prop) (u : List X) :
    {x : {x // x ∈ D} | R x.1 u ∧ x.1.length < u.length}.Finite := by
  have h := List.finite_length_lt X u.length
  refine (h.preimage (Subtype.val_injective.injOn)).subset ?_
  intro x hx
  exact hx.2

end Collatz.Buchi.R3.LevL
