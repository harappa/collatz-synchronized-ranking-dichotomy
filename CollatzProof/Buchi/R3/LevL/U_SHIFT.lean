/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_SHIFT`.
Proves the lemma of module `U_SHIFT` (if $y \in G_\alpha$, then $\mathrm{rk}(y) = \alpha + \mathrm{rk}_{G_\alpha}(y)$; transitivity is
not used), without `sorry`. Written proof: the lemma of module `U_SHIFT`.
The proof: the upper bound by a rank function
($\alpha + \mathrm{rk}_{G_\alpha}$ on $G_\alpha$, $\mathrm{rk}$ outside), the lower bound by the rank function on $G_\alpha$,
$\mathrm{rk} - \alpha$. The rank lemmas use only the declarations of the module `U_RANK`. There are no auxiliary lemmas.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

theorem rk_shift {Y : Type} (R : Y → Y → Prop) (hwf : WellFounded R) (α : Ordinal.{0}) (y : Y)
    (hy : α ≤ rk R hwf y) : rk R hwf y = α + rkOn R hwf {z | α ≤ rk R hwf z} ⟨y, hy⟩ := by
  classical
  set S : Set Y := {z | α ≤ rk R hwf z} with hS
  apply le_antisymm
  · -- Upper bound: ρ(x) := α + rk_S(x) on S, rk(x) outside
    let ρ : Y → Ordinal.{0} := fun x => if h : α ≤ rk R hwf x then α + rkOn R hwf S ⟨x, h⟩ else rk R hwf x
    have hρ : ∀ a b, R a b → ρ a < ρ b := by
      intro a b hab
      have hlt := rk_lt_of_rel R hwf hab
      by_cases hb : α ≤ rk R hwf b
      · by_cases ha : α ≤ rk R hwf a
        · simp only [ρ, ha, hb, ↓reduceDIte]
          have : rkOn R hwf S ⟨a, ha⟩ < rkOn R hwf S ⟨b, hb⟩ :=
            rk_lt_of_rel (restr R S) (InvImage.wf Subtype.val hwf) (show R a b from hab)
          exact (add_lt_add_iff_left α).2 this
        · simp only [ρ, ha, hb, ↓reduceDIte]
          exact lt_of_lt_of_le (not_le.1 ha) le_self_add
      · have ha : ¬ α ≤ rk R hwf a := fun ha => hb (ha.trans hlt.le)
        simp only [ρ, ha, hb, ↓reduceDIte]
        exact hlt
    have := rk_le_of_strictMono R hwf ρ hρ y
    simpa [ρ, hy] using this
  · -- Lower bound: rk_S(z) ≤ rk(z) - α on S
    have h := rk_le_of_strictMono (restr R S) (InvImage.wf Subtype.val hwf)
      (fun z : S => rk R hwf z.1 - α) (fun a b hab => by
        have hlt : rk R hwf a.1 < rk R hwf b.1 := rk_lt_of_rel R hwf hab
        have ha : α ≤ rk R hwf a.1 := a.2
        have hb : α ≤ rk R hwf b.1 := b.2
        have h1 : α + (rk R hwf a.1 - α) < α + (rk R hwf b.1 - α) := by
          rw [Ordinal.add_sub_cancel_of_le ha, Ordinal.add_sub_cancel_of_le hb]; exact hlt
        exact (add_lt_add_iff_left α).1 h1) ⟨y, hy⟩
    calc α + rkOn R hwf S ⟨y, hy⟩ ≤ α + (rk R hwf y - α) := add_le_add_right h α
      _ = rk R hwf y := Ordinal.add_sub_cancel_of_le hy

end Collatz.Buchi.R3.LevL
