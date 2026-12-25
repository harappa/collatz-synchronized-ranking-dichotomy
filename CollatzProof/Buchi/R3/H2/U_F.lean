import CollatzProof.Buchi.R3.H2.Defs
import CollatzProof.Buchi.AutoWFEven

/-!
# Implementation of module `U_F`: the lexicographic certificate `F5_stmt` and `H2.lexPre`

Internal lemmas are in `Collatz.Buchi.R3.H2.UF`.
In the proof, the swapping machine
is expressed with `DFA.comap`.

* Automaticity: move the relation of component `i` to an index `s` in `ℕ` (false for `s ≥ m`), write "incomparable for every `j < s`" as
  `¬ bigor ¬`, and the whole as `bigor`. The swap `R x y` pulls the machine back along `Prod.swap`. The hypothesis on the base is not used.
* Transitivity: the two mixing lemmas for strict weak orders (if `x ~ y` and `y < z` then `x < z`, and its mirror), and a trichotomy of indices.
  Irreflexivity is not used.
* Well-foundedness: induction on the number of components. The two-level lexicographic order of the first component `R 0` (a well-founded
  strict weak order) and the lexicographic product of the rest (well-founded by the induction hypothesis) is well-founded: inside an induction
  on `R 0`, induct with the product of the rest over the points incomparable under `R 0`. Irreflexivity is derived from well-foundedness.
* `F5_stmt`: `H2.lexPre` and the Lean form `autoWF_all` of Theorem A (every base $k \ge 2$).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho Collatz.Buchi.R3.F34

universe u

theorem l4_rec_swap {k : ℕ} {R : ℕ → ℕ → Prop} (h : l4_Rec k R) : l4_Rec k (fun y x => R x y) := by
  obtain ⟨σ, hσ, N, hN⟩ := h
  refine ⟨σ, hσ, N.comap Prod.swap, fun y x => ?_⟩
  have h := hN x y
  rw [DFA.mem_accepts] at h
  rw [DFA.mem_accepts, DFA.eval_comap, encPair_swap]
  exact h

namespace UF

/-- A finite conjunction (`¬ bigor ¬`). -/
lemma l4_rec_bigand {k : ℕ} (P : ℕ → ℕ → ℕ → Prop) (n : ℕ) (hP : ∀ s, s < n → l4_Rec k (P s)) :
    l4_Rec k (fun y x => ∀ s, s < n → P s y x) := by
  have h := l4_rec_not (l4_rec_bigor (k := k) (fun s y x => ¬ P s y x) n
    (fun s hs => l4_rec_not (hP s hs)))
  refine l4_rec_congr (fun y x => ?_) h
  simp only [not_exists, not_and, not_not]

/-- Mixing for a strict weak order: if `x ~ y` and `R y z`, then `R x z`. -/
lemma mixL {R : ℕ → ℕ → Prop} (hsw : IsStrictWeak R) (x y z : ℕ) (h1 : ¬ R x y) (h2 : ¬ R y x)
    (h3 : R y z) : R x z := by
  by_contra h4
  by_cases h5 : R z x
  · exact h2 (hsw.1 _ _ _ h3 h5)
  · exact (hsw.2 y x z h2 h1 h4 h5).1 h3

/-- Mixing for a strict weak order: if `R x y` and `y ~ z`, then `R x z`. -/
lemma mixR {R : ℕ → ℕ → Prop} (hsw : IsStrictWeak R) (x y z : ℕ) (h1 : R x y) (h2 : ¬ R y z)
    (h3 : ¬ R z y) : R x z := by
  by_contra h4
  by_cases h5 : R z x
  · exact h3 (hsw.1 _ _ _ h5 h1)
  · exact (hsw.2 x z y h4 h5 h3 h2).1 h1

/-- Two-level lexicographic order: `R0` is a well-founded strict weak order, `S` is well-founded. -/
lemma lex2_wf {R0 S : ℕ → ℕ → Prop} (hsw : IsStrictWeak R0) (h0 : WellFounded R0)
    (hS : WellFounded S) :
    WellFounded (fun y x => R0 y x ∨ ((¬ R0 y x ∧ ¬ R0 x y) ∧ S y x)) := by
  refine ⟨fun x => ?_⟩
  induction x using h0.induction with
  | _ x ihx =>
    have key : ∀ x', ¬ R0 x' x → ¬ R0 x x' →
        Acc (fun y x => R0 y x ∨ ((¬ R0 y x ∧ ¬ R0 x y) ∧ S y x)) x' := by
      intro x'
      induction x' using hS.induction with
      | _ x' ihx' =>
        intro hx1 hx2
        refine ⟨_, fun y hy => ?_⟩
        rcases hy with hy | ⟨⟨hy1, hy2⟩, hy3⟩
        · exact ihx y (mixR hsw y x' x hy hx1 hx2)
        · have := hsw.2 y x' x hy1 hy2 hx1 hx2
          exact ihx' y hy3 this.1 this.2
    have airr : ∀ z, Acc R0 z → ¬ R0 z z := by
      intro z hz
      induction hz with
      | intro z _ ih => exact fun h => ih z h h
    have hirr : ¬ R0 x x := airr x (h0.apply x)
    exact key x hirr hirr

end UF

open UF in
theorem lexProd_rec {k m : ℕ} (R : Fin m → ℕ → ℕ → Prop) (h : ∀ i, l4_Rec k (R i)) :
    l4_Rec k (lexProd R) := by
  classical
  let R' : ℕ → ℕ → ℕ → Prop := fun s y x => if hs : s < m then R ⟨s, hs⟩ y x else False
  have hR' : ∀ s, s < m → l4_Rec k (R' s) := fun s hs =>
    l4_rec_congr (fun y x => by simp [R', hs]) (h ⟨s, hs⟩)
  let P : ℕ → ℕ → ℕ → Prop := fun s y x => R' s y x ∧ ∀ j, j < s → ¬ R' j y x ∧ ¬ R' j x y
  have hP : ∀ s, s < m → l4_Rec k (P s) := by
    intro s hs
    refine l4_rec_and (hR' s hs) (l4_rec_bigand (fun j y x => ¬ R' j y x ∧ ¬ R' j x y) s ?_)
    intro j hj
    exact l4_rec_and (l4_rec_not (hR' j (by omega))) (l4_rec_not (l4_rec_swap (hR' j (by omega))))
  refine l4_rec_congr (fun y x => ?_) (l4_rec_bigor P m hP)
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    refine ⟨⟨s, hs⟩, by simpa [R', hs] using h1, fun j hj => ?_⟩
    have hj' : (j : ℕ) < s := hj
    have := h2 j hj'
    simpa [R', j.isLt] using this
  · rintro ⟨i, h1, h2⟩
    refine ⟨i, i.isLt, by simpa [R', i.isLt] using h1, fun j hj => ?_⟩
    have hjm : j < m := by omega
    have := h2 ⟨j, hjm⟩ hj
    simpa [R', hjm] using this

open UF in
theorem lexProd_trans {m : ℕ} (R : Fin m → ℕ → ℕ → Prop) (h : ∀ i, IsStrictWeak (R i)) :
    ∀ x y z, lexProd R x y → lexProd R y z → lexProd R x z := by
  intro x y z ⟨i, hi, hi'⟩ ⟨i', hj, hj'⟩
  rcases lt_trichotomy i i' with hlt | rfl | hlt
  · refine ⟨i, ?_, fun j hj => ?_⟩
    · exact mixR (h i) x y z hi (hj' i hlt).1 (hj' i hlt).2
    · have a := hi' j hj; have b := hj' j (lt_trans hj hlt)
      exact (h j).2 x y z a.1 a.2 b.1 b.2
  · refine ⟨i, (h i).1 _ _ _ hi hj, fun j hj => ?_⟩
    have a := hi' j hj; have b := hj' j hj
    exact (h j).2 x y z a.1 a.2 b.1 b.2
  · refine ⟨i', ?_, fun j hj => ?_⟩
    · exact mixL (h i') x y z (hi' i' hlt).1 (hi' i' hlt).2 hj
    · have a := hi' j (lt_trans hj hlt); have b := hj' j hj
      exact (h j).2 x y z a.1 a.2 b.1 b.2

namespace UF

lemma lexProd_wf_aux : ∀ (m : ℕ) (R : Fin m → ℕ → ℕ → Prop), (∀ i, IsStrictWeak (R i)) →
    (∀ i, WellFounded (R i)) → WellFounded (lexProd R) := by
  intro m
  induction m with
  | zero =>
    intro R _ _
    exact ⟨fun x => ⟨_, fun y ⟨i, _⟩ => i.elim0⟩⟩
  | succ m ih =>
    intro R hsw hwf
    have hS := ih (fun i => R i.succ) (fun i => hsw _) (fun i => hwf _)
    refine Subrelation.wf (fun {y x} h => ?_) (lex2_wf (hsw 0) (hwf 0) hS)
    obtain ⟨i, hi, hj⟩ := h
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ i' =>
      exact Or.inr ⟨hj 0 (Fin.succ_pos i'),
        ⟨i', hi, fun j hj' => hj j.succ (Fin.succ_lt_succ_iff.mpr hj')⟩⟩

end UF

theorem lexProd_wf {m : ℕ} (R : Fin m → ℕ → ℕ → Prop) (h : ∀ i, IsStrictWeak (R i))
    (hwf : ∀ i, WellFounded (R i)) : WellFounded (lexProd R) :=
  UF.lexProd_wf_aux m R h hwf

theorem lexPre : lexPre_stmt := fun _ _ _ R hR hsw hwf =>
  ⟨lexProd_rec R hR, lexProd_trans R hsw, lexProd_wf R hsw hwf⟩

theorem F5 : F5_stmt := by
  intro k m hk R hR hsw hwf
  obtain ⟨⟨σ, hσ, N, hN⟩, htr, hwf'⟩ := lexPre k m hk R hR hsw hwf
  exact autoWF_all hk hN htr hwf'

end Collatz.Buchi.R3.H2
