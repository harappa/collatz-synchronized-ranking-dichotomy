/-
An implementation of module `U_FIN`.
-/
import CollatzProof.Buchi.R3.Z01b.Statements
import CollatzProof.Buchi.R3.Z01b.U_REG
import CollatzProof.Buchi.R3.Z01b.U_FREG
import CollatzProof.Buchi.R3.F34.Order
import CollatzProof.Buchi.R3.H3.U_AUT
import CollatzProof.Buchi.AutoWFWindow

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-! `U_FIN` -/

namespace UFIN

lemma dm_irrefl' {α : Type u} [Preorder α] (N : Multiset α) : ¬ Multiset.IsDershowitzMannaLT N N := by
  classical
  rintro ⟨X, Y, Z, hZ, h1, h2, h⟩
  have hYZ : Y = Z := (add_right_inj X).mp (h1.symm.trans h2)
  subst hYZ
  have hZ0 : Y ≠ 0 := by simpa using hZ
  have hne : (Y.toFinset).Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hZ0
    exact ⟨a, by simpa using ha⟩
  obtain ⟨x, hxs, hmax⟩ := (Y.toFinset).exists_maximal hne
  have hx : x ∈ Y := by simpa using hxs
  obtain ⟨z, hz, hxz⟩ := h x hx
  exact (lt_iff_le_not_ge.mp hxz).2 (hmax (by simpa using hz) hxz.le)

lemma rec_const (k : ℕ) (p : Prop) : R3.F34.l4_Rec k (fun _ _ => p) := by
  classical
  by_cases hp : p
  · exact R3.F34.l4_rec_congr (fun _ _ => by simp [hp]) (R3.H3.UAUT.rec_true k)
  · exact R3.F34.l4_rec_congr (fun _ _ => by simp [hp]) (R3.F34.l4_rec_false k)

end UFIN

open UFIN in
theorem lexRel_rec {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    [Preorder (RunVal Γ)] (hR : RunsBounded M) (hB : AllBdd M) (R0 : ℕ → ℕ → Prop)
    (h0 : R3.F34.l4_Rec 2 R0) : R3.F34.l4_Rec 2 (lexRel M R0) := by
  classical
  set L : List (Multiset (RunVal Γ)) := ((range_F_finite M hR hB).toFinset).toList with hL
  set φ : ℕ → Multiset (RunVal Γ) := fun i => L.getD i 0 with hφ
  have hmem : ∀ n, ∃ i, i < L.length ∧ φ i = F M false n := by
    intro n
    have h1 : F M false n ∈ L := by
      rw [hL, Finset.mem_toList, Set.Finite.mem_toFinset]; exact ⟨n, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h1
    exact ⟨i, hi, by rw [hφ]; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]⟩
  have hfib : ∀ ψ, ∃ (σ : Type) (_ : Fintype σ) (D : DFA Bool σ),
      ∀ x, F M false x = ψ ↔ Nat.bits x ∈ D.accepts := fiber_dfa M hR hB
  have hleft : ∀ ψ, R3.F34.l4_Rec 2 (fun y _ => F M false y = ψ) := by
    intro ψ
    obtain ⟨σ, hσ, D, hD⟩ := hfib ψ
    exact rec_bits_left D _ hD
  have hright : ∀ ψ, R3.F34.l4_Rec 2 (fun _ x => F M false x = ψ) := by
    intro ψ
    obtain ⟨σ, hσ, D, hD⟩ := hfib ψ
    exact rec_bits_right D _ hD
  set P : ℕ → ℕ → ℕ → ℕ → Prop := fun i j y x =>
    (F M false y = φ i ∧ F M false x = φ j) ∧
      (Multiset.IsDershowitzMannaLT (φ i) (φ j) ∨ (φ i = φ j ∧ R0 y x)) with hP
  have hPrec : ∀ i j, R3.F34.l4_Rec 2 (P i j) := by
    intro i j
    refine R3.F34.l4_rec_and (R3.F34.l4_rec_and (hleft _) (hright _)) ?_
    exact R3.F34.l4_rec_or (rec_const 2 _)
      (R3.F34.l4_rec_and (rec_const 2 _) h0)
  have hbig : R3.F34.l4_Rec 2 (fun y x => ∃ i, i < L.length ∧ ∃ j, j < L.length ∧ P i j y x) :=
    R3.F34.l4_rec_bigor (fun i y x => ∃ j, j < L.length ∧ P i j y x) L.length
      (fun i _ => R3.F34.l4_rec_bigor (P i) L.length (fun j _ => hPrec i j))
  refine R3.F34.l4_rec_congr (fun y x => ?_) hbig
  constructor
  · rintro ⟨i, -, j, -, ⟨hy, hx⟩, h | ⟨heq, h⟩⟩
    · left; rw [hy, hx]; exact h
    · right; exact ⟨by rw [hy, hx, heq], h⟩
  · intro h
    obtain ⟨i, hi, hyi⟩ := hmem y
    obtain ⟨j, hj, hxj⟩ := hmem x
    refine ⟨i, hi, j, hj, ⟨hyi.symm, hxj.symm⟩, ?_⟩
    rcases h with h | ⟨heq, h⟩
    · left; rw [hyi, hxj]; exact h
    · right; exact ⟨by rw [hyi, hxj, heq], h⟩

theorem lexRel_trans {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ) [Preorder (RunVal Γ)]
    (R0 : ℕ → ℕ → Prop) (h0 : Trans' R0) : Trans' (lexRel M R0) := by
  intro a b c hab hbc
  rcases hab with hab | ⟨eab, hab⟩ <;> rcases hbc with hbc | ⟨ebc, hbc⟩
  · exact Or.inl (hab.trans hbc)
  · left; rw [← ebc]; exact hab
  · left; rw [eab]; exact hbc
  · exact Or.inr ⟨eab.trans ebc, h0 a b c hab hbc⟩

open UFIN in
theorem lexRel_wf {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ) [Preorder (RunVal Γ)]
    (hfin : (Set.range (F M false)).Finite) (R0 : ℕ → ℕ → Prop) (h0 : WellFounded R0) :
    WellFounded (lexRel M R0) := by
  classical
  have : Finite (Set.range (F M false)) := hfin.to_subtype
  let r : Set.range (F M false) → Set.range (F M false) → Prop :=
    fun a b => Multiset.IsDershowitzMannaLT a.1 b.1
  have : IsTrans _ r := ⟨fun a b c hab hbc => hab.trans hbc⟩
  have : Std.Irrefl r := ⟨fun a h => dm_irrefl' a.1 h⟩
  have hr : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  have hlex : WellFounded (Prod.Lex r R0) := WellFounded.prod_lex hr h0
  let f : ℕ → Set.range (F M false) × ℕ := fun n => (⟨F M false n, n, rfl⟩, n)
  refine Subrelation.wf (fun {a b} h => ?_) (InvImage.wf f hlex)
  show Prod.Lex r R0 (f a) (f b)
  rcases h with h | ⟨heq, h⟩
  · exact Prod.Lex.left _ _ h
  · have hf : (f a).1 = (f b).1 := Subtype.ext heq
    rw [Prod.lex_def]
    exact Or.inr ⟨hf, h⟩

theorem fin : fin_stmt.{u, v} := by
  intro Q Γ _ _ M _ hR hB τ _ N R0 hN htr hwf X0 hD
  obtain ⟨σ, hσ, N', hN'⟩ := lexRel_rec M hR hB R0 (R3.H3.UAUT.rec_of_dfa hN)
  exact AutoWFWindow.autoWF_X0_all (by norm_num) hN' (lexRel_trans M R0 htr)
    (lexRel_wf M (range_F_finite M hR hB) R0 hwf) (X0 + 1) (fun n hn => hD n (by omega))

end Collatz.Buchi.R3.Z01b
