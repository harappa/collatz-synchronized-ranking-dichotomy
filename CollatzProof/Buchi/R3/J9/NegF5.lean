import CollatzProof.Buchi.R3.J9.Drop_trans
import CollatzProof.Buchi.R3.J9.Drop_F5incomp
import CollatzProof.Buchi.R3.J9.Drop_lexwf
import CollatzProof.Buchi.R3.J9.Drop_pow2
import CollatzProof.Buchi.R3.J9.Drop_r6g
import CollatzProof.Buchi.R3.J9.Opt5

/-!
# A supplement to `J9`: the form of F5 with only transitivity dropped (`J9.F5_noTrans_stmt`) is false without assuming the conjecture

`J9.F5_noTrans_stmt` (the components are automatic in base `k`, satisfy transitivity of incomparability and are well-founded; transitivity is not assumed)
is refuted in base 2 with two components. The tool is the order `≺_f` (`H2.precF`: automatic, well-founded, descending at every step along `f`).
`f` agrees with `T` on even numbers and on `3 mod 4`, and differs only on `1 mod 4`.

* Component 0: `R0 y x :⟺ ¬ Ea y x ∧ Lo y x`. `Lo` is the strict total order obtained by putting 0 below `precF` (well-founded).
  `Ea` is the equivalence relation joining the pairs `{n, T n}` (`n ≡ 1 mod 4`) (each number lies in at most one pair, so the classes have size at most 2).
  Incomparable ⟺ `Ea` (an equivalence relation), so transitivity of incomparability holds. It is not transitive.
* Component 1: `R1 y x :⟺ y` is even and `x` is odd (a strict weak order of height 1).
* In the lexicographic product `T n ≺ n` (`n > 2`): for `n ≢ 1 (mod 4)` by component 0 (`f n = T n` and the descent property of `H2.precF`);
  for `n ≡ 1 (mod 4)` the two are incomparable in component 0 (`Ea`), and component 1 applies (`T n` is even, `n` is odd).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.J9.NegF5

open Collatz.Buchi Collatz.Buchi.R3

/-- The equivalence relation joining the pairs `{n, (3n+1)/2}` (`n ≡ 1 mod 4`). -/
def Ea (y x : ℕ) : Prop :=
  y = x ∨ (x % 4 = 1 ∧ 2 * y = 3 * x + 1) ∨ (y % 4 = 1 ∧ 2 * x = 3 * y + 1)

/-- The order with 0 put below `precF`. -/
def Lo (y x : ℕ) : Prop := (y = 0 ∧ x ≠ 0) ∨ H2.precF y x

def R0 (y x : ℕ) : Prop := ¬ Ea y x ∧ Lo y x

def R1 (y x : ℕ) : Prop := y % 2 = 0 ∧ x % 2 = 1

def Rs : Fin 2 → ℕ → ℕ → Prop := ![R0, R1]

lemma Rs_zero : Rs 0 = R0 := rfl
lemma Rs_one : Rs 1 = R1 := rfl

/-! ## Automaticity (base 2) -/

lemma rec_Ea : F34.l4_Rec 2 Ea := by
  have h1 : F34.l4_Rec 2 (fun y x => y = x) :=
    F34.l4_rec_congr (fun y x => by constructor <;> intro h <;> omega) (F34.l4_rec_lin le_rfl 1 1 0 0)
  have h2 : F34.l4_Rec 2 (fun y x => x % 4 = 1 ∧ 2 * y = 3 * x + 1) :=
    F34.l4_rec_and (F34.l4_rec_mod le_rfl (by norm_num) 1 (by norm_num))
      (F34.l4_rec_congr (fun y x => by constructor <;> intro h <;> omega) (F34.l4_rec_lin le_rfl 2 3 0 1))
  have h3 : F34.l4_Rec 2 (fun y x => y % 4 = 1 ∧ 2 * x = 3 * y + 1) :=
    F34.l4_rec_and (H2.l4_rec_swap (F34.l4_rec_mod le_rfl (by norm_num) 1 (by norm_num)))
      (F34.l4_rec_congr (fun y x => by constructor <;> intro h <;> omega) (F34.l4_rec_lin le_rfl 3 2 1 0))
  exact F34.l4_rec_or h1 (F34.l4_rec_or h2 h3)

lemma rec_Lo : F34.l4_Rec 2 Lo := by
  have hy : F34.l4_Rec 2 (fun y _ => y = 0) := H2.l4_rec_swap (F34.l4_rec_xeq le_rfl 0)
  have hx : F34.l4_Rec 2 (fun _ x => x ≠ 0) := F34.l4_rec_not (F34.l4_rec_xeq le_rfl 0)
  exact F34.l4_rec_or (F34.l4_rec_and hy hx) H2.prop71aAuto

lemma rec_R0 : F34.l4_Rec 2 R0 := F34.l4_rec_and (F34.l4_rec_not rec_Ea) rec_Lo

lemma rec_R1 : F34.l4_Rec 2 R1 :=
  F34.l4_rec_and (H2.l4_rec_swap (F34.l4_rec_mod le_rfl (by norm_num) 0 (by norm_num)))
    (F34.l4_rec_mod le_rfl (by norm_num) 1 (by norm_num))

/-! ## Well-foundedness -/

lemma acc_zero : Acc Lo 0 :=
  Acc.intro 0 (fun y h => by
    rcases h with ⟨-, h0⟩ | hp
    · exact absurd rfl h0
    · exact absurd hp.2.1 (by omega))

lemma Lo_wf : WellFounded Lo :=
  ⟨fun a => H2.prop71aWF.induction a (C := fun x => Acc Lo x) (fun x ih =>
    Acc.intro x (fun y hy => by
      rcases hy with ⟨hy0, -⟩ | hp
      · rw [hy0]; exact acc_zero
      · exact ih y hp))⟩

lemma R0_wf : WellFounded R0 := Subrelation.wf (fun h => h.2) Lo_wf

lemma R1_wf : WellFounded R1 :=
  ⟨fun a => Acc.intro a (fun b hb => Acc.intro b (fun c hc => absurd hb.1 (by have := hc.2; omega)))⟩

/-! ## Transitivity of incomparability -/

lemma Ea_refl (x : ℕ) : Ea x x := Or.inl rfl

lemma Ea_symm {x y : ℕ} (h : Ea x y) : Ea y x := by
  unfold Ea at *; omega

lemma Ea_trans {x y z : ℕ} (h1 : Ea x y) (h2 : Ea y z) : Ea x z := by
  unfold Ea at *; omega

lemma Lo_total {x y : ℕ} (h : x ≠ y) : Lo x y ∨ Lo y x := by
  unfold Lo H2.precF
  rcases Nat.lt_trichotomy (H2.tau x) (H2.tau y) with ht | ht | ht <;> omega

lemma R0_incomp {x y : ℕ} (h1 : ¬ R0 x y) (h2 : ¬ R0 y x) : Ea x y := by
  by_contra hE
  have hne : x ≠ y := fun hxy => hE (hxy ▸ Ea_refl x)
  rcases Lo_total hne with hl | hl
  · exact h1 ⟨hE, hl⟩
  · exact h2 ⟨fun h => hE (Ea_symm h), hl⟩

lemma R0_incompTrans : J9.IncompTrans R0 := by
  intro x y z h1 h2 h3 h4
  have hxz : Ea x z := Ea_trans (R0_incomp h1 h2) (R0_incomp h3 h4)
  exact ⟨fun h => h.1 hxz, fun h => h.1 (Ea_symm hxz)⟩

lemma R1_incompTrans : J9.IncompTrans R1 := by
  intro x y z h1 h2 h3 h4
  unfold R1 at *
  omega

/-! ## Descent -/

lemma T_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T; split_ifs <;> omega

lemma T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

lemma fMap_eq_T {n : ℕ} (h : n % 4 ≠ 1) : H2.fMap n = T n := by
  unfold H2.fMap T; split_ifs <;> omega

theorem lex_desc (n : ℕ) (hn : 2 < n) : H2.lexProd Rs (T n) n := by
  by_cases h1 : n % 4 = 1
  · have hT : T n = (3 * n + 1) / 2 := T_odd (by omega)
    refine ⟨1, ?_, ?_⟩
    · rw [Rs_one]; unfold R1; rw [hT]; omega
    · intro j hj
      fin_cases j
      · show ¬ R0 (T n) n ∧ ¬ R0 n (T n)
        refine ⟨fun h => h.1 ?_, fun h => h.1 ?_⟩
        · unfold Ea; rw [hT]; omega
        · unfold Ea; rw [hT]; omega
      · exact absurd hj (by decide)
  · refine ⟨0, ?_, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
    rw [Rs_zero]
    refine ⟨?_, Or.inr ?_⟩
    · unfold Ea
      rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · rw [T_even he]; omega
      · rw [T_odd ho]; omega
    · have := H2.prop71b n (by omega)
      rwa [fMap_eq_T h1] at this

/-! ## Main theorem -/

/-- **The form of F5 with only transitivity dropped is false** (without assuming the conjecture; base 2, two components). -/
theorem not_F5_noTrans : ¬ J9.F5_noTrans_stmt := by
  intro h
  refine h 2 2 le_rfl Rs ?_ ?_ ?_ lex_desc
  · intro i; fin_cases i
    · exact rec_R0
    · exact rec_R1
  · intro i; fin_cases i
    · exact R0_incompTrans
    · exact R1_incompTrans
  · intro i; fin_cases i
    · exact R0_wf
    · exact R1_wf

/-- Check: component 0 is not transitive (if it were, the two components would be strict weak orders, contradicting `H2.F5`). -/
theorem R0_not_trans : ¬ ∀ x y z, R0 x y → R0 y z → R0 x z := by
  intro htr
  have hR1tr : ∀ x y z, R1 x y → R1 y z → R1 x z := by
    intro x y z h1 h2; unfold R1 at *; omega
  refine H2.F5 2 2 le_rfl Rs ?_ ?_ ?_ lex_desc
  · intro i; fin_cases i
    · exact rec_R0
    · exact rec_R1
  · intro i; fin_cases i
    · exact ⟨htr, R0_incompTrans⟩
    · exact ⟨hR1tr, R1_incompTrans⟩
  · intro i; fin_cases i
    · exact R0_wf
    · exact R1_wf

end Collatz.Buchi.R3.J9.NegF5
