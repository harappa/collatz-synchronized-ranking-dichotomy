import CollatzProof.Buchi.R3.Paper2

/-!
# A supplement to `J9` (b): without transitivity the lexicographic product can fail to be well-founded

The route of the proof of F5 (the lexicographic product lemma: if the components are strict weak orders and well-founded, the lexicographic product is transitive and well-founded, and
then theorem A) cannot be used when transitivity of the components is dropped. Keeping transitivity of incomparability and well-foundedness, we give an example
where the lexicographic product of two components is not well-founded (automaticity is not considered).

* Component 0: `L0 y x :⟺ cl y ≠ cl x ∧ rk y < rk x` (`cl x = ⌊x/2⌋ mod 2`; `rk` is the identity on even numbers and `+2` on odd numbers).
  `rk` is injective, so incomparable ⟺ equal `cl` (an equivalence relation). It is not transitive.
* Component 1: `L1 y x :⟺ y` is odd and `x` is even (a strict weak order of height 1).
* In the lexicographic product `n + 1 ≺ n` (for every `n`). Hence it is not well-founded.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.J9

open Collatz.Buchi Collatz.Buchi.R3

/-- Transitivity of incomparability. -/
def IncompTrans (R : ℕ → ℕ → Prop) : Prop :=
  ∀ x y z, ¬ R x y → ¬ R y x → ¬ R y z → ¬ R z y → ¬ R x z ∧ ¬ R z x

def rk (x : ℕ) : ℕ := if x % 2 = 0 then x else x + 2

def cl (x : ℕ) : ℕ := (x / 2) % 2

def L0 (y x : ℕ) : Prop := cl y ≠ cl x ∧ rk y < rk x

def L1 (y x : ℕ) : Prop := y % 2 = 1 ∧ x % 2 = 0

def LR : Fin 2 → ℕ → ℕ → Prop := ![L0, L1]

lemma rk_inj {x y : ℕ} (h : rk x = rk y) : x = y := by
  unfold rk at h
  split_ifs at h <;> omega

lemma L0_wf : WellFounded L0 :=
  Subrelation.wf (fun h => h.2) (measure rk).wf

lemma L1_wf : WellFounded L1 :=
  Subrelation.wf (q := L1) (r := InvImage (· < ·) (fun x => if x % 2 = 0 then 1 else 0))
    (fun {y x} h => by
      obtain ⟨hy, hx⟩ := h
      show (if y % 2 = 0 then 1 else 0) < (if x % 2 = 0 then 1 else 0)
      rw [if_neg (by omega), if_pos hx]; omega)
    (measure (fun x => if x % 2 = 0 then 1 else 0)).wf

lemma L0_incomp {x y : ℕ} (h1 : ¬ L0 x y) (h2 : ¬ L0 y x) : cl x = cl y := by
  by_contra hc
  rcases Nat.lt_trichotomy (rk x) (rk y) with h | h | h
  · exact h1 ⟨hc, h⟩
  · exact hc (by rw [rk_inj h])
  · exact h2 ⟨fun e => hc e.symm, h⟩

lemma L0_incompTrans : IncompTrans L0 := by
  intro x y z h1 h2 h3 h4
  have e1 := L0_incomp h1 h2
  have e2 := L0_incomp h3 h4
  exact ⟨fun h => h.1 (e1.trans e2), fun h => h.1 (e1.trans e2).symm⟩

lemma L1_incompTrans : IncompTrans L1 := by
  intro x y z h1 h2 h3 h4
  simp only [L1, not_and] at *
  constructor <;> intro h <;> omega

lemma L0_not_trans : ¬ ∀ x y z, L0 x y → L0 y z → L0 x z := by
  intro h
  -- `0 ≺ 2 ≺ 1` (`cl 0 = 0`, `cl 2 = 1`, `cl 1 = 0`; `rk 0 = 0 < rk 2 = 2 < rk 1 = 3`), but `cl 0 = cl 1`
  have := h 0 2 1 (by simp [L0, cl, rk]) (by simp [L0, cl, rk])
  exact this.1 (by simp [cl])

lemma LR_zero : LR 0 = L0 := rfl
lemma LR_one : LR 1 = L1 := rfl

/-- In the lexicographic product, `n + 1 ≺ n` (for every `n`). -/
theorem lex_succ (n : ℕ) : H2.lexProd LR (n + 1) n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · -- Even `n = 2j`: `cl` is the same, and component 1 descends
    have hc : cl (n + 1) = cl n := by unfold cl; omega
    refine ⟨1, ?_, ?_⟩
    · rw [LR_one]; exact ⟨by omega, h⟩
    · intro j hj
      have : j = 0 := by
        rcases j with ⟨j, hj'⟩
        simp only [Fin.lt_def, Fin.val_one] at hj
        ext; simp; omega
      subst this
      rw [LR_zero]
      exact ⟨fun h' => h'.1 hc, fun h' => h'.1 hc.symm⟩
  · -- Odd `n = 2j + 1`: `cl` changes, and `rk (n+1) = n + 1 < n + 2 = rk n`
    refine ⟨0, ?_, ?_⟩
    · rw [LR_zero]
      refine ⟨?_, ?_⟩
      · unfold cl; omega
      · unfold rk; rw [if_pos (by omega), if_neg (by omega)]; omega
    · intro j hj
      exact absurd hj (by simp)

theorem lex_not_wf : ¬ WellFounded (H2.lexProd LR) := by
  intro hwf
  obtain ⟨a, -, ha⟩ := hwf.has_min Set.univ ⟨0, Set.mem_univ _⟩
  exact ha (a + 1) (Set.mem_univ _) (lex_succ a)

/-- Even if the components satisfy transitivity of incomparability and well-foundedness, the lexicographic product need not be well-founded (two components).
**This refutes a form that does not assume automaticity of the components either**, so by itself it is no evidence that "the lexicographic product lemma (components automatic) fails
without transitivity". The refutation of the form that keeps automaticity is
`J9.NegLex.not_lexPreWF_noTrans` (the components `L0`, `L1` are automatic in base 2: `J9.NegLex.rec_L0`, `rec_L1`). -/
theorem lexPre_noTrans_fails :
    ¬ ∀ R : Fin 2 → ℕ → ℕ → Prop, (∀ i, IncompTrans (R i)) → (∀ i, WellFounded (R i)) →
      WellFounded (H2.lexProd R) := by
  intro h
  refine lex_not_wf (h LR ?_ ?_)
  · intro i; fin_cases i
    · exact L0_incompTrans
    · exact L1_incompTrans
  · intro i; fin_cases i
    · exact L0_wf
    · exact L1_wf

end Collatz.Buchi.R3.J9

#print axioms Collatz.Buchi.R3.J9.lexPre_noTrans_fails
#print axioms Collatz.Buchi.R3.J9.L0_not_trans
