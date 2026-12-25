/-
`H7`: the statements of the theorem `thm2sharp`, the corollary `cor2sharp`, the theorem `thm3k` and the corollary `cor3k` for base $2^e$, and the "every base
$k \ge 2$" forms obtained by combining them with the forms of `F12` for bases that are not powers of 2.

Written proof: the proof for base $2^e$, and the proof for bases that are not powers of 2 (the source of `F12`).


**How the statements are made**: the statements of `F12` (`F12.thm2sharp_stmt` and the others) do not depend on the base apart from the base hypothesis
`NotPowTwo k`. So the base hypothesis is factored out as a predicate `P : ℕ → Prop` in `*_base P`, and
* `*_base NotPowTwo` agrees with the statement of `F12` by definition (`*_base_notPowTwo`, `Iff.rfl`),
* the base-$2^e$ statement is `*_base PowTwoBase` (`*_pow2_stmt`),
* the every-base statement is `*_base (fun k => 2 ≤ k)` (`*_all_stmt`).
**Conclusion checked: the every-base form is just the earlier statement with `NotPowTwo k` replaced by `2 ≤ k`**
(nothing else depends on the base). `*_all_iff`: the every-base form ⇔ (the form for bases that are not powers of 2 ∧ the base-$2^e$ form).

This file has no `sorry` and adds no axioms.
-/
import CollatzProof.Buchi.R3.F12.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.H7

open Collatz.Buchi Collatz.Buchi.R3.F12

/-! ## Base predicates -/

/-- Base $k = 2^e$ ($e \ge 1$). -/
def PowTwoBase (k : ℕ) : Prop := ∃ e : ℕ, 1 ≤ e ∧ k = 2 ^ e

lemma PowTwoBase.two_le {k : ℕ} (h : PowTwoBase k) : 2 ≤ k := by
  obtain ⟨e, he, rfl⟩ := h
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he

lemma not_powTwoBase_of_notPowTwo {k : ℕ} (h : NotPowTwo k) : ¬ PowTwoBase k := by
  rintro ⟨e, -, he⟩
  exact h.2 e he

/-- A base $k \ge 2$ is either not a power of 2 or $2^e$ ($e \ge 1$). -/
lemma notPowTwo_or_powTwoBase {k : ℕ} (hk : 2 ≤ k) : NotPowTwo k ∨ PowTwoBase k := by
  by_cases h : ∃ e : ℕ, k = 2 ^ e
  · obtain ⟨e, he⟩ := h
    refine Or.inr ⟨e, ?_, he⟩
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; simp at he; omega
    · exact h0
  · exact Or.inl ⟨hk, fun e he => h ⟨e, he⟩⟩

example : PowTwoBase 2 ∧ PowTwoBase 4 ∧ PowTwoBase 8 ∧ ¬ PowTwoBase 6 :=
  ⟨⟨1, le_rfl, rfl⟩, ⟨2, by norm_num, rfl⟩, ⟨3, by norm_num, rfl⟩,
    not_powTwoBase_of_notPowTwo (notPowTwo_of_prime_dvd (by norm_num) Nat.prime_three (by norm_num)
      (by norm_num))⟩

/-! ## Statements with the base hypothesis factored out (the content is the statement of `F12` with `NotPowTwo k` replaced by `P k`) -/

universe u

/-- The theorem `thm2sharp` (for base $2^e$, see the written proof for that base). Hypotheses as in `thm2sharp_stmt` of `F12` (only the base is `P k`). -/
def thm2sharp_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B K : ℕ, 1 ≤ K → ∃ x, Good B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (T^[j] x) x

/-- The corollary `cor2sharp`. -/
def cor2sharp_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B : ℕ, ¬ ∀ n, B < n → R (T n) n

/-- The theorem `thm3k` (for base $2^e$, see the written proof for that base). -/
def thm3k_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, Eligible B K x t → R (T^[t] x) x) →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, Good B (a i)) ∧ ∀ i j, i < j → R (a j) (a i)

/-- The first half of the corollary `cor3k`. -/
def cor3k_disj_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, Eligible B K x t → R (T^[t] x) x) →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
        ¬ ∀ y x, R y x → ∃ l, W l y x

/-- The second half of the corollary `cor3k` (the form where the union is automatic). -/
def cor3k_auto_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k → ∀ B K : ℕ, 1 ≤ K →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ x t, Eligible B K x t → ∃ l, W l (T^[t] x) x

/-- The second half of the corollary `cor3k` (the form where each $W_l$ is automatic). -/
def cor3k_each_base (P : ℕ → Prop) : Prop :=
  ∀ {k : ℕ}, P k → ∀ B K : ℕ, 1 ≤ K →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {τ : Fin m → Type u} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
        (∀ l, RelRecognizedBy k (W l) (N l)) →
        ¬ ∀ x t, Eligible B K x t → ∃ l, W l (T^[t] x) x

/-- The second half of the corollary `cor3k` (the $M_{\mathrm{full}}$ form, the union automatic). -/
def cor3k_Mfull_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ y x, Mfull y x → ∃ l, W l y x

/-- The second half of the corollary `cor3k` (the $M_{\mathrm{full}}$ form, each $W_l$ automatic). -/
def cor3k_Mfull_each_base (P : ℕ → Prop) : Prop :=
  ∀ {k : ℕ}, P k →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {τ : Fin m → Type u} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
        (∀ l, RelRecognizedBy k (W l) (N l)) →
        ¬ ∀ y x, Mfull y x → ∃ l, W l y x

/-- For comparison: the form of theorem A of the accompanying paper (`autoWF_all`). -/
def thmA_base (P : ℕ → Prop) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, P k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (T n) n

/-! ## Agreement with the statements of `F12` (equal by definition) -/

theorem thm2sharp_base_notPowTwo : thm2sharp_base.{u} NotPowTwo ↔ thm2sharp_stmt.{u} := Iff.rfl
theorem cor2sharp_base_notPowTwo : cor2sharp_base.{u} NotPowTwo ↔ cor2sharp_stmt.{u} := Iff.rfl
theorem thm3k_base_notPowTwo : thm3k_base.{u} NotPowTwo ↔ thm3k_stmt.{u} := Iff.rfl
theorem cor3k_disj_base_notPowTwo : cor3k_disj_base.{u} NotPowTwo ↔ cor3k_disj_stmt.{u} := Iff.rfl
theorem cor3k_auto_base_notPowTwo : cor3k_auto_base.{u} NotPowTwo ↔ cor3k_auto_stmt.{u} := Iff.rfl
theorem cor3k_each_base_notPowTwo : cor3k_each_base.{u} NotPowTwo ↔ cor3k_each_stmt.{u} := Iff.rfl
theorem cor3k_Mfull_base_notPowTwo : cor3k_Mfull_base.{u} NotPowTwo ↔ cor3k_Mfull_stmt.{u} := Iff.rfl
theorem cor3k_Mfull_each_base_notPowTwo :
    cor3k_Mfull_each_base.{u} NotPowTwo ↔ cor3k_Mfull_each_stmt.{u} := Iff.rfl
theorem thmA_base_notPowTwo : thmA_base.{u} NotPowTwo ↔ thmA_nonpow2_stmt.{u} := Iff.rfl

/-! ## The base-$2^e$ statements and the every-base statements -/

/-- **The theorem `thm2sharp` (base $2^e$)**. -/
abbrev thm2sharp_pow2_stmt : Prop := thm2sharp_base.{u} PowTwoBase
/-- **The corollary `cor2sharp` (base $2^e$)**. -/
abbrev cor2sharp_pow2_stmt : Prop := cor2sharp_base.{u} PowTwoBase
/-- **The theorem `thm3k` (base $2^e$)**. -/
abbrev thm3k_pow2_stmt : Prop := thm3k_base.{u} PowTwoBase
/-- **The corollary `cor3k` (base $2^e$)**: the four forms (first half, union, each, $M_{\mathrm{full}}$). -/
abbrev cor3k_disj_pow2_stmt : Prop := cor3k_disj_base.{u} PowTwoBase
abbrev cor3k_auto_pow2_stmt : Prop := cor3k_auto_base.{u} PowTwoBase
abbrev cor3k_each_pow2_stmt : Prop := cor3k_each_base.{u} PowTwoBase
abbrev cor3k_Mfull_pow2_stmt : Prop := cor3k_Mfull_base.{u} PowTwoBase
abbrev cor3k_Mfull_each_pow2_stmt : Prop := cor3k_Mfull_each_base.{u} PowTwoBase

/-- **The theorem `thm2sharp` (every base $k \ge 2$)**. -/
abbrev thm2sharp_all_stmt : Prop := thm2sharp_base.{u} (fun k => 2 ≤ k)
/-- **The corollary `cor2sharp` (every base $k \ge 2$)**. -/
abbrev cor2sharp_all_stmt : Prop := cor2sharp_base.{u} (fun k => 2 ≤ k)
/-- **The theorem `thm3k` (every base $k \ge 2$)**. -/
abbrev thm3k_all_stmt : Prop := thm3k_base.{u} (fun k => 2 ≤ k)
/-- **The corollary `cor3k` (every base $k \ge 2$)**. -/
abbrev cor3k_disj_all_stmt : Prop := cor3k_disj_base.{u} (fun k => 2 ≤ k)
abbrev cor3k_auto_all_stmt : Prop := cor3k_auto_base.{u} (fun k => 2 ≤ k)
abbrev cor3k_each_all_stmt : Prop := cor3k_each_base.{u} (fun k => 2 ≤ k)
abbrev cor3k_Mfull_all_stmt : Prop := cor3k_Mfull_base.{u} (fun k => 2 ≤ k)
abbrev cor3k_Mfull_each_all_stmt : Prop := cor3k_Mfull_each_base.{u} (fun k => 2 ≤ k)

/-! ## Monotonicity in the base predicate, and combining the two kinds of bases -/

section mono
variable {P Q : ℕ → Prop} (hPQ : ∀ k, P k → Q k)
include hPQ

theorem thm2sharp_base_mono : thm2sharp_base.{u} Q → thm2sharp_base.{u} P :=
  fun H _ _ _ hk => H (hPQ _ hk)
theorem cor2sharp_base_mono : cor2sharp_base.{u} Q → cor2sharp_base.{u} P :=
  fun H _ _ _ hk => H (hPQ _ hk)
theorem thm3k_base_mono : thm3k_base.{u} Q → thm3k_base.{u} P :=
  fun H _ _ _ hk => H (hPQ _ hk)
theorem cor3k_disj_base_mono : cor3k_disj_base.{u} Q → cor3k_disj_base.{u} P :=
  fun H _ _ _ hk => H (hPQ _ hk)
theorem cor3k_auto_base_mono : cor3k_auto_base.{u} Q → cor3k_auto_base.{u} P :=
  fun H _ _ _ hk => H (hPQ _ hk)
theorem cor3k_each_base_mono : cor3k_each_base.{u} Q → cor3k_each_base.{u} P :=
  fun H _ hk => H (hPQ _ hk)
theorem cor3k_Mfull_base_mono : cor3k_Mfull_base.{u} Q → cor3k_Mfull_base.{u} P :=
  fun H _ _ _ hk => H (hPQ _ hk)
theorem cor3k_Mfull_each_base_mono : cor3k_Mfull_each_base.{u} Q → cor3k_Mfull_each_base.{u} P :=
  fun H _ hk => H (hPQ _ hk)
end mono

/-- The theorem `thm2sharp`: the every-base form ⇔ (the form for bases that are not powers of 2 ∧ the base-$2^e$ form). -/
theorem thm2sharp_all_iff : thm2sharp_all_stmt.{u} ↔ thm2sharp_stmt.{u} ∧ thm2sharp_pow2_stmt.{u} := by
  constructor
  · intro h
    exact ⟨thm2sharp_base_mono (fun _ hk => hk.1) h, thm2sharp_base_mono (fun _ hk => hk.two_le) h⟩
  rintro ⟨h1, h2⟩ τ _ k hk
  rcases notPowTwo_or_powTwoBase hk with h | h
  · exact h1 h
  · exact h2 h

/-- The theorem `thm3k`: the every-base form ⇔ (the form for bases that are not powers of 2 ∧ the base-$2^e$ form). -/
theorem thm3k_all_iff : thm3k_all_stmt.{u} ↔ thm3k_stmt.{u} ∧ thm3k_pow2_stmt.{u} := by
  constructor
  · intro h
    exact ⟨thm3k_base_mono (fun _ hk => hk.1) h, thm3k_base_mono (fun _ hk => hk.two_le) h⟩
  rintro ⟨h1, h2⟩ τ _ k hk
  rcases notPowTwo_or_powTwoBase hk with h | h
  · exact h1 h
  · exact h2 h

/-! ## Implications between the statements (independent of the base predicate; copies of the proofs of `F12`) -/

section impl
variable {P : ℕ → Prop}

theorem cor2sharp_of_thm2sharp_base : thm2sharp_base.{u} P → cor2sharp_base.{u} P := by
  intro h τ _ k hk R N hN htrans hirr B hdesc
  obtain ⟨x, ⟨_, hxB⟩, hx⟩ := h hk hN htrans hirr B 1 le_rfl
  exact hx 1 le_rfl le_rfl (by simpa using hdesc x hxB)

theorem thmA_of_cor2sharp_base : cor2sharp_base.{u} P → thmA_base.{u} P := by
  intro h τ _ k hk R N hN htrans hwf
  exact h hk hN htrans (fun x => hwf.irrefl.irrefl x) 2

theorem cor3k_disj_of_thm3k_base : thm3k_base.{u} P → cor3k_disj_base.{u} P := by
  intro h τ _ k hk B K hK R N hN helig m W hW hsub
  obtain ⟨a, -, -, hcl⟩ := h hk B K hK hN helig
  obtain ⟨S, -, hSi, hS⟩ := thin_fin a m W hW Set.univ Set.infinite_univ
  obtain ⟨i, hi⟩ := hSi.nonempty
  obtain ⟨j, hj, hij⟩ := hSi.exists_gt i
  obtain ⟨l, hl⟩ := hsub _ _ (hcl i j hij)
  exact hS l i hi j hj hij hl

theorem cor3k_auto_of_disj_base : cor3k_disj_base.{u} P → cor3k_auto_base.{u} P := by
  intro h τ _ k hk B K hK m W hW N hN hall
  exact h hk B K hK (R := fun y x => ∃ l, W l y x) hN hall m W hW (fun _ _ hyx => hyx)

theorem cor3k_each_of_auto_base : cor3k_auto_base.{u} P → cor3k_each_base.{u} P := by
  intro h k hk B K hK m W hW τ _ N hN
  exact h hk B K hK m W hW (unionDFA_recognized N hN)

theorem cor3k_Mfull_of_auto_base : cor3k_auto_base.{u} P → cor3k_Mfull_base.{u} P := by
  intro h τ _ k hk m W hW N hN hall
  refine h hk 2 1 le_rfl m W hW hN fun x t ⟨ht, hgood⟩ => hall _ _ ⟨t, ht, rfl, fun i hi => ?_⟩
  have := (hgood i (by omega)).2
  omega

theorem cor3k_Mfull_each_of_Mfull_base : cor3k_Mfull_base.{u} P → cor3k_Mfull_each_base.{u} P := by
  intro h k hk m W hW τ _ N hN
  exact h hk m W hW (unionDFA_recognized N hN)

theorem thmA_of_Mfull_base : cor3k_Mfull_base.{u} P → thmA_base.{u} P := by
  intro h τ _ k hk R N hN htrans hwf hdesc
  unfold cor3k_Mfull_base at h
  have hN' : RelRecognizedBy k (fun y x => ∃ _ : Fin 1, R y x) N := fun y x =>
    (hN y x).trans ⟨fun hr => ⟨0, hr⟩, fun ⟨_, hr⟩ => hr⟩
  refine h (τ := τ) hk 1 (fun _ => R) (fun _ => hwf) hN' fun y x ⟨m, hm, hy, h3⟩ => ⟨0, ?_⟩
  subst hy
  exact AutoWF.rel_iter_chain htrans hdesc x m (fun i hi => by have := h3 i hi; omega) m hm le_rfl

/-- Summary of the chain: all forms of the corollary and the form of theorem A follow from the theorem `thm3k` (independent of the base predicate). -/
theorem all_of_thm3k_base (h : thm3k_base.{u} P) :
    cor3k_disj_base.{u} P ∧ cor3k_auto_base.{u} P ∧ cor3k_each_base.{u} P ∧ cor3k_Mfull_base.{u} P ∧
      cor3k_Mfull_each_base.{u} P ∧ thmA_base.{u} P := by
  have h1 : cor3k_disj_base.{u} P := cor3k_disj_of_thm3k_base @h
  have h2 : cor3k_auto_base.{u} P := cor3k_auto_of_disj_base @h1
  have h4 : cor3k_Mfull_base.{u} P := cor3k_Mfull_of_auto_base @h2
  exact ⟨@h1, @h2, cor3k_each_of_auto_base @h2, @h4, cor3k_Mfull_each_of_Mfull_base @h4,
    thmA_of_Mfull_base @h4⟩

end impl

/-- Check: the every-base form of theorem A is the existing `autoWF_all` itself. -/
theorem thmA_all : thmA_base.{u} (fun k => 2 ≤ k) := by
  intro τ _ k hk R N hN htrans hwf
  exact autoWF_all hk hN htrans hwf

end Collatz.Buchi.R3.H7
