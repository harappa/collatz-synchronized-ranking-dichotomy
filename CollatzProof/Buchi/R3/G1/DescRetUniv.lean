/-
# `R_T` satisfies `DescRet`, and the `DescRet` version of the barrier without transitivity would refute the Collatz conjecture ($D = \mathbb N$)

This observation explains why a hypothesis of the theorem ((H$_D$) or transitivity) is needed, so it is stated here as Lean propositions.

We restrict to $D = \mathbb N$ (`Set.univ`). Then the only return time is 1, so `DescRet Set.univ R` is the same as "$T(n) \prec n$
for every $n > 2$" (descent at every step) (`descRet_univ_iff`).

* `rT_descRet`: $R_T = \{(T(x), x) : x > 2\}$ satisfies `DescRet Set.univ`. The same holds for the relation $R_K$ with step bound $K \ge 1$ (`rK_descRet`).
* `descRetUniv_iff`: "for some base $k \ge 2$ there is a relation that is automatic in least-significant-digit alignment, well-founded, and satisfies `DescRet Set.univ`"
  is equivalent to the Collatz conjecture.
* `descRetUniv_barrier`: if for some base "no relation that is automatic in least-significant-digit alignment and well-founded satisfies
  `DescRet Set.univ`" holds, then the Collatz conjecture is false. Hence the `DescRet` version of the barrier without the transitivity hypothesis
  has no prospect of a proof for $D = \mathbb N$ (a proof would refute the Collatz conjecture). The same holds for $R_K$ (`descRetUniv_barrier_K`).

Only the propositions on $R_T$ `F34.orderRecLow`, `F34.orderWF`, `F34.orderK`, `F34.orderExists` are used.
-/
import CollatzProof.Buchi.R3.F34.Order
import CollatzProof.Buchi.R3.F56.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.G1

open Collatz.Buchi

/-- The only return time to the whole set is 1. -/
theorem isReturn_univ_iff (n j : ℕ) : AutoWFAcc.IsReturn Set.univ n j ↔ j = 1 := by
  constructor
  · rintro ⟨h1, -, h⟩
    by_contra hne
    exact h 1 le_rfl (by omega) (Set.mem_univ _)
  · rintro rfl
    exact ⟨le_rfl, Set.mem_univ _, fun i h1 h2 => by omega⟩

/-- `DescRet Set.univ R` is the same as "$R(T(n), n)$ for every $n > 2$". -/
theorem descRet_univ_iff (R : ℕ → ℕ → Prop) :
    F56.DescRet Set.univ R ↔ ∀ n, 2 < n → R (T n) n := by
  constructor
  · intro h n hn
    simpa using h n (Set.mem_univ _) hn 1 ((isReturn_univ_iff n 1).2 rfl)
  · intro h n _ hn j hj
    obtain rfl := (isReturn_univ_iff n j).1 hj
    simpa using h n hn

/-- **Part 1**: $R_T$ satisfies `DescRet Set.univ`. -/
def rT_descRet_stmt : Prop := F56.DescRet Set.univ F34.RT

theorem rT_descRet : rT_descRet_stmt :=
  (descRet_univ_iff _).2 fun n hn => ⟨hn, rfl⟩

/-- **Part 1, the $R_K$ form**: the relation $R_K$ with step bound $K \ge 1$ (with the intermediate condition) also satisfies `DescRet Set.univ`. -/
def rK_descRet_stmt : Prop := ∀ K, 1 ≤ K → F56.DescRet Set.univ (F34.RK K)

theorem rK_descRet : rK_descRet_stmt := by
  intro K hK
  refine (descRet_univ_iff _).2 fun _ hn => ⟨1, le_rfl, hK, fun i hi => ?_, by simp⟩
  obtain rfl : i = 0 := by omega
  simpa using hn

/-- **The equivalence**: for some base $k \ge 2$, the existence of a relation that is automatic in least-significant-digit alignment, well-founded and satisfies
`DescRet Set.univ` is equivalent to the Collatz conjecture. -/
def descRetUniv_iff_stmt : Prop :=
  (∃ k, 2 ≤ k ∧ ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop),
      RelRecognizedBy k R N ∧ WellFounded R ∧ F56.DescRet Set.univ R) ↔ F34.CollatzConj

theorem descRetUniv_iff : descRetUniv_iff_stmt := by
  have h := F34.orderExists
  unfold F34.orderExists_stmt at h
  unfold descRetUniv_iff_stmt
  simp only [descRet_univ_iff]
  exact h

/-- **Part 2 (the barrier form)**: if for some base $k \ge 2$ "no relation that is automatic in least-significant-digit alignment and well-founded satisfies
`DescRet Set.univ`" holds, then the Collatz conjecture is false. -/
def descRetUniv_barrier_stmt : Prop :=
  ∀ k, 2 ≤ k →
    (∀ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop),
        RelRecognizedBy k R N → WellFounded R → ¬ F56.DescRet Set.univ R) →
      ¬ F34.CollatzConj

theorem descRetUniv_barrier : descRetUniv_barrier_stmt := by
  intro k hk h hC
  obtain ⟨σ, inst, N, hN⟩ := F34.orderRecLow k hk
  exact h σ inst N F34.RT hN (F34.orderWF.2 hC) rT_descRet

/-- **Part 2, the $R_K$ form**: the same holds when the barrier is applied to $R_K$ (step bound $K \ge 1$). -/
def descRetUniv_barrier_K_stmt : Prop :=
  ∀ K, 1 ≤ K → ∀ k, 2 ≤ k →
    (∀ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ),
        RelRecognizedBy k (F34.RK K) N → WellFounded (F34.RK K) → ¬ F56.DescRet Set.univ (F34.RK K)) →
      ¬ F34.CollatzConj

theorem descRetUniv_barrier_K : descRetUniv_barrier_K_stmt := by
  intro K hK k hk h hC
  obtain ⟨hrec, hwf⟩ := F34.orderK K hK
  obtain ⟨σ, inst, N, hN⟩ := hrec k hk
  exact h σ inst N hN (hwf.2 hC) (rK_descRet K hK)

end Collatz.Buchi.R3.G1
