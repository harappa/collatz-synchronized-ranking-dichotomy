import CollatzProof.Buchi.R3.H3.Defs
import CollatzProof.Buchi.R3.H3.U_L1
import CollatzProof.Buchi.R3.H3.U_G6
import CollatzProof.Buchi.R3.H3.U_G7
import CollatzProof.Buchi.R3.H3.U_G8
import CollatzProof.Buchi.R3.H3.U_C5
import CollatzProof.Buchi.R3.H3.U_AUT

/-!
# Module `U_BAR` of `R3/H3`: implementation of the conclusion of theorem `H3.r6g` and of corollary `H3.r6bar` (from the written proof)

It uses modules `U_L1`, `U_G6`, `U_G7`, `U_G8`, `U_C5`, and `U_AUT`.

Outline (`r6bar_of_r6g`): raise to $X_1 = X_0 + 1$. $F$ does not increase along the reflexive transitive closure of `lamEdge X1`.
For each $x > X_1$, "$c'(Tx) < c'(x)$" or "$F(\lambda(Tx)) = F(\lambda(x))$": for even $x$ by `lam_two_mul`;
for odd $x$ with $3 \mid x$, $c'$ goes from $2$ to $\le 1$; for odd $x$ with $3 \nmid x$, the contrapositive of `c5i` and `eq_of_lam_singleton` give
$\lambda(x) \in C(X_1)$, and if $\lambda(Tx)$ is in $S(X_1)$ then $c'$ goes from $1$ to $0$, otherwise it is in $C(X_1)$ and
$F$ is equal by theorem `H3.r6g`. Hence the lexicographic product $(c', \prec_2)$ descends at every step, contradicting `autoWF_X0_all`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi

universe u v

/-- Theorem `H3.r6g` (from propositions `H3.r66`, `H3.r67`, `H3.r68`). -/
theorem r6g : r6g_stmt := by
  intro X0 hX π π' hπ hπ'
  obtain ⟨ρ, hρ, h1⟩ := r67 X0 hX π hπ
  obtain ⟨ρ', hρ', h2⟩ := r68 X0 hX π' hπ'
  exact (h1.trans (r66 X0 hX ρ ρ' hρ hρ')).trans h2

namespace UBAR

theorem T_odd (x : ℕ) (h : x % 2 = 1) : T x = (3 * x + 1) / 2 := by
  simp [T, h]

theorem T_even (x : ℕ) (h : x % 2 = 0) : T x = x / 2 := by
  simp [T, h]

/-- For odd `x`, $T(x) \equiv 2 \pmod 3$ (`U_C5` (ii)). -/
theorem T_mod3 (x : ℕ) (h : x % 2 = 1) : T x % 3 = 2 := by
  rw [T_odd x h]; omega

/-- If $3 \nmid y$, then $\lambda(y)$ has an odd part (the contrapositive of `c5i`). -/
theorem odd_part (y : ℕ) (h : y % 3 ≠ 0) : ∃ a ∈ lam y, Odd a := by
  by_contra hne
  exact h (c5i y (fun a ha => Nat.not_odd_iff_even.mp (fun hodd => hne ⟨a, ha, hodd⟩)))

/-- If $\lambda(y) \in S(X_0)$, then $y \in Z$. -/
theorem inZ_of_inS (X0 y : ℕ) (h : inS X0 (lam y)) : inZ X0 y := by
  obtain ⟨μ, hμ, hodd, hX⟩ := h
  obtain ⟨j, hj⟩ := eq_of_lam_singleton y μ hμ
  exact ⟨μ, j, hodd, hX, hj⟩

/-- An odd $y \in Z$ satisfies $y \le X_0$. -/
theorem inZ_odd_le (X0 y : ℕ) (hZ : inZ X0 y) (hy : y % 2 = 1) : y ≤ X0 := by
  obtain ⟨μ, j, -, hX, rfl⟩ := hZ
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hX
  · exfalso
    have : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, mul_assoc, Nat.mul_mod_right] at hy
    omega

/-- A class with an odd part that is not in $S(X_0)$ is in $C(X_0)$. -/
theorem inC_of (X0 y : ℕ) (h3 : y % 3 ≠ 0) (hS : ¬ inS X0 (lam y)) : inC X0 (lam y) :=
  ⟨lam_isPart y, odd_part y h3, hS⟩

theorem two_le_pow_aux (e : ℕ) (he : 1 ≤ e) : 2 ≤ 2 ^ e := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he

end UBAR

open UBAR

/-- Corollary `H3.r6bar` from theorem `H3.r6g`. -/
theorem r6bar_of_r6g : r6bar_of_r6g_stmt.{u, v} := by
  intro hG τ _ e he R N hN htrans hwf P _ F X0 hdesc
  set X1 := X0 + 1 with hX1
  have hX1pos : 1 ≤ X1 := by omega
  -- $F$ does not increase along the edges
  have hle : ∀ x, X0 < x → F (lam (T x)) ≤ F (lam x) := fun x hx =>
    (hdesc x hx).elim le_of_lt (fun h => h.1.le)
  have hmono : ∀ π π', Relation.ReflTransGen (lamEdge X1) π π' → F π' ≤ F π := by
    intro π π' h
    induction h with
    | refl => exact le_rfl
    | tail _ hbc ih =>
      obtain ⟨x, hx, rfl, rfl⟩ := hbc
      exact (hle x (by omega)).trans ih
  -- key: for $x > X_1$, $c'$ strictly decreases or $F \circ \lambda$ is equal
  have key : ∀ x, X1 < x → cfun X1 (T x) < cfun X1 x ∨ F (lam (T x)) = F (lam x) := by
    intro x hx
    by_cases h2 : x % 2 = 0
    · right
      rw [T_even x h2]
      have : x = 2 * (x / 2) := by omega
      conv_rhs => rw [this, lam_two_mul]
    · have h2' : x % 2 = 1 := by omega
      have hT3 := T_mod3 x h2'
      by_cases h3 : x % 3 = 0
      · left
        rw [cfun_of_mod X1 x h3]
        unfold cfun; split_ifs <;> omega
      · have hZx : ¬ inZ X1 x := fun hZ => by have := inZ_odd_le X1 x hZ h2'; omega
        have hcx : cfun X1 x = 1 := cfun_of_not X1 x h3 hZx
        have hSx : ¬ inS X1 (lam x) := fun hS => hZx (inZ_of_inS X1 x hS)
        by_cases hST : inS X1 (lam (T x))
        · left
          rw [hcx, cfun_of_Z X1 _ (by omega) (inZ_of_inS X1 _ hST)]
          omega
        · right
          have hCx := inC_of X1 x h3 hSx
          have hCT := inC_of X1 (T x) (by omega) hST
          exact le_antisymm (hmono _ _ (hG X1 hX1pos _ _ hCx hCT))
            (hmono _ _ (hG X1 hX1pos _ _ hCT hCx))
  -- the lexicographic product
  obtain ⟨σ, hσ, N', hN'⟩ := rec_lex he X1 hN
  have htrans' : ∀ x y z,
      (cfun X1 x < cfun X1 y ∨ (cfun X1 x = cfun X1 y ∧ R x y)) →
      (cfun X1 y < cfun X1 z ∨ (cfun X1 y = cfun X1 z ∧ R y z)) →
      (cfun X1 x < cfun X1 z ∨ (cfun X1 x = cfun X1 z ∧ R x z)) := by
    intro x y z h1 h2
    rcases h1 with h1 | ⟨h1, r1⟩ <;> rcases h2 with h2 | ⟨h2, r2⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨h1.trans h2, htrans x y z r1 r2⟩
  have hwf' : WellFounded (fun y x : ℕ =>
      cfun X1 y < cfun X1 x ∨ (cfun X1 y = cfun X1 x ∧ R y x)) := by
    have hlex : WellFounded (Prod.Lex (· < ·) R) := WellFounded.prod_lex Nat.lt_wfRel.wf hwf
    refine Subrelation.wf (fun {y x} h => ?_) (InvImage.wf (fun x => (cfun X1 x, x)) hlex)
    show Prod.Lex (· < ·) R (cfun X1 y, y) (cfun X1 x, x)
    rw [Prod.lex_def]
    exact h
  apply Collatz.Buchi.AutoWFWindow.autoWF_X0_all (two_le_pow_aux e he) hN' htrans' hwf' (X1 + 1)
  intro n hn
  have hT := cfun_T_le X1 n (by omega)
  rcases Nat.lt_or_ge (cfun X1 (T n)) (cfun X1 n) with h' | h'
  · left; exact h'
  · right
    refine ⟨by omega, ?_⟩
    rcases key n (by omega) with h | h
    · omega
    · rcases hdesc n (by omega) with h'' | h''
      · rw [h] at h''; exact absurd h'' (lt_irrefl _)
      · exact h''.2

/-- **Corollary `H3.r6bar`** (this one line is the whole proof). -/
theorem r6bar : r6bar_stmt.{u, v} := r6bar_of_r6g r6g

end Collatz.Buchi.R3.H3
