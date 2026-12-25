import CollatzProof.Buchi.R3.LexMax.Statements

/-!
# A change of statement: `LexMax.aff_lb*` with its domain aligned to the written proof (relations on the positive integers)

**Before**: `aff_lb1_stmt`, `aff_lb2_stmt`, `aff_lb2_explicit_stmt` assume "a machine recognizing `AffRel m α β τ` (by the formula also at 0) on **all**
pairs of `ℕ`", and state the conclusion with `EPrec (AffRel m α β τ)`. `InAff` in `cStarAff` (`aff_lb3_stmt`) also requires agreement
on all of `ℕ`.

**After** (this file): the relation `R` recognized by the machine is an argument, and `R` agrees with `AffRel m α β τ` **on positive pairs**
(`∀ y x, 1 ≤ y → 1 ≤ x → (R y x ↔ AffRel m α β τ y x)`); the conclusion is stated with `EPrec R` (`aff_lb1_pos_stmt`,
`aff_lb2_pos_stmt`, `aff_lb2_explicit_pos_stmt`). The class is `InAffPos` (agreement on positive pairs), and the best value is `cStarAffPos`
(`aff_lb3_pos_stmt`). The earlier statements are kept, as corollaries of the later ones (`aff_lb1_of_pos` etc., proved below; `aff_lb3_stmt` is
shown separately by the module `U_A3b`).

**Reason**: the written proof's class $\mathcal P^{\mathrm{aff}}$ consists of relations on the positive integers.
The earlier statement also requires recognition of pairs containing 0: a stronger hypothesis than the written proof's, so a weaker statement. The remark at the head of
`Statements.lean`, "extending a relation on the positive integers to `ℕ` by '$y, x \ge 1$ and $y \prec x$', the lower bound follows with $N$ replaced by $4N$",
is correct for `LexMax.cstar_lower_H4_stmt` (a bound on `cStar`) but does not apply to `LexMax.aff_lb*` (the lower sides in `LexMax.aff_lb1` to `LexMax.aff_lb3`): the extended relation agrees with no `AffRel` (`ext_not_InAff`: a relation
of $\mathcal P^{\mathrm{aff}}$ always relates $0$ and $2^m$ of the same class). The later statement is equivalent to the written proof's and contains the earlier one.
The written proof (Myhill–Nerode separating words can be taken with both components large; the climb and Haar arguments use only $(T(n), n)$ with $n > 2$) works
unchanged for the later statement (proof sketch). The written proof's $M$ applies directly to $R := (\text{acceptance by } M)$, so nothing is lost in $N$ either.

Parts of the proof (proved in this file): `T_pos_of_two_lt`, `EPrec_congr_pos` (two relations agreeing on positive pairs
have the same set of failures), `affRel_zero`, `ext_not_InAff`, `InAffPos_of_InAff`, and the bridges to the earlier statements `aff_lb1_of_pos`,
`aff_lb2_of_pos`, `aff_lb2_explicit_of_pos`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Filter Topology

universe u

/-- Agrees with the class $\mathcal P^{\mathrm{aff}}$ on positive pairs (the domain of the written proof). -/
def InAffPos (R : ℕ → ℕ → Prop) : Prop :=
  ∃ (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ), AffPos m α ∧
    ∀ y x, 1 ≤ y → 1 ≤ x → (R y x ↔ AffRel m α β τ y x)

/-- **The claim of `LexMax.aff_lb1` on positive pairs** (the form equivalent to the written proof): if a relation `R` that agrees on positive pairs with some $\prec \in \mathcal P^{\mathrm{aff}}$ is
recognized by a machine with $N$ states, then for every pair of classes $\alpha_s/\alpha_r \in \mathbb Q$ and $\log\alpha_s - \log\alpha_r \le \log(N+2)$. -/
def aff_lb1_pos_stmt : Prop :=
  ∀ (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ), AffPos m α →
    ∀ {σ : Type u} [Fintype σ] (M : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop), RelRecognizedBy 2 R M →
      (∀ y x, 1 ≤ y → 1 ≤ x → (R y x ↔ AffRel m α β τ y x)) →
      ∀ r s, r < 2 ^ m → s < 2 ^ m →
        (∃ q : ℚ, α s / α r = (q : ℝ)) ∧
          Real.log (α s) - Real.log (α r) ≤ Real.log ((Fintype.card σ : ℝ) + 2)

/-- **The first half of the claim of `LexMax.aff_lb2` on positive pairs** (the form equivalent to the written proof): under the same hypotheses, for every $J \ge 1$,
$\underline d(E_R) \ge \tfrac1J\Pr(S_J > \log(N+2))$. -/
def aff_lb2_pos_stmt : Prop :=
  ∀ (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ), AffPos m α →
    ∀ {σ : Type u} [Fintype σ] (M : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop), RelRecognizedBy 2 R M →
      (∀ y x, 1 ≤ y → 1 ≤ x → (R y x ↔ AffRel m α β τ y x)) →
      ∀ J : ℕ, 1 ≤ J →
        LDGeR (EPrec R) (tailPr J (Real.log ((Fintype.card σ : ℝ) + 2)) / (J : ℝ))

/-- **The explicit form of the claim of `LexMax.aff_lb2` on positive pairs** (the form equivalent to the written proof): under the same hypotheses,
$\underline d(E_R) \ge (N+2)^{-1.0073}/(37(7.7\log(N+2) + 17.4)^2)$. -/
def aff_lb2_explicit_pos_stmt : Prop :=
  ∀ (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ), AffPos m α →
    ∀ {σ : Type u} [Fintype σ] (M : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop), RelRecognizedBy 2 R M →
      (∀ y x, 1 ≤ y → 1 ≤ x → (R y x ↔ AffRel m α β τ y x)) →
      LDGeR (EPrec R)
        (((Fintype.card σ : ℝ) + 2) ^ (-(10073 / 10000 : ℝ)) /
          (37 * (77 / 10 * Real.log ((Fintype.card σ : ℝ) + 2) + 87 / 5) ^ 2))

/-- $c^*_{\mathrm{aff}}(k,N)$ (the form equivalent to the written proof): the infimum of $\underline d(E_\prec)$ over the relations of the class $\mathcal O(k,N)$ that
agree with $\mathcal P^{\mathrm{aff}}$ on positive pairs. The set contains the set of `cStarAff` (`InAffPos_of_InAff`). -/
noncomputable def cStarAffPos (k N : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ R : ℕ → ℕ → Prop, OClass k N R ∧ InAffPos R ∧ ldens (EPrec R) = d}

/-- **The claim of `LexMax.aff_lb3` on positive pairs** (the form equivalent to the written proof): $N^{-1.0073-o(1)} \le c^*_{\mathrm{aff}}(2,N) \le N^{-0.025+o(1)}$ (both
in the order "for every $\varepsilon > 0$ there is $N_0$"). -/
def aff_lb3_pos_stmt : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ (-(10073 / 10000 : ℝ) - ε) ≤ cStarAffPos 2 N) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → cStarAffPos 2 N ≤ (N : ℝ) ^ (-(1 / 40 : ℝ) + ε))

/-! ## Parts, and the bridges to the earlier statements (with proofs) -/

/-- If `n > 2`, then `T n ≥ 1`. -/
theorem T_pos_of_two_lt (n : ℕ) (hn : 2 < n) : 1 ≤ T n := by
  unfold T
  split_ifs <;> omega

/-- Two relations agreeing on positive pairs have the same set of failures ($E_\prec$ is determined by $(T(n), n)$ with $n > 2$ alone). -/
theorem EPrec_congr_pos (R R' : ℕ → ℕ → Prop)
    (h : ∀ y x, 1 ≤ y → 1 ≤ x → (R y x ↔ R' y x)) : EPrec R = EPrec R' := by
  ext n
  simp only [EPrec, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hn, hR⟩
    exact ⟨hn, fun h' => hR ((h _ _ (T_pos_of_two_lt n hn) (by omega)).2 h')⟩
  · rintro ⟨hn, hR⟩
    exact ⟨hn, fun h' => hR ((h _ _ (T_pos_of_two_lt n hn) (by omega)).1 h')⟩

/-- A relation of the class $\mathcal P^{\mathrm{aff}}$ always relates `0` and `2^m` of the same class. -/
theorem affRel_zero (m : ℕ) (α β : ℕ → ℝ) (τ : ℕ → ℕ) (hα : AffPos m α) :
    AffRel m α β τ 0 (2 ^ m) := by
  left
  have h1 : (2 ^ m : ℕ) % 2 ^ m = 0 := Nat.mod_self _
  have h2 : (0 : ℕ) % 2 ^ m = 0 := Nat.zero_mod _
  rw [h1, h2]
  have := hα 0 (Nat.two_pow_pos m)
  push_cast
  have h3 : (0 : ℝ) < 2 ^ m := by positivity
  nlinarith

/-- The extension of the remark at the head of `Statements.lean` (not relating 0) leaves `InAff` even when starting from `(<)` (evidence that the earlier
statement is weaker than the written proof). -/
theorem ext_not_InAff : ¬ InAff (fun y x => 1 ≤ y ∧ 1 ≤ x ∧ y < x) := by
  rintro ⟨m, α, β, τ, hα, hR⟩
  have := (hR 0 (2 ^ m)).2 (affRel_zero m α β τ hα)
  omega

theorem InAffPos_of_InAff (R : ℕ → ℕ → Prop) (h : InAff R) : InAffPos R := by
  obtain ⟨m, α, β, τ, hα, hR⟩ := h
  exact ⟨m, α, β, τ, hα, fun y x _ _ => hR y x⟩

/-- The extended relation belongs to `InAffPos` (but not to `InAff`). -/
example : InAffPos (fun y x => 1 ≤ y ∧ 1 ≤ x ∧ y < x) := by
  refine ⟨0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ _ => one_pos, ?_⟩
  intro y x hy hx
  simp [AffRel, hy, hx]

theorem aff_lb1_of_pos (h : aff_lb1_pos_stmt.{u}) : aff_lb1_stmt.{u} := by
  intro m α β τ hα σ _ M hM r s hr hs
  exact h m α β τ hα M _ hM (fun _ _ _ _ => Iff.rfl) r s hr hs

theorem aff_lb2_of_pos (h : aff_lb2_pos_stmt.{u}) : aff_lb2_stmt.{u} := by
  intro m α β τ hα σ _ M hM J hJ
  exact h m α β τ hα M _ hM (fun _ _ _ _ => Iff.rfl) J hJ

theorem aff_lb2_explicit_of_pos (h : aff_lb2_explicit_pos_stmt.{u}) : aff_lb2_explicit_stmt.{u} := by
  intro m α β τ hα σ _ M hM
  exact h m α β τ hα M _ hM (fun _ _ _ _ => Iff.rfl)

end Collatz.Buchi.R3.LexMax
