import CollatzProof.Buchi.SyncDichoNeutral
import CollatzProof.Buchi.NonVacuous

/-!
# Statements of `R3/F7` for the accompanying paper: an extension of the dichotomy for synchronous rank functions

Correspondence between the paper's claims and the statements:

* Proposition `F7.ab_gen_stmt` ((a) ⇒ (b) for an arbitrary partial map): `ab_gen_stmt` (explicit constants) and `ab_gen_exists_stmt`.
* Proposition `F7.ca_gen` (for single-valued families without (F1), no expanding and no neutral cycle give (a″), hence (a′), (a), (b)):
  `ca_gen_stmt`. Generalization to nondeterministic families (also without the gcd of (F1)): `ca_nd_stmt` (stronger than the paper's claim; proving it suffices).
* Example `F7.rel_*`: `rel_i_stmt`, `rel_ii_stmt`, `rel_iii_stmt`, and the reading `rel_reading_stmt`.
* Proposition `F7.z44_B*`: `z44_B1_stmt`, `z44_B2_stmt`, `z44_B3_stmt`.
* Theorem `F7.z44_D`: `z44_D_stmt` (no neutral cycle), `z44_D_halt_stmt` ((H∀)); consequence of counterexample `F7.z44_cex`: `z44_cex_stmt`.
* Agreement in the single-valued case (with the conditions of the existing `FMap`): `bridge_stmt`, `bridge_onto_stmt`.

For each definition introduced here, the docstring states its correspondence with the paper's definition. The structure `NDMap` puts together the nondeterministic family $\mathcal F^{\mathrm{nd}}(M)$,
the family $\mathcal F^-(M)$ without (F1), and the family $\mathcal F(M)$ of the accompanying paper:
$\mathcal F^{\mathrm{nd}}(M) = \{G \mid G.\mathrm{CopF1}\}$, $\mathcal F^-(M) = \{G \mid G.\mathrm{Det}\}$,
$\mathcal F(M) \cong \{G \mid G.\mathrm{Det} \wedge G.\mathrm{CopF1}\}$ (`bridge_onto_stmt`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

/-! ## §1 Applying a branch -/

/-- The value $(Ax + b)/d$ of the branch $\beta = (A, b, d)$ at the point $x$ (negative values are cut to 0; used only at active points).
The same formula as the case `some β` of the existing `FMap.step`. -/
def brApp (β : Branch) (x : ℕ) : ℕ := (((β.A : ℤ) * (x : ℤ) + β.b) / (β.d : ℤ)).toNat

/-- $A(w) = \prod_{i<L} A_{\beta_i}$ of the label sequence (independent of the map). -/
def lprodA (L : ℕ) (q : ℕ → Branch) : ℕ := ∏ i ∈ Finset.range L, (q i).A

/-- $D(w) = \prod_{i<L} d_{\beta_i}$ of the label sequence. -/
def lprodD (L : ℕ) (q : ℕ → Branch) : ℕ := ∏ i ∈ Finset.range L, (q i).d

/-- $T(w) = \sum_{i<L} b_{\beta_i}$ of the label sequence (proposition `F7.z44_B*`). -/
def lsumB (L : ℕ) (q : ℕ → Branch) : ℤ := ∑ i ∈ Finset.range L, (q i).b

/-! ## §2 The structure -/

/-- A nondeterministic generalized Collatz map (the written proof's $G$: to each class $s$ it assigns a finite set $B_s$ of branches;
the empty set means halting). (F1) imposes only $A \ge 1$; $\gcd(A, M) = 1$ is split off into the predicate `CopF1`
(because the family $\mathcal F^-(M)$ of proposition `F7.ca_gen` does not impose the gcd). (F2) to (F4) are as in the written proof. -/
structure NDMap (M : ℕ) where
  br : Fin M → Finset Branch
  two_le : 2 ≤ M
  /-- (F1⁻) $A \ge 1$. -/
  F1 : ∀ s, ∀ β ∈ br s, 1 ≤ β.A
  /-- (F2) $d \ge 1$, $d \mid M$. -/
  F2 : ∀ s, ∀ β ∈ br s, 1 ≤ β.d ∧ β.d ∣ M
  /-- (F3) $d \mid A s + b$. -/
  F3 : ∀ s, ∀ β ∈ br s, (β.d : ℤ) ∣ (β.A : ℤ) * ((s : ℕ) : ℤ) + β.b
  /-- (F4) $A x + b \ge d$ for the positive integers $x$ of the class $s$. -/
  F4 : ∀ s, ∀ β ∈ br s, ∀ x : ℕ, 1 ≤ x → x % M = (s : ℕ) →
    (β.d : ℤ) ≤ (β.A : ℤ) * (x : ℤ) + β.b

variable {M : ℕ}

namespace NDMap

variable (G : NDMap M)

/-- The rest of (F1): $\gcd(A, M) = 1$ for every branch. The condition of $\mathcal F^{\mathrm{nd}}(M)$. -/
def CopF1 : Prop := ∀ s, ∀ β ∈ G.br s, Nat.Coprime β.A M

/-- Single-valued: every class has at most one branch ($\mathcal F^-(M)$, and the shape of $\mathcal F(M)$). -/
def Det : Prop := ∀ s, (G.br s).card ≤ 1

/-- The class of $x$ (the same formula as `FMap.cls`). -/
def cls (x : ℕ) : Fin M := ⟨x % M, Nat.mod_lt _ (by have := G.two_le; omega)⟩

/-- An active class: its set of branches is nonempty. -/
def ActiveClass (s : Fin M) : Prop := (G.br s).Nonempty

/-- An active point: positive and in an active class. -/
def Active (x : ℕ) : Prop := 1 ≤ x ∧ G.ActiveClass (G.cls x)

/-- The one-step relation $y \in G(x)$ (written proof: $G(x) = \{g_\beta(x)\}$ at an active point $x$, empty at an $x$ that is not active). -/
def Next (x y : ℕ) : Prop := G.Active x ∧ ∃ β ∈ G.br (G.cls x), y = brApp β x

/-- A branch path of length $j$: $x_0 = n$, and for $i < j$, $x_i$ is an active point and $x_{i+1} \in G(x_i)$. -/
def Path (n j : ℕ) (x : ℕ → ℕ) : Prop := x 0 = n ∧ ∀ i < j, G.Next (x i) (x (i + 1))

/-- A labelled edge $(s, \beta, t)$: $\beta \in B_s$, $t$ is active, $t \equiv \theta_\beta \pmod{M/d_\beta}$,
$\theta_\beta = (A_\beta s + b_\beta)/d_\beta$ (the labelled version of `FMap.Edge`). -/
def Edge (s : Fin M) (β : Branch) (t : Fin M) : Prop :=
  β ∈ G.br s ∧ G.ActiveClass t ∧
    ((t : ℕ) : ℤ) ≡ ((β.A : ℤ) * ((s : ℕ) : ℤ) + β.b) / (β.d : ℤ) [ZMOD ((M / β.d : ℕ) : ℤ)]

/-- A labelled walk of length $L$: vertices `p 0, …, p L`, labels `q 0, …, q (L-1)`. -/
def Walk (L : ℕ) (p : ℕ → Fin M) (q : ℕ → Branch) : Prop :=
  ∀ i < L, G.Edge (p i) (q i) (p (i + 1))

/-- A cycle: $L \ge 1$, $s_L = s_0$ (not necessarily simple). -/
def ClosedWalk (L : ℕ) (p : ℕ → Fin M) (q : ℕ → Branch) : Prop :=
  1 ≤ L ∧ p L = p 0 ∧ G.Walk L p q

/-- There is no expanding cycle (condition (c)). -/
def NoExpanding : Prop := ∀ L p q, G.ClosedWalk L p q → lprodA L q ≤ lprodD L q

/-- There is no neutral cycle. -/
def NoNeutral : Prop := ∀ L p q, G.ClosedWalk L p q → lprodA L q ≠ lprodD L q

/-- A rank function in base `k` (it decreases along every branch: $\Phi(y) < \Phi(n)$ for the active points $n$ outside $F$ and **every** $y \in G(n)$).
In the single-valued case it agrees with `FMap.SyncRank` (`bridge_stmt`). -/
def SyncRank (k : ℕ) : Prop :=
  ∃ Φ : ℕ → ℕ, KRecognizable k Φ ∧ (∀ v, (Φ ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n y, n ∉ F → G.Next n y → Φ y < Φ n

/-- (a) In some base. -/
def CondA : Prop := ∃ k, 2 ≤ k ∧ G.SyncRank k

/-- (a′) In every base $k \ge 2$. -/
def CondA' : Prop := ∀ k, 2 ≤ k → G.SyncRank k

/-- The class-wise linear form $a_{n \bmod M} n + c_{n \bmod M}$ (the same formula as `FMap.classAffine`). -/
def classAffine (a c : Fin M → ℕ) (n : ℕ) : ℕ := a (G.cls n) * n + c (G.cls n)

/-- (a″) A rank function given by a class-wise linear form. -/
def CondA'' : Prop :=
  ∃ a c : Fin M → ℕ, (∀ v, (G.classAffine a c ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n y, n ∉ F → G.Next n y → G.classAffine a c y < G.classAffine a c n

/-- (b) $x_j \le Cn + C$ on every branch path. -/
def CondB : Prop :=
  ∃ C : ℕ, ∀ n j (x : ℕ → ℕ), 1 ≤ n → G.Path n j x → x j ≤ C * n + C

/-- (c) There is no expanding cycle. -/
def CondC : Prop := G.NoExpanding

/-- (H∀) There is no infinite branch path (all of whose points are active) starting from a positive integer. -/
def HaltsAll : Prop := ¬ ∃ x : ℕ → ℕ, 1 ≤ x 0 ∧ ∀ i, G.Next (x i) (x (i + 1))

/-- (H∃) Every positive integer $n$ has a finite branch path that reaches a halting class. -/
def HaltsSome : Prop :=
  ∀ n, 1 ≤ n → ∃ j x, G.Path n j x ∧ G.br (G.cls (x j)) = ∅

/-- A class-wise choice $\sigma$: $\sigma(s) \in B_s$ for each active class $s$ (the values at classes that are not active are not used). -/
def IsSel (σ : Fin M → Branch) : Prop := ∀ s, G.ActiveClass s → σ s ∈ G.br s

open Classical in
/-- The single-valued map $g_\sigma \in \mathcal F(M)$ of the choice $\sigma$ (written proof; needs `CopF1`). -/
noncomputable def toFMap (hcop : G.CopF1) (σ : Fin M → Branch) (hσ : G.IsSel σ) : FMap M where
  br s := if G.ActiveClass s then some (σ s) else none
  two_le := G.two_le
  F1 s β h := by
    split_ifs at h with hs
    · cases h; exact ⟨G.F1 s _ (hσ s hs), hcop s _ (hσ s hs)⟩
  F2 s β h := by
    split_ifs at h with hs
    · cases h; exact G.F2 s _ (hσ s hs)
  F3 s β h := by
    split_ifs at h with hs
    · cases h; exact G.F3 s _ (hσ s hs)
  F4 s β h := by
    split_ifs at h with hs
    · cases h; exact G.F4 s _ (hσ s hs)

end NDMap

/-- Embeds an existing single-valued map `FMap` into `NDMap` (a branch `some β` to the singleton `{β}`, `none` to the empty set). -/
def toND (g : FMap M) : NDMap M where
  br s := (g.br s).toFinset
  two_le := g.two_le
  F1 s β h := (g.F1 s β (Option.mem_toFinset.mp h)).1
  F2 s β h := g.F2 s β (Option.mem_toFinset.mp h)
  F3 s β h := g.F3 s β (Option.mem_toFinset.mp h)
  F4 s β h := g.F4 s β (Option.mem_toFinset.mp h)

/-! ## §3 Agreement in the single-valued case -/

/-- Agreement in the single-valued case: each condition of an `FMap` is equivalent to the same condition of its embedding into `NDMap`. -/
def bridge_stmt : Prop :=
  ∀ (M : ℕ) (g : FMap M),
    (toND g).Det ∧ (toND g).CopF1 ∧
    ((toND g).CondA ↔ g.CondA) ∧ ((toND g).CondA' ↔ g.CondA') ∧ ((toND g).CondA'' ↔ g.CondA'') ∧
    ((toND g).CondB ↔ g.CondB) ∧ ((toND g).CondC ↔ g.CondC) ∧
    ((toND g).NoNeutral ↔ g.NoNeutral) ∧ ((toND g).HaltsAll ↔ g.AllHalt)

/-- Converse: a single-valued `NDMap` satisfying the gcd condition is the embedding of some `FMap`. -/
def bridge_onto_stmt : Prop :=
  ∀ (M : ℕ) (G : NDMap M), G.Det → G.CopF1 → ∃ g : FMap M, (toND g) = G

/-! ## §4 Proposition `F7.ab_gen_stmt` -/

open Classical in
/-- Proposition `F7.ab_gen_stmt` (with explicit constants): for any partial map (domain `D`, values `g`; the values of `g` outside `D` are not used),
any base $k \ge 2$, any $\Phi$ whose graph is recognized by an $N$-state automaton and which has finite fibres, and any finite set $F$,
if $\Phi(g(n)) < \Phi(n)$ for all $n \in D \setminus F$, then with $S = k^N$,
$B_F = \max\{\Phi(g(f)) \mid f \in F \cap D\}$ (0 if empty) and $C = S^2k^2 + S^2k + SkB_F + S$,
$g^j(n) \le Cn + C$ for all $n \ge 1$ and $j$ with $g^0(n), \dots, g^{j-1}(n) \in D$.
The written proof's "$D \subseteq \mathbb N_{\ge 1}$, $g \colon D \to \mathbb N_{\ge 1}$" is not imposed (the proof does not use it; the statement is stronger). -/
def ab_gen_stmt.{u} : Prop :=
  ∀ (D : Set ℕ) (g : ℕ → ℕ) (k : ℕ) (σ : Type u) [Fintype σ] (N : DFA (ℕ × ℕ) σ)
    (Φ : ℕ → ℕ) (F : Finset ℕ),
    2 ≤ k → GraphRecognizedBy k Φ N → (∀ v, (Φ ⁻¹' {v}).Finite) →
    (∀ n ∈ D, n ∉ F → Φ (g n) < Φ n) →
    ∀ n j, 1 ≤ n → (∀ i < j, g^[i] n ∈ D) →
      g^[j] n ≤
        (k ^ Fintype.card σ * k ^ Fintype.card σ * k * k + k ^ Fintype.card σ * k ^ Fintype.card σ * k
          + k ^ Fintype.card σ * k * (F.filter (· ∈ D)).sup (fun f => Φ (g f))
          + k ^ Fintype.card σ) * n +
        (k ^ Fintype.card σ * k ^ Fintype.card σ * k * k + k ^ Fintype.card σ * k ^ Fintype.card σ * k
          + k ^ Fintype.card σ * k * (F.filter (· ∈ D)).sup (fun f => Φ (g f))
          + k ^ Fintype.card σ)

/-- The form (a) ⇒ (b) of proposition `F7.ab_gen_stmt` (only the existence of the constant). Written with `KRecognizable`. -/
def ab_gen_exists_stmt : Prop :=
  ∀ (D : Set ℕ) (g : ℕ → ℕ) (k : ℕ) (Φ : ℕ → ℕ) (F : Finset ℕ),
    2 ≤ k → KRecognizable k Φ → (∀ v, (Φ ⁻¹' {v}).Finite) →
    (∀ n ∈ D, n ∉ F → Φ (g n) < Φ n) →
    ∃ C : ℕ, ∀ n j, 1 ≤ n → (∀ i < j, g^[i] n ∈ D) → g^[j] n ≤ C * n + C

/-! ## §5 Proposition `F7.ca_gen` -/

/-- Proposition `F7.ca_gen`: for a map of $\mathcal F^-(M)$ (single-valued; (F1) is only $A \ge 1$) with neither an expanding cycle nor a neutral cycle,
(a″), hence (a′), (a), (b). -/
def ca_gen_stmt : Prop :=
  ∀ (M : ℕ) (G : NDMap M), G.Det → G.NoExpanding → G.NoNeutral →
    G.CondA'' ∧ G.CondA' ∧ G.CondA ∧ G.CondB

/-- The generalization of `F7.ca_gen` to nondeterministic families (neither single-valuedness nor the gcd is imposed; stronger than the written proof's claim, and it also contains another contracting-case claim of the written proof). -/
def ca_nd_stmt : Prop :=
  ∀ (M : ℕ) (G : NDMap M), G.NoExpanding → G.NoNeutral →
    G.CondA'' ∧ G.CondA' ∧ G.CondA ∧ G.CondB

/-! ## §6 Example `F7.rel_*` -/

/-- The map $g_h$ of example `F7.rel_*`: $M = 2$, class 0 halts, class 1 has the branch $(3, 1, 2)$ ($(3x+1)/2$ at odd $x$). -/
def gh : FMap 2 where
  br s := if (s : ℕ) = 1 then some ⟨3, 1, 2⟩ else none
  two_le := le_rfl
  F1 s β h := by
    split_ifs at h
    · cases h; exact ⟨by norm_num, by decide⟩
  F2 s β h := by
    split_ifs at h
    · cases h; exact ⟨by norm_num, dvd_rfl⟩
  F3 s β h := by
    split_ifs at h with hs
    · cases h; rw [hs]; norm_num
  F4 s β h := by
    split_ifs at h
    · cases h; intro x hx _; push_cast; omega

/-- The relation $R_h$ of example `F7.rel_*` (`R y x` means "$y$ is below $x$"): $x$ is odd and $2y = 3x + 1$. -/
def Rh (y x : ℕ) : Prop := x % 2 = 1 ∧ 2 * y = 3 * x + 1

/-- `F7.rel_*` (i): $g_h$ halts at every positive integer ($g_h \in \mathcal F(2)$ is given by the type). -/
def rel_i_stmt : Prop := gh.AllHalt

/-- `F7.rel_*` (ii): $\Gamma(g_h)$ has only the vertex 1 and the loop $1 \to 1$, the loop is expanding, and (a) and (b) fail. -/
def rel_ii_stmt : Prop :=
  (∀ s : Fin 2, gh.ActiveClass s ↔ (s : ℕ) = 1) ∧
  (∀ s t : Fin 2, gh.Edge s t ↔ ((s : ℕ) = 1 ∧ (t : ℕ) = 1)) ∧
    gh.ClosedWalk 1 (fun _ => 1) ∧ gh.prodA 1 (fun _ => 1) = 3 ∧ gh.prodD 1 (fun _ => 1) = 2 ∧ ¬ gh.CondC ∧
    ¬ gh.CondA ∧ ¬ gh.CondB

/-- `F7.rel_*` (iii): $R_h$ is automatic with least-significant-digit alignment in every base $k \ge 2$ (the state type is `Type`, as in `KRecognizable`), irreflexive, well-founded, and $R_h(g_h(x), x)$ at the active points. -/
def rel_iii_stmt : Prop :=
  (∀ k, 2 ≤ k → ∃ (τ : Type) (_ : Fintype τ) (N : DFA (ℕ × ℕ) τ), RelRecognizedBy k Rh N) ∧
    (∀ x, ¬ Rh x x) ∧ WellFounded Rh ∧ ∀ x, gh.Active x → Rh (gh.step x) x

/-- The reading of `F7.rel_*`: from (a) in the form of a relation without transitivity (automatic in every base $k \ge 2$, irreflexive, well-founded, descent at every step),
neither (b) nor (c) follows. -/
def rel_reading_stmt : Prop :=
  ¬ ∀ (M : ℕ) (g : FMap M) (R : ℕ → ℕ → Prop),
      (∀ k, 2 ≤ k → ∃ (τ : Type) (_ : Fintype τ) (N : DFA (ℕ × ℕ) τ), RelRecognizedBy k R N) →
      (∀ x, ¬ R x x) → WellFounded R → (∀ x, g.Active x → R (g.step x) x) →
      g.CondB ∨ g.CondC

/-! ## §7 Proposition `F7.z44_B*` -/

/-- `F7.z44_B1`: for a neutral cycle of $\mathcal F^{\mathrm{nd}}(M)$, $T(w) \ge 0$ and $T(w) \equiv 0 \pmod M$. -/
def z44_B1_stmt : Prop :=
  ∀ (M : ℕ) (G : NDMap M), G.CopF1 → ∀ L p q, G.ClosedWalk L p q →
    lprodA L q = lprodD L q → 0 ≤ lsumB L q ∧ (M : ℤ) ∣ lsumB L q

/-- `F7.z44_B2`: (b) ⟺ there is no expanding cycle and every neutral cycle has $T(w) = 0$ (no hypothesis on neutral cycles). -/
def z44_B2_stmt : Prop :=
  ∀ (M : ℕ) (G : NDMap M), G.CopF1 →
    (G.CondB ↔ G.NoExpanding ∧
      ∀ L p q, G.ClosedWalk L p q → lprodA L q = lprodD L q → lsumB L q = 0)

/-- `F7.z44_B3`: (b)$_G$ ⟺ (b)$_{g_\sigma}$ for every class-wise choice $\sigma$ ($g_\sigma \in \mathcal F(M)$). -/
def z44_B3_stmt : Prop :=
  ∀ (M : ℕ) (G : NDMap M) (hcop : G.CopF1),
    (G.CondB ↔ ∀ (σ : Fin M → Branch) (hσ : G.IsSel σ), (G.toFMap hcop σ hσ).CondB)

/-! ## §8 Theorem `F7.z44_D` -/

/-- Theorem `F7.z44_D`: in $\mathcal F^{\mathrm{nd}}(M)$, if there is no neutral cycle, then (a), (a′), (a″), (b), (c) are equivalent. -/
def z44_D_stmt : Prop :=
  ∀ (M : ℕ) (G : NDMap M), G.CopF1 → G.NoNeutral →
    (G.CondA ↔ G.CondB) ∧ (G.CondB ↔ G.CondC) ∧ (G.CondA ↔ G.CondA') ∧ (G.CondA ↔ G.CondA'')

/-- The halting version of theorem `F7.z44_D`: (H∀) in place of the absence of neutral cycles. -/
def z44_D_halt_stmt : Prop :=
  ∀ (M : ℕ) (G : NDMap M), G.CopF1 → G.HaltsAll →
    (G.CondA ↔ G.CondB) ∧ (G.CondB ↔ G.CondC) ∧ (G.CondA ↔ G.CondA') ∧ (G.CondA ↔ G.CondA'')

/-- The consequence of counterexample `F7.z44_cex`: if halting is read as (H∃), the last sentence of theorem `F7.z44_D` is false. -/
def z44_cex_stmt : Prop :=
  ¬ ∀ (M : ℕ) (G : NDMap M), G.CopF1 → G.HaltsSome → (G.CondA ↔ G.CondB)

/-- The branches of counterexample `F7.z44_cex`: $M = 4$, classes 0, 1, 2 halt (empty set), $B_3 = \{(1,0,1), (1,-1,2)\}$
($x \mapsto x$ and $x \mapsto (x-1)/2$ for $x$ in class 3). -/
noncomputable def cexBr : Fin 4 → Finset Branch := by
  classical
  exact fun s => if (s : ℕ) = 3 then {(⟨1, 0, 1⟩ : Branch), (⟨1, -1, 2⟩ : Branch)} else ∅

/-- The concrete facts of counterexample `F7.z44_cex`: there is a $G \in \mathcal F^{\mathrm{nd}}(4)$ with branches `cexBr` such that
(H∃) is true, (H∀) is false, there is a neutral cycle, (b) and (c) are true, and (a) is false. -/
def z44_cex_detail_stmt : Prop :=
  ∃ G : NDMap 4, (∀ s, G.br s = cexBr s) ∧ G.CopF1 ∧ G.HaltsSome ∧ ¬ G.HaltsAll ∧
    ¬ G.NoNeutral ∧ G.CondB ∧ G.CondC ∧ ¬ G.CondA

end Collatz.Buchi.R3.F7
