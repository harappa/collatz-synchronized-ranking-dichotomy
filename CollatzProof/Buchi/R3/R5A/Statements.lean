import CollatzProof.Buchi.R3.F7.Statements
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# R5A statements for the accompanying paper

The statements follow the written proof, with its corrections incorporated.


Correspondence:

* The theorem on finite trees (equivalence when the tree is finite): `r5A_stmt`; the check ("determined by a finite procedure"): `r5A_dec_stmt`.
* Parts 1–5 of the proposition on the growth rate $\gamma$: `r5C_1_stmt`, `r5C_2_stmt`, `r5C_3_stmt`, `r5C_4_stmt`, `r5C_5_stmt`.
* The proposition on the modulus (and the equivalent formula): `r5D_stmt`.
* The proposition on $\gamma > 1$ (and its corollaries, $\mathcal O \subseteq \{\gamma = 1\}$): `r5I_stmt`, `r5I_O_stmt`, `r5I_cor_stmt`.
* Parts 1–4 of the proposition used in the chain: `r5B_1_stmt`, `r5B_2_stmt`, `r5B_3_stmt`, `r5B_4_stmt`. Lemma 1′: `lemma1p_stmt`;
  Lemmas 2 and 4 (positive-integer form): `lemma24_stmt`. Existence and uniqueness of the return map $R_{\le S_0}$ (`r5B_3_stmt`):
  `truncRet_exists_stmt`, `truncRet_unique_stmt`. $\gamma$ is a limit (Fekete): `gam_tendsto_stmt`.

**Family**: (P2): $p$ is prime, $K \ge 1$, $M' \ge 2$, $\gcd(p, M') = 1$, $M = p^KM'$, and each class $s \bmod M$ has a branch $(A_s, b_s, d_s)$
((G1) $A_s \ge 1$, $\gcd(A_s, d_s) = 1$; (F2) $d_s \mid M$; (F3) $d_s \mid A_ss + b_s$; (F4) $A_sx + b_s \ge d_s$ at positive points of the class),
$\gcd(A_s, M') = 1$ for every branch, and **every class is active** (no halting classes; the written proof treats them only in a proof sketch, which is outside the scope).

**Formulations not equivalent to the written proof (before, after, reason)**. In logical content each is equivalent to the written proof or stronger. In the computability part, the
statements of this file alone are weaker than the written proof, but **with the three equivalences of `R5A/Finite.lean` (items 1–3) they are made equivalent to the written proof** (see the item
on "determined by a finite procedure" and "confirmable by a search that stops when it holds" below.
The statements of this file are unchanged).
* Before: the written proof states things for points of $\hat{\mathbb Z}_M$ (and of $\hat{\mathbb Z}_{MN}$ in `r5D`) (the tree is finite $:\iff B = \emptyset$, a nonnegative loop is
  a sequence of classes traced by a point of $\hat{\mathbb Z}_M$, and $\Lambda_L$ is the maximum over $\hat{\mathbb Z}_M$). After: stated **on the positive integers**. Finiteness of the tree is
  (iii) of Lemma 2, "$\sigma$ is bounded on the positive integers" (`TreeFinite`); a nonnegative loop is a word traced by a positive integer $u$ (`NonnegLoopAt u t`);
  $\Lambda_L$ is the maximum over the positive integers (`LamMax`, the maximum over the representatives $1, \dots, M^L$ modulo $M^L$). Reason: projective limits are not built
  in Lean. Equivalence follows from Lemma 2 of the written proof ((i)⇔(iii)), from the facts that the tracing conditions are open and closed and that the positive integers are dense,
  and from the opening of the growth-rate proposition ($\lambda_L$ is a function of the class $\bmod N_L$). Steps of the proof that use points of $\hat{\mathbb Z}_M$ (König, compactness) are
  replaced in the implementation by König's lemma on the tree of residue classes (Mathlib's `exists_seq_forall_proj_of_forall_finite`).
* Before: condition 3 of `r5A_stmt`, "(a″) (modulus $N = M_\phi := p^{(j+1)K}M'^{(j+1)S}$, $j$ determined by the proof)". After: both "(a″) for some multiple $N$ of $M$" and
  "(a″) modulo $p^{(j+1)K}M'^{(j+1)S}$ for some $j$" ($S$ = `sigMax`) are put into the chain of equivalences (`r5A_stmt`). Reason: $j$ is
  a constant of the construction (treated as in H1's `y5_1_2_stmt`), following the correction "(a″) for some multiple $N$ of $M$ (in particular one can take $N = M_\phi$)".
* Before: "determined by a finite procedure" in `r5A_stmt`, and "confirmable by a search that stops when it holds" in `r5C_3_stmt` and `r5I_stmt`. After: computability (`Computable`) is not put into the statements; as in H1's
  `y5_1_4_stmt`, they are written in the forms "existence of an upper bound for the stopping of the parallel run", "the two do not happen together", "a finite check suffices"
  (`r5A_dec_stmt`, `r5C_3_stmt`, `r5I_cor_stmt`). `LamMax` is a maximum over a finite set (a computable formula).
  **The statements of this file alone are weaker than the written proof in the computability part**: only `TreeCheck`, `LoopCheck`, `LamMax` enter the statements as finite checks,
  while $\Gamma(R)$ and $\Gamma(R_{\le S_0})$ are given by `IsTruncRet` (a condition on all positive integers), and `FG N` by closed walks of unbounded length and $\exists x$.
  "The parallel run stops" is a logical disjunction, and that each step is a finite computation is not in the statements.
  **Made equivalent to the written proof in `R5A/Finite.lean`** (proved): `truncRet_check_stmt` (`IsTruncRet` is equivalent to the finite check on the representatives $1 \le u \le 2p^KM'^{S_0}$),
  `fineEdge_bound_stmt` (realized edges are exhausted by the search over $x \le N(p^KM' + 1)$), and `FG_bound_stmt` ((FG) is determined by closed walks
  of length at most $N$). In addition, `LamMax_spec_stmt` (`LamMax` is the maximum of $\lambda_L$ over the positive integers) and
  `r5D_cor_stmt` (the corollary of `r5D_stmt`). Lean's `Computable` is not used: reading "each step is equivalent to a finite check" as expressing computability is an informal judgement, not a theorem.
* Before: $\gamma := \lim_L\Lambda_L^{1/L}$ (it exists by Fekete and equals the $\inf$). After: `gam` is defined as $\inf_{L \ge 1}\Lambda_L^{1/L}$, and
  the fact that it is a limit is separated into `gam_tendsto_stmt`.
* Before: an edge of (FG) is "when some positive point of the class $s$ is mapped into the class $t$, that is, $t \equiv \theta_s \pmod{N/d_s}$". After: defined by the first half,
  "realized edge" (`FineEdge`; the same as H1's `RealEdge`). Equivalence with the second half is a lemma of the proof.
* Before: $\Gamma(R_{\le S_0})$. After: an `FMap (p ^ K * M' ^ S0)` carrying the branches of $R_{\le S_0}$ is characterized by `IsTruncRet` (treated as H1's `IsReturnMap`),
  and existence and uniqueness are separate statements. The evidence `ExpTrunc` for `r5B_3_stmt` is read with "there is", and (c$_R$) with "every".
* Lemma 1′: the modulus $p^{K+N_p}\prod_q q^{v_q(M)+N_q}$ ($\sum_{m<l}v_q(d_{s_m}) \le N_q$) of the written proof is written with an arbitrary $Q$ satisfying "$M'\prod_{m<l}d'_{s_m} \mid Q$ for $l < i$"
  and the modulus $p^{K+N_p}Q$ (the modulus of the written proof is one such $Q$, so the statement is equivalent to or stronger than the written proof).

Range of bases: (a′) is for **every base $k \ge 2$** (both bases that are powers of 2 and bases that are not; there is no case split). (a) is "some base".
The alignment is least-significant-digit alignment (`Collatz.Buchi.encPair`, the definition `def:automatic` of the accompanying paper). The rank is in the form of a function $\Phi$ (the relation is the pullback of $<$,
transitive, irreflexive and well-founded). At every step, finitely many exceptions. (b) is the linear bound on excursions, and (R) is a rank with no restriction at all.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

/-! ## §1 The family (P2) (every class active) -/

/-- The subclass (P2) of the family $\mathcal G(M)$ of the written proof, with **every class active**. The modulus is $M = p^KM'$
($p$ prime, $K \ge 1$, $M' \ge 2$, $\gcd(p, M') = 1$). Each class $s$ has a branch $(A_s, b_s, d_s)$: (G1) $A_s \ge 1$,
$\gcd(A_s, d_s) = 1$; (F2) $d_s \ge 1$, $d_s \mid M$; (F3) $d_s \mid A_ss + b_s$; (F4) $A_sx + b_s \ge d_s$ at positive points of the class;
(P2) $\gcd(A_s, M') = 1$. Coprimality of the multiplier and $p$ is not imposed. -/
structure P2Map (p K M' : ℕ) where
  br : Fin (p ^ K * M') → Branch
  prime : p.Prime
  one_le_K : 1 ≤ K
  two_le_M' : 2 ≤ M'
  copM' : Nat.Coprime p M'
  /-- (G1) -/
  G1 : ∀ s : Fin (p ^ K * M'), 1 ≤ (br s).A ∧ Nat.Coprime (br s).A (br s).d
  /-- (F2) -/
  F2 : ∀ s : Fin (p ^ K * M'), 1 ≤ (br s).d ∧ (br s).d ∣ p ^ K * M'
  /-- (F3) -/
  F3 : ∀ s : Fin (p ^ K * M'), ((br s).d : ℤ) ∣ ((br s).A : ℤ) * ((s : ℕ) : ℤ) + (br s).b
  /-- (F4) -/
  F4 : ∀ s : Fin (p ^ K * M'), ∀ x : ℕ, 1 ≤ x → x % (p ^ K * M') = (s : ℕ) →
    ((br s).d : ℤ) ≤ ((br s).A : ℤ) * (x : ℤ) + (br s).b
  /-- (P2) Among the primes of the modulus, only $p$ may divide a multiplier. -/
  P2 : ∀ s : Fin (p ^ K * M'), Nat.Coprime (br s).A M'

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-- The class $x \bmod M$ ($M = p^KM'$). -/
def cls (x : ℕ) : Fin (p ^ K * M') :=
  ⟨x % (p ^ K * M'), Nat.mod_lt _ (Nat.mul_pos (pow_pos G.prime.pos K) (by have := G.two_le_M'; omega))⟩

/-- The map $g$ ($(A_sx + b_s)/d_s$ at a positive point $x$, $s = x \bmod M$). The value at `x = 0` is not used. -/
def step (x : ℕ) : ℕ := brApp (G.br (G.cls x)) x

/-- The level $\iota(s) = e_s - v_s = v_p(A_s) - v_p(d_s)$. -/
noncomputable def iota (s : Fin (p ^ K * M')) : ℤ :=
  (padicValNat p (G.br s).A : ℤ) - (padicValNat p (G.br s).d : ℤ)

/-- The level $\iota_i(u) = \sum_{l<i}\iota(u_l \bmod M)$. -/
noncomputable def lev (u i : ℕ) : ℤ := ∑ l ∈ Finset.range i, G.iota (G.cls (G.step^[l] u))

/-- The slope $A_s/d_s$ of a branch. -/
def slope (s : Fin (p ^ K * M')) : ℚ := ((G.br s).A : ℚ) / ((G.br s).d : ℚ)

/-- The real slope $\lambda_i(u) = \prod_{l<i}A_{u_l}/d_{u_l}$. -/
def lam (u i : ℕ) : ℚ := ∏ l ∈ Finset.range i, G.slope (G.cls (G.step^[l] u))

/-- $d'_s = d_s/p^{v_s}$ (the part of the division by the primes of $M'$). -/
noncomputable def dq (s : Fin (p ^ K * M')) : ℕ := (G.br s).d / p ^ padicValNat p (G.br s).d

/-- $D'_l(u) = \prod_{m<l}d'_{u_m}$. -/
noncomputable def dqProd (u l : ℕ) : ℕ := ∏ m ∈ Finset.range l, G.dq (G.cls (G.step^[m] u))

/-! ## §2 First return, finiteness of the tree, nonnegative loops -/

/-- $\sigma(u) \le S$: $\iota_s(u) < 0$ for some $1 \le s \le S$. -/
def RetLe (u S : ℕ) : Prop := ∃ s, 1 ≤ s ∧ s ≤ S ∧ G.lev u s < 0

/-- $\sigma(u) < \infty$. -/
def HasRet (u : ℕ) : Prop := ∃ s, 1 ≤ s ∧ G.lev u s < 0

open Classical in
/-- First return $\sigma(u) = \min\{s \ge 1 \mid \iota_s(u) < 0\}$ (0 if there is none; used only at points with $\sigma(u) < \infty$). -/
noncomputable def sig (u : ℕ) : ℕ := if h : G.HasRet u then Nat.find h else 0

/-- The return map $R(u) = g^{\sigma(u)}(u)$. -/
noncomputable def retMap (u : ℕ) : ℕ := G.step^[G.sig u] u

/-- **The branching tree is finite**: $\sigma$ is bounded on the positive integers ((iii) of Lemma 2 of the written proof; equivalent to the definition $B = \emptyset$ ((i)) of the written proof). -/
def TreeFinite : Prop := ∃ S, ∀ u, 1 ≤ u → G.RetLe u S

open Classical in
/-- $S = \max\sigma$ (when the tree is finite, the least upper bound of $\sigma$ on the positive integers; 0 otherwise). -/
noncomputable def sigMax : ℕ := if h : G.TreeFinite then Nat.find h else 0

/-- A **nonnegative loop** of length $t$ traced by a positive integer $u$: $t \ge 1$, $\iota_l(u) \ge 0$ for $1 \le l \le t$, and
$u_t \equiv u \pmod M$. The real slope is $\mu = \lambda_t(u)$. (The written proof uses a sequence of classes traced by a point of $\hat{\mathbb Z}_M$. The tracing condition is a condition on classes
modulo $p^KM'^{t+1}$, so it is the same as for words traced by positive integers.) -/
def NonnegLoopAt (u t : ℕ) : Prop :=
  1 ≤ t ∧ (∀ l, 1 ≤ l → l ≤ t → 0 ≤ G.lev u l) ∧ G.cls (G.step^[t] u) = G.cls u

/-- Neutral loop (evidence for `r5B_1_stmt`): a nonnegative loop with $\mu = 1$. -/
def NeutralLoop : Prop := ∃ u t, 1 ≤ u ∧ G.NonnegLoopAt u t ∧ G.lam u t = 1

/-- Expanding loop (evidence for `r5B_2_stmt`): a nonnegative loop with $\mu > 1$. -/
def ExpLoop : Prop := ∃ u t, 1 ≤ u ∧ G.NonnegLoopAt u t ∧ 1 < G.lam u t

/-! ## §3 The truncated return map $R_{\le S_0}$ (`r5B_3_stmt`) -/

/-- `gR` is a map in $\mathcal F(p^KM'^{S_0})$ carrying the branches of $R_{\le S_0}$: the class $u \bmod p^KM'^{S_0}$ is active if and only if
$\sigma(u) \le S_0$, and then $g_R(u) = R(u) = g^{\sigma(u)}(u)$ (the other classes are halt). -/
def IsTruncRet (S0 : ℕ) (gR : FMap (p ^ K * M' ^ S0)) : Prop :=
  ∀ u, 1 ≤ u → (((gR.br (gR.cls u)).isSome ↔ G.RetLe u S0) ∧ (G.RetLe u S0 → gR.step u = G.retMap u))

/-- Evidence for `r5B_3_stmt`: for some $S_0 \ge 1$, $\Gamma(R_{\le S_0})$ has an expanding cycle. -/
def ExpTrunc : Prop :=
  ∃ S0, 1 ≤ S0 ∧ ∃ gR : FMap (p ^ K * M' ^ S0), G.IsTruncRet S0 gR ∧ ¬ gR.NoExpanding

/-! ## §4 Conditions -/

/-- Synchronous rank in base $k$: a $k$-automatic graph (least-significant-digit alignment), finite fibres, and descent at every step at positive points outside a finite set $F$. -/
def SyncRank (k : ℕ) : Prop :=
  ∃ Φ : ℕ → ℕ, KRecognizable k Φ ∧ (∀ v, (Φ ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → Φ (G.step n) < Φ n

/-- (a) For some base $k \ge 2$. -/
def CondA : Prop := ∃ k, 2 ≤ k ∧ G.SyncRank k

/-- (a′) For every base $k \ge 2$. -/
def CondA' : Prop := ∀ k, 2 ≤ k → G.SyncRank k

/-- The linear form per class modulo $N$, $a_{n \bmod N}n + c_{n \bmod N}$ (natural-number coefficients; only the values of $a, c$ on $[0, N)$ are used). -/
def affMod (N : ℕ) (a c : ℕ → ℕ) (n : ℕ) : ℕ := a (n % N) * n + c (n % N)

/-- (a″) modulo $N$ (a positive multiple of $M$): a rank given by a linear form per class (finite fibres, at every step, finitely many exceptions). -/
def CondA''Mod (N : ℕ) : Prop :=
  0 < N ∧ p ^ K * M' ∣ N ∧ ∃ a c : ℕ → ℕ, (∀ v, (affMod N a c ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → affMod N a c (G.step n) < affMod N a c n

/-- (b) Excursions are linearly bounded. -/
def CondB : Prop := ∃ C : ℕ, ∀ n j, 1 ≤ n → G.step^[j] n ≤ C * n + C

/-- (R) A rank with no restriction at all (neither automaticity nor finite fibres is assumed; at every step, finitely many exceptions). -/
def CondR : Prop := ∃ Φ : ℕ → ℕ, ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → Φ (G.step n) < Φ n

/-- (c$_R$): when the tree is finite, $\Gamma(R)$ ($R = R_{\le S}$, $S = \max\sigma$, modulus $M_R = p^KM'^S$) has no expanding cycle
(for every `FMap` carrying the branches of the return map). -/
def CondCR : Prop :=
  ∀ gR : FMap (p ^ K * M' ^ G.sigMax), G.IsTruncRet G.sigMax gR → gR.CondC

/-! ## §5 The graph $\Gamma_N(g)$ of the finer modulus and (FG) -/

/-- Realized edge $s \to t$ of $\Gamma_N(g)$ ($s, t$ are the representatives in $[0, N)$ of classes $\bmod N$): some positive point of the class $s$ is mapped into the class $t$. -/
def FineEdge (N s t : ℕ) : Prop := ∃ x, 1 ≤ x ∧ x % N = s ∧ G.step x % N = t

/-- The numerator $\prod_{i<L}A_{q_i}$ of the weight of the vertex sequence `q` (the branch of the class $q_i \bmod N$ is the branch of $q_i \bmod M$). -/
def fA (L : ℕ) (q : ℕ → ℕ) : ℕ := ∏ i ∈ Finset.range L, (G.br (G.cls (q i))).A

/-- The denominator $\prod_{i<L}d_{q_i}$ of the weight. -/
def fD (L : ℕ) (q : ℕ → ℕ) : ℕ := ∏ i ∈ Finset.range L, (G.br (G.cls (q i))).d

/-- **(FG)** modulo $N$ (a positive multiple of $M$): $\Gamma_N(g)$ has neither an expanding cycle nor a neutral cycle (the product of weights is $< 1$ for every
closed walk). -/
def FG (N : ℕ) : Prop :=
  0 < N ∧ p ^ K * M' ∣ N ∧
    ∀ L (q : ℕ → ℕ), 1 ≤ L → q L = q 0 → (∀ i < L, G.FineEdge N (q i) (q (i + 1))) → G.fA L q < G.fD L q

/-! ## §6 The maximal growth rate $\gamma$ -/

/-- $\Lambda_L = \max_{x}\lambda_L(x)$ (the maximum over the positive integers; $\lambda_L$ is a function of the class $\bmod N_L = M^L$, so it equals the maximum over the representatives
$1, \dots, M^L$; the formula is this finite maximum). -/
def LamMax (L : ℕ) : ℚ :=
  (Finset.range ((p ^ K * M') ^ L)).sup'
    ⟨0, Finset.mem_range.mpr
      (pow_pos (Nat.mul_pos (pow_pos G.prime.pos K) (by have := G.two_le_M'; omega)) L)⟩
    (fun n => G.lam (n + 1) L)

/-- $\gamma = \inf_{L \ge 1}\Lambda_L^{1/L}$ ($\Lambda$ is submultiplicative, so by Fekete it equals the limit: `gam_tendsto_stmt`). -/
noncomputable def gam : ℝ :=
  sInf ((fun L : ℕ => ((G.LamMax L : ℚ) : ℝ) ^ ((1 : ℝ) / (L : ℝ))) '' Set.Ici 1)

/-- The unresolved subclass $\mathcal O$ of the written proof: maps whose tree is infinite and which have none of the three kinds of evidence of `r5B_1_stmt`–`r5B_3_stmt` and no (FG). -/
def InO : Prop :=
  ¬ G.TreeFinite ∧ (¬ ∃ N, G.FG N) ∧ ¬ G.NeutralLoop ∧ ¬ G.ExpLoop ∧ ¬ G.ExpTrunc

/-! ## §7 Finite checks (`r5A_dec_stmt`) -/

/-- Finite check for finiteness of the tree: $\sigma(u) \le T$ for every representative $1 \le u \le p^KM'^T$ (in the written proof, $\{\sigma \le T\}$ is
a union of classes modulo $p^KM'^T$). -/
def TreeCheck (T : ℕ) : Prop := ∀ u, 1 ≤ u → u ≤ p ^ K * M' ^ T → G.RetLe u T

/-- Finite check for nonnegative loops: a nonnegative loop of length $t \le T$ at a representative $1 \le u \le p^KM'^{T+1}$. -/
def LoopCheck (T : ℕ) : Prop := ∃ u t, 1 ≤ u ∧ u ≤ p ^ K * M' ^ (T + 1) ∧ t ≤ T ∧ G.NonnegLoopAt u t

end P2Map

/-! ## §8 Lemma 1′, Lemmas 2/4, return maps -/

/-- Lemma 1′ of the written proof: for $u, u' \ge 1$, $i$, $N_p$, $Q$, if $M'\prod_{m<l}d'_{u_m} \mid Q$ and
$\iota_l(u) \ge -N_p$ for $l < i$, and $u \equiv u' \pmod{p^{K+N_p}Q}$, then $u'_l$ is in the same class as $u_l$ (same branch) for $l < i$, and
$u_l - u'_l = \lambda_l(u)(u - u')$ for $l \le i$. (The modulus $p^{K+N_p}\prod_q q^{v_q(M) + N_q}$ of the written proof is one such $Q$.) -/
def lemma1p_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (Np Q i u u' : ℕ), 1 ≤ u → 1 ≤ u' →
    (∀ l < i, M' * G.dqProd u l ∣ Q) → (∀ l < i, -(Np : ℤ) ≤ G.lev u l) →
    Nat.ModEq (p ^ (K + Np) * Q) u u' →
    (∀ l < i, G.cls (G.step^[l] u') = G.cls (G.step^[l] u)) ∧
    (∀ l ≤ i, ((G.step^[l] u : ℕ) : ℚ) - ((G.step^[l] u' : ℕ) : ℚ) = G.lam u l * ((u : ℚ) - (u' : ℚ)))

/-- Lemmas 2 and 4 of the written proof (positive-integer form): the tree is infinite ($\sigma$ is not bounded on the positive integers) if and only if there is a nonnegative loop
traced by a positive integer. (Written proof: (i) $B = \emptyset$ ⇔ (iii) $\sigma$ is bounded on the positive integers; $B \ne \emptyset$ ⇔ a nonnegative loop.) -/
def lemma24_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), ¬ G.TreeFinite ↔ ∃ u t, 1 ≤ u ∧ G.NonnegLoopAt u t

/-- The $R_{\le S_0}$ of the written proof (also in `r5B_3_stmt`): if $S_0 \ge 1$, there is a map in $\mathcal F(p^KM'^{S_0})$ carrying the branches of $R_{\le S_0}$,
and all its branches have $d_R \ge p$ (in particular $\Gamma(R_{\le S_0})$ has no neutral cycle). -/
def truncRet_exists_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (S0 : ℕ), 1 ≤ S0 →
    ∃ gR : FMap (p ^ K * M' ^ S0), G.IsTruncRet S0 gR ∧ (∀ c β, gR.br c = some β → p ≤ β.d) ∧ gR.NoNeutral

/-- Supplement to the statement (the written proof treats $R_{\le S_0}$ as a single map): there is only one map carrying the branches of $R_{\le S_0}$. -/
def truncRet_unique_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (S0 : ℕ) (g₁ g₂ : FMap (p ^ K * M' ^ S0)),
    G.IsTruncRet S0 g₁ → G.IsTruncRet S0 g₂ → g₁.br = g₂.br

/-- Reading of the definition of $\gamma$ (Fekete): $\Lambda_L^{1/L} \to \gamma$. -/
def gam_tendsto_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    Filter.Tendsto (fun L : ℕ => ((G.LamMax L : ℚ) : ℝ) ^ ((1 : ℝ) / (L : ℝ))) Filter.atTop (nhds G.gam)

/-! ## §9 The proposition with parts `r5B_1_stmt`–`r5B_4_stmt` (used in the chain) -/

/-- `r5B_1_stmt`: if there is a neutral loop, (R) fails. -/
def r5B_1_stmt : Prop := ∀ (p K M' : ℕ) (G : P2Map p K M'), G.NeutralLoop → ¬ G.CondR

/-- `r5B_2_stmt`: if there is an expanding loop, (b) fails, and (a), (a′), (a″) (for every modulus) also fail. -/
def r5B_2_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), G.ExpLoop →
    ¬ G.CondB ∧ ¬ G.CondA ∧ ¬ G.CondA' ∧ ∀ N, ¬ G.CondA''Mod N

/-- `r5B_3_stmt`: if $\Gamma(R_{\le S_0})$ has an expanding cycle for some $S_0$, then neither (b) nor (a) holds. -/
def r5B_3_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), G.ExpTrunc →
    ¬ G.CondB ∧ ¬ G.CondA ∧ ¬ G.CondA' ∧ ∀ N, ¬ G.CondA''Mod N

/-- `r5B_4_stmt`: if (FG) holds modulo $N$, then (a″) holds modulo the same $N$, hence (a), (a′), (b). The tree may be infinite. -/
def r5B_4_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (N : ℕ), G.FG N →
    G.CondA''Mod N ∧ G.CondA ∧ G.CondA' ∧ G.CondB

/-! ## §10 The theorem on finite trees (`r5A_stmt`) -/

/-- The theorem on finite trees: under (P2), with every class active and the tree finite, the following are equivalent: (a), (a′), (a″) (for some modulus that is a multiple of $M$),
(a″) (modulo $M_\phi = p^{(j+1)K}M'^{(j+1)S}$ for some $j$, $S = \max\sigma$), (b), (c$_R$), (FG) (for some modulus that is a multiple of $M$).
(c$_R$) is for every `FMap` carrying the branches of the return map (existence is `truncRet_exists_stmt`, uniqueness is
`truncRet_unique_stmt`). -/
def r5A_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), G.TreeFinite →
    (G.CondA ↔ G.CondA') ∧ (G.CondA ↔ ∃ N, G.CondA''Mod N) ∧
    (G.CondA ↔ ∃ j, G.CondA''Mod (p ^ ((j + 1) * K) * M' ^ ((j + 1) * G.sigMax))) ∧
    (G.CondA ↔ G.CondB) ∧
    (∀ gR : FMap (p ^ K * M' ^ G.sigMax), G.IsTruncRet G.sigMax gR → (G.CondA ↔ gR.CondC)) ∧
    (G.CondA ↔ G.CondCR) ∧
    (G.CondA ↔ ∃ N, G.FG N)

/-- "Whether these hold is determined by a finite procedure" in the theorem `r5A_stmt` (the check of the written proof). Computability is not put into the statement;
as in H1's `y5_1_4_stmt`, it is written by the following four items (before, after and reason are in the header comment):
(i) for some $T$, "the finite check for finiteness of the tree" or "the finite check for nonnegative loops" passes (the parallel run stops; there is no upper bound for $T$),
(in the computability part, this file alone is weaker than the written proof; with the three equivalences of `Finite.lean` it is equivalent to the written proof: see the header comment)
(ii) the former check implies that the tree is finite, and the latter that it is infinite (the two do not both pass),
(iii) if the tree is finite, $S = \max\sigma$ is the least $T$ for which the check passes (it passes at $T = S$, and every $T$ for which it passes is at least $S$), and
it gives the upper bound $\sigma \le S$,
(iv) whether a map in $\mathcal F(m)$ has an expanding cycle is determined by closed walks of length at most $m$ (a finite check for $\Gamma(R)$). -/
def r5A_dec_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    (∃ T, G.TreeCheck T ∨ G.LoopCheck T) ∧
    (∀ T, G.TreeCheck T → G.TreeFinite) ∧ (∀ T, G.LoopCheck T → ¬ G.TreeFinite) ∧
    (G.TreeFinite → G.TreeCheck G.sigMax ∧ (∀ u, 1 ≤ u → G.RetLe u G.sigMax) ∧
      ∀ T, G.TreeCheck T → G.sigMax ≤ T) ∧
    ∀ (m : ℕ) (gR : FMap m), gR.NoExpanding ↔
      ∀ L, L ≤ m → ∀ q, gR.ClosedWalk L q → gR.prodA L q ≤ gR.prodD L q

/-! ## §11 The proposition on the growth rate (`r5C_1_stmt`–`r5C_5_stmt`) -/

/-- `r5C_1_stmt`: $\gamma < 1$ ⇔ (FG) for some multiple $N$ of $M$. ((⇐) is in the corrected form: estimated on the positive integers.) -/
def r5C_1_stmt : Prop := ∀ (p K M' : ℕ) (G : P2Map p K M'), G.gam < 1 ↔ ∃ N, G.FG N

/-- `r5C_2_stmt`: with the constant $C$ of (b), $\Lambda_L \le C$ for every $L$. Hence (b) ⇒ $\gamma \le 1$, and
if $\gamma > 1$, then (b), (a), (a′), (a″) (for every modulus) fail. -/
def r5C_2_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    (∀ C : ℕ, (∀ n j, 1 ≤ n → G.step^[j] n ≤ C * n + C) → ∀ L, G.LamMax L ≤ C) ∧
    (G.CondB → G.gam ≤ 1) ∧
    (1 < G.gam → ¬ G.CondB ∧ ¬ G.CondA ∧ ¬ G.CondA' ∧ ∀ N, ¬ G.CondA''Mod N)

/-- `r5C_3_stmt` ("$\gamma < 1$ is confirmable by a search that stops when it holds"): $\gamma < 1$ ⇔ $\Lambda_L < 1$ for some $L \ge 1$
($\Lambda_L$ is a finite maximum over the representatives modulo $N_L = M^L$, computed exactly as a fraction: the formula of `LamMax`). -/
def r5C_3_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), G.gam < 1 ↔ ∃ L, 1 ≤ L ∧ G.LamMax L < 1

/-- `r5C_4_stmt`: if there is evidence for `r5B_2_stmt` (an expanding loop) or for `r5B_3_stmt` (an expanding cycle of $\Gamma(R_{\le S_0})$), then $\gamma > 1$. -/
def r5C_4_stmt : Prop := ∀ (p K M' : ℕ) (G : P2Map p K M'), G.ExpLoop ∨ G.ExpTrunc → 1 < G.gam

/-- `r5C_5_stmt`: if the tree is finite, (a) ⇔ $\gamma < 1$. Even if the tree is infinite, $\gamma < 1$ ⇒ (a″) (for some modulus that is a multiple of $M$). -/
def r5C_5_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    (G.TreeFinite → (G.CondA ↔ G.gam < 1)) ∧ (G.gam < 1 → ∃ N, G.CondA''Mod N)

/-! ## §12 The proposition on the modulus (`r5D_stmt`) -/

/-- `r5D_stmt` (in the corrected form: $N$ may contain primes not dividing $M$): if (a″) holds modulo $N$, then $\gamma < 1$.
Hence ((a″) for some $N$) ⇔ ((FG) for some $N$) ⇔ $\gamma < 1$ (whether the tree is finite or infinite). -/
def r5D_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    (∀ N, G.CondA''Mod N → G.gam < 1) ∧
    ((∃ N, G.CondA''Mod N) ↔ ∃ N, G.FG N) ∧ ((∃ N, G.FG N) ↔ G.gam < 1)

/-! ## §13 The proposition on $\gamma > 1$ (`r5I_stmt`) -/

/-- `r5I_stmt`: $\gamma > 1$ ⇔ there is evidence for `r5B_2_stmt` (a nonnegative loop with $\mu > 1$) or for `r5B_3_stmt`
(an expanding cycle of $\Gamma(R_{\le S_0})$ for some $S_0$). -/
def r5I_stmt : Prop := ∀ (p K M' : ℕ) (G : P2Map p K M'), 1 < G.gam ↔ G.ExpLoop ∨ G.ExpTrunc

/-- A consequence of `r5I_stmt`: $\mathcal O \subseteq \{\gamma = 1\}$. -/
def r5I_O_stmt : Prop := ∀ (p K M' : ℕ) (G : P2Map p K M'), G.InO → G.gam = 1

/-- The corollary of `r5I_stmt`: if $\gamma \ne 1$, either the search for (FG) or the search for evidence (`r5B_2_stmt`, `r5B_3_stmt`) succeeds
(the parallel run stops; written as a logical disjunction, and the fact that each step of the search is a finite computation is put into the statements by the three equivalences of `Finite.lean`: see the header comment);
the former gives (a″) and (a), the latter gives the negations of (a) and (b), and the two do not both succeed. -/
def r5I_cor_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'),
    (G.gam ≠ 1 → (∃ N, G.FG N) ∨ G.ExpLoop ∨ G.ExpTrunc) ∧
    ((∃ N, G.FG N) → (∃ N, G.CondA''Mod N) ∧ G.CondA) ∧
    (G.ExpLoop ∨ G.ExpTrunc → ¬ G.CondA ∧ ¬ G.CondB) ∧
    ¬ ((∃ N, G.FG N) ∧ (G.ExpLoop ∨ G.ExpTrunc))

end Collatz.Buchi.R3.R5A
