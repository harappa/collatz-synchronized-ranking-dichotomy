import CollatzProof.Buchi.R3.F7.Statements
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Statements of `R3/H1`: the theorem `y5_1_*`, the corollary `y5_2_*`, and examples (accompanying paper)

Correspondence with the claims 1–6 of the written proof:


* 1. The first lemma: `lemma1_stmt`. Independence of the representative (the step "times per class"): `rep_indep_stmt`.
* 2. The second lemma (the return map): `lemma2_stmt`; uniqueness of the return map (a supplement to the statement): `return_unique_stmt`.
* 3. Parts 1–4 of the theorem: `y5_1_1_stmt`, `y5_1_2_stmt`, `y5_1_3_stmt`, `y5_1_4_stmt`.
* 4. The corollary: `y5_2_stmt`; the value of $J$ in its part 3: `y5_2_J_stmt`;
  and, accompanying it, "answer the question at the end of Section 7 of the second revision of the paper (in the paper: `Root.paper_outside_pow2_multiplier_answer`) affirmatively, in every base $k \ge 2$": `sharp_answer_stmt`.
* 5. The examples of `e1_stmt` and `e2_stmt`, and the relation with the proposition `pow2-mult`: `e1_stmt`, `e2_stmt`, `pow2_rel_stmt`.
* 6. The example `t2_stmt`, and its consequence (the proposition `prop:dicho-neutral-norank` is false outside the family): `t2_norank_false_stmt`.
  A supplement (not included in the final statements): `t2_noAffineMod2_stmt`.

**Change of scope from the written proof (before, after, reason)**:
* Before: the written proof allows halting classes (each branch of $\mathcal G(p^K)$ is, per class, halt or $(A_s, b_s, d_s)$).
  After: **all classes are active** (the field `br` of the structure `PMap` is a total function, so halting classes cannot be written).
  Reason: the formalization is restricted to the hypothesis "all classes are active".
  Hence $H(u) = \infty$ and $\rho = \sigma$, and the $P_t$ of the written proof
  (the extension of $R$ to the halting classes) does not appear.
* Part 4 of the theorem ("determined by a finite procedure") is written without computability (Mathlib's `Computable`) in the statement,
  as three items: (i) the existence of a bound on the halting of two one-sided searches run in parallel, (ii) the two negate each other, (iii) the check
  for expanding cycles of $\Gamma(R)$ is bounded to closed walks of length $\le p^K$ (the docstring of `y5_1_4_stmt`).
* Part 3 of the corollary is split into the form "(a″) for some $J$; if 5 holds, $J = K + 2E_\omega$ works"
  (`y5_2_stmt` and `y5_2_J_stmt`). As written in the written proof's statement, $E_\omega$ is not defined for maps for which 5 fails.
* The Lean map of the example `t2_stmt` is `PMap 2 1` with $K = 1$.

Range of bases: (a′) and `sharp_answer_stmt` concern **every base $k \ge 2$** (powers of 2 or not; no case split). (a) is "some base". The alignment is
least-significant-digit (`Collatz.Buchi.encPair`, the definition `def:automatic` of the accompanying paper); the other alignment is not treated. The rank
has the form of a function $\Phi$ (the relation is the pullback of $<$, transitive and well-founded). Descent at every step, with finitely many exceptions.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

/-! ## §1 The family $\mathcal G(p^K)$ (all classes active) -/

/-- The maps of the family $\mathcal G(M)$ of the written proof whose modulus is a prime power $M = p^K$ and in which **all classes are active**
(no halting classes). Each class $s$ has a branch $(A_s, b_s, d_s)$.
(G1) $A_s \ge 1$, $\gcd(A_s, d_s) = 1$. (F2) $d_s \ge 1$, $d_s \mid p^K$. (F3) $d_s \mid A_ss + b_s$. (F4) $A_sx + b_s \ge d_s$ at the
positive points of the class. Coprimality of the multiplier $A_s$ and the modulus ((F1) of the accompanying paper) is not imposed. -/
structure PMap (p K : ℕ) where
  br : Fin (p ^ K) → Branch
  prime : p.Prime
  one_le_K : 1 ≤ K
  /-- (G1) -/
  G1 : ∀ s : Fin (p ^ K), 1 ≤ (br s).A ∧ Nat.Coprime (br s).A (br s).d
  /-- (F2) -/
  F2 : ∀ s : Fin (p ^ K), 1 ≤ (br s).d ∧ (br s).d ∣ p ^ K
  /-- (F3) -/
  F3 : ∀ s : Fin (p ^ K), ((br s).d : ℤ) ∣ ((br s).A : ℤ) * ((s : ℕ) : ℤ) + (br s).b
  /-- (F4) -/
  F4 : ∀ s : Fin (p ^ K), ∀ x : ℕ, 1 ≤ x → x % p ^ K = (s : ℕ) →
    ((br s).d : ℤ) ≤ ((br s).A : ℤ) * (x : ℤ) + (br s).b

namespace PMap

variable {p K : ℕ} (G : PMap p K)

/-- The class $n \bmod p^J$ modulo $p^J$ (any $J$). -/
def clsJ (J : ℕ) (n : ℕ) : Fin (p ^ J) := ⟨n % p ^ J, Nat.mod_lt _ (pow_pos G.prime.pos J)⟩

/-- The class $n \bmod p^K$. -/
def cls (n : ℕ) : Fin (p ^ K) := G.clsJ K n

/-- The map $g$ ($(A_sx + b_s)/d_s$ at an active point $x \ge 1$, $s = x \bmod p^K$). The value at `x = 0` is not used. -/
def step (x : ℕ) : ℕ := brApp (G.br (G.cls x)) x

/-- The positive representative $u^*$ of the class $c$ ($c$ itself, or $p^K$ if $c = 0$). The value does not depend on $G$
(`have _ := G` is only for the dot notation `G.rep`). -/
def rep (G : PMap p K) (c : Fin (p ^ K)) : ℕ :=
  have _ := G
  if (c : ℕ) = 0 then p ^ K else c

/-- The information level of a branch, $\iota(s) = v_p(A_s) - v_p(d_s)$. -/
noncomputable def iota (s : Fin (p ^ K)) : ℤ :=
  (padicValNat p (G.br s).A : ℤ) - (padicValNat p (G.br s).d : ℤ)

/-- The level $\iota_i(u) = \sum_{l<i} \iota(u_l \bmod p^K)$. -/
noncomputable def lev (u i : ℕ) : ℤ := ∑ l ∈ Finset.range i, G.iota (G.cls (G.step^[l] u))

/-- The slope $A_s/d_s$ of a branch. -/
def slope (s : Fin (p ^ K)) : ℚ := ((G.br s).A : ℚ) / ((G.br s).d : ℚ)

/-- The product of slopes $\lambda_i(u) = \prod_{l<i} A_{u_l}/d_{u_l}$. -/
def lam (u i : ℕ) : ℚ := ∏ l ∈ Finset.range i, G.slope (G.cls (G.step^[l] u))

/-- The point $u$ has a first return: $\iota_s(u) < 0$ for some $s \ge 1$. -/
def HasReturn (u : ℕ) : Prop := ∃ s, 1 ≤ s ∧ G.lev u s < 0

/-- $\sigma(c) < \infty$ for the class $c$ (read at the representative $u^*$; independence of the representative is `rep_indep_stmt`). -/
def SigmaFin (c : Fin (p ^ K)) : Prop := G.HasReturn (G.rep c)

/-- $\sigma(c) < \infty$ for every class (there are no halting classes, so $\rho = \sigma$). -/
def AllSigmaFin : Prop := ∀ c, G.SigmaFin c

open Classical in
/-- The first return time $\sigma(c) = \min\{s \ge 1 \mid \iota_s(u^*) < 0\}$ (0 if there is none; used only for classes with $\sigma(c) < \infty$). -/
noncomputable def sig (c : Fin (p ^ K)) : ℕ :=
  if h : G.HasReturn (G.rep c) then Nat.find h else 0

/-- The return map $R(u) = g^{\sigma(u \bmod p^K)}(u)$. -/
noncomputable def retMap (u : ℕ) : ℕ := G.step^[G.sig (G.cls u)] u

/-- A nonnegative loop of length $t$ at the class $c$: $t \ge 1$, $\iota_l(u^*) \ge 0$ for $1 \le l \le t$, and $u^*_t \equiv c \pmod{p^K}$. -/
def NonnegLoop (c : Fin (p ^ K)) (t : ℕ) : Prop :=
  1 ≤ t ∧ (∀ l, 1 ≤ l → l ≤ t → 0 ≤ G.lev (G.rep c) l) ∧ G.cls (G.step^[t] (G.rep c)) = c

/-- `gR` is a map of $\mathcal F(p^K)$ with the branches of the return map $R$: all classes are active and $g_R(u) = R(u)$ for every positive $u$. -/
def IsReturnMap (gR : FMap (p ^ K)) : Prop :=
  (∀ c, (gR.br c).isSome) ∧ ∀ u, 1 ≤ u → gR.step u = G.retMap u

/-! ## §2 Conditions -/

/-- A synchronous rank in base $k$: a $k$-automatic graph (least-significant-digit alignment), finite fibres, descent at every step at active points outside a finite $F$. -/
def SyncRank (k : ℕ) : Prop :=
  ∃ Φ : ℕ → ℕ, KRecognizable k Φ ∧ (∀ v, (Φ ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → Φ (G.step n) < Φ n

/-- (a) for some base $k \ge 2$. -/
def CondA : Prop := ∃ k, 2 ≤ k ∧ G.SyncRank k

/-- (a′) for every base $k \ge 2$. -/
def CondA' : Prop := ∀ k, 2 ≤ k → G.SyncRank k

/-- The classwise linear form $a_{n \bmod p^J}n + c_{n \bmod p^J}$ modulo $p^J$ (natural-number coefficients). -/
def classAffJ (J : ℕ) (a c : Fin (p ^ J) → ℕ) (n : ℕ) : ℕ := a (G.clsJ J n) * n + c (G.clsJ J n)

/-- (a″) modulo $p^J$: a classwise linear rank (finite fibres, every step, finitely many exceptions). -/
def CondA''At (J : ℕ) : Prop :=
  ∃ a c : Fin (p ^ J) → ℕ, (∀ v, (G.classAffJ J a c ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → G.classAffJ J a c (G.step n) < G.classAffJ J a c n

/-- (a″) for some $J$. -/
def CondA'' : Prop := ∃ J, G.CondA''At J

/-- (b) The excursion is linearly bounded (all classes are active, so no condition of activity along the way is needed). -/
def CondB : Prop := ∃ C : ℕ, ∀ n j, 1 ≤ n → G.step^[j] n ≤ C * n + C

/-- (R) A rank without any restriction (neither automaticity nor finite fibres is assumed; every step, finitely many exceptions). -/
def CondR : Prop := ∃ Φ : ℕ → ℕ, ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → Φ (G.step n) < Φ n

/-! ## §3 The abstraction graph $\Gamma_{p^J}(g)$ for a finer modulus -/

/-- The branch of the class $s$ modulo $p^J$ (the branch of $s \bmod p^K$; used for $J \ge K$). -/
def fineBr (J : ℕ) (s : Fin (p ^ J)) : Branch := G.br (G.cls (s : ℕ))

/-- A realized edge $s \to t$: some positive point of the class $s \bmod p^J$ is mapped to the class $t$. -/
def RealEdge (J : ℕ) (s t : Fin (p ^ J)) : Prop :=
  ∃ x, 1 ≤ x ∧ G.clsJ J x = s ∧ G.clsJ J (G.step x) = t

/-- A closed walk of length $L$ in $\Gamma_{p^J}(g)$ (vertices `q 0, …, q L`, $L \ge 1$, $q_L = q_0$). -/
def FineClosedWalk (J L : ℕ) (q : ℕ → Fin (p ^ J)) : Prop :=
  1 ≤ L ∧ q L = q 0 ∧ ∀ i < L, G.RealEdge J (q i) (q (i + 1))

/-- The product of the numerators of the weights. -/
def finePA (J L : ℕ) (q : ℕ → Fin (p ^ J)) : ℕ := ∏ i ∈ Finset.range L, (G.fineBr J (q i)).A

/-- The product of the denominators of the weights. -/
def finePD (J L : ℕ) (q : ℕ → Fin (p ^ J)) : ℕ := ∏ i ∈ Finset.range L, (G.fineBr J (q i)).d

/-- $\Gamma_{p^J}(g)$ has neither expanding nor neutral cycles (the product of weights is $< 1$ on every cycle). -/
def FineContracting (J : ℕ) : Prop :=
  ∀ L q, G.FineClosedWalk J L q → G.finePA J L q < G.finePD J L q

end PMap

/-! ## §4 `lemma1_stmt` and `lemma2_stmt` -/

/-- The first lemma of the written proof: if $N, s \ge 0$, $u, u' \ge 1$, $u \equiv u' \pmod{p^{K+N}}$, and $\iota_l(u) \ge -N$ for $0 \le l < s$, then
$u'_l$ is in the same class as $u_l$ for $l < s$, $u_l - u'_l = \lambda_l(u)(u - u')$ for $0 \le l \le s$,
and if moreover $\iota_s(u) \ge -N$, then $u_s \equiv u'_s \pmod{p^K}$. (All points are active, so "$u_0, \dots, u_{s-1}$ are active" is dropped.) -/
def lemma1_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMap p K) (N s u u' : ℕ), 1 ≤ u → 1 ≤ u' → u % p ^ (K + N) = u' % p ^ (K + N) →
    (∀ l < s, -(N : ℤ) ≤ G.lev u l) →
    (∀ l < s, G.cls (G.step^[l] u') = G.cls (G.step^[l] u)) ∧
    (∀ l ≤ s, ((G.step^[l] u : ℕ) : ℚ) - ((G.step^[l] u' : ℕ) : ℚ) = G.lam u l * ((u : ℚ) - (u' : ℚ))) ∧
    (-(N : ℤ) ≤ G.lev u s → G.cls (G.step^[s] u') = G.cls (G.step^[s] u))

/-- The informal step "times per class" (the first lemma with $N = 0$): for positive points $u, u'$ of the same class, the existence of a first return,
its time (if it exists), and the levels and products of slopes at times $\le \sigma$ agree; nonnegative loops also do not depend on the representative. -/
def rep_indep_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMap p K) (u u' : ℕ), 1 ≤ u → 1 ≤ u' → G.cls u = G.cls u' →
    (G.HasReturn u ↔ G.HasReturn u') ∧
    (∀ s, (1 ≤ s ∧ G.lev u s < 0 ∧ ∀ i, 1 ≤ i → i < s → 0 ≤ G.lev u i) →
      (G.lev u' s = G.lev u s ∧ ∀ i ≤ s, G.lam u' i = G.lam u i ∧ G.lev u' i = G.lev u i)) ∧
    (∀ t, 1 ≤ t → (∀ l, 1 ≤ l → l ≤ t → 0 ≤ G.lev u l) → G.cls (G.step^[t] u) = G.cls u →
      (∀ l, 1 ≤ l → l ≤ t → 0 ≤ G.lev u' l) ∧ G.cls (G.step^[t] u') = G.cls u')

/-- The second lemma of the written proof (in the form where all classes are active): if $\sigma(c) < \infty$ for every class, then the return map $R$ is
a map $g_R$ of $\mathcal F(p^K)$ (all classes active), the branch of the class $c$ has $A_R/d_R = \lambda_{\sigma(c)}(c)$ (in lowest terms),
$p \nmid A_R$, $d_R = p^{-\iota_{\sigma(c)}(c)}$, and $1 \le -\iota_{\sigma(c)}(c) \le K$ (so $d_R \in \{p, \dots, p^K\}$).
In particular $\Gamma(R)$ has no neutral cycle. -/
def lemma2_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMap p K), G.AllSigmaFin →
    ∃ gR : FMap (p ^ K), G.IsReturnMap gR ∧
      (∀ c, ∃ β, gR.br c = some β ∧
        (β.A : ℚ) / (β.d : ℚ) = G.lam (G.rep c) (G.sig c) ∧ Nat.Coprime β.A β.d ∧ ¬ p ∣ β.A ∧
        1 ≤ -(G.lev (G.rep c) (G.sig c)) ∧ -(G.lev (G.rep c) (G.sig c)) ≤ K ∧
        β.d = p ^ (-(G.lev (G.rep c) (G.sig c))).toNat) ∧
      gR.NoNeutral

/-- A supplement (the written proof treats "$R \in \mathcal F(p^K)$" as one map): only one map of $\mathcal F(p^K)$ has the branches of the return map. -/
def return_unique_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMap p K) (g₁ g₂ : FMap (p ^ K)), G.IsReturnMap g₁ → G.IsReturnMap g₂ → g₁.br = g₂.br

/-! ## §5 The theorem `y5_1_*` -/

/-- Part 1 of the theorem: $\sigma(c) = \infty$ for some class if and only if some class has a nonnegative loop.
In that case (R) (a rank assuming neither automaticity nor finite fibres) fails. -/
def y5_1_1_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMap p K),
    ((∃ c, ¬ G.SigmaFin c) ↔ ∃ c t, G.NonnegLoop c t) ∧ ((∃ c, ¬ G.SigmaFin c) → ¬ G.CondR)

/-- Part 2 of the theorem: if $\sigma(c) < \infty$ for every class, then (a), (a′), (a″) (for some modulus $p^J$), (b), and
(c$_R$) "$\Gamma(R)$ has no expanding cycle" are equivalent ($g_R$ is the map of $\mathcal F(p^K)$ with the branches of the return map;
its existence is `lemma2_stmt`, and its uniqueness is `return_unique_stmt`). The $j$ in "$J = (j+1)K$ works" of the written proof is
a constant of the construction and does not enter the statement ("for some $J$"). -/
def y5_1_2_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMap p K), G.AllSigmaFin → ∀ gR : FMap (p ^ K), G.IsReturnMap gR →
    (G.CondA ↔ G.CondA') ∧ (G.CondA ↔ G.CondA'') ∧ (G.CondA ↔ G.CondB) ∧ (G.CondA ↔ gR.CondC)

/-- Part 3 of the theorem: (a), (a′), (a″), "for some $J \ge K$, $\Gamma_{p^J}(g)$ has neither expanding nor neutral cycles",
and "there is no nonnegative loop and $\Gamma(R)$ has no expanding cycle" are equivalent. The last condition is
written both with the map $g_R$ of the return map read as "some" and read as "every" (the same, by uniqueness). -/
def y5_1_3_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMap p K),
    (G.CondA ↔ G.CondA') ∧ (G.CondA ↔ G.CondA'') ∧
    (G.CondA ↔ ∃ J, K ≤ J ∧ G.FineContracting J) ∧
    (G.CondA ↔ ((∀ c t, ¬ G.NonnegLoop c t) ∧ ∃ gR : FMap (p ^ K), G.IsReturnMap gR ∧ gR.CondC)) ∧
    (G.CondA ↔ ((∀ c t, ¬ G.NonnegLoop c t) ∧ ∀ gR : FMap (p ^ K), G.IsReturnMap gR → gR.CondC))

/-- Part 4 of the theorem (the check). Informal proof: "the last condition is determined by a finite procedure (two one-sided searches run in parallel, then
a finite check of $\Gamma(R)$; no bound on the number of steps is given)". In Lean, computability is not in the statement; instead three items (see the header
comment): (i) for some $T$, "the level of the representative of every class becomes negative within $T$ steps" or "there is a nonnegative loop of length at most
$T$" (the parallel run halts; no bound on $T$), (ii) the two do not happen simultaneously, (iii) whether a map of $\mathcal F(p^K)$ has an expanding cycle is
determined by its closed walks of length at most $p^K$. The two predicates in (i) can be checked by computing finite orbits of the representatives. -/
def y5_1_4_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMap p K),
    (∃ T : ℕ, (∀ c, ∃ s, 1 ≤ s ∧ s ≤ T ∧ G.lev (G.rep c) s < 0) ∨ (∃ c t, t ≤ T ∧ G.NonnegLoop c t)) ∧
    ¬ (G.AllSigmaFin ∧ ∃ c t, G.NonnegLoop c t) ∧
    ∀ gR : FMap (p ^ K), gR.NoExpanding ↔
      ∀ L, L ≤ p ^ K → ∀ q, gR.ClosedWalk L q → gR.prodA L q ≤ gR.prodD L q

/-! ## §6 The corollary `y5_2_*` (the family $\mathcal P(K)$ of the proposition `prop:pow2-mult`) -/

/-- The family $\mathcal P(K)$: the branch of an even class is $(1, 0, 2)$ ($n/2$), and the branch of an odd class $r$ is $(2^{e_r}, \beta_r, 1)$ ($e_r \ge 0$).
"Positive values" is (F4) of `PMap`. There are no halting classes. -/
def IsPow2Mult {K : ℕ} (G : PMap 2 K) : Prop :=
  ∀ s : Fin (2 ^ K), ((s : ℕ) % 2 = 0 → G.br s = ⟨1, 0, 2⟩) ∧
    ((s : ℕ) % 2 = 1 → (G.br s).d = 1 ∧ ∃ e : ℕ, (G.br s).A = 2 ^ e)

/-- A rank proportional per class modulo $2^J$, $\Phi(n) = a_{n \bmod 2^J}n$ (finite fibres, every step, finitely many exceptions). -/
def CondPropAt {K : ℕ} (G : PMap 2 K) (J : ℕ) : Prop :=
  ∃ a : Fin (2 ^ J) → ℕ, (∀ v, ((fun n => a (G.clsJ J n) * n) ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → a (G.clsJ J (G.step n)) * G.step n < a (G.clsJ J n) * n

/-- Every orbit reaches a fixed finite set. -/
def ReachFinite {K : ℕ} (G : PMap 2 K) : Prop :=
  ∃ F : Finset ℕ, ∀ n, 1 ≤ n → ∃ i, G.step^[i] n ∈ F

/-- The corollary: for $\psi \in \mathcal P(K)$ (orbits not assumed bounded) the following are equivalent: 1. every orbit reaches a fixed finite set,
2. (R), 3. for some $J$, a rank proportional per class modulo $2^J$ (the value of $J$ is `y5_2_J_stmt`),
4. (a′) for every base $k \ge 2$, 5. no odd class has a nonnegative loop (every $\sigma(c) < \infty$). The equivalence of the two phrasings of 5 is also stated. -/
def y5_2_stmt : Prop :=
  ∀ (K : ℕ) (G : PMap 2 K), IsPow2Mult G →
    (ReachFinite G ↔ G.CondR) ∧ (G.CondR ↔ ∃ J, CondPropAt G J) ∧ ((∃ J, CondPropAt G J) ↔ G.CondA') ∧
    (G.CondA' ↔ G.AllSigmaFin) ∧ (G.AllSigmaFin ↔ ∀ c : Fin (2 ^ K), (c : ℕ) % 2 = 1 → ∀ t, ¬ G.NonnegLoop c t)

/-- $E_\omega = \max_c\max_{i \le \sigma(c)}\omega_i(c)$ ($\omega = \iota$; the value is $\ge 0$, so it is written as a natural number). -/
noncomputable def Eomega {K : ℕ} (G : PMap 2 K) : ℕ :=
  Finset.univ.sup fun c : Fin (2 ^ K) =>
    (Finset.range (G.sig c + 1)).sup fun i => (G.lev (G.rep c) i).toNat

/-- The modulus in part 3 of the corollary: if 5 holds, $J = K + 2E_\omega$ works (the construction
in the written proof with the natural logarithm, $\delta = (\log 2)/(2S)$, $j = 2E_\omega + 1$). -/
def y5_2_J_stmt : Prop :=
  ∀ (K : ℕ) (G : PMap 2 K), IsPow2Mult G → G.AllSigmaFin → CondPropAt G (K + 2 * Eomega G)

/-- Accompanying result (the first of the "answers to the questions of the accompanying paper"): a map of $\mathcal P(K)$ all of whose orbits reach a fixed finite
set has, in **every base** $k \ge 2$, a relation that is automatic with least-significant-digit alignment, transitive and well-founded, descending at every
step outside a finite set (the question at the end of Section 7 of the second revision of the paper asks for "some base" for maps with $e_r \ge 1$ for some $r$; the statement is stronger). -/
def sharp_answer_stmt : Prop :=
  ∀ (K : ℕ) (G : PMap 2 K), IsPow2Mult G → ReachFinite G → ∀ k, 2 ≤ k →
    ∃ R : ℕ → ℕ → Prop, (∃ (τ : Type) (_ : Fintype τ) (N : DFA (ℕ × ℕ) τ), RelRecognizedBy k R N) ∧
      (∀ x y z, R x y → R y z → R x z) ∧ WellFounded R ∧
      ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → R (G.step n) n

/-! ## §7 The examples `e1_stmt`, `e2_stmt` and the relation with the proposition `pow2-mult` -/

/-- The branches of the example `e1_stmt` ($K = 1$): $n/2$ on even numbers, $n$ on odd numbers. -/
def e1Br : Fin (2 ^ 1) → Branch := fun s => if (s : ℕ) % 2 = 0 then ⟨1, 0, 2⟩ else ⟨1, 0, 1⟩

/-- The branches of the example `e2_stmt` ($K = 2$): $n/2$ on even numbers, $2n$ on $1 \bmod 4$, $n + 1$ on $3 \bmod 4$. -/
def e2Br : Fin (2 ^ 2) → Branch := fun s =>
  if (s : ℕ) % 2 = 0 then ⟨1, 0, 2⟩ else if (s : ℕ) = 1 then ⟨2, 0, 1⟩ else ⟨1, 1, 1⟩

/-- The example `e1_stmt`: there is $\psi \in \mathcal P(1)$ with branches `e1Br` such that every orbit is bounded ($\psi^i(n) \le n$), (b) holds,
the class 1 has a nonnegative loop of length 1 ($\sigma(1) = \infty$), and the orbits do not reach a fixed finite set. -/
def e1_stmt : Prop :=
  ∃ G : PMap 2 1, (∀ s, G.br s = e1Br s) ∧ IsPow2Mult G ∧
    (∀ n i, 1 ≤ n → G.step^[i] n ≤ n) ∧ G.CondB ∧ G.NonnegLoop ⟨1, by norm_num⟩ 1 ∧
    ¬ G.SigmaFin ⟨1, by norm_num⟩ ∧ ¬ ReachFinite G

/-- The example `e2_stmt`: there is $\psi \in \mathcal P(2)$ with branches `e2Br` such that $\psi^i(n) \le 2n$,
(b) holds, and the class 1 has a nonnegative loop of length 2 (levels $1, 0$; $\sigma(1) = \infty$). -/
def e2_stmt : Prop :=
  ∃ G : PMap 2 2, (∀ s, G.br s = e2Br s) ∧ IsPow2Mult G ∧
    (∀ n i, 1 ≤ n → G.step^[i] n ≤ 2 * n) ∧ G.CondB ∧ G.NonnegLoop ⟨1, by norm_num⟩ 2 ∧
    ¬ G.SigmaFin ⟨1, by norm_num⟩

/-- The relation with the proposition `pow2-mult`: in $\mathcal P$, 5 ⇒ (b) ⇒ every orbit is bounded, and the converse (bounded ⇒ 5) is false. -/
def pow2_rel_stmt : Prop :=
  (∀ (K : ℕ) (G : PMap 2 K), IsPow2Mult G → G.AllSigmaFin → G.CondB) ∧
  (∀ (K : ℕ) (G : PMap 2 K), G.CondB → ∀ n, 1 ≤ n → ∃ B, ∀ i, G.step^[i] n ≤ B) ∧
  ¬ (∀ (K : ℕ) (G : PMap 2 K), IsPow2Mult G → (∀ n, 1 ≤ n → ∃ B, ∀ i, G.step^[i] n ≤ B) → G.AllSigmaFin)

/-! ## §8 The example `t2_stmt` -/

/-- The branches of the example `t2_stmt` ($K = 1$): $n/2$ on even numbers, $2n + 2$ on odd numbers. -/
def t2Br : Fin (2 ^ 1) → Branch := fun s => if (s : ℕ) % 2 = 0 then ⟨1, 0, 2⟩ else ⟨2, 2, 1⟩

/-- The branches of the return map of the example `t2_stmt`: $n/2$ on even numbers, $(n+1)/2$ on odd numbers. -/
def t2RBr : Fin (2 ^ 1) → Branch := fun s => if (s : ℕ) % 2 = 0 then ⟨1, 0, 2⟩ else ⟨1, 1, 2⟩

/-- The example `t2_stmt`: there is $\psi \in \mathcal P(1)$ with branches `t2Br` such that $\Gamma_2$ has the neutral cycle $1 \to 0 \to 1$ ($A = D = 2$), and
yet a rank exists ((a′), and (a″) modulo 4). $\sigma(0) = 1$, $\sigma(1) = 3$, the return map has the branches `t2RBr`, and $\Gamma(R)$ has no expanding cycle.
All cycles of $\Gamma_4$ are contracting. -/
def t2_stmt : Prop :=
  ∃ G : PMap 2 1, (∀ s, G.br s = t2Br s) ∧ IsPow2Mult G ∧
    (∃ q : ℕ → Fin (2 ^ 1), G.FineClosedWalk 1 2 q ∧ q 0 = ⟨1, by norm_num⟩ ∧ q 1 = ⟨0, by norm_num⟩ ∧
      G.finePA 1 2 q = 2 ∧ G.finePD 1 2 q = 2) ∧
    G.sig ⟨0, by norm_num⟩ = 1 ∧ G.sig ⟨1, by norm_num⟩ = 3 ∧ G.AllSigmaFin ∧
    (∃ gR : FMap (2 ^ 1), (∀ s, gR.br s = some (t2RBr s)) ∧ G.IsReturnMap gR ∧ gR.CondC) ∧
    G.FineContracting 2 ∧ G.CondA' ∧ G.CondA''At 2

/-- Consequence of the example `t2_stmt`: the form of the proposition `prop:dicho-neutral-norank` of the accompanying paper extended verbatim outside the family
("if $\Gamma_{p^K}(g)$ has a neutral cycle, then (R) fails") is false. Edges are read as realized edges (`FineClosedWalk`).
Realized edges are among the congruence edges of the accompanying paper, so this counterexample also falsifies the form read with congruence edges. -/
def t2_norank_false_stmt : Prop :=
  ¬ ∀ (p K : ℕ) (G : PMap p K),
      (∃ L q, G.FineClosedWalk K L q ∧ G.finePA K L q = G.finePD K L q) → ¬ G.CondR

/-- A supplement to the example `t2_stmt` (not included in the final statements): there is no classwise linear rank modulo 2.
Hence (a″) of the accompanying paper (modulo $M$) is not equivalent to the other conditions outside the family. -/
def t2_noAffineMod2_stmt : Prop :=
  ∀ G : PMap 2 1, (∀ s, G.br s = t2Br s) → G.CondA' ∧ ¬ G.CondA''At 1

end Collatz.Buchi.R3.H1
