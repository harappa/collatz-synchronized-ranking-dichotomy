import CollatzProof.Buchi.R3.H1.Statements

/-!
# H1h statements: the main theorem in a form that allows halting classes

The module H1 (`R3/H1/Statements.lean`) restricts to the case where **every class is active** (see the header comment of H1).
H1h restates the results in the original scope of the written proof: **each class of $\mathcal G(p^K)$ has either halt or a branch $(A_s, b_s, d_s)$**.

The files of H1 are unchanged; the definitions of H1 (`PMap`, `lev`, `lam`, `sig`, `retMap`, `classAffJ`, `finePA`, etc.) are used
through the **identity completion** `PMapH.full` (the `PMap` that puts the identity branch $(1, 0, 1)$ on the halting classes).

Correspondence with the written proof:
* Lemma 1: `lemma1_stmt`. Independence of the representative ("times per class"): `rep_indep_stmt`.
* Lemma 2 (return map; $R$ has halting classes): `lemma2_stmt`; uniqueness (a supplement to the statement): `return_unique_stmt`.
* Parts 1–4 of the main theorem: `y5_1_1_stmt`, `y5_1_2_stmt`, `y5_1_3_stmt`, `y5_1_4_stmt`.
* Bridge to the case where every class is active (the results become corollaries of the theorems of H1): `PMap.toH`, `bridge_stmt`, `bridge_return_stmt`.
* The corollary and the examples treated in H1 concern the family $\mathcal P(K)$ and concrete maps, which have no halting classes. Their H1 statements
  already match the scope of the written proof, so they are not restated here (they carry over to the language of H1h via the bridge `bridge_stmt`).

**Reading of times**: the orbit of a point $u$ is $u_i = g^i(u)$. `ActPre u s` means "$u_0, \dots, u_{s-1}$ are active points".
* $H(u) = s$ ⟺ `HaltAt u s` ($u_0, \dots, u_{s-1}$ are active and $u_s$ is a point of a halting class).
* "$s \le H(u)$ and $s \ge 1$ and $\iota_s(u) < 0$" ⟺ `RetAt u s`. $\sigma(u)$ is the minimum of such $s$.
* "a class with $\sigma(c) \le H(c)$" ⟺ `RetCls c` (read at the representative $u^*$; independence of the representative is `rep_indep_stmt`).
* "$\rho(c) < \infty$" ⟺ `RhoFin c` (`RetAt` or `HaltAt` for some $s$).
* The level, the product of slopes, the first return time and the return map are `G.full.lev`, `G.full.lam`, `G.full.sig`, `G.full.retMap`.
  At times $< H(u)$ the orbit of the identity completion is the same as the orbit of $g$ (it does not pass through a halting class; the point at time $H$ is in a halting class), so they agree with $\iota_i$, $\lambda_i$ of the written proof.
  For a class with `RetCls c`, `G.full.sig c` is $\sigma(c)$ of the written proof (in the identity completion the level does not move after halting, so the first negative level
  can only come at or before time $H$ ($\le H$). There are points with $\sigma(u) = H(u)$ (in one of the examples, $u = 6$ gives `RetAt 6 1 ∧ HaltAt 6 1`). Implementation lemmas: `retCls_iff_hasReturn`, `sig_retAt`).

**Formulations not equivalent to the written proof (before, after, reason)**:
* Part 4 of the theorem: as in H1, computability is not put into the statement; it is written as three items: (i) an upper bound for the stopping of the parallel run, (ii) the two do not happen together, (iii) a bound
  for checking $\Gamma(R)$ (`y5_1_4_stmt`).
* (a″): "one can take $J = (j+1)K$" in the written proof is a constant of the construction, so the statement says "some $J$" (as in H1). The parenthetical "(or a modulus that is a multiple of $M$)" of the written proof was
  dropped in H1. In H1h, `CondA''Mod` (a modulus that is a multiple of $p^K$) is placed separately and added to the equivalences of parts 2 and 3 of the theorem (dropping it
  would remove the direction "rank for a general modulus ⇒ (a)" from the statement).
* The last condition of part 3 of the theorem: $g_R$ in two versions, "there is" and "every" (as in H1).
* Lemma 2: the written proof says "if every $\rho < \infty$, then $R \in \mathcal F(p^K)$". In Lean, the placement of the halting classes of $g_R$
  (exactly the classes that are not `RetCls` are halting) is put into `IsReturnMap`, and it is stated that on active classes one step agrees with the return map.

Range of bases: (a′) is for **every base $k \ge 2$** (both bases that are powers of 2 and bases that are not; there is no case split). (a) is "some base".
The alignment is least-significant-digit alignment (`Collatz.Buchi.encPair`, the definition `def:automatic` of the accompanying paper). Leading-digit alignment is not treated.
The rank is in the form of a function $\Phi$ (the relation is the pullback of $<$, transitive and well-founded). Descent at every step (at **active points** outside $F$), finitely many exceptions.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

/-! ## §1 The family $\mathcal G(p^K)$ (allowing halting classes) -/

/-- The maps of the family $\mathcal G(M)$ of the written proof whose modulus is a prime power $M = p^K$. Each class $s$ has halt (`none`) or a branch
$(A_s, b_s, d_s)$ (`some`). On active classes: (G1) $A_s \ge 1$, $\gcd(A_s, d_s) = 1$; (F2) $d_s \ge 1$, $d_s \mid p^K$;
(F3) $d_s \mid A_ss + b_s$; (F4) $A_sx + b_s \ge d_s$ at positive points of the class. Coprimality of the multiplier and the modulus ((F1) of the accompanying paper) is not imposed.
The shape follows `SyncDicho.FMap` (halt is written as `none`). -/
structure PMapH (p K : ℕ) where
  br : Fin (p ^ K) → Option Branch
  prime : p.Prime
  one_le_K : 1 ≤ K
  /-- (G1) -/
  G1 : ∀ s β, br s = some β → 1 ≤ β.A ∧ Nat.Coprime β.A β.d
  /-- (F2) -/
  F2 : ∀ s β, br s = some β → 1 ≤ β.d ∧ β.d ∣ p ^ K
  /-- (F3) -/
  F3 : ∀ s β, br s = some β → (β.d : ℤ) ∣ (β.A : ℤ) * ((s : ℕ) : ℤ) + β.b
  /-- (F4) -/
  F4 : ∀ s β, br s = some β → ∀ x : ℕ, 1 ≤ x → x % p ^ K = (s : ℕ) →
    (β.d : ℤ) ≤ (β.A : ℤ) * (x : ℤ) + β.b

/-- The identity branch $(1, 0, 1)$ (used to complete the halting classes; $\iota = 0$). -/
def idBr : Branch := ⟨1, 0, 1⟩

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

/-- **Identity completion**: the `PMap` with every class active (the type of H1) obtained by putting the identity branch on the halting classes. `G.full.step` is
$g$ at active points and the identity at points of halting classes (the same convention as `SyncDicho.FMap.step`). The quantities of the written proof are used only at times $\le H(u)$. -/
def full : PMap p K where
  br s := (G.br s).getD idBr
  prime := G.prime
  one_le_K := G.one_le_K
  G1 s := by
    rcases h : G.br s with _ | β
    · simp [idBr]
    · simpa using G.G1 s β h
  F2 s := by
    rcases h : G.br s with _ | β
    · simp [idBr]
    · simpa using G.F2 s β h
  F3 s := by
    rcases h : G.br s with _ | β
    · simp [idBr]
    · simpa using G.F3 s β h
  F4 s x hx hxs := by
    rcases h : G.br s with _ | β
    · simp [idBr]; omega
    · simpa using G.F4 s β h x hx hxs

/-- Active class. -/
def ActiveCls (s : Fin (p ^ K)) : Prop := (G.br s).isSome

/-- Active point: positive and in an active class. -/
def Active (x : ℕ) : Prop := 1 ≤ x ∧ G.ActiveCls (G.full.cls x)

/-- Point of a halting class (the class $x \bmod p^K$ is halt). -/
def IsHalt (x : ℕ) : Prop := G.br (G.full.cls x) = none

/-- $u_0, \dots, u_{s-1}$ are all active points ($g^s(u)$ is defined). -/
def ActPre (u s : ℕ) : Prop := ∀ i < s, G.Active (G.full.step^[i] u)

/-- $H(u) = s$: $u_0, \dots, u_{s-1}$ are active, and $u_s$ is a point of a halting class. -/
def HaltAt (u s : ℕ) : Prop := G.ActPre u s ∧ G.IsHalt (G.full.step^[s] u)

/-- $1 \le s \le H(u)$ and $\iota_s(u) < 0$ (evidence that $\sigma(u) \le s$). -/
def RetAt (u s : ℕ) : Prop := 1 ≤ s ∧ G.ActPre u s ∧ G.full.lev u s < 0

/-- "A class with $\sigma(c) \le H(c)$": $\sigma(u^*) \le H(u^*)$ at the representative $u^*$. -/
def RetCls (c : Fin (p ^ K)) : Prop := ∃ s, G.RetAt (G.full.rep c) s

/-- $\rho(c) = \min(\sigma(c), H(c)) < \infty$ (at the representative $u^*$). For a halting class it holds automatically, with $H = 0$. -/
def RhoFin (c : Fin (p ^ K)) : Prop := ∃ s, G.RetAt (G.full.rep c) s ∨ G.HaltAt (G.full.rep c) s

/-- $\rho(c) < \infty$ for every class. -/
def AllRhoFin : Prop := ∀ c, G.RhoFin c

/-- Nonnegative loop of length $t$ at the class $c$: $t \ge 1$, the points $u_0, \dots, u_{t-1}$ of the representative $u^*$ are active,
$\iota_l(u^*) \ge 0$ for $1 \le l \le t$, and $u_t \equiv c \pmod{p^K}$. (Since $t \ge 1$, $c$ is an active class.) -/
def NonnegLoop (c : Fin (p ^ K)) (t : ℕ) : Prop :=
  G.full.NonnegLoop c t ∧ G.ActPre (G.full.rep c) t

/-- `gR` is a map in $\mathcal F(p^K)$ carrying the branches of the return map $R$: the active classes of $R$ are exactly the "classes with $\sigma(c) \le H(c)$"
(the others are halting classes of $R$), and at positive points $u$ of such a class, $g_R(u) = R(u) = g^{\sigma(c)}(u)$. -/
def IsReturnMap (gR : FMap (p ^ K)) : Prop :=
  (∀ c, (gR.br c).isSome ↔ G.RetCls c) ∧
    ∀ u, 1 ≤ u → G.RetCls (G.full.cls u) → gR.step u = G.full.retMap u

/-! ## §2 Conditions (read at active points) -/

/-- Synchronous rank in base $k$: a $k$-automatic graph (least-significant-digit alignment), finite fibres, and descent at every step at **active points** outside a finite set $F$. -/
def SyncRank (k : ℕ) : Prop :=
  ∃ Φ : ℕ → ℕ, KRecognizable k Φ ∧ (∀ v, (Φ ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, G.Active n → n ∉ F → Φ (G.full.step n) < Φ n

/-- (a) For some base $k \ge 2$. -/
def CondA : Prop := ∃ k, 2 ≤ k ∧ G.SyncRank k

/-- (a′) For every base $k \ge 2$. -/
def CondA' : Prop := ∀ k, 2 ≤ k → G.SyncRank k

/-- (a″) modulo $p^J$: a rank given by a linear form per class, $a_{n \bmod p^J}n + c_{n \bmod p^J}$ (finite fibres, at every step at active points, finitely many exceptions). -/
def CondA''At (J : ℕ) : Prop :=
  ∃ a c : Fin (p ^ J) → ℕ, (∀ v, (G.full.classAffJ J a c ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, G.Active n → n ∉ F →
      G.full.classAffJ J a c (G.full.step n) < G.full.classAffJ J a c n

/-- (a″) for some $J$. -/
def CondA'' : Prop := ∃ J, G.CondA''At J

/-- (a″) in the form of the parenthetical of the written proof: a rank given by a linear form per class modulo a modulus $M'$ that is a multiple of $M = p^K$ (finite fibres, at every step at active points, finitely many exceptions).
The modulus $p^J$ ($J \ge K$) is a special case. -/
def CondA''Mod : Prop :=
  ∃ (M' : ℕ) (hM : 0 < M'), p ^ K ∣ M' ∧ ∃ a c : Fin M' → ℕ,
    (∀ v, ((fun n => a ⟨n % M', Nat.mod_lt _ hM⟩ * n + c ⟨n % M', Nat.mod_lt _ hM⟩) ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, G.Active n → n ∉ F →
      a ⟨G.full.step n % M', Nat.mod_lt _ hM⟩ * G.full.step n + c ⟨G.full.step n % M', Nat.mod_lt _ hM⟩ <
        a ⟨n % M', Nat.mod_lt _ hM⟩ * n + c ⟨n % M', Nat.mod_lt _ hM⟩

/-- (b) Excursions are linearly bounded: if $g^0(n), \dots, g^{j-1}(n)$ are active points, then $g^j(n) \le Cn + C$. -/
def CondB : Prop := ∃ C : ℕ, ∀ n j, 1 ≤ n → G.ActPre n j → G.full.step^[j] n ≤ C * n + C

/-- (R) A rank with no restriction at all (neither automaticity nor finite fibres is assumed; at every step at active points, finitely many exceptions). -/
def CondR : Prop := ∃ Φ : ℕ → ℕ, ∃ F : Finset ℕ, ∀ n, G.Active n → n ∉ F → Φ (G.full.step n) < Φ n

/-! ## §3 The abstraction graph $\Gamma_{p^J}(g)$ of the finer modulus (vertices are the active classes $\bmod p^J$) -/

/-- Realized edge $s \to t$: some **active point** of the class $s \bmod p^J$ is mapped into the class $t$. -/
def RealEdge (J : ℕ) (s t : Fin (p ^ J)) : Prop :=
  ∃ x, G.Active x ∧ G.full.clsJ J x = s ∧ G.full.clsJ J (G.full.step x) = t

/-- Closed walk of length $L$ in $\Gamma_{p^J}(g)$ (vertices `q 0, …, q L`, $L \ge 1$, $q_L = q_0$; each vertex is the source of an edge, hence an active class). -/
def FineClosedWalk (J L : ℕ) (q : ℕ → Fin (p ^ J)) : Prop :=
  1 ≤ L ∧ q L = q 0 ∧ ∀ i < L, G.RealEdge J (q i) (q (i + 1))

/-- $\Gamma_{p^J}(g)$ has neither an expanding cycle nor a neutral cycle (the products of weights are `G.full.finePA` and `finePD`; the vertices are active, so these are
products of branches of $g$). -/
def FineContracting (J : ℕ) : Prop :=
  ∀ L q, G.FineClosedWalk J L q → G.full.finePA J L q < G.full.finePD J L q

end PMapH

/-! ## §4 Lemma 1 and Lemma 2 -/

open PMapH

/-- Lemma 1 of the written proof: if $N, s \ge 0$, $u, u' \ge 1$, $u \equiv u' \pmod{p^{K+N}}$, the points $u_0, \dots, u_{s-1}$ are
active, and $\iota_l(u) \ge -N$ for $0 \le l < s$, then $u'_0, \dots, u'_{s-1}$ are also active points, $u'_l$ is in the same class as $u_l$ for $l < s$,
$u_l - u'_l = \lambda_l(u)(u - u')$ for $0 \le l \le s$, and if moreover $\iota_s(u) \ge -N$, then $u_s \equiv u'_s \pmod{p^K}$. -/
def lemma1_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMapH p K) (N s u u' : ℕ), 1 ≤ u → 1 ≤ u' → u % p ^ (K + N) = u' % p ^ (K + N) →
    G.ActPre u s → (∀ l < s, -(N : ℤ) ≤ G.full.lev u l) →
    G.ActPre u' s ∧
    (∀ l < s, G.full.cls (G.full.step^[l] u') = G.full.cls (G.full.step^[l] u)) ∧
    (∀ l ≤ s, ((G.full.step^[l] u : ℕ) : ℚ) - ((G.full.step^[l] u' : ℕ) : ℚ) =
      G.full.lam u l * ((u : ℚ) - (u' : ℚ))) ∧
    (-(N : ℤ) ≤ G.full.lev u s → G.full.cls (G.full.step^[s] u') = G.full.cls (G.full.step^[s] u))

/-- "Times per class" of the written proof (a consequence of Lemma 1 with $N = 0$): for positive points $u, u'$ of the same class,
(i) if $\sigma(u) = s \le H(u)$ (first return), then $\sigma(u') = s \le H(u')$, and the levels and the products of slopes at times $\le s$ agree;
(ii) if $H(u) = s < \sigma(u)$ (levels $\ge 0$ at times $1, \dots, s$), then $H(u') = s < \sigma(u')$, and the levels and the products of slopes at times $\le s$ agree;
(iii) whether $\sigma \le H$ does not depend on the representative; (iv) nonnegative loops do not depend on the representative. -/
def rep_indep_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMapH p K) (u u' : ℕ), 1 ≤ u → 1 ≤ u' → G.full.cls u = G.full.cls u' →
    (∀ s, G.RetAt u s → (∀ i, 1 ≤ i → i < s → 0 ≤ G.full.lev u i) →
      G.RetAt u' s ∧ ∀ i ≤ s, G.full.lam u' i = G.full.lam u i ∧ G.full.lev u' i = G.full.lev u i) ∧
    (∀ s, G.HaltAt u s → (∀ i, 1 ≤ i → i ≤ s → 0 ≤ G.full.lev u i) →
      G.HaltAt u' s ∧ ∀ i ≤ s, G.full.lam u' i = G.full.lam u i ∧ G.full.lev u' i = G.full.lev u i) ∧
    ((∃ s, G.RetAt u s) ↔ (∃ s, G.RetAt u' s)) ∧
    (∀ t, 1 ≤ t → G.ActPre u t → (∀ l, 1 ≤ l → l ≤ t → 0 ≤ G.full.lev u l) →
      G.full.cls (G.full.step^[t] u) = G.full.cls u →
      G.ActPre u' t ∧ (∀ l, 1 ≤ l → l ≤ t → 0 ≤ G.full.lev u' l) ∧
        G.full.cls (G.full.step^[t] u') = G.full.cls u')

/-- Lemma 2 of the written proof: if $\rho(c) < \infty$ for every class, then the return map $R$ is a map $g_R$ in $\mathcal F(p^K)$
(its halting classes are the "classes with $H(c) < \sigma(c)$"), the branch of an active class $c$ has $A_R/d_R = \lambda_{\sigma(c)}(c)$ (in lowest terms),
$p \nmid A_R$, $d_R = p^{-\iota_{\sigma(c)}(c)}$, and $1 \le -\iota_{\sigma(c)}(c) \le K$ (hence $d_R \in \{p, \dots, p^K\}$).
In particular $\Gamma(R)$ has no neutral cycle. -/
def lemma2_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMapH p K), G.AllRhoFin →
    ∃ gR : FMap (p ^ K), G.IsReturnMap gR ∧
      (∀ c, G.RetCls c → ∃ β, gR.br c = some β ∧
        (β.A : ℚ) / (β.d : ℚ) = G.full.lam (G.full.rep c) (G.full.sig c) ∧ Nat.Coprime β.A β.d ∧
        ¬ p ∣ β.A ∧ 1 ≤ -(G.full.lev (G.full.rep c) (G.full.sig c)) ∧
        -(G.full.lev (G.full.rep c) (G.full.sig c)) ≤ K ∧
        β.d = p ^ (-(G.full.lev (G.full.rep c) (G.full.sig c))).toNat) ∧
      gR.NoNeutral

/-- Supplement to the statement: there is only one map in $\mathcal F(p^K)$ carrying the branches of the return map (finiteness of $\rho$ is not assumed). -/
def return_unique_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMapH p K) (g₁ g₂ : FMap (p ^ K)), G.IsReturnMap g₁ → G.IsReturnMap g₂ → g₁.br = g₂.br

/-! ## §5 The main theorem (allowing halting classes) -/

/-- Part 1 of the main theorem: $\rho(c) = \infty$ for some class if and only if some class has a nonnegative loop.
In that case (R) (a rank assuming neither automaticity nor finite fibres) fails. -/
def y5_1_1_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMapH p K),
    ((∃ c, ¬ G.RhoFin c) ↔ ∃ c t, G.NonnegLoop c t) ∧ ((∃ c, ¬ G.RhoFin c) → ¬ G.CondR)

/-- Part 2 of the main theorem: if $\rho(c) < \infty$ for every class, then (a), (a′), (a″) (for some modulus $p^J$), (b) and
(c$_R$) "$\Gamma(R)$ has no expanding cycle" are equivalent ($g_R$ is a map in $\mathcal F(p^K)$ carrying the branches of the return map; its existence is
`lemma2_stmt`, and its uniqueness is `return_unique_stmt`). -/
def y5_1_2_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMapH p K), G.AllRhoFin → ∀ gR : FMap (p ^ K), G.IsReturnMap gR →
    (G.CondA ↔ G.CondA') ∧ (G.CondA ↔ G.CondA'') ∧ (G.CondA ↔ G.CondA''Mod) ∧ (G.CondA ↔ G.CondB) ∧
    (G.CondA ↔ gR.CondC)

/-- Part 3 of the main theorem: (a), (a′), (a″), "for some $J \ge K$, $\Gamma_{p^J}(g)$ has neither an expanding cycle nor a neutral cycle", and
"there is no nonnegative loop and $\Gamma(R)$ has no expanding cycle" are equivalent (the last one with $g_R$ both as "there is" and as "every"). -/
def y5_1_3_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMapH p K),
    (G.CondA ↔ G.CondA') ∧ (G.CondA ↔ G.CondA'') ∧ (G.CondA ↔ G.CondA''Mod) ∧
    (G.CondA ↔ ∃ J, K ≤ J ∧ G.FineContracting J) ∧
    (G.CondA ↔ ((∀ c t, ¬ G.NonnegLoop c t) ∧ ∃ gR : FMap (p ^ K), G.IsReturnMap gR ∧ gR.CondC)) ∧
    (G.CondA ↔ ((∀ c t, ¬ G.NonnegLoop c t) ∧ ∀ gR : FMap (p ^ K), G.IsReturnMap gR → gR.CondC))

/-- Part 4 of the main theorem (the check; before, after and reason are in the header comment): (i) for some $T$, either "the representative of every class reaches a negative level or
a halting class within $T$ steps" or "there is a nonnegative loop of length at most $T$" (the parallel run stops; there is no upper bound for $T$); (ii) the two do not happen together;
(iii) whether a map in $\mathcal F(p^K)$ (allowing halting classes) has an expanding cycle is determined by closed walks of length at most $p^K$.
(i) and (ii) are equivalent to the first half of part 1; what is added as content of the check is (iii). -/
def y5_1_4_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMapH p K),
    (∃ T : ℕ, (∀ c, ∃ s, s ≤ T ∧ (G.RetAt (G.full.rep c) s ∨ G.HaltAt (G.full.rep c) s)) ∨
      (∃ c t, t ≤ T ∧ G.NonnegLoop c t)) ∧
    ¬ (G.AllRhoFin ∧ ∃ c t, G.NonnegLoop c t) ∧
    ∀ gR : FMap (p ^ K), gR.NoExpanding ↔
      ∀ L, L ≤ p ^ K → ∀ q, gR.ClosedWalk L q → gR.prodA L q ≤ gR.prodD L q

/-! ## §6 Bridge to the case where every class is active (H1) -/

/-- View a `PMap` of H1 (every class active) as a `PMapH` with no halting class. -/
def _root_.Collatz.Buchi.R3.H1.PMap.toH {p K : ℕ} (G : PMap p K) : PMapH p K where
  br s := some (G.br s)
  prime := G.prime
  one_le_K := G.one_le_K
  G1 s β h := by cases h; exact G.G1 s
  F2 s β h := by cases h; exact G.F2 s
  F3 s β h := by cases h; exact G.F3 s
  F4 s β h := by cases h; exact G.F4 s

/-- Bridge: for a map all of whose classes are active, the identity completion is the original map, and the conditions, times and loops of H1h agree with those of H1.
Hence the main theorem of H1h, in the case where every class is active, is the same claim as the main theorem of H1 (a corollary of the theorems of H1). -/
def bridge_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMap p K),
    G.toH.full = G ∧ (G.toH.AllRhoFin ↔ G.AllSigmaFin) ∧ (∀ c, G.toH.RhoFin c ↔ G.SigmaFin c) ∧
    (∀ c t, G.toH.NonnegLoop c t ↔ G.NonnegLoop c t) ∧
    (G.toH.CondA ↔ G.CondA) ∧ (G.toH.CondA' ↔ G.CondA') ∧ (∀ J, G.toH.CondA''At J ↔ G.CondA''At J) ∧
    (G.toH.CondA'' ↔ G.CondA'') ∧ (G.toH.CondB ↔ G.CondB) ∧ (G.toH.CondR ↔ G.CondR) ∧
    (∀ J, G.toH.FineContracting J ↔ G.FineContracting J)

/-- Bridge (return map): if $\sigma < \infty$ for every class, the `IsReturnMap` of H1h agrees with the `IsReturnMap` of H1
(the `IsReturnMap` of H1 requires every class to be active, so they do not agree if some class has $\sigma = \infty$). -/
def bridge_return_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMap p K), G.AllSigmaFin → ∀ gR : FMap (p ^ K), (G.toH.IsReturnMap gR ↔ G.IsReturnMap gR)

end Collatz.Buchi.R3.H1h
