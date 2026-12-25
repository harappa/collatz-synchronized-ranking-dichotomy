import CollatzProof.Buchi.All
import CollatzProof.Buchi.R3.F34.Order
import CollatzProof.Buchi.R3.F7.Statements

/-!
# Statements of `R3/H2`
Targets: Proposition `prop:sharp-f` (the example $f$), Proposition `prop:sharp-g` (the example $g$), Proposition `prop:pow2-mult`,
the remarks [The hypotheses] and [The Collatz map] in the section on the dichotomy, and the lexicographic certificate `F5_stmt` (a corollary of Theorem A).
In addition, the remark [rankings and orders] and the examples in the running text (Walnut sample values, the FALSE sentences) are given as optional statements. Quoted texts ("paper text") and "the paper" in this file are those of the second revision of the paper; there, parts (a), (b), (c) of Propositions `prop:sharp-f` and `prop:sharp-g` are parts (i)–(iii), (iv) and (v) of the current version, whose numbering the labels below use.

Only the statements (`def …_stmt : Prop`) and the definitions they need are here. No proofs.

Notation: `R y x` means `y ≺ x`. `T` is `Collatz.Buchi.T` (`LemmaB.lean`, `T 0 = 0`).
"Automatic in base `k`" is `R3.F34.l4_Rec k R` (a finite deterministic automaton whose state type is in `Type` recognizes `R` on the pair words
`encPair k y x` in least-significant-digit alignment with minimal padding; the paper's definition `def:automatic`. Since this is an existence claim,
`Type` suffices for the universe of the state type: a finite type in any universe can be moved to `Fin (card)`).
$\nu_2$ is `padicValNat 2` (`padicValNat 2 0 = 0`), and $V_2(n)=2^{\nu_2(n)}$ (this agrees with the paper's convention $V_2(0)=1$).

Only one formulation is not equivalent to the paper: `lexPre_stmt` is the weaker form that drops "the lexicographic product is a strict weak order"
from the conclusion of the source claim (this form suffices for `F5_stmt`; noted by the independent check of the statements).
The "differences from the paper" in the other docstrings are equivalent reformulations only.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho

universe u

/-! ## Common definitions -/

/-- $V_2(n) = 2^{\nu_2(n)}$. Since `padicValNat 2 0 = 0`, $V_2(0)=1$ (the same as the written proof's convention). -/
def V2 (n : ℕ) : ℕ := 2 ^ padicValNat 2 n

/-- $t(n)=\nu_2(n+1)$ of Proposition `prop:sharp-g` (the number of trailing 1 digits). The paper uses it only for odd $n$; here it is defined for all $n$
(0 on even numbers; the paper's Walnut input `tone` uses the same convention). -/
def tOne (n : ℕ) : ℕ := padicValNat 2 (n + 1)

/-- The number of binary digits $\mathrm{len}(n)$ (`len 0 = 0`). -/
def bitLen (n : ℕ) : ℕ := (Nat.digits 2 n).length

/-- $n$ is a power of 2 ($1, 2, 4, \dots$). -/
def IsPow2 (n : ℕ) : Prop := ∃ e : ℕ, n = 2 ^ e

/-! ## Proposition `prop:sharp-f` (the example $f$, dropping property (iii)) -/

/-- The map $f$ of Proposition `prop:sharp-f`: $n/2$ on even numbers, $(3n+1)/2$ on $3 \bmod 4$, $(n+1)/2$ on $1 \bmod 8$, $(n-3)/2$ on
$5 \bmod 8$. The last branch is "odd and neither $3 \bmod 4$ nor $1 \bmod 8$" $=$ $5 \bmod 8$. The natural-number subtraction is used only
for $n \equiv 5 \pmod 8$ ($n \ge 5$), so no truncation occurs. -/
def fMap (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2
  else if n % 4 = 3 then (3 * n + 1) / 2
  else if n % 8 = 1 then (n + 1) / 2
  else (n - 3) / 2

/-- $\tau(n) = \nu_2(n + V_2(n))$ of Proposition `prop:sharp-f` (the paper uses it for $n \ge 1$; $\tau(0) = 0$ is an unused value). -/
def tau (n : ℕ) : ℕ := padicValNat 2 (n + V2 n)

/-- The relation of Proposition `prop:sharp-f`: $y \prec_f x$ ⟺ $y, x \ge 1$ and ($\tau(y) < \tau(x)$, or $\tau(y) = \tau(x)$ and
$y < x$). -/
def precF (y x : ℕ) : Prop := 1 ≤ y ∧ 1 ≤ x ∧ (tau y < tau x ∨ (tau y = tau x ∧ y < x))

/-- **Proposition `prop:sharp-f` (i)** (automaticity). Of the paper text of part (a), "The relation $\prec_f$ is $2$-automatic, transitive and well-founded.",
the part "$2$-automatic". Base 2 only (the paper also claims base 2 only). The second revision of the paper relied on Walnut and on Büchi and BHMV here. -/
def prop71aAuto_stmt : Prop := R3.F34.l4_Rec 2 precF

/-- **Proposition `prop:sharp-f` (ii)** (transitivity). -/
def prop71aTrans_stmt : Prop := ∀ x y z : ℕ, precF x y → precF y z → precF x z

/-- **Proposition `prop:sharp-f` (iii)** (well-foundedness). -/
def prop71aWF_stmt : Prop := WellFounded precF

/-- **Proposition `prop:sharp-f` (iv)**. Paper text: "$f(n)\prec_f n$ for every $n\ge3$." At every step, no waiting. -/
def prop71b_stmt : Prop := ∀ n : ℕ, 3 ≤ n → precF (fMap n) n

/-- **Proposition `prop:sharp-f` (v)**. Paper text: "$f^j(2^a-1)=3^j2^{a-j}-1$ for all $a\ge2$ and $j\le a-1$. Consequently there is
no $C\in\mathbb N$ with $f^j(n)\le C(n+1)$ for all $n,j\in\mathbb N$." -/
def prop71c_stmt : Prop :=
  (∀ a : ℕ, 2 ≤ a → ∀ j : ℕ, j ≤ a - 1 → fMap^[j] (2 ^ a - 1) = 3 ^ j * 2 ^ (a - j) - 1) ∧
    ¬ ∃ C : ℕ, ∀ n j : ℕ, fMap^[j] n ≤ C * (n + 1)

/-- **Proposition `prop:sharp-f`** as a whole (the conjunction of (i)–(v)). -/
def prop71_stmt : Prop :=
  prop71aAuto_stmt ∧ prop71aTrans_stmt ∧ prop71aWF_stmt ∧ prop71b_stmt ∧ prop71c_stmt

/-! ## Proposition `prop:sharp-g` (the example $g$, dropping property (iv)) -/

/-- The map $g$ of Proposition `prop:sharp-g`: $n/2$ on even numbers, $(3n+1)/2$ on $3 \bmod 4$, $2^{\mathrm{len}(n)}$ on $1 \bmod 4$ (the least power of 2
greater than $n$). -/
def gMap (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2
  else if n % 4 = 3 then (3 * n + 1) / 2
  else 2 ^ bitLen n

open Classical in
/-- $\theta(n) \in \{0,1,2,3\}$ of Proposition `prop:sharp-g`: 0 on powers of 2, 1 on $1 \bmod 4$ with $n \ge 5$, 2 on $3 \bmod 4$, 3 on even numbers
that are not powers of 2. The four cases of the paper are disjoint and cover everything ($n=0$ is an even number that is not a power of 2). The
last branch of the if-chain is "neither a power of 2, nor $1 \bmod 4$ and $\ge 5$, nor $3 \bmod 4$" $=$ an even number that is not a power of 2. -/
noncomputable def thetaG (n : ℕ) : ℕ :=
  if IsPow2 n then 0
  else if n % 4 = 1 ∧ 5 ≤ n then 1
  else if n % 4 = 3 then 2
  else 3

open Classical in
/-- $\varphi(n)$ of Proposition `prop:sharp-g`: $n$ on powers of 2, 0 on $1 \bmod 4$ with $n \ge 5$, $2^{t(n)}-1$ on $3 \bmod 4$,
$n$ on even numbers that are not powers of 2. -/
noncomputable def phiG (n : ℕ) : ℕ :=
  if IsPow2 n then n
  else if n % 4 = 1 ∧ 5 ≤ n then 0
  else if n % 4 = 3 then 2 ^ tOne n - 1
  else n

/-- The relation of Proposition `prop:sharp-g`: $(\theta(y),\varphi(y)) <_{\mathrm{lex}} (\theta(x),\varphi(x))$. -/
def precG (y x : ℕ) : Prop :=
  thetaG y < thetaG x ∨ (thetaG y = thetaG x ∧ phiG y < phiG x)

/-- **Proposition `prop:sharp-g` (i)** (automaticity). Of the paper text of part (a), "The relation $\prec_g$ is $2$-automatic, transitive and well-founded.",
the part "$2$-automatic". Base 2 only. -/
def prop72aAuto_stmt : Prop := R3.F34.l4_Rec 2 precG

/-- **Proposition `prop:sharp-g` (ii)** (transitivity). -/
def prop72aTrans_stmt : Prop := ∀ x y z : ℕ, precG x y → precG y z → precG x z

/-- **Proposition `prop:sharp-g` (iii)** (well-foundedness). -/
def prop72aWF_stmt : Prop := WellFounded precG

/-- **Proposition `prop:sharp-g` (iv)**. Paper text: "$g(n)\prec_g n$ for every $n\ge3$." -/
def prop72b_stmt : Prop := ∀ n : ℕ, 3 ≤ n → precG (gMap n) n

/-- **Proposition `prop:sharp-g` (v)**. Paper text: "$g^j(2^a-1)=3^j2^{a-j}-1$ for all $a\ge2$ and $j\le a-1$. Consequently there is
no $C\in\mathbb N$ with $g^j(n)\le C(n+1)$ for all $n,j\in\mathbb N$." -/
def prop72c_stmt : Prop :=
  (∀ a : ℕ, 2 ≤ a → ∀ j : ℕ, j ≤ a - 1 → gMap^[j] (2 ^ a - 1) = 3 ^ j * 2 ^ (a - j) - 1) ∧
    ¬ ∃ C : ℕ, ∀ n j : ℕ, gMap^[j] n ≤ C * (n + 1)

/-- **Proposition `prop:sharp-g`** as a whole. -/
def prop72_stmt : Prop :=
  prop72aAuto_stmt ∧ prop72aTrans_stmt ∧ prop72aWF_stmt ∧ prop72b_stmt ∧ prop72c_stmt

/-! ## Proposition `prop:pow2-mult` -/

/-- The value of $\psi$ of Proposition `prop:pow2-mult` (an integer): $n/2$ on even numbers, $2^{e_r}n+\beta_r$ on odd $n \equiv r \pmod{2^K}$.
The paper's "$e_r, \beta_r$ for each odd $r \in \{0,\dots,2^K-1\}$" is written with functions `e : ℕ → ℕ`, `β : ℕ → ℤ`
(equivalent, since only the values at odd $r < 2^K$ are used). -/
def psiZ (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else (2 : ℤ) ^ e (n % 2 ^ K) * (n : ℤ) + β (n % 2 ^ K)

/-- $\psi$ of Proposition `prop:pow2-mult` as a map on the natural numbers (`toNat`). Under the positivity hypothesis it agrees with $\psi$ on the positive integers. -/
def psiMap (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ) (n : ℕ) : ℕ := (psiZ K e β n).toNat

/-- **Proposition `prop:pow2-mult`**. Paper text: "Let $K\ge1$, and for every odd $r\in\{0,\dots,2^K-1\}$ let
$e_r\in\mathbb N$ and $\beta_r\in\mathbb Z$. Suppose that the map $\psi$ defined on the positive integers by
[$n/2$ on even $n$, $2^{e_r}n+\beta_r$ on odd $n\equiv r$] takes only positive values, and that every orbit of
$\psi$ is bounded. Then there is $C\in\mathbb N$ such that $\psi^i(n)\le C(n+1)$ for all $n\ge1$ and $i\in\mathbb N$."

Difference from the paper (an equivalent reformulation): $\psi$ is a map on the positive integers. In Lean `psiMap : ℕ → ℕ` is extended to everything, and the
hypothesis "takes only positive values" is written as `∀ n ≥ 1, 1 ≤ psiZ … n` (on the integer values). Under this hypothesis the orbits of positive integers
stay in the positive integers, and `psiMap` agrees with $\psi$. "Every orbit is bounded" is an upper bound `Y` for the orbit of each positive integer. -/
def prop74_stmt : Prop :=
  ∀ (K : ℕ) (e : ℕ → ℕ) (β : ℕ → ℤ), 1 ≤ K →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ psiZ K e β n) →
    (∀ n : ℕ, 1 ≤ n → ∃ Y : ℕ, ∀ i : ℕ, (psiMap K e β)^[i] n ≤ Y) →
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ, (psiMap K e β)^[i] n ≤ C * (n + 1)

/-! ## The remark [The Collatz map] -/

/-- $T$ as a map of $\mathcal F(2)$: both classes active, $(A_0,b_0,d_0)=(1,0,2)$, $(A_1,b_1,d_1)=(3,1,2)$.
The checks of (F1)–(F4) are as in the text of the remark. -/
def gT : FMap 2 where
  br s := if (s : ℕ) = 0 then some ⟨1, 0, 2⟩ else some ⟨3, 1, 2⟩
  two_le := le_rfl
  F1 s β h := by
    split_ifs at h
    · cases h; exact ⟨le_rfl, by decide⟩
    · cases h; exact ⟨by norm_num, by decide⟩
  F2 s β h := by
    split_ifs at h
    · cases h; exact ⟨by norm_num, dvd_rfl⟩
    · cases h; exact ⟨by norm_num, dvd_rfl⟩
  F3 s β h := by
    split_ifs at h with hs
    · cases h; rw [hs]; norm_num
    · cases h
      have : (s : ℕ) = 1 := by have := s.isLt; omega
      rw [this]; norm_num
  F4 s β h := by
    split_ifs at h with hs
    · cases h; intro x hx hxs; push_cast; omega
    · cases h; intro x hx _; push_cast; omega

/-- **The remark [The Collatz map]**, the concrete part. Paper text: "The shortcut Collatz map $T$ on the positive
integers is the map of $\mathcal F(2)$ in which both classes are active, with $(A_0,b_0,d_0)=(1,0,2)$ and
$(A_1,b_1,d_1)=(3,1,2)$ … As $T$ has no halting class, no positive integer halts … The hypothesis on neutral cycles
holds … every ordered pair of classes is an edge of $\Gamma(T)$, and the cycle $(1,1)$ has $A=3>2=D$, so it is
expanding and (c) fails. By [the dichotomy theorem `thm:dicho`], (a) fails … Condition (b) fails as well."

Added: `gT.step` agrees with `T` (for every `n`, including `n = 0`), and the active points are the positive integers. -/
def rem46_stmt : Prop :=
  (∀ n : ℕ, gT.step n = T n) ∧ (∀ n : ℕ, gT.Active n ↔ 1 ≤ n) ∧ (∀ x : ℕ, ¬ gT.Halts x) ∧
    gT.NoNeutral ∧ (∀ s t : Fin 2, gT.Edge s t) ∧
    gT.ClosedWalk 1 (fun _ => 1) ∧ gT.prodA 1 (fun _ => 1) = 3 ∧ gT.prodD 1 (fun _ => 1) = 2 ∧
    ¬ gT.CondC ∧ ¬ gT.CondA ∧ ¬ gT.CondB

/-- The conclusion of **the remark [The Collatz map]** in terms of $T$ (a consequence of the dichotomy theorem `thm:dicho`): "in no base $k\ge2$
is there a function $\Phi\colon\mathbb N\to\mathbb N$ with $k$-automatic graph and finite fibres such that $\Phi(T(n))<\Phi(n)$ for all $n\ge1$
outside a finite set." The finite set is a `Finset`. The state type may lie in any universe (stronger than the `Type` of `KRecognizable`). -/
def rem46_plain_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ}, GraphRecognizedBy k Φ M → (∀ v, (Φ ⁻¹' {v}).Finite) →
      ¬ ∃ F : Finset ℕ, ∀ n : ℕ, 1 ≤ n → n ∉ F → Φ (T n) < Φ n

/-- The last claim of **the remark [The Collatz map]** (a consequence of Theorem C, without finiteness of the fibres): "This is a weaker form of a
consequence of Theorem C, which gives the same conclusion without the assumption on the fibres: … for an arbitrary
finite exceptional set $F$, to which we add $0$ …, one applies the bound of Theorem C with $f=T$ and $c=2$ to the
orbit of $2^a-1$ …" -/
def rem46_C_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ}, GraphRecognizedBy k Φ M →
      ¬ ∃ F : Finset ℕ, ∀ n : ℕ, 1 ≤ n → n ∉ F → Φ (T n) < Φ n

/-! ## The remark [The hypotheses] -/

/-- The first map of the remark: $M=2$, class 0 halts, class 1 has the branch $(1,2,1)$ ($x+2$ for odd $x$). -/
def g45a : FMap 2 where
  br s := if (s : ℕ) = 1 then some ⟨1, 2, 1⟩ else none
  two_le := le_rfl
  F1 s β h := by
    split_ifs at h
    · cases h; exact ⟨le_rfl, by decide⟩
  F2 s β h := by
    split_ifs at h
    · cases h; exact ⟨le_rfl, by decide⟩
  F3 s β h := by
    split_ifs at h
    · cases h; exact one_dvd _
  F4 s β h := by
    split_ifs at h
    · cases h; intro x hx _; push_cast; omega

/-- The second map of the remark: $M=2$, class 0 halts, class 1 has the branch $(1,0,1)$ ($x$ for odd $x$). -/
def g45b : FMap 2 where
  br s := if (s : ℕ) = 1 then some ⟨1, 0, 1⟩ else none
  two_le := le_rfl
  F1 s β h := by
    split_ifs at h
    · cases h; exact ⟨le_rfl, by decide⟩
  F2 s β h := by
    split_ifs at h
    · cases h; exact ⟨le_rfl, by decide⟩
  F3 s β h := by
    split_ifs at h
    · cases h; exact one_dvd _
  F4 s β h := by
    split_ifs at h
    · cases h; intro x hx _; push_cast; omega

/-- The third function of the remark, $\Phi(n) = 2^{\nu_2(n+1)}$. -/
def phi45 (n : ℕ) : ℕ := 2 ^ padicValNat 2 (n + 1)

/-- **The remark [The hypotheses]**, first part. Paper text: "Let $M=2$, let the class $0$ halt, and give the class
$1$ the branch $(1,2,1)$, that is, $g(x)=x+2$ for odd $x$. Then $\Gamma(g)$ consists of the vertex $1$ with the
neutral loop $1\to1$; condition (c) holds, but (b) fails, since $g^j(1)=2j+1$ for every $j$. … Neither map halts on
any odd integer, and for both maps (a) fails by [Proposition `prop:dicho-neutral-norank`]." -/
def rem45a_stmt : Prop :=
  (∀ s : Fin 2, g45a.ActiveClass s ↔ (s : ℕ) = 1) ∧
    (∀ s t : Fin 2, g45a.Edge s t ↔ ((s : ℕ) = 1 ∧ (t : ℕ) = 1)) ∧
    g45a.ClosedWalk 1 (fun _ => 1) ∧ g45a.prodA 1 (fun _ => 1) = g45a.prodD 1 (fun _ => 1) ∧
    ¬ g45a.NoNeutral ∧ g45a.CondC ∧ ¬ g45a.CondB ∧ (∀ j : ℕ, g45a.step^[j] 1 = 2 * j + 1) ∧
    (∀ x : ℕ, x % 2 = 1 → ¬ g45a.Halts x) ∧ ¬ g45a.CondA

/-- **The remark [The hypotheses]**, second part. Paper text: "With the branch $(1,0,1)$ instead, $g(x)=x$ for odd $x$, conditions
(b) and (c) hold, while (a) fails, because $\Phi(g(n))<\Phi(n)$ is false for every odd $n$. Neither map halts on any
odd integer, and for both maps (a) fails by [Proposition `prop:dicho-neutral-norank`]." -/
def rem45b_stmt : Prop :=
  (∀ s : Fin 2, g45b.ActiveClass s ↔ (s : ℕ) = 1) ∧
    (∀ s t : Fin 2, g45b.Edge s t ↔ ((s : ℕ) = 1 ∧ (t : ℕ) = 1)) ∧
    g45b.ClosedWalk 1 (fun _ => 1) ∧ g45b.prodA 1 (fun _ => 1) = g45b.prodD 1 (fun _ => 1) ∧
    ¬ g45b.NoNeutral ∧ g45b.CondB ∧ g45b.CondC ∧
    (∀ (Φ : ℕ → ℕ) (n : ℕ), n % 2 = 1 → ¬ Φ (g45b.step n) < Φ n) ∧
    (∀ x : ℕ, x % 2 = 1 → ¬ g45b.Halts x) ∧ ¬ g45b.CondA

/-- **The remark [The hypotheses]**, third part (finiteness of the fibres cannot be dropped). Paper text: "for $M=2$ with the class $0$ halting and
the branch $(3,1,2)$ on the class $1$, we have $\nu_2(g(n)+1)=\nu_2(n+1)-1$ for odd $n$, so the map halts on every
positive integer, and $\Phi(n):=2^{\nu_2(n+1)}$ satisfies $\Phi(g(n))=\Phi(n)/2$ for every odd $n$ and has
$2$-automatic graph …, whereas (c) fails because of the loop $1\to1$ with $A=3>2=D$."

The map is `R3.F7.gh` (the same map as the example in `R3/F7`). The last two conjuncts make explicit the conclusion of the remark (the form of (a) without
finiteness of the fibres holds, but neither (c) nor (a) holds). -/
def rem45c_stmt : Prop :=
  R3.F7.gh.AllHalt ∧
    (∀ n : ℕ, n % 2 = 1 → padicValNat 2 (R3.F7.gh.step n + 1) = padicValNat 2 (n + 1) - 1) ∧
    (∀ n : ℕ, n % 2 = 1 → phi45 (R3.F7.gh.step n) = phi45 n / 2) ∧
    KRecognizable 2 phi45 ∧ ¬ R3.F7.gh.CondC ∧
    (∃ F : Finset ℕ, ∀ n : ℕ, R3.F7.gh.Active n → n ∉ F → phi45 (R3.F7.gh.step n) < phi45 n) ∧
    ¬ R3.F7.gh.CondA

/-! ## The lexicographic certificate (`F5_stmt`, a corollary of Theorem A) -/

/-- The lexicographic product of a list of relations $R_0,\dots,R_{m-1}$: $y \prec x$ ⟺ $R_i(y,x)$ for some $i$, and for every $j<i$,
$y$ and $x$ are incomparable under $R_j$. -/
def lexProd {m : ℕ} (R : Fin m → ℕ → ℕ → Prop) (y x : ℕ) : Prop :=
  ∃ i : Fin m, R i y x ∧ ∀ j : Fin m, j < i → ¬ R j y x ∧ ¬ R j x y

/-- Strict weak order: transitive, with transitive incomparability (irreflexivity is not assumed, since it follows from well-foundedness;
including it gives an equivalent notion). -/
def IsStrictWeak (R : ℕ → ℕ → Prop) : Prop :=
  (∀ x y z, R x y → R y z → R x z) ∧
    (∀ x y z, ¬ R x y → ¬ R y x → ¬ R y z → ¬ R z y → ¬ R x z ∧ ¬ R z x)

/-- **`H2.lexPre`** (a component of `F5_stmt`): the lexicographic product of components that are automatic in base `k`, strict weak orders and
well-founded is automatic in base `k`, transitive and well-founded. Source statement: "if each component is a $k$-automatic strict weak order
… and well-founded, then the lexicographic product has the same properties." Being a strict weak order (transitivity of incomparability) is not
included in the conclusion (of the "same properties" of the source, `F5_stmt` uses only automaticity, transitivity and well-foundedness). -/
def lexPre_stmt : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → ∀ R : Fin m → ℕ → ℕ → Prop,
    (∀ i, R3.F34.l4_Rec k (R i)) → (∀ i, IsStrictWeak (R i)) → (∀ i, WellFounded (R i)) →
      R3.F34.l4_Rec k (lexProd R) ∧ (∀ x y z, lexProd R x y → lexProd R y z → lexProd R x z) ∧
        WellFounded (lexProd R)

/-- **The lexicographic certificate** (`F5_stmt`). Source statement: "a lexicographic tuple of automatic strict weak orders cannot
descend at every step, as a corollary of Theorem A". Every base `k ≥ 2` (both bases that are not powers of 2 and bases `2^e`; the Lean
form `autoWF_all` of Theorem A covers every base `k ≥ 2`), any number `m` of components, descent at every step (`n > 2`), no waiting. -/
def F5_stmt : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → ∀ R : Fin m → ℕ → ℕ → Prop,
    (∀ i, R3.F34.l4_Rec k (R i)) → (∀ i, IsStrictWeak (R i)) → (∀ i, WellFounded (R i)) →
      ¬ ∀ n : ℕ, 2 < n → lexProd R (T n) n

/-! ## Optional: the remark [rankings and orders] and the running text -/

/-- **The remark [rankings and orders]** (the part on $f$). Paper text: "The maps $f$ and $g$ satisfy $n\le5f(n)$ and $n\le2g(n)$
for every $n\in\mathbb N$ … Hence in no base $k\ge2$ is there a function $\Phi\colon\mathbb N\to\mathbb N$ with
$k$-automatic graph and $\Phi(f(n))<\Phi(n)$ for every $n>2$, and the same holds for $g$.", together with
"$f$ satisfies $n\le5f(n)$ but not $n\le2f(n)$" from the opening of the same section. -/
def remRank_stmt : Prop :=
  (∀ n : ℕ, n ≤ 5 * fMap n) ∧ ¬ (∀ n : ℕ, n ≤ 2 * fMap n) ∧ (∀ n : ℕ, n ≤ 2 * gMap n) ∧
    (∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ},
      GraphRecognizedBy k Φ M → ¬ ∀ n : ℕ, 2 < n → Φ (fMap n) < Φ n) ∧
    (∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → ∀ {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ},
      GraphRecognizedBy k Φ M → ¬ ∀ n : ℕ, 2 < n → Φ (gMap n) < Φ n)

/-- Running text (after Proposition `prop:sharp-f`): the Walnut FALSE sentences and sample values, and "every orbit of a positive integer reaches $\{1,2\}$".
Paper text: "$f$ does not descend in the usual order ($f(3)=5$), and $T$ does not descend along $\prec_f$ …; for
instance $T(5)=8$, while $\tau(5)=1<4=\tau(8)$. The predicates … check sample values such as $2^{\tau(11)}=4$,
$f(9)=f(13)=5$ and $f(11)=17$ … By (b) and the well-foundedness of $\prec_f$, every orbit of a positive integer
reaches $\{1,2\}$; here $f(1)=f(2)=1$." -/
def text71_stmt : Prop :=
  fMap 3 = 5 ∧ T 5 = 8 ∧ tau 5 = 1 ∧ tau 8 = 4 ∧ ¬ precF (T 5) 5 ∧ V2 (11 + V2 11) = 4 ∧
    fMap 9 = 5 ∧ fMap 13 = 5 ∧ fMap 11 = 17 ∧ fMap 1 = 1 ∧ fMap 2 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, fMap^[j] n ≤ 2)

/-- Running text (after Proposition `prop:sharp-g`). Paper text: "sample values such as $g(5)=8$, $g(9)=16$, $g(7)=11$, $g(5)\ne16$,
$\theta(5)=1$, $\theta(7)=2$ and $\varphi(11)=3$ … every orbit of a positive integer reaches $\{1,2\}$." -/
def text72_stmt : Prop :=
  gMap 5 = 8 ∧ gMap 9 = 16 ∧ gMap 7 = 11 ∧ gMap 5 ≠ 16 ∧ thetaG 5 = 1 ∧ thetaG 7 = 2 ∧ phiG 11 = 3 ∧
    (∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, gMap^[j] n ≤ 2)

end Collatz.Buchi.R3.H2
