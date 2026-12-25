import CollatzProof.Buchi.R3.LevL.Statements

/-!
# Definitions shared by the implementation modules of proposition `LevL.lev_stmt` and theorem `LevL.thmL_stmt` (no proofs)

Only the definitions needed by the statements of the lemmas shared between the modules are placed here. No theorems.
Written proof: the written proof of proposition `LevL.lev_stmt` and theorem `LevL.thmL_stmt`.

* §1 2-adic congruence: the written proof works over $\mathbb Z_2$, but the 2-adic numbers that occur (the periodic points $\xi$, the points $p^*_j$ following a walk)
  are all rationals with odd denominators (`perPt_oddDen` of `U_AFF` and `qStar_oddDen` of `U_PSTAR`), so the congruence `Cong2` over $\mathbb Q$ is used.
  `Cong2 n y y'` is $\nu_2(y - y') \ge n$ (including $y = y'$). The written proof's fuel $\tau(y) \ge n$ is `Cong2 n y ξ`.
* §2 linear maps along a walk (`walkQ_affine` of `U_AFF`), the backward construction (`follows_walkBack` of `U_AFF`),
  periodic points (`perPt_*` of `U_AFF`), and the walk $P_j$ and the points $p^*_j$ of the written proof.
* §3 bands ($\mathrm{bd}(s) = e(\mathrm{comp}(s))$ in the written proof).
* §4 ranks on subsets ($\mathrm{rk}_Y$ and $\mathrm{ht}(Y)$ in the written proof) and the pieces of proposition `LevL.lev_stmt`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

/-! ## §1 2-adic congruence -/

/-- $\nu_2(y - y') \ge n$: the reduced denominator of $(y - y')/2^n$ is odd. For $y, y' \in \mathbb N$ this is $y \equiv y' \pmod{2^n}$. -/
def Cong2 (n : ℕ) (y y' : ℚ) : Prop := Odd ((y - y') / 2 ^ n).den

/-- The 2-adic residue of a rational $\xi$ with odd denominator: $0 \le r < 2^a$ with $\xi \equiv r \pmod{2^a}$
($\sum_{l<a}\mathrm{dig}_l(\xi)2^l$ in the written proof). -/
noncomputable def res2 (a : ℕ) (ξ : ℚ) : ℕ := ((ξ.num : ZMod (2 ^ a)) * ((ξ.den : ZMod (2 ^ a)))⁻¹).val

/-- The 2-adic shift $S^a(\xi) = (\xi - \text{its lowest } a \text{ digits})/2^a$ (as in the written proof). -/
noncomputable def sh2 (a : ℕ) (ξ : ℚ) : ℚ := (ξ - (res2 a ξ : ℚ)) / 2 ^ a

/-! ## §2 Linear maps along a walk -/

/-- The composition $\varphi_{p_{t-1}} \circ \cdots \circ \varphi_{p_0}$ of $t$ steps along the walk `p` ($\varphi_s(y) = (A_s y + b_s)/2$,
`Q5ORD.phiQ`). -/
noncomputable def walkQ {M : ℕ} (g : FMap M) (p : ℕ → Fin M) : ℕ → ℚ → ℚ
  | 0, y => y
  | t + 1, y => phiQ g (p t) (walkQ g p t y)

/-- One backward step $y \mapsto (2y - b_s)/A_s$. -/
noncomputable def backQ {M : ℕ} (g : FMap M) (s : Fin M) (y : ℚ) : ℚ :=
  (2 * y - (g.coefB s : ℚ)) / (g.coefA s : ℚ)

/-- $t$ steps backward: `walkQ g p t (walkBack g p t y) = y`. -/
noncomputable def walkBack {M : ℕ} (g : FMap M) (p : ℕ → Fin M) : ℕ → ℚ → ℚ
  | 0, y => y
  | t + 1, y => walkBack g p t (backQ g (p t) y)

/-- The rational $y$ follows the walk `p` for $t$ steps (in the written proof: "the first $t+1$ terms of the itinerary are $p_0 \cdots p_t$"). -/
def FollowsQ {m : ℕ} (g : FMap (2 ^ m)) (p : ℕ → Fin (2 ^ m)) (t : ℕ) (y : ℚ) : Prop :=
  ∀ i, i ≤ t → Cong2 m (walkQ g p i y) (((p i : ℕ) : ℕ) : ℚ)

/-- Extend a closed walk (vertices `p 0, …, p (L-1)`) periodically. -/
def loopExt {M : ℕ} (L : ℕ) (p : ℕ → Fin M) : ℕ → Fin M := fun i => p (i % L)

/-- Concatenation of walks: `p i` for $i < n$, and `q (i - n)` from then on. -/
def walkApp {M : ℕ} (n : ℕ) (p q : ℕ → Fin M) : ℕ → Fin M := fun i => if i < n then p i else q (i - n)

/-- The periodic point $\xi = c/(1 - \Pi/2^L)$ of the closed walk $(L, p)$ ($c$ = `walkQ g p L 0`; see `perPt_*` in `U_AFF`). -/
noncomputable def perPt {M : ℕ} (g : FMap M) (L : ℕ) (p : ℕ → Fin M) : ℚ :=
  walkQ g p L 0 / (1 - (g.prodA L p : ℚ) / 2 ^ L)

/-- The walk $P_j$ of the written proof: the first closed walk $(L_1, p_1)$ $j$ times, then the walk $\varpi$ (of length $\ell$), then the second
closed walk $(L_2, p_2)$ forever (used with $\varpi_0 = p_{1,0}$, $\varpi_\ell = p_{2,0}$). -/
def walkP {M : ℕ} (L₁ : ℕ) (p₁ : ℕ → Fin M) (ℓ : ℕ) (ϖ : ℕ → Fin M) (L₂ : ℕ) (p₂ : ℕ → Fin M) (j : ℕ) :
    ℕ → Fin M :=
  walkApp (j * L₁) (loopExt L₁ p₁) (walkApp ℓ ϖ (loopExt L₂ p₂))

/-- The point $q^* = p^*_0$ of the written proof: the point obtained from the periodic point $\xi_2$ by following $\varpi$ backward. -/
noncomputable def qStar {M : ℕ} (g : FMap M) (ℓ : ℕ) (ϖ : ℕ → Fin M) (L₂ : ℕ) (p₂ : ℕ → Fin M) : ℚ :=
  walkBack g ϖ ℓ (perPt g L₂ p₂)

/-- The point $p^*_j$ of the written proof: the point obtained from $q^*$ by following the first closed walk backward $j$ times. -/
noncomputable def pStar {M : ℕ} (g : FMap M) (L₁ : ℕ) (p₁ : ℕ → Fin M) (ℓ : ℕ) (ϖ : ℕ → Fin M) (L₂ : ℕ)
    (p₂ : ℕ → Fin M) (j : ℕ) : ℚ :=
  walkBack g (loopExt L₁ p₁) (j * L₁) (qStar g ℓ ϖ L₂ p₂)

/-! ## §3 Bands -/

/-- A chain of length `k` of EXP1 components reachable from $s$. -/
def ChainFrom {M : ℕ} (g : FMap M) (s : Fin M) (k : ℕ) : Prop :=
  ∃ c : Fin k → Fin M, (∀ i, IsEXP1 g (c i)) ∧ (∀ i, Reach g s (c i)) ∧
    ∀ i j : Fin k, i < j → Reach g (c i) (c j) ∧ ¬ SameComp g (c i) (c j)

/-- The band $\mathrm{bd}(s) = e(\mathrm{comp}(s))$ of the written proof: the maximal number of EXP1 components on a path of the condensation starting from $s$
(the same rewriting as `eStar`; remark 2 at the head of `Statements.lean`). -/
noncomputable def eAt {M : ℕ} (g : FMap M) (s : Fin M) : ℕ := by
  classical exact Nat.findGreatest (ChainFrom g s) M

/-! ## §4 Ranks on subsets and the pieces of proposition `LevL.lev_stmt` -/

/-- The restriction to a subset `Y`. -/
def restr {X : Type} (R : X → X → Prop) (Y : Set X) : Y → Y → Prop := fun a b => R a.1 b.1

/-- The rank $\mathrm{rk}_Y$ of the restriction (as in the written proof). -/
noncomputable def rkOn {X : Type} (R : X → X → Prop) (hwf : WellFounded R) (Y : Set X) (y : Y) : Ordinal.{0} :=
  rk (restr R Y) (InvImage.wf Subtype.val hwf) y

/-- The height $\mathrm{ht}(Y)$ of the restriction (as in the written proof). -/
noncomputable def htOn {X : Type} (R : X → X → Prop) (hwf : WellFounded R) (Y : Set X) : Ordinal.{0} :=
  ht (restr R Y) (InvImage.wf Subtype.val hwf)

/-- The piece $X^u_v := \{x \in D : x = vw,\ x \prec u\}$ of the written proof (a subset of the subtype of $D$). -/
def piece {X : Type} (D : Language X) (R : List X → List X → Prop) (u v : List X) : Set {x // x ∈ D} :=
  {x | v <+: x.1 ∧ R x.1 u}

/-- The class of a piece of the written proof, $c(u, v) := (\delta^*_{\mathcal D}(\iota, v), \delta^*_{\mathcal A}(\iota, v \otimes u),
\delta^*_{\mathcal A}(\iota, v \otimes v))$. -/
def pieceCls {X Γ SD Q : Type} (f : Option X × Option X → Γ) (𝒟 : DFA X SD) (𝒜 : DFA Γ Q) (u v : List X) :
    SD × Q × Q :=
  (𝒟.eval v, 𝒜.eval (convL f v u), 𝒜.eval (convL f v v))

end Collatz.Buchi.R3.LevL
