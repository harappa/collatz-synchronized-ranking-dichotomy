/-
Lean statements of `R3/F22a`: theorems `F22a.tw`, PW, `F22a.lw`, `F22a.lwp` (growing waits).

Source: the written proofs of theorem `F22a.tw`, theorem `F22a.pw`, theorem `F22a.lw`, its corollary (`cor61_stmt`), and theorem `F22a.lwp`.


**Orientation convention** (the same as the existing `RelRecognizedBy`, `TopShort.RelRecognizedTop`, `R3.H5`): Lean's `R y x` means
"`y` is below `x`"; that is, the written proof's $R(x, y)$ ("$y \prec x$") is Lean's `R y x`. The tracks of the pair word are in the order (lower side `y`, upper side `x`),
swapped from the written proof's $\langle x, y\rangle$ ($x$ first). Swapping the alphabet $(a, b) \mapsto (b, a)$ does not change the number of states of the DFA,
so the statements are equivalent with the same $q$ (as in the note of `R3.H5.oddNL_stmt`).

**Conventions of the written proof copied as they are:**
* The relation is on the positive integers (`AutoOn`, `TransPos`, `WFPos`). The value of `R` at 0 does not affect the statements (the failure values are $> B \ge 0$).
* The blank $\square$ is `none`. Leading-digit alignment is the existing `TopShort.encTop` (not redefined); least-significant-digit alignment is `encLowB`, defined here.
  `F22a.tw` and PW have constants depending on the number of states $q$ (`Fintype.card σ`), so writing them with zero padding gives, for the same $q$, statements weaker than the written proof's
  (a relation automatic with zero padding is automatic with blank padding by a DFA with the same number of states that reads blanks as 0 (`autoOn_of_rec`); with leading-digit alignment the converse fails (with zero padding $\langle x, y\rangle$ and $\langle xk^j, y\rangle$ give the same word)).
  The zero-padded forms (the forms that connect to `R3/H5`) are stated as corollaries and derived from the blank-padded forms by short proofs (`pw0_of_pw` etc.).
* The DFA reads a word from its head (Mathlib's `DFA`). Leading-digit alignment reads from the most significant digit, least-significant-digit alignment from the least significant digit.
  The written proof's remark "if an automaton reading from below with leading-digit alignment is given, replace it by the reversed automaton before using `F22a.tw`"
  concerns something outside the hypothesis type of `F22a.tw` (a DFA reading from the top), so it is not put into the statement.

**Strongest form and corollaries:** the strongest form is `lwAll_stmt` (every even base $k \ge 2$, least-significant-digit alignment, blank padding,
"for each band of widths, $n$ steps at width $n$"). It is not one of the source theorems but the "in particular" of theorem `H5.cnt` (in Lean, `R3.H5.cnt`).
The written proof's `F22a.lwp` ($k \ge 4$), `F22a.lw` (with a $\log$ loss), the corollary `cor61_stmt` ($\ell \le r^2$) and PW ($\ell \le r^{E_k}$) are
all corollaries of `lwAll_stmt` (`lw_of_lwAll` etc., proved in this file). `lwAll_stmt` follows from `cnt_stmt` of H5 and
the transfer from blank padding to zero padding `zeroOfBox_stmt` (proved in module `U_CONV`) (`lwAll_of_cnt`, proved in this file).
Only `F22a.tw` (leading-digit alignment) is proved separately (modules `U_TW1`, `U_TW2A`, `U_TW2B`, `U_TW3`; the assembly `tw` is the module `U_TWA`).
The definitions shared by the modules are in `Defs.lean` ($\mathcal E_W$, exclusion, the subset $S_L$).

This file has no `sorry` and no new axioms.

-/
import CollatzProof.Buchi.TopShort
import CollatzProof.Buchi.R3.H5.Statements
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Digits.Lemmas

set_option autoImplicit false

namespace Collatz.Buchi.R3.F22a

open Collatz.Buchi

universe u

/-! ## Definitions (the notation of the written proof) -/

/-- The written proof's $\ell_k(x)$ (the number of base-$k$ digits, `ell k 0 = 0`). The same formula as `ell` of H5 (`R3/H5/Defs.lean`);
it is placed here so that the statement file does not depend on the implementation (`ell_eq_H5` can be closed by `rfl`). -/
def ell (k x : ℕ) : ℕ := (Nat.digits k x).length

/-- The least-significant-digit-aligned pair word $\langle y, x\rangle_\downarrow$ (written proof): length $\max(\ell(y), \ell(x))$, column $i$ is
$(y_i, x_i)$, and above the end of the shorter one the blank $\square$ = `none`. Listed from the low digits (the DFA reads from the low end).
The same shape as the existing `TopShort.encTop` (leading-digit alignment), without reversing `Nat.digits`. -/
def encLowB (k y x : ℕ) : List (Option ℕ × Option ℕ) :=
  List.zip
    ((Nat.digits k y).map some ++
      List.replicate (max (Nat.digits k y).length (Nat.digits k x).length - (Nat.digits k y).length) none)
    ((Nat.digits k x).map some ++
      List.replicate (max (Nat.digits k y).length (Nat.digits k x).length - (Nat.digits k x).length) none)

/-- The written proof's "$R$ is $k$-automatic (with this alignment): there is a $q$-state DFA $\mathcal A$ such that, for positive $x, y$,
$R(x,y) \iff \mathcal A$ accepts the encoding". `enc` is `encLowB k` (least-significant-digit alignment) or `TopShort.encTop k` (leading-digit alignment).
Both directions of the equivalence (the written proof uses both directions). Acceptance on non-positive pairs is not constrained. -/
def AutoOn {σ : Type*} (enc : ℕ → ℕ → List (Option ℕ × Option ℕ)) (R : ℕ → ℕ → Prop)
    (A : DFA (Option ℕ × Option ℕ) σ) : Prop :=
  ∀ y x, 0 < y → 0 < x → (enc y x ∈ A.accepts ↔ R y x)

/-- The relation restricted to the positive integers (`R y x` and both are positive). -/
def PosRel (R : ℕ → ℕ → Prop) : ℕ → ℕ → Prop := fun y x => 0 < y ∧ 0 < x ∧ R y x

/-- The written proof's transitivity (on the positive integers): $R(x,y)$, $R(y,z) \Rightarrow R(x,z)$. -/
def TransPos (R : ℕ → ℕ → Prop) : Prop :=
  ∀ x y z, 0 < x → 0 < y → 0 < z → R x y → R y z → R x z

/-- The written proof's well-foundedness (on the positive integers): there is no infinite sequence of positive integers with $R(x_0, x_1), R(x_1, x_2), \ldots$.
`WellFounded` is the form "every nonempty set has a minimal element", which on the positive integers is equivalent to the form with infinite sequences (a sequence can be chosen
by the least number principle). Irreflexivity is not assumed (it follows from well-foundedness). -/
def WFPos (R : ℕ → ℕ → Prop) : Prop := WellFounded (PosRel R)

/-- The written proof's **failure** (the definition of the prior work): for a cutoff $B$, a seed $z$ and a length $r \ge 1$, $T^t(z) > B$ ($0 \le t \le r$)
and $\neg R(z, T^d(z))$ ($1 \le d \le r$; in Lean, `¬ R (T^[d] z) z`). The wait counts steps of $T$; this is the type of the negation of a bounded wait
($r$ steps without ever going down). The written proof's $B \ge 0$ is an integer. -/
def Fails (R : ℕ → ℕ → Prop) (B z r : ℕ) : Prop :=
  1 ≤ r ∧ (∀ t, t ≤ r → B < T^[t] z) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] z) z

/-- Existence of $t_1$ (the existing `TopShort.exists_J`). -/
lemma t1_exists (k q : ℕ) : ∃ t, (k ^ q + 1) * 2 ^ t ≤ 3 ^ t := by
  obtain ⟨J, -, hJ⟩ := TopShort.exists_J (k ^ q + 1)
  exact ⟨J, hJ.le⟩

/-- The written proof's $t_1 := \lceil\log_{3/2}(k^q + 1)\rceil$, in integers: $\min\{t : (k^q+1)2^t \le 3^t\}$.
Since $(3/2)^t \ge k^q + 1 \iff t \ge \log_{3/2}(k^q+1)$, the two are equal. -/
def t1 (k q : ℕ) : ℕ := Nat.find (t1_exists k q)

/-- The written proof's $E_k := \lceil qk^q\ln k\rceil + 2$. It is named $E_k$ but also depends on $q$. $\ln$ is the natural logarithm (`Real.log`). -/
noncomputable def Ek (k q : ℕ) : ℕ := ⌈(q : ℝ) * (k : ℝ) ^ q * Real.log k⌉₊ + 2

/-! ## Shapes of the conclusions (the parts of the four theorems and the corollary without the hypotheses) -/

/-- The conclusion of `F22a.tw`: for every $N \ge \max(1, \ell(B))$, $N \le \ell(z) < N + 2^q + q + 2t_1$, $r > N$, and
$z$ has a failure of length $r$. -/
def TWConc (k q B : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ N : ℕ, max 1 (ell k B) ≤ N → ∃ z r : ℕ,
    N ≤ ell k z ∧ ell k z < N + 2 ^ q + q + 2 * t1 k q ∧ N < r ∧ Fails R B z r

/-- The conclusion of PW: there are arbitrarily wide seeds ($\forall L_0\ \exists z$ with $\ell(z) \ge L_0$; equivalent to the written proof's "a sequence with $\ell(z) \to \infty$")
and $r \ge 2$ such that $z$ has a failure of length $r$ and $\ell(z) \le r^E$. -/
def PWConc (k E B : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ L0 : ℕ, ∃ z r : ℕ, L0 ≤ ell k z ∧ 2 ≤ r ∧ Fails R B z r ∧ ell k z ≤ r ^ E

/-- The conclusion of `F22a.lw`: there are constants $N_0, C_0, K_0$ such that for every $N \ge N_0$, $N \le \ell(z) \le N + C_0$,
$r \ge \ell(z) - K_0\log_2\ell(z)$, and $z$ has a failure of length $r$. The written proof's $K_0$ may be real, but since $\ell(z) \ge 1$ gives
$\log_2\ell(z) \ge 0$, it can be rounded up to a natural number (equivalent). $\log_2$ is `Real.logb 2`. -/
def LWConc (k B : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∃ N0 C0 K0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ z r : ℕ, N ≤ ell k z ∧ ell k z ≤ N + C0 ∧
    (ell k z : ℝ) - K0 * Real.logb 2 (ell k z) ≤ r ∧ Fails R B z r

/-- The conclusion of `F22a.lwp`: there are constants $N_0, C_0$ such that for every $N \ge N_0$, $N \le \ell(z) \le N + C_0$,
$r \ge \ell(z)$, and $z$ has a failure of length $r$ (the level "$n$ steps at width $n$"). -/
def LWpConc (k B : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∃ N0 C0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ z r : ℕ, N ≤ ell k z ∧ ell k z ≤ N + C0 ∧ ell k z ≤ r ∧ Fails R B z r

/-! ## Statements: the four theorems and the corollary (blank padding, on the positive integers) -/

/-- **Theorem `F22a.tw`** (written proof). All hypotheses: the base $k \ge 2$ is even ($k = 2^ek'$, $e \ge 1$, $k'$ odd and
arbitrary; $k = 2$ included). $R$ is $k$-automatic with leading-digit alignment: a $q$-state DFA `A` ($q$ = `Fintype.card σ`) **reading from the most significant digit**
$\langle y, x\rangle_\uparrow$ (tops aligned, the low end of the shorter one padded with $\square$; the existing `TopShort.encTop`)
represents $R$ on pairs of positive integers. $R$ is transitive and well-founded on the positive integers (irreflexivity is not assumed). Cutoff $B \ge 0$.
Conclusion: for every $N \ge \max(1, \ell(B))$ there is a failure with $N \le \ell(z) < N + 2^q + q + 2t_1$ ($t_1 = \lceil\log_{3/2}(k^q+1)\rceil$)
and wait $r > N$. The constants depend only on $k, q$ (neither on $R$ nor on $B$). Order of the quantifiers:
$\forall k, \mathcal A, R, B$; $\forall N \ge \max(1,\ell(B))$; $\exists z, r$. -/
def TW_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (TopShort.encTop k) R A →
      TransPos R → WFPos R → ∀ B : ℕ, TWConc k (Fintype.card σ) B R

/-- **Theorem `F22a.pw`** (written proof). All hypotheses: the base is $k = 2^e3^c$ ($e, c \ge 1$; not a power of 2,
and the odd part is a power of 3). $R$ is $k$-automatic with least-significant-digit alignment: a $q$-state DFA `A` **reading from the least significant digit**
$\langle y, x\rangle_\downarrow$ (`encLowB`) represents $R$ on pairs of positive integers. $R$ is transitive and well-founded on the positive integers. Cutoff $B \ge 0$.
Conclusion: there are arbitrarily wide seeds $z$ and $r \ge 2$ such that $z$ has a failure of length $r$ and $\ell(z) \le r^{E_k}$,
$E_k = \lceil qk^q\ln k\rceil + 2$. Order of the quantifiers: $\forall k, \mathcal A, R, B$; $\forall L_0$; $\exists z, r$.

Note: since $E_k \ge 2$, this statement follows from the corollary `cor61_stmt` ($\ell(z) \le r^2$, every even base) (`pw_of_lwAll`).
The value of the written proof's PW (the Dirichlet route and the explicit $q$) does not appear in the statement. -/
def PW_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k e c : ℕ}, 1 ≤ e → 1 ≤ c → k = 2 ^ e * 3 ^ c →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
      TransPos R → WFPos R → ∀ B : ℕ, PWConc k (Ek k (Fintype.card σ)) B R

/-- **Theorem `F22a.lw`** (written proof). All hypotheses: the base $k \ge 2$ is even (including 10, 14, 30 and $k = 2$).
$R$ is $k$-automatic with least-significant-digit alignment (`encLowB`, a DFA reading from the least significant digit), and transitive and well-founded on the positive integers. Cutoff $B \ge 0$.
Conclusion: there are constants $N_0, C_0, K_0$ (depending on $R$, the automaton and $B$; placed after `∀ B` as in the written proof's statement; in the written proof $C_0, K_0$ do not depend on $B$, but this statement does not claim that) such that for every $N \ge N_0$
there is a failure with $N \le \ell(z) \le N + C_0$ and $r \ge \ell(z) - K_0\log_2\ell(z)$. Since the constants are existentially quantified, the difference between blank padding and
zero padding does not matter. Order of the quantifiers: $\forall k, \mathcal A, R, B$; $\exists N_0, C_0, K_0$;
$\forall N \ge N_0$; $\exists z, r$. -/
def LW_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
      TransPos R → WFPos R → ∀ B : ℕ, LWConc k B R

/-- **Theorem `F22a.lwp`** (written proof). The hypotheses are those of `F22a.lw`, with the base $k \ge 4$ even
($k = 2$ excluded). Conclusion: there are constants $N_0, C_0$ such that for every $N \ge N_0$ there is a failure with $N \le \ell(z) \le N + C_0$ and $r \ge \ell(z)$.
The order of the quantifiers is that of `F22a.lw`. -/
def LWp_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 4 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
      TransPos R → WFPos R → ∀ B : ℕ, LWpConc k B R

/-- **The corollary of `F22a.lw`** (written proof; proved from `F22a.lw`): for every even base, with least-significant-digit alignment, there are failures with arbitrarily wide seeds and $\ell(z) \le r^2$.
The written proof's sentence does not write $r \ge 2$; it is added to match the shape of the conclusion of PW. Literally stronger, but the whole statement is equivalent to the written proof's
(replace $L_0$ by $\max(L_0, 2)$; then $\ell(z) \ge 2$ and $\ell(z) \le r^2$ give $r \ge 2$). -/
def cor61_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
      TransPos R → WFPos R → ∀ B : ℕ, PWConc k 2 B R

/-- **The strongest form** (not one of the source theorems; the "in particular" of theorem `H5.cnt`, a corollary of Lean's `R3.H5.cnt`): the conclusion of `F22a.lwp`
holds for every even base $k \ge 2$ ($k = 2$ included). The hypotheses are those of `F22a.lw`. The case $k = 2$ is contained in the "in particular" sentence of Theorem 12 of
Mangano's manuscript and in its Lean corollary. The main sentence of Theorem 12 is in counting form. -/
def lwAll_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
      TransPos R → WFPos R → ∀ B : ℕ, LWpConc k B R

/-! ## Statements: the zero-padded forms that connect to the results of H5, and the form with the existing leading-digit-aligned recognition (corollaries) -/

/-- `F22a.tw` written with the existing `TopShort.RelRecognizedTop` (blank padding, all pairs including 0), transitivity on `ℕ` and
`WellFounded R` (the style of H4 and TopFin). It follows from `F22a.tw` by `tw_top_of_tw` (the same $q$). -/
def TWtop_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ∀ B : ℕ, TWConc k (Fintype.card σ) B R

/-- The zero-padded form of PW (the existing `RelRecognizedBy`: the pair word of minimal length padded with 0; transitivity and well-foundedness on `ℕ`).
$q$ is the number of states of the zero-padded DFA. As a statement with the same $q$ it is weaker than PW (`pw0_of_pw`). -/
def PW0_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k e c : ℕ}, 1 ≤ e → 1 ≤ c → k = 2 ^ e * 3 ^ c →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ∀ B : ℕ, PWConc k (Ek k (Fintype.card σ)) B R

/-- The zero-padded form of `F22a.lw` (the same hypothesis type as `cnt_stmt` of H5). -/
def LW0_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ∀ B : ℕ, LWConc k B R

/-- The zero-padded form of `F22a.lwp`. -/
def LWp0_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 4 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ∀ B : ℕ, LWpConc k B R

/-- The zero-padded form of the strongest form (it follows directly from `R3.H5.cnt_stmt`: `lwAll0_of_cnt`). -/
def lwAll0_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ∀ B : ℕ, LWpConc k B R

/-- **Transfer (proved in module `U_CONV`)**: a relation represented by a DFA with least-significant-digit alignment and blank padding on the positive integers, extended to `ℕ`
as false on the pairs containing 0 (`PosRel R`), is represented by a DFA on the zero-padded pair words (`encPair`) (the number of states may change).
The written proof's remark for H5, "determinize the automaton that nondeterministically guesses where □ starts" (head of `R3/H5/Statements.lean`). -/
def zeroOfBox_stmt : Prop :=
  ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
      ∃ (τ : Type u) (_ : Fintype τ) (N : DFA (ℕ × ℕ) τ), RelRecognizedBy k (PosRel R) N

/-! ## Proofs of the corollaries (no `sorry`) -/

section Bridges

lemma transPos_of_trans {R : ℕ → ℕ → Prop} (h : ∀ x y z, R x y → R y z → R x z) : TransPos R :=
  fun x y z _ _ _ hxy hyz => h x y z hxy hyz

lemma wfPos_of_wf {R : ℕ → ℕ → Prop} (h : WellFounded R) : WFPos R :=
  Subrelation.wf (fun {_ _} hr => hr.2.2) h

lemma trans_posRel {R : ℕ → ℕ → Prop} (h : TransPos R) : ∀ x y z, PosRel R x y → PosRel R y z → PosRel R x z :=
  fun x y z hxy hyz => ⟨hxy.1, hyz.2.1, h x y z hxy.1 hxy.2.1 hyz.2.1 hxy.2.2 hyz.2.2⟩

lemma autoOn_top {σ : Type*} {k : ℕ} {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}
    (h : TopShort.RelRecognizedTop k R A) : AutoOn (TopShort.encTop k) R A :=
  fun y x _ _ => h y x

/-- Read blanks as 0. -/
def blank0 : Option ℕ × Option ℕ → ℕ × ℕ := Prod.map (fun o => o.getD 0) (fun o => o.getD 0)

/-- From a zero-padded DFA, the blank-padded DFA that reads blanks as 0 (the same state type). -/
def boxOfZero {σ : Type*} (N : DFA (ℕ × ℕ) σ) : DFA (Option ℕ × Option ℕ) σ where
  step s p := N.step s (blank0 p)
  start := N.start
  accept := N.accept

lemma evalFrom_boxOfZero {σ : Type*} (N : DFA (ℕ × ℕ) σ) :
    ∀ (w : List (Option ℕ × Option ℕ)) (s : σ), (boxOfZero N).evalFrom s w = N.evalFrom s (w.map blank0) := by
  intro w
  induction w with
  | nil => intro s; rfl
  | cons p w ih => intro s; rw [DFA.evalFrom_cons, List.map_cons, DFA.evalFrom_cons, ih]; rfl

lemma map_getD_track (l : List ℕ) (n : ℕ) :
    (l.map some ++ List.replicate n (none : Option ℕ)).map (fun o => o.getD 0) = l ++ List.replicate n 0 := by
  simp [List.map_append, List.map_replicate]

lemma encLowB_blank0 (k y x : ℕ) : (encLowB k y x).map blank0 = encPair k y x := by
  unfold encLowB encPair blank0 padTo
  rw [← List.zip_map, map_getD_track, map_getD_track]

/-- A relation represented with zero padding is also represented with blank padding on the positive integers, by a DFA with the same number of states that reads blanks as 0. -/
lemma autoOn_of_rec {σ : Type*} {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}
    (h : RelRecognizedBy k R N) : AutoOn (encLowB k) R (boxOfZero N) := by
  intro y x _ _
  rw [← h y x, DFA.mem_accepts, DFA.mem_accepts]
  unfold DFA.eval
  rw [evalFrom_boxOfZero, encLowB_blank0]
  rfl

lemma fails_mono {R : ℕ → ℕ → Prop} {B z r r' : ℕ} (h : Fails R B z r) (h1 : 1 ≤ r') (hr : r' ≤ r) :
    Fails R B z r' :=
  ⟨h1, fun t ht => h.2.1 t (le_trans ht hr), fun d hd1 hd2 => h.2.2 d hd1 (le_trans hd2 hr)⟩

end Bridges

section Concl

/-- The conclusion of `F22a.lw` from that of `F22a.lwp` ($K_0 = 0$). -/
lemma lwConc_of_lwpConc {k B : ℕ} {R : ℕ → ℕ → Prop} (h : LWpConc k B R) : LWConc k B R := by
  obtain ⟨N0, C0, hN⟩ := h
  refine ⟨N0, C0, 0, fun N hN0 => ?_⟩
  obtain ⟨z, r, h1, h2, h3, h4⟩ := hN N hN0
  refine ⟨z, r, h1, h2, ?_, h4⟩
  have : ((ell k z : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h3
  simpa using this

/-- The shape of the conclusion of PW from that of `F22a.lwp` (any exponent $E \ge 1$). -/
lemma pwConc_of_lwpConc {k B E : ℕ} {R : ℕ → ℕ → Prop} (hE : 1 ≤ E) (h : LWpConc k B R) :
    PWConc k E B R := by
  obtain ⟨N0, C0, hN⟩ := h
  intro L0
  obtain ⟨z, r, h1, -, h3, h4⟩ := hN (max N0 (max L0 2)) (le_max_left _ _)
  refine ⟨z, r, le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans h1 h3), h4,
    le_trans h3 (Nat.le_self_pow (by omega) r)⟩

end Concl

section Stmts

lemma lwp_of_lwAll : lwAll_stmt.{u} → LWp_stmt.{u} :=
  fun h _ _ _ hk hev _ _ hA ht hw B => h (by omega) hev hA ht hw B

lemma lw_of_lwAll : lwAll_stmt.{u} → LW_stmt.{u} :=
  fun h _ _ _ hk hev _ _ hA ht hw B => lwConc_of_lwpConc (h hk hev hA ht hw B)

/-- The written proof's form "for $k \ge 4$, `F22a.lwp` ⇒ `F22a.lw`" ($K_0 = 0$). `F22a.lw` for $k = 2$ does not follow from `F22a.lwp` (use `lw_of_lwAll`). -/
lemma lw_ge4_of_lwp : LWp_stmt.{u} →
    ∀ {σ : Type u} [Fintype σ] {k : ℕ}, 4 ≤ k → Even k →
      ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, AutoOn (encLowB k) R A →
        TransPos R → WFPos R → ∀ B : ℕ, LWConc k B R :=
  fun h _ _ _ hk hev _ _ hA ht hw B => lwConc_of_lwpConc (h hk hev hA ht hw B)

lemma cor61_of_lwAll : lwAll_stmt.{u} → cor61_stmt.{u} :=
  fun h _ _ _ hk hev _ _ hA ht hw B => pwConc_of_lwpConc (by norm_num) (h hk hev hA ht hw B)

lemma pw_of_lwAll : lwAll_stmt.{u} → PW_stmt.{u} := by
  intro h σ _ k e c he hc hk R A hA ht hw B
  have hk2 : 2 ≤ k := by
    subst hk
    have h1 : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    have h2 : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hev : Even k := by
    subst hk
    exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right _
  exact pwConc_of_lwpConc (by unfold Ek; omega) (h hk2 hev hA ht hw B)

lemma tw_top_of_tw : TW_stmt.{u} → TWtop_stmt.{u} :=
  fun h _ _ _ hk hev _ _ hA ht hw B =>
    h hk hev (autoOn_top hA) (transPos_of_trans ht) (wfPos_of_wf hw) B

lemma pw0_of_pw : PW_stmt.{u} → PW0_stmt.{u} :=
  fun h _ _ _ _ _ he hc hk _ _ hN ht hw B =>
    h he hc hk (autoOn_of_rec hN) (transPos_of_trans ht) (wfPos_of_wf hw) B

lemma lw0_of_lw : LW_stmt.{u} → LW0_stmt.{u} :=
  fun h _ _ _ hk hev _ _ hN ht hw B =>
    h hk hev (autoOn_of_rec hN) (transPos_of_trans ht) (wfPos_of_wf hw) B

lemma lwp0_of_lwp : LWp_stmt.{u} → LWp0_stmt.{u} :=
  fun h _ _ _ hk hev _ _ hN ht hw B =>
    h hk hev (autoOn_of_rec hN) (transPos_of_trans ht) (wfPos_of_wf hw) B

end Stmts

section H5link

/-- From the failure of H5 (a seed of width $n$, $n$ steps), the failure here and the number of digits. -/
lemma fails_of_failsTest {k B n z : ℕ} {R : ℕ → ℕ → Prop} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (h : H5.FailsTest k B R n z) : ell k z = n ∧ Fails R B z n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, hn, h3, h4⟩
  apply le_antisymm
  · exact (Nat.digits_length_le_iff (by omega) z).mpr h2
  · have h5 : n - 1 < ell k z := (Nat.lt_digits_length_iff (by omega) z).mpr h1
    omega

/-- **Connection to H5**: from `R3.H5.cnt_stmt` (theorem `H5.cnt`), the zero-padded form of the strongest form. -/
lemma lwAll0_of_cnt : H5.cnt_stmt.{u} → lwAll0_stmt.{u} := by
  intro hc σ _ k hk hev R N hN ht hw B
  obtain ⟨C, d, T0, hT⟩ := hc hk hev hN ht hw B
  refine ⟨max T0 1, C, fun Nw hNw => ?_⟩
  obtain ⟨n, hn1, hn2, hn3⟩ := hT Nw (le_trans (le_max_left _ _) hNw)
  have hn : 1 ≤ n := le_trans (le_trans (le_max_right _ _) hNw) hn1
  have hkn : H5.kn n ≤ n := Nat.clog_le_of_le_pow (Nat.pow_le_pow_left (by norm_num) n)
  have hpos : 0 < (k / 2) ^ n * n.choose (H5.kn n) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.choose_pos hkn)
  have hF : H5.FCount k B R n ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hn3; omega
  obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero hF
  obtain ⟨hl, hf⟩ := fails_of_failsTest hk hn hz
  exact ⟨z, n, by omega, by omega, by omega, hf⟩

/-- The strongest form (blank padding) follows from `cnt_stmt` of H5 and the transfer `zeroOfBox_stmt`. -/
lemma lwAll_of_cnt : H5.cnt_stmt.{u} → zeroOfBox_stmt.{u} → lwAll_stmt.{u} := by
  intro hc hz σ _ k hk hev R A hA ht hw B
  obtain ⟨τ, _, N, hN⟩ := hz hk hA
  obtain ⟨N0, C0, hL⟩ := lwAll0_of_cnt hc hk hev hN (trans_posRel ht) hw B
  refine ⟨N0, C0, fun Nw hNw => ?_⟩
  obtain ⟨z, r, h1, h2, h3, hf⟩ := hL Nw hNw
  refine ⟨z, r, h1, h2, h3, hf.1, hf.2.1, fun d hd1 hd2 hR => hf.2.2 d hd1 hd2 ⟨?_, ?_, hR⟩⟩
  · exact lt_of_le_of_lt (Nat.zero_le B) (hf.2.1 d hd2)
  · exact lt_of_le_of_lt (Nat.zero_le B) (by simpa using hf.2.1 0 (Nat.zero_le _))

end H5link

end Collatz.Buchi.R3.F22a
