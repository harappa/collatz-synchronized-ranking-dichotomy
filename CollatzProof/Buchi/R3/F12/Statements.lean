/-
Lean statements for the F2 part (`thm2sharp_stmt`, `cor2sharp_stmt`) and the F1 part (`thm3k_stmt` and its corollary, `cor3k_*_stmt`).

The statements are transcribed from the written proof.


Orientation convention (the same as for the existing `RelRecognizedBy` and `autoWF_all`): Lean's `R y x` means "`y` is below `x`",
that is, the written proof's $R(x, y)$ ("$Y$ is below $X$") is Lean's `R y x`. The written proof's $T(n) \prec n$ is `R (T n) n`.
Automaticity is the existing `RelRecognizedBy k R N` (`encPair` read from the least significant digit; a condition only on words padded with 0 to minimal length).

This file contains no `sorry` and no additional axiom. The implications between the statements (`*_stmt`) and the satisfiability of the hypotheses
are proved in the theorems below (only the statements themselves still need proofs; these are given in the other files of `R3/F12`).
-/
import CollatzProof.Buchi.Order
import CollatzProof.Buchi.AutoWFEven

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi

/-! ## Definitions (correspondence with the definitions of the written proof) -/

/-- The written proof's $\ell(x) := 1 + \lfloor \log_2 x \rfloor$ (for $x \ge 1$, the number of binary digits).
The value at `x = 0` (namely 1) is not used (`Fast` requires `1 ≤ x`). -/
def ell (x : ℕ) : ℕ := Nat.log 2 x + 1

/-- The written proof's **fast**: a positive integer $x$ with $T^i x = 1$ for some $i \le 2\ell(x)$. -/
def Fast (x : ℕ) : Prop := 1 ≤ x ∧ ∃ i, i ≤ 2 * ell x ∧ T^[i] x = 1

/-- The written proof's **good**: fast and $x > B$. The written proof's cutoff $B \ge 0$ may be real, but $x > B$ is
the same as $x > \lfloor B \rfloor$, so natural numbers suffice. -/
def Good (B x : ℕ) : Prop := Fast x ∧ B < x

/-- The written proof's **eligible path** $x_0 = x, x_1 = T x_0, \dots, x_t$: of length $t \ge K$, with every point, including the endpoint, good.
The pair $(x, T^t x)$ of its ends is an eligible pair in the written proof's sense. -/
def Eligible (B K x t : ℕ) : Prop := K ≤ t ∧ ∀ i, i ≤ t → Good B (T^[i] x)

/-- The written proof's "the base $k \ge 2$ is not a power of 2". -/
def NotPowTwo (k : ℕ) : Prop := 2 ≤ k ∧ ∀ e : ℕ, k ≠ 2 ^ e

/-- The written proof's $M_{\mathrm{full}} = \{(x, T^m x) \mid m \ge 1,\ T^i x \ge 3\ (0 \le i < m)\}$ (from the corollary of `thm3k_stmt`).
Lean's `Mfull y x` says that the pair $(x, y)$ lies in $M_{\mathrm{full}}$ (`y` is the lower side). -/
def Mfull (y x : ℕ) : Prop := ∃ m, 1 ≤ m ∧ y = T^[m] x ∧ ∀ i, i < m → 3 ≤ T^[i] x

/-- The union machine of finitely many automata (states are tuples of states of the components; it accepts if some component accepts).
Used for "if each $W_l$ is $k$-automatic, then so is the union" in the corollary of `thm3k_stmt`. -/
def unionDFA {m : ℕ} {τ : Fin m → Type*} (N : ∀ l, DFA (ℕ × ℕ) (τ l)) :
    DFA (ℕ × ℕ) (∀ l, τ l) where
  step s a := fun l => (N l).step (s l) a
  start := fun l => (N l).start
  accept := {s | ∃ l, s l ∈ (N l).accept}

/-! ## Statements -/

/-- **`thm2sharp_stmt`**. The base $k$ is not a power of 2. $R$ is $k$-automatic (aligned at the least significant digit), transitive and irreflexive
(well-foundedness is not assumed). The cutoff $B \ge 0$ and the deadline $K \ge 1$ are arbitrary. Then there is a good $x$ such that
$\neg R(x, T^j x)$ (in Lean, `¬ R (T^[j] x) x`) for every $j$ with $1 \le j \le K$. -/
def thm2sharp_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, NotPowTwo k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B K : ℕ, 1 ≤ K → ∃ x, Good B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (T^[j] x) x

/-- **`cor2sharp_stmt`**. For a base $k$ that is not a power of 2 and $B \ge 0$, there is no $k$-automatic, transitive, irreflexive $\prec$
with $T(n) \prec n$ for all $n > B$. Well-foundedness is not assumed. -/
def cor2sharp_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, NotPowTwo k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B : ℕ, ¬ ∀ n, B < n → R (T n) n

/-- **`thm3k_stmt`**. The base $k$ is not a power of 2 (`NotPowTwo k`). $B \ge 0$, $K \ge 1$.
$R$ is $k$-automatic (aligned at the least significant digit), and $R(x_0, x_t)$ holds for every eligible path $x_0, \dots, x_t$
(in Lean, `R (T^[t] x) x`). Transitivity, irreflexivity and well-foundedness are not assumed. Then there is a strictly increasing sequence of good numbers
$x_1 < x_2 < \cdots$ with $i < j \Rightarrow R(x_i, x_j)$ (in Lean, `R (a j) (a i)`).

The written proof's hypothesis $R \subseteq \mathbb N_{\ge 1}^2$ is not imposed (Lean's `R` is a relation on `ℕ`; the statement is equivalent to the written proof's form: the written proof's form is the special case, and the converse follows by applying the written proof's form to $R \cap \mathbb N_{\ge1}^2$;
the written proof's statement follows from this one, since extending a relation on $\mathbb N_{\ge1}^2$ by false at 0 does not change automaticity). -/
def thm3k_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, Eligible B K x t → R (T^[t] x) x) →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, Good B (a i)) ∧ ∀ i j, i < j → R (a j) (a i)

/-- **First half of the corollary of `thm3k_stmt`**. For $R$ with the same hypotheses as in `thm3k_stmt` and arbitrary well-founded relations $W_1, \dots, W_m$
(not necessarily automatic), $R \not\subseteq W_1 \cup \dots \cup W_m$.
The written proof's well-foundedness ("there is no infinite sequence with $W_l(y_r, y_{r+1})$ for all $r$") is equivalent, under classical logic, to Lean's `WellFounded (W l)`
(`W l y x` means "`y` is below `x`"). The case $m = 0$ is included. -/
def cor3k_disj_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, Eligible B K x t → R (T^[t] x) x) →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
        ¬ ∀ y x, R y x → ∃ l, W l y x

/-- **Second half of the corollary of `thm3k_stmt` (form with an automatic union)** (the "in particular" clause). If the union of well-founded $W_1, \dots, W_m$ is $k$-automatic,
then this union does not contain all eligible pairs. -/
def cor3k_auto_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ x t, Eligible B K x t → ∃ l, W l (T^[t] x) x

/-- **Second half of the corollary of `thm3k_stmt` (form with each $W_l$ automatic)** (the clause "for example, if each $W_l$ is $k$-automatic"). -/
def cor3k_each_stmt.{u} : Prop :=
  ∀ {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {τ : Fin m → Type u} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
        (∀ l, RelRecognizedBy k (W l) (N l)) →
        ¬ ∀ x t, Eligible B K x t → ∃ l, W l (T^[t] x) x

/-- **Second half of the corollary of `thm3k_stmt` ($M_{\mathrm{full}}$ form, automatic union)** (the last sentence of the corollary). If the union of well-founded $W_1, \dots, W_m$ is
$k$-automatic, then this union does not contain all of $M_{\mathrm{full}}$ (a form independent of $B, K$). -/
def cor3k_Mfull_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, NotPowTwo k →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ y x, Mfull y x → ∃ l, W l y x

/-- **Second half of the corollary of `thm3k_stmt` ($M_{\mathrm{full}}$ form, each $W_l$ automatic)**: "a union of finitely many automatic well-founded relations
cannot cover $M_{\mathrm{full}}$". -/
def cor3k_Mfull_each_stmt.{u} : Prop :=
  ∀ {k : ℕ}, NotPowTwo k →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {τ : Fin m → Type u} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
        (∀ l, RelRecognizedBy k (W l) (N l)) →
        ¬ ∀ y x, Mfull y x → ∃ l, W l y x

/-- For comparison: `autoWF_all` restricted to bases that are not powers of 2. -/
def thmA_nonpow2_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, NotPowTwo k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (T n) n

/-! ## Implications between the statements (the original theorems follow as corollaries) -/

universe u

/-- The restricted form is exactly the existing `autoWF_all` (a check that the comparison statement is written correctly). -/
theorem thmA_nonpow2 : thmA_nonpow2_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf
  exact autoWF_all hk.1 hN htrans hwf

/-- `thm2sharp_stmt` ⇒ `cor2sharp_stmt` (the proof of the corollary: $K = 1$). -/
theorem cor2sharp_of_thm2sharp : thm2sharp_stmt.{u} → cor2sharp_stmt.{u} := by
  intro h τ _ k hk R N hN htrans hirr B hdesc
  obtain ⟨x, ⟨_, hxB⟩, hx⟩ := h hk hN htrans hirr B 1 le_rfl
  exact hx 1 le_rfl le_rfl (by simpa using hdesc x hxB)

/-- `cor2sharp_stmt` ⇒ `thmA_nonpow2_stmt` (bases that are not powers of 2): well-foundedness implies irreflexivity, so `cor2sharp_stmt` is stronger than `thmA_nonpow2_stmt`. -/
theorem thmA_of_cor2sharp : cor2sharp_stmt.{u} → thmA_nonpow2_stmt.{u} := by
  intro h τ _ k hk R N hN htrans hwf
  exact h hk hN htrans (fun x => hwf.irrefl.irrefl x) 2

/-- Thinning (for the proof of the corollary; instead of the infinite Ramsey theorem used in the written proof, no Ramsey argument is used here):
from a well-founded `W` and an infinite index set `S`, one can take an infinite subset on which `W (a j) (a i)` never holds for `i < j`. -/
lemma thin (a : ℕ → ℕ) {W : ℕ → ℕ → Prop} (hW : WellFounded W) (S : Set ℕ) (hS : S.Infinite) :
    ∃ S' ⊆ S, S'.Infinite ∧ ∀ i ∈ S', ∀ j ∈ S, i < j → ¬ W (a j) (a i) := by
  refine ⟨{i | i ∈ S ∧ ∀ j ∈ S, i < j → ¬ W (a j) (a i)}, fun i hi => hi.1, ?_, fun i hi => hi.2⟩
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨n0, hn0S, hn0⟩ := hS.exists_gt n
  obtain ⟨_, ⟨i, ⟨hiS, hin⟩, rfl⟩, hmin⟩ :=
    hW.has_min (a '' {i | i ∈ S ∧ n < i}) ⟨a n0, n0, ⟨hn0S, hn0⟩, rfl⟩
  refine ⟨i, ⟨hiS, fun j hjS hij => hmin (a j) ⟨j, ⟨hjS, by omega⟩, rfl⟩⟩, hin⟩

/-- Thinning repeated over finitely many well-founded relations. -/
lemma thin_fin (a : ℕ → ℕ) : ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
    ∀ S : Set ℕ, S.Infinite → ∃ S' ⊆ S, S'.Infinite ∧
      ∀ l, ∀ i ∈ S', ∀ j ∈ S', i < j → ¬ W l (a j) (a i) := by
  intro m
  induction m with
  | zero =>
    intro W _ S hS
    exact ⟨S, le_rfl, hS, fun l => l.elim0⟩
  | succ m ih =>
    intro W hW S hS
    obtain ⟨S1, hS1, hS1i, h1⟩ := ih (fun l => W l.succ) (fun l => hW l.succ) S hS
    obtain ⟨S2, hS2, hS2i, h2⟩ := thin a (hW 0) S1 hS1i
    refine ⟨S2, hS2.trans hS1, hS2i, fun l => ?_⟩
    refine Fin.cases ?_ (fun l' => ?_) l
    · intro i hi j hj hij
      exact h2 i hi j (hS2 hj) hij
    · intro i hi j hj hij
      exact h1 l' i (hS2 hi) j (hS2 hj) hij

/-- `thm3k_stmt` ⇒ the first half of its corollary. -/
theorem cor3k_disj_of_thm3k : thm3k_stmt.{u} → cor3k_disj_stmt.{u} := by
  intro h τ _ k hk B K hK R N hN helig m W hW hsub
  obtain ⟨a, -, -, hcl⟩ := h hk B K hK hN helig
  obtain ⟨S, -, hSi, hS⟩ := thin_fin a m W hW Set.univ Set.infinite_univ
  obtain ⟨i, hi⟩ := hSi.nonempty
  obtain ⟨j, hj, hij⟩ := hSi.exists_gt i
  obtain ⟨l, hl⟩ := hsub _ _ (hcl i j hij)
  exact hS l i hi j hj hij hl

/-- First half of the corollary ⇒ the form with an automatic union (take $R$ to be the union itself). -/
theorem cor3k_auto_of_disj : cor3k_disj_stmt.{u} → cor3k_auto_stmt.{u} := by
  intro h τ _ k hk B K hK m W hW N hN hall
  exact h hk B K hK (R := fun y x => ∃ l, W l y x) hN hall m W hW (fun _ _ hyx => hyx)

lemma unionDFA_evalFrom {m : ℕ} {τ : Fin m → Type*} (N : ∀ l, DFA (ℕ × ℕ) (τ l)) :
    ∀ (w : List (ℕ × ℕ)) (s : ∀ l, τ l),
      (unionDFA N).evalFrom s w = fun l => (N l).evalFrom (s l) w := by
  intro w
  induction w with
  | nil => intro s; rfl
  | cons a w ih =>
    intro s
    rw [DFA.evalFrom_cons, ih]
    funext l
    rw [DFA.evalFrom_cons]
    rfl

/-- The union machine recognizes the union relation. -/
lemma unionDFA_recognized {k m : ℕ} {τ : Fin m → Type*} {W : Fin m → ℕ → ℕ → Prop}
    (N : ∀ l, DFA (ℕ × ℕ) (τ l)) (hN : ∀ l, RelRecognizedBy k (W l) (N l)) :
    RelRecognizedBy k (fun y x => ∃ l, W l y x) (unionDFA N) := by
  intro y x
  rw [DFA.mem_accepts]
  unfold DFA.eval
  rw [show (unionDFA N).start = fun l => (N l).start from rfl, unionDFA_evalFrom]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, (hN l y x).mp ((DFA.mem_accepts _).mpr hl)⟩
  · rintro ⟨l, hl⟩
    exact ⟨l, (DFA.mem_accepts _).mp ((hN l y x).mpr hl)⟩

/-- Form with an automatic union ⇒ form with each $W_l$ automatic. -/
theorem cor3k_each_of_auto : cor3k_auto_stmt.{u} → cor3k_each_stmt.{u} := by
  intro h k hk B K hK m W hW τ _ N hN
  exact h hk B K hK m W hW (unionDFA_recognized N hN)

/-- Form with an automatic union ⇒ the $M_{\mathrm{full}}$ form (used with $B = 2$, $K = 1$: eligible pairs lie in $M_{\mathrm{full}}$). -/
theorem cor3k_Mfull_of_auto : cor3k_auto_stmt.{u} → cor3k_Mfull_stmt.{u} := by
  intro h τ _ k hk m W hW N hN hall
  refine h hk 2 1 le_rfl m W hW hN fun x t ⟨ht, hgood⟩ => hall _ _ ⟨t, ht, rfl, fun i hi => ?_⟩
  have := (hgood i (by omega)).2
  omega

/-- The $M_{\mathrm{full}}$ form (automatic union) ⇒ the form with each $W_l$ automatic. -/
theorem cor3k_Mfull_each_of_Mfull : cor3k_Mfull_stmt.{u} → cor3k_Mfull_each_stmt.{u} := by
  intro h k hk m W hW τ _ N hN
  exact h hk m W hW (unionDFA_recognized N hN)

/-- The $M_{\mathrm{full}}$ form ⇒ `thmA_nonpow2_stmt` (bases that are not powers of 2): a transitive `R` that descends at every step for `n > 2`
contains $M_{\mathrm{full}}$ ($m = 1$, $W_1 = R$). -/
theorem thmA_of_Mfull : cor3k_Mfull_stmt.{u} → thmA_nonpow2_stmt.{u} := by
  intro h τ _ k hk R N hN htrans hwf hdesc
  have hN' : RelRecognizedBy k (fun y x => ∃ _ : Fin 1, R y x) N := fun y x =>
    (hN y x).trans ⟨fun hr => ⟨0, hr⟩, fun ⟨_, hr⟩ => hr⟩
  refine h (τ := τ) hk 1 (fun _ => R) (fun _ => hwf) hN' fun y x ⟨m, hm, hy, h3⟩ => ⟨0, ?_⟩
  subst hy
  exact AutoWF.rel_iter_chain htrans hdesc x m (fun i hi => by have := h3 i hi; omega) m hm le_rfl

/-- Summary of the chain: all forms of the corollary and `thmA_nonpow2_stmt` (bases that are not powers of 2) follow from `thm3k_stmt`. -/
theorem all_of_thm3k (h : thm3k_stmt.{u}) :
    cor3k_disj_stmt.{u} ∧ cor3k_auto_stmt.{u} ∧ cor3k_each_stmt.{u} ∧ cor3k_Mfull_stmt.{u} ∧
      cor3k_Mfull_each_stmt.{u} ∧ thmA_nonpow2_stmt.{u} := by
  have h1 : cor3k_disj_stmt.{u} := cor3k_disj_of_thm3k h
  have h2 : cor3k_auto_stmt.{u} := cor3k_auto_of_disj h1
  have h4 : cor3k_Mfull_stmt.{u} := cor3k_Mfull_of_auto h2
  exact ⟨h1, h2, cor3k_each_of_auto h2, h4, cor3k_Mfull_each_of_Mfull h4, thmA_of_Mfull h4⟩

/-! ## The hypotheses can be satisfied (non-vacuity) -/

/-- A base divisible by an odd prime is not a power of 2. -/
lemma notPowTwo_of_prime_dvd {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hp2 : p ≠ 2) (hpk : p ∣ k) :
    NotPowTwo k := by
  refine ⟨hk, fun e he => hp2 ?_⟩
  subst he
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpk)

/-- Example: the bases 3, 5, 6, 10 are not powers of 2 (covering both even and odd bases with $3 \mid k$, and both odd and even bases with $3 \nmid k$). -/
example : NotPowTwo 3 ∧ NotPowTwo 5 ∧ NotPowTwo 6 ∧ NotPowTwo 10 :=
  ⟨notPowTwo_of_prime_dvd (by norm_num) Nat.prime_three (by norm_num) dvd_rfl,
    notPowTwo_of_prime_dvd (by norm_num) Nat.prime_five (by norm_num) dvd_rfl,
    notPowTwo_of_prime_dvd (by norm_num) Nat.prime_three (by norm_num) (by norm_num),
    notPowTwo_of_prime_dvd (by norm_num) Nat.prime_five (by norm_num) (by norm_num)⟩

/-- The base 4 is a power of 2 (`NotPowTwo` correctly excludes the bases $2^e$). -/
example : ¬ NotPowTwo 4 := fun h => h.2 2 (by norm_num)

/-- The hypotheses of `thm2sharp_stmt` and `cor2sharp_stmt` can be satisfied: the order `(· < ·)` is automatic, transitive and irreflexive (in every base $k \ge 2$).
Then `cor2sharp_stmt` is the negation of "`T n < n` for all `n > B`", a claim with content. -/
example {k : ℕ} (hk : 2 ≤ k) :
    RelRecognizedBy k (· < ·) ltDFA ∧ (∀ x y z : ℕ, x < y → y < z → x < z) ∧ (∀ x : ℕ, ¬ x < x) :=
  ⟨lt_relRecognized hk, fun _ _ _ => lt_trans, fun x => lt_irrefl x⟩

lemma log_two_pow (n : ℕ) : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by norm_num) n

lemma T_iter_two_pow {n i : ℕ} (hi : i ≤ n) : T^[i] (2 ^ n) = 2 ^ (n - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h : 2 ^ (n - i) = 2 * 2 ^ (n - (i + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [h]
    unfold T
    simp

lemma good_two_pow {B n : ℕ} (hn : B < 2 ^ n) : Good B (2 ^ n) := by
  refine ⟨⟨Nat.one_le_two_pow, n, ?_, ?_⟩, hn⟩
  · unfold ell; rw [log_two_pow]; omega
  · rw [T_iter_two_pow le_rfl, Nat.sub_self, pow_zero]

/-- Eligible paths exist for every $B, K$: $2^{B+K} \to 2^B$. Hence the hypothesis of `thm3k_stmt` and of its corollary,
"every eligible pair lies in $R$", is a nonempty constraint (it cannot be satisfied if $R$ contains nothing). -/
lemma eligible_two_pow (B K : ℕ) : Eligible B K (2 ^ (B + K)) K := by
  refine ⟨le_rfl, fun i hi => ?_⟩
  rw [T_iter_two_pow (by omega)]
  exact good_two_pow (lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- The machine accepting everything: the `R` relating everything is automatic (an example in which the hypotheses of `thm3k_stmt` can be satisfied). -/
def allDFA : DFA (ℕ × ℕ) Unit where
  step _ _ := ()
  start := ()
  accept := Set.univ

example {k : ℕ} : RelRecognizedBy k (fun _ _ => True) allDFA := by
  intro y x
  simp [DFA.mem_accepts, allDFA]

/-- The hypotheses of the corollary of `thm3k_stmt` can be satisfied: $m = 1$, $W_1 = (<)$ is well-founded, and the union `∃ l, W l y x` is automatic.
Then the corollary becomes the claims "some eligible pair $(x, T^t x)$ has $T^t x \ge x$" and "some $(x, y) \in M_{\mathrm{full}}$ has $y \ge x$",
which have content. -/
example {k : ℕ} (hk : 2 ≤ k) :
    (∀ _ : Fin 1, WellFounded (fun y x : ℕ => y < x)) ∧
      RelRecognizedBy k (fun y x => ∃ _ : Fin 1, y < x) ltDFA := by
  refine ⟨fun _ => wellFounded_lt, fun y x => ?_⟩
  rw [lt_relRecognized hk y x]
  exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

end Collatz.Buchi.R3.F12
