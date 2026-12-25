/-
Implementation of the module `U_MNon` (no markers of unproved parts).
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.Z01.UMNon`. The needed auxiliary lemmas of the modules `U_Lam`, `U_Climb`, `U_Q2` and `U_Trap`
(`shift`, `const_of_periodic`, `eventually_periodic_out` (extended to general streams), `T_iter_mul`, `num_mul_eq`,
`isCoprime_num_den`, `runFrom_append`) are not within the imports of this file, so they are copied here.

Differences from step 2 (and its supplement) of the argument reading from the top in the written proof (route only; the claims are the same):
* Pumping (pigeonhole on the states from position 1 on, in a run of length $\lvert Q\rvert + 2$) and the case where $y$ contains both 0 and 1 are
  as in the written proof. That the value of $xy^\infty$ is a non-dyadic rational in $[1,2)$ whose expansion read from the top is exactly $xy^\infty$
  is shown from the fact that $t_i := 2^i\theta - v_i$ ($v_i$ is the value of the first $i+1$ letters) stays in $(0,1)$ (`UMNon.stream_rat`).
* In the cases $y = 1^j$ and $y = 0^j$, instead of "the $n$ of one step ($J = 1$) and induction on the 3-adic valuation" of the written proof, the odd steps are
  used together, $J := X + 1$ (or $X$) steps at once ($X$ is the value of `x`). Since $3^J > X + 1$, $3^J \nmid X + 1$, and
  $\theta' := \mathcal N((X+1)/3^J)$ (or $\mathcal N(X/3^J)$) is not dyadic. If $\theta' \in \Lambda^{\mathrm M}$,
  we are done. Otherwise the constant segments of $\tau^{\mathrm M}(\theta')$ are shorter than $B$ (the run on an eventually periodic stream).
  - $y = 1^j$: at a position $K$ where the digit of $\theta'$ is 1 (there are infinitely many, since $\theta'$ is not dyadic), take $w := \lfloor 2^K\theta'\rfloor$ (odd) and
    $n := 2^Jw - 1$. The word of $n$ is the first $K$ letters of $\theta'$, then 0, then $1^J$, so $\lambda(n) < B + J + 1$.
    The word of $T^J(n) = 3^Jw - 1 \in [(X+1)2^{K'+2J} - 2^{2J}, (X+1)2^{K'+2J})$ is $x1^{K'}\cdots$, so
    $\lambda(T^Jn) \ge K' - j + 1$.
  - $y = 0^j$: the word of $n := 2^Jw - 1$ with $w := \lfloor 2^K\theta'\rfloor + 1$ is the first $K+1$ letters of $\theta'$ followed by $1^J$, so
    $\lambda(n) < B + J$. The word of $T^J(n) = 3^Jw - 1 \in [X2^{K'+2J}, X2^{K'+2J} + 2^{2J})$ is $x0^{K'}\cdots$.
  In both cases, taking $K'$ large contradicts (MON) ($J$ steps, intermediate values at least $n$). The case "$x$ is empty" of the written proof does not occur.
* $\theta'$ is written not with `Nrm` but as $A2^{2A}/(3^A2^\beta)$ ($\beta := \lfloor\log_2\lfloor A2^{2A}/3^A\rfloor\rfloor$)
  (the same number; `InLamM` does not use `Nrm`).
* Upstream lemmas used: `bits_floor_rev` and `mdig_eventually_periodic` of `U_MQ`, and `lam_ge_iff`, `outFrom_length`,
  `outFrom_append`, `outFrom_stream` of `U_Runs`. The lemmas of `U_MLam` are not used (the import is kept).
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_MQ
import CollatzProof.Buchi.R3.Z01.U_MLam
import CollatzProof.Buchi.R3.Z01.U_Runs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UMNon

/-! ### Arithmetic of words read from the top (`(Nat.bits n).reverse`) -/

lemma wd_two_mul {c : ℕ} (hc : c ≠ 0) :
    (Nat.bits (2 * c)).reverse = (Nat.bits c).reverse ++ [false] := by
  rw [Nat.bit0_bits c hc]; simp

lemma wd_two_mul_add_one (c : ℕ) :
    (Nat.bits (2 * c + 1)).reverse = (Nat.bits c).reverse ++ [true] := by
  rw [Nat.bit1_bits c]; simp

/-- The word of $a2^s + r$ ($r < 2^s$) starts with the word of $a$. -/
lemma wd_shift (a : ℕ) (ha : a ≠ 0) : ∀ (s r : ℕ), r < 2 ^ s →
    ∃ L : List Bool, (Nat.bits (a * 2 ^ s + r)).reverse = (Nat.bits a).reverse ++ L := by
  intro s
  induction s with
  | zero => intro r hr; refine ⟨[], ?_⟩; simp at hr; subst hr; simp
  | succ s ih =>
    intro r hr
    have hr2 : r / 2 < 2 ^ s := by rw [pow_succ] at hr; omega
    obtain ⟨L, hL⟩ := ih (r / 2) hr2
    have hne : a * 2 ^ s + r / 2 ≠ 0 := by
      have : 0 < a * 2 ^ s := Nat.mul_pos (Nat.pos_of_ne_zero ha) (by positivity)
      omega
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have e : a * 2 ^ (s + 1) + r = 2 * (a * 2 ^ s + r / 2) := by
        have : a * 2 ^ (s + 1) = 2 * (a * 2 ^ s) := by rw [pow_succ]; ring
        omega
      refine ⟨L ++ [false], ?_⟩
      rw [e, wd_two_mul hne, hL, List.append_assoc]
    · have e : a * 2 ^ (s + 1) + r = 2 * (a * 2 ^ s + r / 2) + 1 := by
        have : a * 2 ^ (s + 1) = 2 * (a * 2 ^ s) := by rw [pow_succ]; ring
        omega
      refine ⟨L ++ [true], ?_⟩
      rw [e, wd_two_mul_add_one, hL, List.append_assoc]

lemma wd_shift_zero (a : ℕ) (ha : a ≠ 0) : ∀ s : ℕ,
    (Nat.bits (a * 2 ^ s)).reverse = (Nat.bits a).reverse ++ List.replicate s false := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have hne : a * 2 ^ s ≠ 0 := Nat.mul_ne_zero ha (by positivity)
    rw [show a * 2 ^ (s + 1) = 2 * (a * 2 ^ s) by rw [pow_succ]; ring, wd_two_mul hne, ih,
      List.replicate_succ', List.append_assoc]

lemma wd_shift_ones (a : ℕ) : ∀ s : ℕ,
    (Nat.bits (a * 2 ^ s + (2 ^ s - 1))).reverse = (Nat.bits a).reverse ++ List.replicate s true := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have h2 : a * 2 ^ (s + 1) = 2 * (a * 2 ^ s) := by rw [pow_succ]; ring
    have h3 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
    rw [show a * 2 ^ (s + 1) + (2 ^ (s + 1) - 1) = 2 * (a * 2 ^ s + (2 ^ s - 1)) + 1 by
        omega, wd_two_mul_add_one, ih, List.replicate_succ', List.append_assoc]

/-- The word of a nonzero number starts with 1. -/
lemma wd_head : ∀ n : ℕ, n ≠ 0 → ((Nat.bits n).reverse).head? = some true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have hc : n / 2 ≠ 0 := by omega
      rw [show n = 2 * (n / 2) by omega, wd_two_mul hc, List.head?_append, ih (n / 2) (by omega) hc]
      rfl
    · by_cases hc : n / 2 = 0
      · rw [show n = 2 * 0 + 1 by omega]; simp
      · rw [show n = 2 * (n / 2) + 1 by omega, wd_two_mul_add_one, List.head?_append,
          ih (n / 2) (by omega) hc]
        rfl

/-- A word starting with 1 is the word of some nonzero number. -/
lemma exists_val : ∀ l : List Bool, l ≠ [] → l.head? = some true →
    ∃ X : ℕ, X ≠ 0 ∧ (Nat.bits X).reverse = l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton l b ih =>
    intro _ hh
    by_cases hl : l = []
    · subst hl
      simp at hh
      subst hh
      exact ⟨1, by norm_num, by simp⟩
    · have hh' : l.head? = some true := by
        rw [List.head?_append] at hh
        rcases hl' : l.head? with _ | c
        · simp at hl'; exact absurd hl' hl
        · rw [hl'] at hh; simpa using hh
      obtain ⟨X, hX, hXw⟩ := ih hl hh'
      cases b
      · exact ⟨2 * X, by omega, by rw [wd_two_mul hX, hXw]⟩
      · exact ⟨2 * X + 1, by omega, by rw [wd_two_mul_add_one, hXw]⟩

end UMNon



namespace UMNon

/-! ### An eventually periodic stream that is not eventually constant is the expansion read from the top of a non-dyadic rational -/

/-- The value of a letter. -/
def bz (b : Bool) : ℤ := if b then 1 else 0

/-- The value of the first `i+1` letters of the stream (read from the top). -/
def pv (s : ℕ → Bool) : ℕ → ℤ
  | 0 => bz (s 0)
  | i + 1 => 2 * pv s i + bz (s (i + 1))

lemma bz_nonneg (b : Bool) : (0 : ℚ) ≤ (bz b : ℚ) := by cases b <;> simp [bz]

lemma bz_le_one (b : Bool) : (bz b : ℚ) ≤ 1 := by cases b <;> simp [bz]

/-- A stream `s` (`s 0 = true`, periodic with period `p` from position `a`, with infinitely many 1s and 0s) is the expansion read from the top of some non-dyadic
$\theta \in [1,2)$. The value is $\theta = (v_{a+p} - v_a)/(2^{a+p} - 2^a)$. Proof:
$t_i := 2^i\theta - v_i$ satisfies $t_{i+1} = 2t_i - s_{i+1}$ and $t_{a+p} = t_a$, so it is periodic and hence bounded. If $t_i \ge 1$,
then $t$ either moves away from 1 by doubling, or stays at 1 and all later letters are 1. Similarly for $t_i \le 0$. Hence $t_i \in (0,1)$. -/
theorem stream_rat (s : ℕ → Bool) {a p : ℕ} (hp : 0 < p) (hper : ∀ i, a ≤ i → s (i + p) = s i)
    (h0 : s 0 = true) (hT : ∀ e, ∃ i, e ≤ i ∧ s i = true) (hF : ∀ e, ∃ i, e ≤ i ∧ s i = false) :
    ∃ θ : ℚ, 1 ≤ θ ∧ θ < 2 ∧ ¬ Dyadic θ ∧ ∀ i, mdig θ i = s i := by
  set θ : ℚ := ((pv s (a + p) - pv s a : ℤ) : ℚ) / ((2 : ℚ) ^ (a + p) - 2 ^ a) with hθ
  set t : ℕ → ℚ := fun i => (2 : ℚ) ^ i * θ - (pv s i : ℚ) with ht
  have hstep : ∀ i, t (i + 1) = 2 * t i - (bz (s (i + 1)) : ℚ) := by
    intro i
    simp only [ht, pv, pow_succ]
    push_cast
    ring
  have hden : (2 : ℚ) ^ (a + p) - 2 ^ a ≠ 0 := by
    have : (2 : ℚ) ^ a < 2 ^ (a + p) := pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  have hθ' : θ * ((2 : ℚ) ^ (a + p) - 2 ^ a) = ((pv s (a + p) - pv s a : ℤ) : ℚ) :=
    div_mul_cancel₀ _ hden
  have hap : t (a + p) = t a := by
    simp only [ht]
    push_cast at hθ'
    linear_combination hθ'
  have hper' : ∀ k, t (a + p + k) = t (a + k) := by
    intro k
    induction k with
    | zero => simpa using hap
    | succ k ih =>
      rw [show a + p + (k + 1) = (a + p + k) + 1 by omega, hstep, ih,
        show a + p + k + 1 = (a + k + 1) + p by omega, hper _ (by omega), ← hstep]
      rfl
  -- bounded
  obtain ⟨C, hC⟩ : ∃ C : ℚ, ∀ i, |t i| ≤ C := by
    refine ⟨∑ j ∈ Finset.range (a + p), |t j|, ?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hi : i < a + p
      · exact Finset.single_le_sum (f := fun j => |t j|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.mpr hi)
      · obtain ⟨k, rfl⟩ : ∃ k, i = a + p + k := ⟨i - (a + p), by omega⟩
        rw [hper' k]
        exact ih (a + k) (by omega)
  have g1 : ∀ j, 1 < t j → False := by
    intro j hj
    have hgrow : ∀ k, 2 ^ k * (t j - 1) ≤ t (j + k) - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show j + (k + 1) = (j + k) + 1 by omega, hstep, pow_succ]
        have := bz_le_one (s (j + k + 1))
        nlinarith
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / (t j - 1)) (one_lt_two : (1 : ℚ) < 2)
    have hpos : 0 < t j - 1 := by linarith
    have h1 : C < 2 ^ k * (t j - 1) := by rwa [div_lt_iff₀ hpos] at hk
    have h2 := hgrow k
    have h3 := hC (j + k)
    have h4 := le_abs_self (t (j + k))
    linarith
  have g2 : ∀ j, t j < 0 → False := by
    intro j hj
    have hgrow : ∀ k, t (j + k) ≤ 2 ^ k * t j := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show j + (k + 1) = (j + k) + 1 by omega, hstep, pow_succ]
        have := bz_nonneg (s (j + k + 1))
        nlinarith
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / (- t j)) (one_lt_two : (1 : ℚ) < 2)
    have hpos : 0 < - t j := by linarith
    have h1 : C < 2 ^ k * (- t j) := by rwa [div_lt_iff₀ hpos] at hk
    have h2 := hgrow k
    have h3 := hC (j + k)
    have h4 := neg_abs_le (t (j + k))
    linarith
  have hpos : ∀ i, 0 < t i := by
    intro i
    by_contra hle
    push Not at hle
    have hz : ∀ k, t (i + k) = 0 := by
      intro k
      induction k with
      | zero => exact le_antisymm hle (not_lt.mp (g2 i))
      | succ k ih =>
        rw [show i + (k + 1) = (i + k) + 1 by omega, hstep, ih]
        have h1 := bz_nonneg (s (i + k + 1))
        have h2 : ¬ (2 * 0 - (bz (s (i + k + 1)) : ℚ) < 0) := g2 (i + k + 1) ∘ by
          rw [hstep, ih]; exact id
        linarith [not_lt.mp h2]
    obtain ⟨j, hj, hsj⟩ := hT (i + 1)
    have e1 := hz (j - 1 - i)
    have e2 := hz (j - i)
    rw [show i + (j - i) = (i + (j - 1 - i)) + 1 by omega, hstep, e1,
      show i + (j - 1 - i) + 1 = j by omega, hsj] at e2
    simp [bz] at e2
  have hlt : ∀ i, t i < 1 := by
    intro i
    by_contra hle
    push Not at hle
    have hz : ∀ k, t (i + k) = 1 := by
      intro k
      induction k with
      | zero => exact le_antisymm (not_lt.mp (g1 i)) hle
      | succ k ih =>
        rw [show i + (k + 1) = (i + k) + 1 by omega, hstep, ih]
        have h1 := bz_le_one (s (i + k + 1))
        have h2 : ¬ (1 < 2 * 1 - (bz (s (i + k + 1)) : ℚ)) := g1 (i + k + 1) ∘ by
          rw [hstep, ih]; exact id
        linarith [not_lt.mp h2]
    obtain ⟨j, hj, hsj⟩ := hF (i + 1)
    have e1 := hz (j - 1 - i)
    have e2 := hz (j - i)
    rw [show i + (j - i) = (i + (j - 1 - i)) + 1 by omega, hstep, e1,
      show i + (j - 1 - i) + 1 = j by omega, hsj] at e2
    simp [bz] at e2
  have hfl : ∀ i, ⌊(2 : ℚ) ^ i * θ⌋ = pv s i := by
    intro i
    rw [Int.floor_eq_iff]
    have h1 := hpos i
    have h2 := hlt i
    simp only [ht] at h1 h2
    constructor <;> linarith
  have hpar : ∀ i, pv s i % 2 = bz (s i) := by
    intro i
    cases i with
    | zero => cases hb : s 0 <;> simp [pv, bz, hb]
    | succ i => cases hb : s (i + 1) <;> simp [pv, bz, hb]
  have hth : θ = 1 + t 0 := by
    simp only [ht, pv, h0, bz, pow_zero, one_mul]
    push_cast
    ring
  refine ⟨θ, by linarith [hpos 0], by linarith [hlt 0], ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have e : (2 : ℚ) ^ k * θ = θ.num := by
      rw [← Rat.mul_den_eq_num θ, hk]
      push_cast
      ring
    have h1 := hpos k
    have h2 := hlt k
    simp only [ht, e] at h1 h2
    have h1' : (0 : ℚ) < ((θ.num - pv s k : ℤ) : ℚ) := by push_cast; linarith
    have h2' : ((θ.num - pv s k : ℤ) : ℚ) < 1 := by push_cast; linarith
    have h1'' : (0 : ℤ) < θ.num - pv s k := by exact_mod_cast h1'
    have h2'' : θ.num - pv s k < 1 := by exact_mod_cast h2'
    omega
  · intro i
    unfold mdig
    rw [hfl i, hpar i]
    cases s i <;> simp [bz]

end UMNon



namespace UMNon

/-! ### Runs of transducers -/

section Run
variable {Q : Type u} {Γ : Type v}

lemma runFrom_append (M : LTrans Q Γ) : ∀ (q : Q) (a b : List Bool),
    M.runFrom q (a ++ b) = M.runFrom (M.runFrom q a) b
  | _, [], _ => rfl
  | q, c :: a, b => runFrom_append M (M.step q c) a b

/-- Reading the word `w` from position `K` of an infinite input (a copy of `ULam.shift` of the module `U_Lam`). -/
lemma shift (M : LTrans Q Γ) (s : ℕ → Bool) (w : List Bool) : ∀ K,
    (∀ j (h : j < w.length), s (K + j) = w[j]) →
    stState M s (K + w.length) = M.runFrom (stState M s K) w ∧
      ∀ j, j < w.length → (M.outFrom (stState M s K) w)[j]? = some (stOut M s (K + j)) := by
  induction w with
  | nil =>
    intro K _
    exact ⟨by simp [LTrans.runFrom], fun j hj => by simp at hj⟩
  | cons b w ih =>
    intro K hs
    have hb : s K = b := by
      have := hs 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at this
      exact this
    have hs' : ∀ j (h : j < w.length), s (K + 1 + j) = w[j] := by
      intro j h
      have := hs (j + 1) (by simp; omega)
      rw [show K + 1 + j = K + (j + 1) by omega]
      simpa using this
    obtain ⟨h1, h2⟩ := ih (K + 1) hs'
    have hst : stState M s (K + 1) = M.step (stState M s K) b := by
      simp [stState, hb]
    refine ⟨?_, ?_⟩
    · rw [show K + (b :: w).length = K + 1 + w.length by simp; omega, h1, hst]
      rfl
    · intro j hj
      rcases j with _ | j
      · simp [LTrans.outFrom, stOut, hb]
      · simp only [LTrans.outFrom, List.getElem?_cons_succ]
        rw [← hst, h2 j (by simpa using hj)]
        congr 2
        omega

/-- For a sequence periodic with period `P`, from a constant segment of length `P` on, it is constant forever (a copy from the module `U_Lam`). -/
lemma const_of_periodic {f : ℕ → Option Γ} {a P : ℕ} (hP : 0 < P)
    (hper : ∀ i, a ≤ i → f (i + P) = f i) {c : ℕ} {γ : Γ} (hc : a ≤ c)
    (hblk : ∀ j, c ≤ j → j < c + P → f j = some γ) : ∀ i, c ≤ i → f i = some γ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases h : i < c + P
    · exact hblk i hi h
    · have e : i = (i - P) + P := by omega
      rw [e, hper (i - P) (by omega)]
      exact ih (i - P) (by omega) (by omega)

/-- The output of the run on an eventually periodic stream is eventually periodic (pigeonhole on states; `ULam.eventually_periodic_out` of the module `U_Lam`
extended to general streams). -/
lemma eventually_periodic_out [Fintype Q] (M : LTrans Q Γ) (s : ℕ → Bool) {a P : ℕ} (hP : 0 < P)
    (hdig : ∀ i, a ≤ i → s (i + P) = s i) :
    ∃ a' P', 0 < P' ∧ ∀ i, a' ≤ i → stOut M s (i + P') = stOut M s i := by
  have hdigm : ∀ t i, a ≤ i → s (i + t * P) = s i := by
    intro t
    induction t with
    | zero => intro i _; simp
    | succ t ih =>
      intro i hi
      rw [show i + (t + 1) * P = (i + t * P) + P by ring, hdig _ (by omega), ih i hi]
  obtain ⟨j1, j2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (Fintype.card Q + 1) => stState M s (a + j.val * P)) (by simp)
  obtain ⟨i1, i2, hlt, hst⟩ : ∃ i1 i2 : ℕ, i1 < i2 ∧
      stState M s (a + i1 * P) = stState M s (a + i2 * P) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨j1.val, j2.val, h, heq⟩
    · exact ⟨j2.val, j1.val, h, heq.symm⟩
  have hmul : i1 * P < i2 * P := Nat.mul_lt_mul_of_pos_right hlt hP
  refine ⟨a + i1 * P, i2 * P - i1 * P, by omega, ?_⟩
  have hdigP : ∀ i, a ≤ i → s (i + (i2 * P - i1 * P)) = s i := by
    intro i hi
    rw [← Nat.sub_mul]
    exact hdigm _ i hi
  have hstP : ∀ t, stState M s (a + i1 * P + t + (i2 * P - i1 * P)) =
      stState M s (a + i1 * P + t) := by
    intro t
    induction t with
    | zero =>
      rw [show a + i1 * P + 0 + (i2 * P - i1 * P) = a + i2 * P by omega, Nat.add_zero, hst]
    | succ t ih =>
      rw [show a + i1 * P + (t + 1) + (i2 * P - i1 * P) =
        (a + i1 * P + t + (i2 * P - i1 * P)) + 1 by omega,
        show a + i1 * P + (t + 1) = (a + i1 * P + t) + 1 by omega]
      simp only [stState]
      rw [ih, hdigP _ (by omega)]
  intro i hi
  obtain ⟨t, rfl⟩ : ∃ t, i = a + i1 * P + t := ⟨i - (a + i1 * P), by omega⟩
  simp only [stOut]
  rw [hstP t, hdigP _ (by omega)]

/-- The output on an eventually periodic stream either eventually becomes a single `γ`, or its constant segments have bounded length. -/
lemma win_bound [Fintype Q] (M : LTrans Q Γ) (s : ℕ → Bool) {a P : ℕ} (hP : 0 < P)
    (hdig : ∀ i, a ≤ i → s (i + P) = s i)
    (hno : ¬ ∃ e γ, ∀ i, e ≤ i → stOut M s i = some γ) :
    ∃ B, 0 < B ∧ ∀ c (γ : Γ), ¬ ∀ j, c ≤ j → j < c + B → stOut M s j = some γ := by
  obtain ⟨a', P', hP', hper⟩ := eventually_periodic_out M s hP hdig
  refine ⟨a' + P', by omega, ?_⟩
  intro c γ hblk
  exact hno ⟨c + a', γ, const_of_periodic hP' hper (by omega)
    (fun j h1 h2 => hblk j (by omega) (by omega))⟩

/-- Reading the cycle `y` `k` times. -/
lemma cyc_pow [DecidableEq Γ] (M : LTrans Q Γ) {p : Q} {y : List Bool} {γ : Γ} (hyy : M.runFrom p y = p)
    (hyout : M.outFrom p y = List.replicate y.length (some γ)) : ∀ k : ℕ,
    M.runFrom p (List.replicate k y).flatten = p ∧
      M.outFrom p (List.replicate k y).flatten = List.replicate (k * y.length) (some γ) := by
  intro k
  induction k with
  | zero => simp [LTrans.runFrom, LTrans.outFrom]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, runFrom_append, outFrom_append, hyy, ih.1, ih.2,
      hyout, ← List.replicate_add]
    refine ⟨rfl, ?_⟩
    congr 1
    ring

end Run

/-! ### Upper and lower estimates of run lengths -/

section LamBd
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

omit [DecidableEq Γ] in
lemma outWord_true (M : LTrans Q Γ) (n : ℕ) :
    outWord M true n = M.outFrom M.start (Nat.bits n).reverse := rfl

/-- If the word is "the first `K` letters of the stream `s` ++ `suf`" and the output on `s` has no constant segment of length `B`, then
$\lambda(n) < B + \lvert suf\rvert$. -/
lemma lam_upper (M : LTrans Q Γ) (s : ℕ → Bool) {B : ℕ} (hB : 0 < B)
    (hwin : ∀ c (γ : Γ), ¬ ∀ j, c ≤ j → j < c + B → stOut M s j = some γ)
    {n K : ℕ} {suf : List Bool}
    (hw : (Nat.bits n).reverse = List.ofFn (fun i : Fin K => s i) ++ suf) :
    lam M true n < B + suf.length := by
  by_contra hge
  push Not at hge
  have hw' : outWord M true n = M.outFrom M.start (List.ofFn (fun i : Fin K => s i)) ++
      M.outFrom (M.runFrom M.start (List.ofFn (fun i : Fin K => s i))) suf := by
    rw [outWord_true, hw, outFrom_append]
  have hlen1 : (M.outFrom M.start (List.ofFn (fun i : Fin K => s i))).length = K := by
    rw [outFrom_length, List.length_ofFn]
  have hlen : (outWord M true n).length = K + suf.length := by
    rw [hw', List.length_append, hlen1, outFrom_length]
  rcases (lam_ge_iff (outWord M true n) (B + suf.length)).mp hge with h | ⟨c, γ, hc, hblk⟩
  · omega
  · apply hwin c γ
    intro j h1 h2
    have h3 := hblk j h1 (by omega)
    rw [hw', List.getElem?_append_left (by omega), outFrom_stream M s K j (by omega)] at h3
    simpa using h3

/-- If the word is "`x` ++ `k` copies of the cycle `y` ++ rest", then $\lambda(m) \ge k\lvert y\rvert$. -/
lemma lam_lower (M : LTrans Q Γ) {m : ℕ} {x y rest : List Bool} {γ : Γ} {k : ℕ}
    (hyy : M.runFrom (M.runFrom M.start x) y = M.runFrom M.start x)
    (hyout : M.outFrom (M.runFrom M.start x) y = List.replicate y.length (some γ))
    (hw : (Nat.bits m).reverse = x ++ (List.replicate k y).flatten ++ rest) :
    k * y.length ≤ lam M true m := by
  obtain ⟨hc1, hc2⟩ := cyc_pow M hyy hyout k
  have hw' : outWord M true m = M.outFrom M.start x ++
      (List.replicate (k * y.length) (some γ) ++
        M.outFrom (M.runFrom M.start x) rest) := by
    rw [outWord_true, hw, List.append_assoc, outFrom_append, outFrom_append, hc2, hc1]
  rcases Nat.eq_zero_or_pos (k * y.length) with h0 | hpos
  · omega
  refine (lam_ge_iff (outWord M true m) (k * y.length)).mpr (Or.inr ⟨x.length, γ, ?_, ?_⟩)
  · rw [hw']; simp [outFrom_length]
  · intro i h1 h2
    rw [hw', List.getElem?_append_right (by rw [outFrom_length]; omega), outFrom_length,
      List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp only [show i - x.length < k * y.length by omega, ite_true]

end LamBd

end UMNon


namespace UMNon

/-! ### Pumping, and the case where `y` contains both letters -/

section Pump
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- Pumping in step 2 of the argument reading from the top: from the word of a number with a long run, a nonempty word `x` starting with 1, and the word `y` of a cycle of
`γ` at the state reached by `x` (by pigeonhole from position 1 on). -/
lemma pump [Fintype Q] (M : LTrans Q Γ) (hU : RunsUnbounded M true) :
    ∃ (x y : List Bool) (γ : Γ), x ≠ [] ∧ x.head? = some true ∧ y ≠ [] ∧
      M.runFrom (M.runFrom M.start x) y = M.runFrom M.start x ∧
      M.outFrom (M.runFrom M.start x) y = List.replicate y.length (some γ) := by
  obtain ⟨n, hn⟩ := hU (Fintype.card Q + 1)
  rcases (lam_ge_iff (outWord M true n) (Fintype.card Q + 2)).mp hn with h | ⟨a, γ, ha, hblk⟩
  · omega
  set w := (Nat.bits n).reverse with hwdef
  set s : ℕ → Bool := fun j => w.getD j false with hsdef
  have hsw : ∀ j (h : j < w.length), s (0 + j) = w[j] := by
    intro j h
    simp [hsdef, List.getD_eq_getElem?_getD, h]
  have hout := (shift M s w 0 hsw).2
  have hlenw : (outWord M true n).length = w.length := by
    rw [outWord_true, outFrom_length]
  have hconst : ∀ j, a ≤ j → j < a + (Fintype.card Q + 2) → stOut M s j = some γ := by
    intro j h1 h2
    have h3 := hout j (by omega)
    have h4 := hblk j h1 h2
    rw [outWord_true, ← hwdef] at h4
    rw [show stState M s 0 = M.start from rfl, Nat.zero_add] at h3
    rw [h3] at h4
    simpa using h4
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h0 : w.length = 0 := by simp [hwdef]
    omega
  have hs0 : s 0 = true := by
    have := wd_head n hn0
    rw [← hwdef, List.head?_eq_getElem?] at this
    simp [hsdef, List.getD_eq_getElem?_getD, this]
  obtain ⟨j1, j2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (Fintype.card Q + 1) => stState M s (a + 1 + j.val)) (by simp)
  obtain ⟨i, j, hij, hjle, hst⟩ : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card Q ∧
      stState M s (a + 1 + i) = stState M s (a + 1 + j) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨j1.val, j2.val, h, by omega, heq⟩
    · exact ⟨j2.val, j1.val, h, by omega, heq.symm⟩
  set x := List.ofFn (fun k : Fin (a + 1 + i) => s k) with hxdef
  set y := List.ofFn (fun k : Fin (j - i) => s (a + 1 + i + k)) with hydef
  have hxlen : x.length = a + 1 + i := by simp [hxdef]
  have hylen : y.length = j - i := by simp [hydef]
  have hx := shift M s x 0 (by intro k hk; simp [hxdef])
  have hy := shift M s y (a + 1 + i) (by intro k hk; simp [hydef])
  set p := M.runFrom M.start x with hpdef
  have hp : stState M s (a + 1 + i) = p := by
    have := hx.1
    rw [Nat.zero_add, hxlen] at this
    exact this
  have hyy : M.runFrom p y = p := by
    have := hy.1
    rw [hp, hylen, show a + 1 + i + (j - i) = a + 1 + j by omega, ← hst, hp] at this
    exact this.symm
  have hyout : M.outFrom p y = List.replicate y.length (some γ) := by
    apply List.ext_getElem?
    intro r
    by_cases hr : r < y.length
    · have := hy.2 r hr
      rw [hp] at this
      rw [this, hconst _ (by omega) (by omega), List.getElem?_replicate_of_lt hr]
    · rw [List.getElem?_eq_none (by rw [outFrom_length]; omega),
        List.getElem?_eq_none (by simp; omega)]
  refine ⟨x, y, γ, ?_, ?_, ?_, hyy, hyout⟩
  · intro h
    have := congrArg List.length h
    simp only [hxlen, List.length_nil] at this
    omega
  · rw [List.head?_eq_getElem?, hxdef, List.getElem?_ofFn]
    simp [hs0]
  · intro h
    have := congrArg List.length h
    simp only [hylen, List.length_nil] at this
    omega

omit [DecidableEq Γ] in
/-- The first case of step 2 of the argument reading from the top: if `y` contains both 0 and 1, the value of $xy^\infty$ is not dyadic and
lies in $\Lambda^{\mathrm M}$. -/
lemma case_mixed [Fintype Q] (M : LTrans Q Γ) {x y : List Bool} {γ : Γ}
    (hxne : x ≠ []) (hxh : x.head? = some true) (hyne : y ≠ [])
    (hyy : M.runFrom (M.runFrom M.start x) y = M.runFrom M.start x)
    (hyout : M.outFrom (M.runFrom M.start x) y = List.replicate y.length (some γ))
    (hy1 : true ∈ y) (hy0 : false ∈ y) : ∃ θ, InLamM M θ := by
  set p := M.runFrom M.start x with hpdef
  have hypos : 0 < y.length := List.length_pos_iff.mpr hyne
  have hxpos : 0 < x.length := List.length_pos_iff.mpr hxne
  have hpy : ∀ t k (hk : k < y.length), pumpS x y (x.length + t * y.length + k) = y[k] := by
    intro t k hk
    have h1 : ¬ (x.length + t * y.length + k < x.length) := by omega
    have h2 : (x.length + t * y.length + k - x.length) % y.length = k := by
      rw [show x.length + t * y.length + k - x.length = k + y.length * t by ring_nf; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    simp only [pumpS, h1, dite_false, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some]
  have hper : ∀ i, x.length ≤ i → pumpS x y (i + y.length) = pumpS x y i := by
    intro i hi
    have h1 : ¬ (i + y.length < x.length) := by omega
    have h2 : ¬ (i < x.length) := by omega
    simp only [pumpS, h1, h2, dite_false]
    rw [show i + y.length - x.length = (i - x.length) + y.length by omega, Nat.add_mod_right]
  have h0 : pumpS x y 0 = true := by
    simp only [pumpS, hxpos, dite_true]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hxpos] at hxh
    exact Option.some.inj hxh
  have hocc : ∀ b : Bool, b ∈ y → ∀ e, ∃ i, e ≤ i ∧ pumpS x y i = b := by
    intro b hb e
    obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hb
    refine ⟨x.length + e * y.length + k, ?_, by rw [hpy e k hk, hkb]⟩
    have : e ≤ e * y.length := Nat.le_mul_of_pos_right e hypos
    omega
  obtain ⟨θ, h1, h2, hnd, hdig⟩ :=
    stream_rat (pumpS x y) hypos hper h0 (hocc true hy1) (hocc false hy0)
  refine ⟨θ, h1, h2, hnd, x.length, γ, ?_⟩
  have hd : mdig θ = pumpS x y := funext hdig
  rw [hd]
  have hpx : ∀ k (hk : k < x.length), pumpS x y (0 + k) = x[k] := by
    intro k hk
    simp [pumpS, hk]
  have hst0 : stState M (pumpS x y) x.length = p := by
    have := (shift M (pumpS x y) x 0 hpx).1
    rw [Nat.zero_add] at this
    exact this
  have hstt : ∀ t, stState M (pumpS x y) (x.length + t * y.length) = p := by
    intro t
    induction t with
    | zero => simpa using hst0
    | succ t ih =>
      have := (shift M (pumpS x y) y (x.length + t * y.length) (hpy t)).1
      rw [ih, hyy] at this
      rw [show x.length + (t + 1) * y.length = x.length + t * y.length + y.length by ring]
      exact this
  intro i0 hi0
  have hr : (i0 - x.length) % y.length < y.length := Nat.mod_lt _ hypos
  have := (shift M (pumpS x y) y (x.length + ((i0 - x.length) / y.length) * y.length)
    (hpy _)).2 _ hr
  rw [hstt, hyout, List.getElem?_replicate_of_lt hr] at this
  have e : x.length + (i0 - x.length) / y.length * y.length + (i0 - x.length) % y.length = i0 := by
    rw [add_assoc, Nat.div_add_mod', Nat.add_sub_cancel' hi0]
  rw [e] at this
  exact (Option.some.inj this).symm

end Pump

end UMNon

namespace UMNon

/-! ### Arithmetic: infinitely many 1s in expansions read from the top, iterates of $T$, and the rational obtained by moving $X'/3^J$ into $[1,2)$ -/

/-- A copy of `UQ2.num_mul_eq` of the module `U_Q2`. -/
lemma num_mul_eq {q : ℚ} {a b : ℤ} (hb : b ≠ 0) (h : q = a / b) : q.num * b = a * q.den := by
  have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den]; exact h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [div_eq_div_iff hd hb'] at hq
  exact_mod_cast hq

/-- A copy of `UQ2.isCoprime_num_den` of the module `U_Q2`. -/
lemma isCoprime_num_den (q : ℚ) : IsCoprime q.num (q.den : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  simpa [Int.gcd] using q.reduced

/-- The expansion read from the top of a non-dyadic rational contains infinitely many 1s (if it were only 0s from some point on,
the fractional part of $2^e\theta$ would stay below 1 under doubling and hence be 0, i.e. $\theta$ would be dyadic). -/
lemma inf_true {θ : ℚ} (hnd : ¬ Dyadic θ) : ∀ e, ∃ K, e ≤ K ∧ mdig θ K = true := by
  intro e
  by_contra hc
  push Not at hc
  have hf : ∀ k, Int.fract ((2 : ℚ) ^ (e + k) * θ) = 2 ^ k * Int.fract ((2 : ℚ) ^ e * θ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      set z := ⌊(2 : ℚ) ^ (e + k) * θ⌋ with hz
      have hzf : (2 : ℚ) ^ (e + k) * θ = z + Int.fract ((2 : ℚ) ^ (e + k) * θ) := by
        rw [Int.fract]; ring
      have hf0 := Int.fract_nonneg ((2 : ℚ) ^ (e + k) * θ)
      have hf1 := Int.fract_lt_one ((2 : ℚ) ^ (e + k) * θ)
      set f := Int.fract ((2 : ℚ) ^ (e + k) * θ) with hfdef
      have h2 : (2 : ℚ) ^ (e + (k + 1)) * θ = 2 * z + 2 * f := by
        rw [show e + (k + 1) = (e + k) + 1 by omega, pow_succ, mul_comm _ (2 : ℚ), mul_assoc, hzf]
        ring
      by_cases hlt : 2 * f < 1
      · have hfl : ⌊(2 : ℚ) ^ (e + (k + 1)) * θ⌋ = 2 * z := by
          rw [Int.floor_eq_iff, h2]
          push_cast
          constructor <;> linarith
        have : Int.fract ((2 : ℚ) ^ (e + (k + 1)) * θ) = 2 * f := by
          rw [Int.fract, hfl, h2]
          push_cast
          ring
        rw [this, ih, pow_succ]
        ring
      · have hfl : ⌊(2 : ℚ) ^ (e + (k + 1)) * θ⌋ = 2 * z + 1 := by
          rw [Int.floor_eq_iff, h2]
          push_cast
          constructor <;> linarith
        exfalso
        apply hc (e + (k + 1)) (by omega)
        simp only [mdig, hfl]
        simp only [ne_eq, decide_eq_true_eq]
        omega
  set F := Int.fract ((2 : ℚ) ^ e * θ) with hF
  have hF0 : F = 0 := by
    by_contra hne
    have hpos : 0 < F := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hne)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / F) (one_lt_two : (1 : ℚ) < 2)
    have h1 : 1 < 2 ^ k * F := by rwa [div_lt_iff₀ hpos] at hk
    have h2 := Int.fract_lt_one ((2 : ℚ) ^ (e + k) * θ)
    rw [hf k] at h2
    linarith
  set z := ⌊(2 : ℚ) ^ e * θ⌋ with hz
  have hθz : θ = (z : ℚ) / (((2 : ℤ) ^ e : ℤ) : ℚ) := by
    have : (2 : ℚ) ^ e * θ = z := by
      have := Int.fract_add_floor ((2 : ℚ) ^ e * θ)
      rw [← hF, hF0, zero_add] at this
      exact this.symm
    push_cast
    rw [← this]
    field_simp
  have e1 := num_mul_eq (by positivity) hθz
  have hdvd : (θ.den : ℤ) ∣ θ.num * 2 ^ e := ⟨z, by rw [e1]; ring⟩
  have hdvd2 : (θ.den : ℤ) ∣ 2 ^ e := (isCoprime_num_den θ).symm.dvd_of_dvd_mul_left hdvd
  have hdvd3 : θ.den ∣ 2 ^ e := by
    have : ((θ.den : ℕ) : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by push_cast; exact hdvd2
    exact Int.natCast_dvd_natCast.mp this
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd3
  exact hnd ⟨k, hk⟩

/-- $T^i(2^ku - 1) = 3^i2^{k-i}u - 1$ ($i \le k$, $u \ge 1$; a copy of `UClimb.T_iter_mul` of the module `U_Climb`). -/
lemma T_iter_mul (k u : ℕ) (hu : 1 ≤ u) :
    ∀ j, j ≤ k → T^[j] (2 ^ k * u - 1) = 3 ^ j * 2 ^ (k - j) * u - 1 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hP : 1 ≤ 3 ^ j * 2 ^ (k - (j + 1)) * u :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsplit : 3 ^ j * 2 ^ (k - j) * u = 2 * (3 ^ j * 2 ^ (k - (j + 1)) * u) := by
      have : k - j = (k - (j + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    have hgoal : 3 ^ (j + 1) * 2 ^ (k - (j + 1)) * u = 3 * (3 ^ j * 2 ^ (k - (j + 1)) * u) := by
      ring
    rw [hsplit, hgoal]
    set P := 3 ^ j * 2 ^ (k - (j + 1)) * u
    unfold T
    split_ifs <;> omega

/-- The intermediate values of the iteration are at least the initial value. -/
lemma T_iter_mul_ge (k u : ℕ) (hu : 1 ≤ u) :
    ∀ j, j ≤ k → 2 ^ k * u - 1 ≤ T^[j] (2 ^ k * u - 1) := by
  intro j hj
  rw [T_iter_mul k u hu j hj]
  have : 2 ^ k ≤ 3 ^ j * 2 ^ (k - j) := by
    calc 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
      _ ≤ 3 ^ j * 2 ^ (k - j) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) j)
  have := Nat.mul_le_mul_right u this
  omega

lemma three_pow_le (J : ℕ) : 3 ^ J ≤ 2 ^ (2 * J) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) J

/-- For $A \ge 1$: $\theta' = A2^{2A}/(3^A2^\beta) \in [1,2)$ (not dyadic: $3^A \nmid A$), and its floor
$\lfloor 2^{\beta+K'}\theta'\rfloor = \lfloor A2^{2A+K'}/3^A\rfloor \ge 2^{\beta+K'}$. -/
lemma mk_theta (A : ℕ) (hA : 1 ≤ A) :
    ∃ (θ : ℚ) (β : ℕ), 1 ≤ θ ∧ θ < 2 ∧ ¬ Dyadic θ ∧
      ∀ K', ⌊(2 : ℚ) ^ (β + K') * θ⌋₊ = A * 2 ^ (2 * A + K') / 3 ^ A ∧
        2 ^ (β + K') ≤ A * 2 ^ (2 * A + K') / 3 ^ A := by
  have hDpos : 0 < 3 ^ A := by positivity
  have hDs : 3 ^ A ≤ 2 ^ (2 * A) := three_pow_le A
  have hY0D : 3 ^ A ≤ A * 2 ^ (2 * A) := le_trans hDs (Nat.le_mul_of_pos_left _ hA)
  have hYq1 : 1 ≤ A * 2 ^ (2 * A) / 3 ^ A := Nat.div_pos hY0D hDpos
  set Y0 := A * 2 ^ (2 * A) with hY0
  set D := 3 ^ A with hD
  set Yq := Y0 / D with hYq
  set β := Nat.log 2 Yq with hβ
  have hb1 : 2 ^ β ≤ Yq := Nat.pow_log_le_self 2 (by omega)
  have hb2 : Yq < 2 ^ (β + 1) := Nat.lt_pow_succ_log_self (by norm_num) Yq
  have hlo : D * 2 ^ β ≤ Y0 := by
    calc D * 2 ^ β ≤ D * Yq := Nat.mul_le_mul_left _ hb1
      _ = Yq * D := mul_comm _ _
      _ ≤ Y0 := Nat.div_mul_le_self Y0 D
  have hhi : Y0 < D * 2 ^ (β + 1) := by
    have h1 := Nat.lt_div_mul_add (a := Y0) hDpos
    have h2 : (Yq + 1) * D ≤ 2 ^ (β + 1) * D := Nat.mul_le_mul_right _ hb2
    have h3 : Y0 / D * D + D = (Yq + 1) * D := by rw [hYq]; ring
    rw [mul_comm D]
    omega
  set θ : ℚ := (Y0 : ℚ) / ((D : ℚ) * 2 ^ β) with hθ
  have hpos : (0 : ℚ) < (D : ℚ) * 2 ^ β := by positivity
  refine ⟨θ, β, ?_, ?_, ?_, ?_⟩
  · rw [hθ, le_div_iff₀ hpos, one_mul]
    exact_mod_cast hlo
  · rw [hθ, div_lt_iff₀ hpos]
    have : (Y0 : ℚ) < (D : ℚ) * 2 ^ (β + 1) := by exact_mod_cast hhi
    rw [pow_succ] at this
    linarith
  · rintro ⟨k, hk⟩
    have e1 : θ * (2 : ℚ) ^ k = θ.num := by
      rw [← Rat.mul_den_eq_num θ, hk]
      push_cast
      ring
    have e2 : ((Y0 * 2 ^ k : ℕ) : ℚ) = ((θ.num * ((D * 2 ^ β : ℕ) : ℤ) : ℤ) : ℚ) := by
      push_cast
      rw [← e1, hθ]
      field_simp
    have e3 : ((Y0 * 2 ^ k : ℕ) : ℤ) = θ.num * ((D * 2 ^ β : ℕ) : ℤ) := by exact_mod_cast e2
    have hdvd : ((D : ℕ) : ℤ) ∣ ((Y0 * 2 ^ k : ℕ) : ℤ) := by
      rw [e3]
      exact Dvd.dvd.mul_left (by push_cast; exact Dvd.intro _ rfl) _
    have hdvd' : D ∣ A * 2 ^ (2 * A + k) := by
      have := Int.natCast_dvd_natCast.mp hdvd
      rwa [hY0, mul_assoc, ← pow_add] at this
    have hcop : Nat.Coprime D (2 ^ (2 * A + k)) := Nat.Coprime.pow _ _ (by norm_num)
    have hDA : D ∣ A := hcop.dvd_of_dvd_mul_right hdvd'
    have h1 := Nat.le_of_dvd (by omega) hDA
    have h2 : A < 3 ^ A := Nat.lt_pow_self (by norm_num)
    omega
  · intro K'
    have e : (2 : ℚ) ^ (β + K') * θ = ((A * 2 ^ (2 * A + K') : ℕ) : ℚ) / ((D : ℕ) : ℚ) := by
      rw [hθ, hY0]
      push_cast
      rw [pow_add, pow_add]
      field_simp
    rw [e, Rat.natFloor_natCast_div_natCast]
    refine ⟨rfl, ?_⟩
    rw [Nat.le_div_iff_mul_le hDpos]
    calc 2 ^ (β + K') * D = (D * 2 ^ β) * 2 ^ K' := by rw [pow_add]; ring
      _ ≤ Y0 * 2 ^ K' := Nat.mul_le_mul_right _ hlo
      _ = A * 2 ^ (2 * A + K') := by rw [hY0, pow_add]; ring

/-! ### The second and third cases of step 2 of the argument reading from the top ($y = 0^j$, $y = 1^j$) -/

section Const
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- The case $y = 0^j$: a cycle of 0 after the word `x` of $X$. With $J := X$ ($3^J \nmid X$), if $\theta' = \mathcal N(X/3^J)$ is not in
$\Lambda^{\mathrm M}$, the runs are bounded, and $n := 2^Jw - 1$ ($w - 1 = \lfloor X2^{2X+K'}/3^X\rfloor$) has
$\lambda(n) < B + J$, while the word of $T^J(n) = 3^Jw - 1$ is $x0^{K'}\cdots$ with $\lambda \ge K' - j + 1$. This contradicts (MON). -/
lemma case_zero [Fintype Q] (M : LTrans Q Γ) {X0 : ℕ} (hM : MonLam M true X0)
    (hno : ∀ θ, ¬ InLamM M θ) {x : List Bool} {X j : ℕ} {γ : Γ}
    (hX : X ≠ 0) (hXw : (Nat.bits X).reverse = x) (hj : 0 < j)
    (hyy : M.runFrom (M.runFrom M.start x) (List.replicate j false) = M.runFrom M.start x)
    (hyout : M.outFrom (M.runFrom M.start x) (List.replicate j false) =
      List.replicate (List.replicate j false).length (some γ)) : False := by
  obtain ⟨θ, β, h1, h2, hnd, hfl⟩ := mk_theta X (Nat.one_le_iff_ne_zero.mpr hX)
  obtain ⟨a, P, hP, hper⟩ := mdig_eventually_periodic h1
  obtain ⟨B, hB, hwin⟩ := win_bound M (mdig θ) hP hper (fun h => hno θ ⟨h1, h2, hnd, h⟩)
  set K' := B + X + j + X0 + 1 with hK'
  obtain ⟨hw0, hw0ge⟩ := hfl K'
  have hdm := Nat.div_add_mod (X * 2 ^ (2 * X + K')) (3 ^ X)
  have hDpos : 0 < 3 ^ X := by positivity
  have hDs : 3 ^ X ≤ 2 ^ (2 * X) := three_pow_le X
  have hr0D : X * 2 ^ (2 * X + K') % 3 ^ X < 3 ^ X := Nat.mod_lt _ hDpos
  set D := 3 ^ X with hD
  set w0 := X * 2 ^ (2 * X + K') / D with hw0def
  set r0 := X * 2 ^ (2 * X + K') % D with hr0
  have hpow1 : X * 2 ^ (2 * X + K') = X * 2 ^ K' * 2 ^ (2 * X) := by rw [pow_add]; ring
  have hm : D * (w0 + 1) - 1 = X * 2 ^ K' * 2 ^ (2 * X) + (D - 1 - r0) := by
    have : D * (w0 + 1) = D * w0 + D := by ring
    omega
  have hXK : X * 2 ^ K' ≠ 0 := Nat.mul_ne_zero hX (by positivity)
  obtain ⟨L, hL⟩ := wd_shift (X * 2 ^ K') hXK (2 * X) (D - 1 - r0) (by omega)
  have hwm : (Nat.bits (D * (w0 + 1) - 1)).reverse =
      x ++ (List.replicate (K' / j) (List.replicate j false)).flatten ++
        (List.replicate (K' % j) false ++ L) := by
    rw [hm, hL, wd_shift_zero X hX, hXw, List.flatten_replicate_replicate]
    conv_lhs => rw [← Nat.div_add_mod' K' j, List.replicate_add]
    simp only [List.append_assoc]
  have hlm := lam_lower M hyy hyout hwm
  rw [List.length_replicate] at hlm
  have h2K : 1 ≤ 2 ^ (β + K') := Nat.one_le_two_pow
  have hw0ne : w0 ≠ 0 := by omega
  have hn : 2 ^ X * (w0 + 1) - 1 = w0 * 2 ^ X + (2 ^ X - 1) := by
    have : 2 ^ X * (w0 + 1) = w0 * 2 ^ X + 2 ^ X := by ring
    have : 1 ≤ 2 ^ X := Nat.one_le_two_pow
    omega
  have hwn : (Nat.bits (2 ^ X * (w0 + 1) - 1)).reverse =
      List.ofFn (fun i : Fin (β + K' + 1) => mdig θ i) ++ List.replicate X true := by
    rw [hn, wd_shift_ones w0 X, ← hw0, bits_floor_rev h1 h2]
  have hln := lam_upper M (mdig θ) hB hwin hwn
  rw [List.length_replicate] at hln
  have hTX : T^[X] (2 ^ X * (w0 + 1) - 1) = D * (w0 + 1) - 1 := by
    rw [T_iter_mul X (w0 + 1) (by omega) X le_rfl, Nat.sub_self, pow_zero, mul_one]
  have hnX0 : X0 < 2 ^ X * (w0 + 1) - 1 := by
    have h1' : K' < 2 ^ K' := Nat.lt_two_pow_self
    have h2' : 2 ^ K' ≤ 2 ^ (β + K') := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3' : 2 * (w0 + 1) ≤ 2 ^ X * (w0 + 1) := by
      have : 2 ≤ 2 ^ X := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.mul_le_mul_right _ this
    omega
  have hmon := hM _ X hnX0 (Nat.one_le_iff_ne_zero.mpr hX)
    (fun i hi => lt_of_lt_of_le hnX0 (T_iter_mul_ge X (w0 + 1) (by omega) i hi.le))
  rw [hTX] at hmon
  have hq := Nat.div_add_mod' K' j
  have hr := Nat.mod_lt K' hj
  omega

/-- The case $y = 1^j$: a cycle of 1 after the word `x` of $X$. $J := X + 1$, $\theta' = \mathcal N((X+1)/3^J)$.
Taking $w := \lfloor 2^K\theta'\rfloor$ (odd) at a position $K$ of a 1 in the expansion of $\theta'$, the word of $n := 2^Jw - 1$ is
the first $K$ letters of $\theta'$, then 0, then $1^J$, so $\lambda(n) < B + J + 1$, and the word of $T^J(n) = 3^Jw - 1$ is $x1^{K'}\cdots$. -/
lemma case_one [Fintype Q] (M : LTrans Q Γ) {X0 : ℕ} (hM : MonLam M true X0)
    (hno : ∀ θ, ¬ InLamM M θ) {x : List Bool} {X j : ℕ} {γ : Γ}
    (hX : X ≠ 0) (hXw : (Nat.bits X).reverse = x) (hj : 0 < j)
    (hyy : M.runFrom (M.runFrom M.start x) (List.replicate j true) = M.runFrom M.start x)
    (hyout : M.outFrom (M.runFrom M.start x) (List.replicate j true) =
      List.replicate (List.replicate j true).length (some γ)) : False := by
  obtain ⟨θ, β, h1, h2, hnd, hfl⟩ := mk_theta (X + 1) (by omega)
  obtain ⟨a, P, hP, hper⟩ := mdig_eventually_periodic h1
  obtain ⟨B, hB, hwin⟩ := win_bound M (mdig θ) hP hper (fun h => hno θ ⟨h1, h2, hnd, h⟩)
  obtain ⟨K, hK, hKt⟩ := inf_true hnd (β + B + X + j + X0 + 3)
  obtain ⟨K', rfl⟩ : ∃ K', K = β + K' := ⟨K - β, by omega⟩
  obtain ⟨hw, hwge⟩ := hfl K'
  have hdm := Nat.div_add_mod ((X + 1) * 2 ^ (2 * (X + 1) + K')) (3 ^ (X + 1))
  have hDpos : 0 < 3 ^ (X + 1) := by positivity
  have hDs : 3 ^ (X + 1) ≤ 2 ^ (2 * (X + 1)) := three_pow_le (X + 1)
  have hr0D : (X + 1) * 2 ^ (2 * (X + 1) + K') % 3 ^ (X + 1) < 3 ^ (X + 1) := Nat.mod_lt _ hDpos
  set D := 3 ^ (X + 1) with hD
  set w := (X + 1) * 2 ^ (2 * (X + 1) + K') / D with hwdef
  set r0 := (X + 1) * 2 ^ (2 * (X + 1) + K') % D with hr0
  have hww : (Nat.bits w).reverse = List.ofFn (fun i : Fin (β + K' + 1) => mdig θ i) := by
    rw [← hw, bits_floor_rev h1 h2]
  have hsplit : List.ofFn (fun i : Fin (β + K' + 1) => mdig θ i) =
      List.ofFn (fun i : Fin (β + K') => mdig θ i) ++ [true] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [Fin.val_castSucc, Fin.val_last, hKt]
  have h2K : 2 ≤ 2 ^ (β + K') := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (β + K') := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨c, hc⟩ : ∃ c, w = 2 * c + 1 := by
    obtain ⟨c, hc | hc⟩ := Nat.even_or_odd' w
    · exfalso
      have hc0 : c ≠ 0 := by omega
      have := hww
      rw [hc, wd_two_mul hc0, hsplit] at this
      have := (List.append_inj' this rfl).2
      simp at this
    · exact ⟨c, hc⟩
  have hc0 : c ≠ 0 := by omega
  have hcw : (Nat.bits c).reverse = List.ofFn (fun i : Fin (β + K') => mdig θ i) := by
    have := hww
    rw [hc, wd_two_mul_add_one, hsplit] at this
    exact List.append_cancel_right this
  have hn : 2 ^ (X + 1) * w - 1 = 2 * c * 2 ^ (X + 1) + (2 ^ (X + 1) - 1) := by
    have : 2 ^ (X + 1) * w = 2 * c * 2 ^ (X + 1) + 2 ^ (X + 1) := by rw [hc]; ring
    have : 1 ≤ 2 ^ (X + 1) := Nat.one_le_two_pow
    omega
  have hwn : (Nat.bits (2 ^ (X + 1) * w - 1)).reverse =
      List.ofFn (fun i : Fin (β + K') => mdig θ i) ++ (false :: List.replicate (X + 1) true) := by
    rw [hn, wd_shift_ones (2 * c) (X + 1), wd_two_mul hc0, hcw]
    simp
  have hln := lam_upper M (mdig θ) hB hwin hwn
  simp only [List.length_cons, List.length_replicate] at hln
  have hs1 : 1 ≤ 2 ^ (2 * (X + 1)) := Nat.one_le_two_pow
  have hsK : 2 ^ (2 * (X + 1)) ≤ 2 ^ K' * 2 ^ (2 * (X + 1)) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hpow1 : (X + 1) * 2 ^ (2 * (X + 1) + K') =
      X * 2 ^ K' * 2 ^ (2 * (X + 1)) + 2 ^ K' * 2 ^ (2 * (X + 1)) := by
    rw [pow_add]; ring
  have hN1s : (X * 2 ^ K' + (2 ^ K' - 1)) * 2 ^ (2 * (X + 1)) =
      X * 2 ^ K' * 2 ^ (2 * (X + 1)) + 2 ^ K' * 2 ^ (2 * (X + 1)) - 2 ^ (2 * (X + 1)) := by
    rw [add_mul, Nat.sub_mul, one_mul]
    omega
  have hm : D * w - 1 = (X * 2 ^ K' + (2 ^ K' - 1)) * 2 ^ (2 * (X + 1)) +
      (2 ^ (2 * (X + 1)) - 1 - r0) := by
    omega
  have hN10 : X * 2 ^ K' + (2 ^ K' - 1) ≠ 0 := by
    have : 0 < X * 2 ^ K' := Nat.mul_pos (Nat.pos_of_ne_zero hX) (by positivity)
    omega
  obtain ⟨L, hL⟩ := wd_shift (X * 2 ^ K' + (2 ^ K' - 1)) hN10 (2 * (X + 1))
    (2 ^ (2 * (X + 1)) - 1 - r0) (by omega)
  have hwm : (Nat.bits (D * w - 1)).reverse =
      x ++ (List.replicate (K' / j) (List.replicate j true)).flatten ++
        (List.replicate (K' % j) true ++ L) := by
    rw [hm, hL, wd_shift_ones X K', hXw, List.flatten_replicate_replicate]
    conv_lhs => rw [← Nat.div_add_mod' K' j, List.replicate_add]
    simp only [List.append_assoc]
  have hlm := lam_lower M hyy hyout hwm
  rw [List.length_replicate] at hlm
  have hTX : T^[X + 1] (2 ^ (X + 1) * w - 1) = D * w - 1 := by
    rw [T_iter_mul (X + 1) w (by omega) (X + 1) le_rfl, Nat.sub_self, pow_zero, mul_one]
  have hnX0 : X0 < 2 ^ (X + 1) * w - 1 := by
    have h1' : K' < 2 ^ K' := Nat.lt_two_pow_self
    have h2' : 2 ^ K' ≤ 2 ^ (β + K') := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3' : 2 * w ≤ 2 ^ (X + 1) * w := by
      have : 2 ≤ 2 ^ (X + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (X + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.mul_le_mul_right _ this
    omega
  have hmon := hM _ (X + 1) hnX0 (by omega)
    (fun i hi => lt_of_lt_of_le hnX0 (T_iter_mul_ge (X + 1) w (by omega) i hi.le))
  rw [hTX] at hmon
  have hq := Nat.div_add_mod' K' j
  have hr := Nat.mod_lt K' hj
  omega

end Const

end UMNon

/-! ## Module `U_MNon` (from the top): step 2 of the argument reading from the top in the written proof -/

section MUnits
variable {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ]

/-- Module `U_MNon`: step 2 of the argument reading from the top in the written proof ($\Lambda^{\mathrm M}$ is nonempty; three cases). -/
theorem inLamM_nonempty (M : LTrans Q Γ) {X0 : ℕ} (hM : MonLam M true X0)
    (hU : RunsUnbounded M true) : ∃ θ, InLamM M θ := by
  by_contra hno
  push Not at hno
  obtain ⟨x, y, γ, hxne, hxh, hyne, hyy, hyout⟩ := UMNon.pump M hU
  obtain ⟨X, hX, hXw⟩ := UMNon.exists_val x hxne hxh
  have hj : 0 < y.length := List.length_pos_iff.mpr hyne
  by_cases hT : ∀ c ∈ y, c = true
  · have hy : y = List.replicate y.length true := List.eq_replicate_iff.mpr ⟨rfl, hT⟩
    rw [hy] at hyy hyout
    exact UMNon.case_one M hM hno hX hXw hj hyy hyout
  by_cases hF : ∀ c ∈ y, c = false
  · have hy : y = List.replicate y.length false := List.eq_replicate_iff.mpr ⟨rfl, hF⟩
    rw [hy] at hyy hyout
    exact UMNon.case_zero M hM hno hX hXw hj hyy hyout
  push Not at hT hF
  obtain ⟨c1, hc1, hc1f⟩ := hT
  obtain ⟨c2, hc2, hc2t⟩ := hF
  have h0 : false ∈ y := by
    have : c1 = false := by simpa using hc1f
    rw [this] at hc1
    exact hc1
  have h1 : true ∈ y := by
    have : c2 = true := by simpa using hc2t
    rw [this] at hc2
    exact hc2
  obtain ⟨θ, hθ⟩ := UMNon.case_mixed M hxne hxh hyne hyy hyout h1 h0
  exact hno θ hθ

end MUnits

end Collatz.Buchi.R3.Z01
