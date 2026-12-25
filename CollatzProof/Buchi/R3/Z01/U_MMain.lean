/-
Implementation of the module `U_MMain` (no markers of gaps in the proofs).
Step 6 (the climb, reading from the top) of the argument reading from the top in the written proof, the assembly of `Z01M_stmt`, and the corollary `Z02L_stmt` (both directions).

Route (auxiliary lemmas in the namespace `…Z01.UMMain`):
* `climb_of_trapM` (step 6): let $W$ ($1 \le W < 2^\ell$, whose word read from the top is $w_B$) be the value of the word $w_B$ (starting with 1, of length $\ell$) that enters the bottom class $B$.
  Take $k$ with $2^{\ell+1}2^k < 3^k - 1$ and $2^k \ge X_0 + 2$, and put $L := 2k$
  ($3^k \le 2^L$) and $u := \lfloor W2^L/3^k\rfloor + 1$; then $3^ku \in (W2^L, W2^L + 3^k] \subseteq (W2^L, (W+1)2^L]$.
  $n := 2^ku - 1$ and $m := T^k(n) = 3^ku - 1$ satisfy $\lfloor m/2^L\rfloor = W$, so the word of $m$ read from the top is $w_B$ followed by $L$ letters, and
  the outputs of those $L$ letters are all $\gamma$: $\lambda(m) \ge L$. On the other hand, from $3^k\cdot 2^ku \le 2^k(W+1)2^L \le 2^{\ell+1}2^k2^{L-1}
  < 3^k2^{L-1}$ we get $n < 2^{L-1}$ and $\lambda(n) \le L - 1$.
  Difference from the written proof (route only; the claims are the same): the written proof takes the least $L$ with $2^L \ge 2\cdot3^k$ and compares with $\lambda(n) \le k + \lvert w_B\rvert + 2$ using $2^{\lvert w_B\rvert} \le u < 2^{\lvert w_B\rvert+2}$.
  Here $L = 2k$ is fixed and the length of $n$ is bounded directly by $L - 1$
  (the upper bound on $n$ is determined by $2^{k+\ell+1} \le 3^k$ alone, independently of $L$). $\log_23$ is not used; integer inequalities of the type of `LemmaB.exists_three_pow_gt`
  are used instead. $T^i(2^ku - 1) = 3^i2^{k-i}u - 1$ is a copy of an auxiliary lemma of the module `U_Climb`.
* `z01_strong_msb`, `z01_order_msb`: the same as the assembly reading from the bottom in the module `U_MainL` (assume (MON) for contradiction, then
  `trap_of_monM` of step 5 and `climb_of_trapM` of step 6).
* `z02_both`: `≤` of a nesting with $d \ge 1$ is "equality or `<` of `U_DM`", and by `ml_mono_lt` (module `U_DM`) the maximal leaf length does not increase.
  By descent and transitivity $T^J(n) \prec n$, hence $\lambda(T^Jn) \le \lambda(n)$ ((MON)). This contradicts the climbs of the strong forms in both directions (`z01_strong_lsb`,
  `z01_strong_msb`).
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_MainL
import CollatzProof.Buchi.R3.Z01.U_DM
import CollatzProof.Buchi.R3.Z01.U_MWT
import CollatzProof.Buchi.R3.Z01.U_MNon
import CollatzProof.Buchi.R3.Z01.U_MLam

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UMMain

/-! ### Binary words (a copy of auxiliary lemmas of the module `U_Climb`) -/

/-- The number given by the word `u` (from the bottom) followed by the number `q`. -/
def ofBitsFrom (u : List Bool) (q : ℕ) : ℕ := u.foldr Nat.bit q

lemma ofBitsFrom_eq (u : List Bool) (q : ℕ) :
    ofBitsFrom u q = ofBitsFrom u 0 + 2 ^ u.length * q := by
  induction u with
  | nil => simp [ofBitsFrom]
  | cons b u ih =>
    simp only [ofBitsFrom, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih]
    cases b <;> simp [Nat.bit, pow_succ] <;> ring

lemma ofBitsFrom_lt (u : List Bool) : ofBitsFrom u 0 < 2 ^ u.length := by
  induction u with
  | nil => simp [ofBitsFrom]
  | cons b u ih =>
    simp only [ofBitsFrom, List.foldr_cons, List.length_cons] at ih ⊢
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

lemma bits_ofBitsFrom (u : List Bool) {q : ℕ} (hq : q ≠ 0) :
    Nat.bits (ofBitsFrom u q) = u ++ Nat.bits q := by
  induction u with
  | nil => simp [ofBitsFrom]
  | cons b u ih =>
    have hne : ofBitsFrom u q ≠ 0 := by
      rw [ofBitsFrom_eq]
      have : 0 < 2 ^ u.length * q := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hq)
      omega
    simp only [ofBitsFrom, List.foldr_cons] at ih hne ⊢
    rw [Nat.bits_append_bit _ b (fun h => absurd h hne), ih]
    rfl

lemma bits_cons {n : ℕ} (hn : n ≠ 0) : Nat.bits n = decide (n % 2 = 1) :: Nat.bits (n / 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn2 : n / 2 ≠ 0 := by omega
    have e : n = 2 * (n / 2) := by omega
    conv_lhs => rw [e]
    rw [Nat.bit0_bits _ hn2, h]
    rfl
  · have e : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [e]
    rw [Nat.bit1_bits, h]
    rfl

lemma bits_len_le : ∀ (k n : ℕ), n < 2 ^ k → (Nat.bits n).length ≤ k := by
  intro k
  induction k with
  | zero => intro n hn; simp at hn; subst hn; simp
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · rw [bits_cons (by omega), List.length_cons]
      have : n / 2 < 2 ^ k := by rw [pow_succ] at hn; omega
      have := ih (n / 2) this
      omega

/-- If the upper part $\lfloor m/2^L\rfloor$ is not 0, the word of $m$ (from the bottom) is the concatenation of a word of length $L$ and the word of $\lfloor m/2^L\rfloor$. -/
lemma bits_split : ∀ (L m : ℕ), m / 2 ^ L ≠ 0 →
    ∃ l : List Bool, l.length = L ∧ Nat.bits m = l ++ Nat.bits (m / 2 ^ L)
  | 0, m, _ => ⟨[], rfl, by simp⟩
  | L + 1, m, h => by
    have hm2 : m / 2 / 2 ^ L = m / 2 ^ (L + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    obtain ⟨l, hl, hb⟩ := bits_split L (m / 2) (by rw [hm2]; exact h)
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨decide (m % 2 = 1) :: l, by simp [hl], ?_⟩
    rw [bits_cons hm0, hb, hm2]
    rfl

/-- A word starting with 1 is the word read from the top of some number $W$ ($1 \le W < 2^{\lvert u\rvert}$). -/
lemma exists_val (u : List Bool) (hu : u.head? = some true) :
    ∃ W, 0 < W ∧ W < 2 ^ u.length ∧ (Nat.bits W).reverse = u := by
  obtain ⟨u', rfl⟩ : ∃ u', u = true :: u' := by
    cases u with
    | nil => simp at hu
    | cons b u' =>
      simp only [List.head?_cons, Option.some.injEq] at hu
      exact ⟨u', by rw [hu]⟩
  refine ⟨ofBitsFrom u'.reverse 1, ?_, ?_, ?_⟩
  · rw [ofBitsFrom_eq]
    positivity
  · rw [ofBitsFrom_eq]
    have := ofBitsFrom_lt u'.reverse
    simp only [List.length_reverse] at this ⊢
    rw [List.length_cons, pow_succ]
    omega
  · rw [bits_ofBitsFrom _ one_ne_zero, Nat.one_bits]
    simp

/-! ### Orbits of $T$ and inequalities (a copy of auxiliary lemmas of the module `U_Climb`) -/

/-- $T^i(2^ku - 1) = 3^i2^{k-i}u - 1$ ($i \le k$, $u \ge 1$). -/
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

/-- The inequality of `exists_three_pow_gt` is monotone in the exponent. -/
lemma three_pow_gt_mono (K a : ℕ) (h : K * 2 ^ a < 3 ^ a - 1) :
    ∀ k, a ≤ k → K * 2 ^ k < 3 ^ k - 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have : K * (2 ^ k * 2) = 2 * (K * 2 ^ k) := by ring
    omega

/-! ### Lemmas on runs and on the assembly -/

section Gen
variable {Q : Type u} {Γ : Type v}

/-- Reading from inside a bottom class, all outputs are `γ`. -/
lemma outFrom_trap (M : LTrans Q Γ) {B : Set Q} {γ : Γ}
    (hB : ∀ s ∈ B, ∀ b, M.step s b ∈ B ∧ M.out s b = some γ) :
    ∀ (w : List Bool) (s : Q), s ∈ B → M.outFrom s w = List.replicate w.length (some γ) := by
  intro w
  induction w with
  | nil => intro s _; rfl
  | cons b w ih =>
    intro s hs
    simp only [LTrans.outFrom, List.length_cons, List.replicate_succ]
    rw [(hB s hs b).2, ih _ (hB s hs b).1]

variable [DecidableEq Γ]

/-- (MON) and a climb are incompatible (a copy of an auxiliary lemma of the module `U_MainL`). -/
theorem not_climbs_of_monLam (M : LTrans Q Γ) (msb : Bool) {X0 : ℕ} (hM : MonLam M msb X0) :
    ¬ Climbs M msb X0 := by
  rintro ⟨n, J, hn, hJ, hi, hlt⟩
  exact absurd (hM n J hn hJ hi) (not_le.mpr hlt)

/-- If there is no climb, then (MON) (a copy of an auxiliary lemma of the module `U_MainL`). -/
theorem monLam_of_not_climbs (M : LTrans Q Γ) (msb : Bool) {X0 : ℕ} (h : ¬ Climbs M msb X0) :
    MonLam M msb X0 := by
  intro n J hn hJ hi
  by_contra hc
  exact h ⟨n, J, hn, hJ, hi, not_le.mp hc⟩

end Gen

/-- $T^J(n) \prec n$ from descent at every step and transitivity (a copy of an auxiliary lemma of the module `U_DM`). -/
theorem desc_iter {R : ℕ → ℕ → Prop} (hR : Trans' R) {X0 : ℕ} (hD : DescEvery R X0) (n : ℕ) :
    ∀ J, 1 ≤ J → (∀ i, i < J → X0 < T^[i] n) → R (T^[J] n) n := by
  intro J
  induction J with
  | zero => intro h; omega
  | succ J ih =>
    intro _ hi
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simpa using hD n (by simpa using hi 0 (by omega))
    · have h1 : R (T^[J] n) n := ih hJ (fun i hi' => hi i (by omega))
      have h2 : R (T (T^[J] n)) (T^[J] n) := hD _ (hi J (by omega))
      rw [Function.iterate_succ_apply']
      exact hR _ _ _ h2 h1

/-- Under `≤` of a nesting of depth $d \ge 1$, the maximal leaf length does not increase (the leaves of `Y` are positive). -/
theorem ml_le_of_le {Γ : Type v} [DecidableEq Γ] (P : Preorder (RunVal Γ)) (hL : @LenFirst Γ P)
    (d : ℕ) (hd : 1 ≤ d) (X Y : NType Γ d) (hY : LeafPos Γ d Y) (h : (nestPre Γ P d).le X Y) :
    ml Γ d X ≤ ml Γ d Y := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  have h' : X = Y ∨ (nestPre Γ P (j + 1)).lt X Y := h
  rcases h' with rfl | hlt
  · exact le_rfl
  · exact ml_mono_lt P hL (j + 1) X Y hY hlt

/-- From the strong form to the statement of the corollary `Z02L_stmt` (for either direction). -/
theorem z02_of_strong (msb : Bool) (hs : Z01_strong_stmt.{u, v} msb) : Z02_stmt.{u, v} msb := by
  intro Q Γ _ _ M P hL hU d hd V hLeaf hml R hR hle X0 _ hD
  have hM : MonLam M msb X0 := by
    intro n J _ hJ hi
    have hRJ := desc_iter hR hD n J hJ hi
    have h1 := ml_le_of_le P hL d hd (V _) (V n) (hLeaf n) (hle _ _ hRJ)
    rw [hml, hml] at h1
    exact h1
  exact not_climbs_of_monLam M msb hM (hs M hU X0)

end UMMain

section MUnits
variable {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ]

set_option linter.unusedSectionVars false in
/-- Step 6 (the climb) of the argument reading from the top in the written proof. (The hypothesis `[Fintype Q]` is kept in the type.) -/
theorem climb_of_trapM (M : LTrans Q Γ) (hB : Trap M true) (X0 : ℕ) : Climbs M true X0 := by
  obtain ⟨B, γ, uB, hstart, hhead, hBcl⟩ := hB
  obtain ⟨W, hW0, hWlt, hWbits⟩ := UMMain.exists_val uB (hhead rfl)
  set ℓ := uB.length with hℓ
  -- the exponent k and L = 2k
  obtain ⟨a, -, ha⟩ := exists_three_pow_gt (2 ^ (ℓ + 1))
  set k := a + X0 + 2 with hkdef
  have hbig : 2 ^ (ℓ + 1) * 2 ^ k < 3 ^ k - 1 := UMMain.three_pow_gt_mono _ a ha k (by omega)
  have h2k : X0 + 2 ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    omega
  have h3k : 0 < 3 ^ k := by positivity
  set L := 2 * k with hLdef
  have h34 : 3 ^ k ≤ 2 ^ L := by
    rw [hLdef, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) k
  clear_value k
  -- the point n = 2^k c - 1; 3^k c is the multiple of 3^k right after W 2^L
  have hq1 := Nat.mul_div_le (W * 2 ^ L) (3 ^ k)
  have hq2 := Nat.lt_mul_div_succ (W * 2 ^ L) h3k
  generalize W * 2 ^ L / 3 ^ k = q at hq1 hq2
  set c := q + 1 with hcdef
  have hc1 : 1 ≤ c := by omega
  have hclo : W * 2 ^ L < 3 ^ k * c := hq2
  have hchi : 3 ^ k * c ≤ W * 2 ^ L + 3 ^ k := by
    rw [hcdef, mul_add, mul_one]
    omega
  clear_value c L
  set n := 2 ^ k * c - 1 with hndef
  have h2kc : 2 ^ k ≤ 2 ^ k * c := Nat.le_mul_of_pos_right _ hc1
  have hiter := UMMain.T_iter_mul k c hc1
  refine ⟨n, k, by omega, by omega, ?_, ?_⟩
  · -- every intermediate value is at least n
    intro i hi
    rw [hiter i hi.le]
    have : 2 ^ k ≤ 3 ^ i * 2 ^ (k - i) := by
      calc 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add]; congr 1; omega
        _ ≤ 3 ^ i * 2 ^ (k - i) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) i)
    have : 2 ^ k * c ≤ 3 ^ i * 2 ^ (k - i) * c := Nat.mul_le_mul_right _ this
    omega
  · -- m = T^k n = 3^k c - 1
    set m := 3 ^ k * c - 1 with hmdef
    have hm : T^[k] n = m := by rw [hndef, hiter k le_rfl]; simp [hmdef]
    rw [hm]
    -- the upper part ⌊m/2^L⌋ of m is W
    have hmdiv : m / 2 ^ L = W := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [add_mul, one_mul]
        omega
    have hWne : m / 2 ^ L ≠ 0 := by rw [hmdiv]; omega
    obtain ⟨l, hl, hbits⟩ := UMMain.bits_split L m hWne
    rw [hmdiv] at hbits
    have hword : wordOf true m = uB ++ l.reverse := by
      simp only [wordOf, ite_true]
      rw [hbits, List.reverse_append, hWbits]
    -- the output word: after the head w_B, everything is γ
    have hout : outWord M true m =
        M.outFrom M.start uB ++ List.replicate l.reverse.length (some γ) := by
      unfold outWord
      rw [hword, outFrom_append, UMMain.outFrom_trap M hBcl _ _ hstart]
    have hlen1 : (M.outFrom M.start uB).length = ℓ := (outFrom_length M _ uB).trans hℓ.symm
    have hlamm : L ≤ lam M true m := by
      refine (lam_ge_iff (outWord M true m) L).mpr (Or.inr ⟨ℓ, γ, ?_, ?_⟩)
      · rw [hout, List.length_append, hlen1, List.length_replicate, List.length_reverse, hl]
      · intro i h1 h2
        rw [hout, List.getElem?_append_right (by omega), hlen1, List.getElem?_replicate]
        simp only [List.length_reverse, hl, ite_eq_left_iff]
        omega
    -- λ(n) ≤ L - 1
    have hL1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hn_lt : n < 2 ^ (L - 1) := by
      have e1 : 3 ^ k * (2 ^ k * c) ≤ 2 ^ k * ((W + 1) * 2 ^ L) := by
        have : 3 ^ k * c ≤ (W + 1) * 2 ^ L := by rw [add_mul, one_mul]; omega
        calc 3 ^ k * (2 ^ k * c) = 2 ^ k * (3 ^ k * c) := by ring
          _ ≤ 2 ^ k * ((W + 1) * 2 ^ L) := Nat.mul_le_mul_left _ this
      have e2 : 2 ^ k * ((W + 1) * 2 ^ L) ≤ 2 ^ (ℓ + 1) * 2 ^ k * 2 ^ (L - 1) := by
        have hW1 : W + 1 ≤ 2 ^ ℓ := hWlt
        rw [hL1, pow_succ]
        calc 2 ^ k * ((W + 1) * (2 * 2 ^ (L - 1)))
            ≤ 2 ^ k * (2 ^ ℓ * (2 * 2 ^ (L - 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hW1)
          _ = 2 ^ ℓ * 2 * 2 ^ k * 2 ^ (L - 1) := by ring
      have e3 : 2 ^ (ℓ + 1) * 2 ^ k * 2 ^ (L - 1) < 3 ^ k * 2 ^ (L - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      have e4 : 3 ^ k * (2 ^ k * c) < 3 ^ k * 2 ^ (L - 1) := lt_of_le_of_lt (e1.trans e2) e3
      have := Nat.lt_of_mul_lt_mul_left e4
      omega
    have hlamn : lam M true n ≤ L - 1 := by
      have h1 := lam_le_length M true n
      have h2 := UMMain.bits_len_le (L - 1) n hn_lt
      simp only [wordOf, ite_true, List.length_reverse] at h1
      omega
    omega

end MUnits

theorem z01_strong_msb : Z01_strong_stmt.{u, v} true := by
  intro Q Γ _ _ M hU X0
  by_contra h
  have hM : MonLam M true X0 := UMMain.monLam_of_not_climbs M true h
  exact h (climb_of_trapM M (trap_of_monM M hM hU) X0)

theorem z01_order_msb : Z01_order_stmt.{u, v} true := by
  intro Q Γ _ _ M _ hL hU R hR hC X0 _ hD
  have hM : MonLam M true X0 := monLam_of_desc M true hL hR hC hD
  exact UMMain.not_climbs_of_monLam M true hM (climb_of_trapM M (trap_of_monM M hM hU) X0)

theorem z02_both : Z02_stmt.{u, v} false ∧ Z02_stmt.{u, v} true :=
  ⟨UMMain.z02_of_strong false z01_strong_lsb, UMMain.z02_of_strong true z01_strong_msb⟩

end Collatz.Buchi.R3.Z01
