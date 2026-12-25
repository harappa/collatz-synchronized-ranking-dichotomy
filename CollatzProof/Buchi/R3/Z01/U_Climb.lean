/-
Implementation of the module `U_Climb` (no markers of unproved parts).
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.Z01.UClimb`.

Difference from the corresponding lemma of the written proof (route only; the claims are the same): instead of choosing, for each $k$, a $u$ with $3^ku \equiv t_B + 1 \pmod{2^{\ell_B}}$,
take $k$ to be a multiple of $\varphi(2^{\ell_B})$ so that $3^k \equiv 1 \pmod{2^{\ell_B}}$ (Euler), and fix $u := t_B + 1$.
$\log_23$ is not used; instead, the integer inequality $4^{\ell_B}2^k < 3^k - 1$ of the type of `LemmaB.exists_three_pow_gt` is used.
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_Runs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UClimb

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

lemma bits_len_succ {n : ℕ} (hn : n ≠ 0) : (Nat.bits n).length = (Nat.bits (n / 2)).length + 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn2 : n / 2 ≠ 0 := by omega
    have e : n = 2 * (n / 2) := by omega
    have hb : Nat.bits n = false :: Nat.bits (n / 2) := by
      conv_lhs => rw [e]
      exact Nat.bit0_bits _ hn2
    rw [hb]
    simp
  · have e : n = 2 * (n / 2) + 1 := by omega
    have hb : Nat.bits n = true :: Nat.bits (n / 2) := by
      conv_lhs => rw [e]
      exact Nat.bit1_bits _
    rw [hb]
    simp

lemma bits_len_le : ∀ (k n : ℕ), n < 2 ^ k → (Nat.bits n).length ≤ k := by
  intro k
  induction k with
  | zero => intro n hn; simp at hn; subst hn; simp
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · rw [bits_len_succ (by omega)]
      have : n / 2 < 2 ^ k := by rw [pow_succ] at hn; omega
      have := ih (n / 2) this
      omega

lemma bits_len_ge : ∀ (k n : ℕ), 2 ^ k ≤ n → k + 1 ≤ (Nat.bits n).length := by
  intro k
  induction k with
  | zero => intro n hn; rw [bits_len_succ (by simp at hn; omega)]; omega
  | succ k ih =>
    intro n hn
    have hpos : n ≠ 0 := by have := Nat.one_le_two_pow (n := k + 1); omega
    rw [bits_len_succ hpos]
    have : 2 ^ k ≤ n / 2 := by rw [pow_succ] at hn; omega
    have := ih (n / 2) this
    omega

/-- $T^i(2^ku - 1) = 3^i2^{k-i}u - 1$ ($i \le k$, $u \ge 1$). `LemmaB.T_iter_mersenne` with $u$. -/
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

variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

omit [DecidableEq Γ] in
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

end UClimb

/-! ## Module `U_Climb` (from the bottom): the climbing lemma of the written proof -/

theorem climb_of_trap {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    (hB : Trap M false) (X0 : ℕ) : Climbs M false X0 := by
  obtain ⟨B, γ, uB, hstart, -, hBcl⟩ := hB
  set ℓ := uB.length with hℓ
  set tB := UClimb.ofBitsFrom uB 0 with htB
  have htBlt : tB < 2 ^ ℓ := UClimb.ofBitsFrom_lt uB
  clear_value tB ℓ
  -- the exponent k: a multiple of φ(2^ℓ), sufficiently large
  obtain ⟨a, -, ha⟩ := exists_three_pow_gt (4 ^ ℓ)
  set φ := Nat.totient (2 ^ ℓ) with hφdef
  have hφ : 1 ≤ φ := Nat.totient_pos.mpr (by positivity)
  set k := φ * (a + X0 + 1) with hkdef
  have hk1 : a + X0 + 1 ≤ k := Nat.le_mul_of_pos_left _ hφ
  have h3k : 3 ^ k ≡ 1 [MOD 2 ^ ℓ] := by
    have h := Nat.ModEq.pow_totient (x := 3) (n := 2 ^ ℓ)
      (Nat.Coprime.pow_right _ (by norm_num))
    rw [hkdef, pow_mul]
    simpa using h.pow (a + X0 + 1)
  clear_value k φ
  have hbig : 4 ^ ℓ * 2 ^ k < 3 ^ k - 1 := UClimb.three_pow_gt_mono _ a ha k (by omega)
  have h2k : X0 + 2 ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    omega
  -- the point n = 2^k u - 1, u = t_B + 1
  set u := tB + 1 with hudef
  have hu1 : 1 ≤ u := by omega
  have hule : u ≤ 2 ^ ℓ := by omega
  clear_value u
  set n := 2 ^ k * u - 1 with hndef
  have h2ku : 2 ^ k ≤ 2 ^ k * u := Nat.le_mul_of_pos_right _ hu1
  have hiter := UClimb.T_iter_mul k u hu1
  refine ⟨n, k, by omega, by omega, ?_, ?_⟩
  · -- every intermediate value is at least n
    intro i hi
    rw [hiter i hi.le]
    have : 2 ^ k ≤ 3 ^ i * 2 ^ (k - i) := by
      calc 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add]; congr 1; omega
        _ ≤ 3 ^ i * 2 ^ (k - i) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) i)
    have : 2 ^ k * u ≤ 3 ^ i * 2 ^ (k - i) * u := Nat.mul_le_mul_right _ this
    omega
  · -- m = T^k n = 3^k u - 1
    set m := 3 ^ k * u - 1 with hmdef
    have hm : T^[k] n = m := by rw [hndef, hiter k le_rfl]; simp [hmdef]
    rw [hm]
    clear_value m n
    -- λ(n) ≤ k + ℓ
    have hn_lt : n < 2 ^ (k + ℓ) := by
      have : 2 ^ k * u ≤ 2 ^ k * 2 ^ ℓ := Nat.mul_le_mul_left _ hule
      rw [pow_add]
      omega
    have hlamn : lam M false n ≤ k + ℓ := by
      have h1 := lam_le_length M false n
      have h2 := UClimb.bits_len_le (k + ℓ) n hn_lt
      simp only [wordOf, Bool.false_eq_true, ite_false] at h1
      omega
    -- m ≥ 2^(k + 2ℓ)
    have h3ku : 3 ^ k ≤ 3 ^ k * u := Nat.le_mul_of_pos_right _ hu1
    have hm_ge : 2 ^ (k + 2 * ℓ) ≤ m := by
      have : 2 ^ (k + 2 * ℓ) = 4 ^ ℓ * 2 ^ k := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, add_comm]
      omega
    -- m ≡ t_B (mod 2^ℓ)
    have hmod : m % 2 ^ ℓ = tB := by
      have h1 : 3 ^ k * u ≡ 1 * u [MOD 2 ^ ℓ] := Nat.ModEq.mul_right u h3k
      rw [one_mul] at h1
      have h2 : m + 1 ≡ tB + 1 [MOD 2 ^ ℓ] := by
        have : m + 1 = 3 ^ k * u := by have := Nat.one_le_pow k 3 (by norm_num); omega
        rw [this]; exact h1.trans (by rw [hudef])
      have h3 := Nat.ModEq.add_right_cancel' 1 h2
      unfold Nat.ModEq at h3
      rw [h3, Nat.mod_eq_of_lt htBlt]
    -- decomposition of the word: ⟨m⟩ = u_B ++ ⟨q⟩
    set q := m / 2 ^ ℓ with hqdef
    have hℓle : 2 ^ ℓ ≤ m := by
      have : 2 ^ ℓ ≤ 2 ^ (k + 2 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hq0 : q ≠ 0 := by
      have : 0 < q := Nat.div_pos hℓle (by positivity)
      omega
    have hmq : m = UClimb.ofBitsFrom uB q := by
      rw [UClimb.ofBitsFrom_eq, ← htB, ← hℓ]
      have := Nat.mod_add_div m (2 ^ ℓ)
      rw [hmod, ← hqdef] at this
      omega
    have hbits : Nat.bits m = uB ++ Nat.bits q := by rw [hmq]; exact UClimb.bits_ofBitsFrom uB hq0
    have hlenm := UClimb.bits_len_ge (k + 2 * ℓ) m hm_ge
    rw [hbits, List.length_append] at hlenm
    -- the output word: after the head u_B, everything is γ
    have hout : outWord M false m =
        M.outFrom M.start uB ++ List.replicate (Nat.bits q).length (some γ) := by
      simp only [outWord, wordOf, Bool.false_eq_true, ite_false]
      rw [hbits, outFrom_append, UClimb.outFrom_trap M hBcl _ _ hstart]
    have hlen1 : (M.outFrom M.start uB).length = ℓ := (outFrom_length M _ uB).trans hℓ.symm
    have hlamm : (Nat.bits q).length ≤ lam M false m := by
      refine (lam_ge_iff (outWord M false m) (Nat.bits q).length).mpr (Or.inr ⟨ℓ, γ, ?_, ?_⟩)
      · rw [hout, List.length_append, hlen1, List.length_replicate]
      · intro i h1 h2
        rw [hout, List.getElem?_append_right (by omega), hlen1, List.getElem?_replicate]
        simp only [ite_eq_left_iff]
        omega
    omega

end Collatz.Buchi.R3.Z01
