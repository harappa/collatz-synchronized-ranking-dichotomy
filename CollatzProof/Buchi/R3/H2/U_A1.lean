import CollatzProof.Buchi.R3.H2.Defs

/-!
# Implementation of module `U_A1`: decomposing pair words, lifting a single band, the machine for powers of 2

Internal lemmas are in the namespace `Collatz.Buchi.R3.H2.UA1`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho Collatz.Buchi.R3.F34

universe u

namespace UA1

/-- Strip the first letter of the digit sequence padded to length `L + 1`. -/
lemma padTo_succ_digits {k : ℕ} (hk : 2 ≤ k) (n L : ℕ)
    (hL : (Nat.digits k n).length ≤ L + 1) :
    padTo (L + 1) (Nat.digits k n) = (n % k) :: padTo L (Nat.digits k (n / k)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [padTo, List.replicate_succ]
  · rw [Nat.digits_def' (by omega) hn]
    simp only [padTo, List.length_cons, List.cons_append, Nat.add_sub_add_right]

/-- Length of the digit sequence: for `n ≠ 0`, the length for the quotient plus 1. -/
lemma length_digits_div {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (Nat.digits k (n / k)).length = (Nat.digits k n).length - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by omega) hn]
    simp

lemma length_digits_pos {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (hn : n ≠ 0) :
    1 ≤ (Nat.digits k n).length := by
  rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn)]
  simp

/-- `2 m` is a power of 2 if and only if `m` is a power of 2. -/
lemma isPow2_two_mul (m : ℕ) : IsPow2 (2 * m) ↔ IsPow2 m := by
  constructor
  · rintro ⟨e, he⟩
    rcases e with _ | e
    · rw [pow_zero] at he; omega
    · exact ⟨e, by rw [pow_succ] at he; omega⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e + 1, by rw [pow_succ]; ring⟩

/-- The only odd power of 2 is 1. -/
lemma isPow2_odd (n : ℕ) (hn : n % 2 = 1) : IsPow2 n ↔ n = 1 := by
  constructor
  · rintro ⟨e, rfl⟩
    rcases e with _ | e
    · rfl
    · rw [pow_succ] at hn; omega
  · rintro rfl
    exact ⟨0, rfl⟩

lemma not_isPow2_zero : ¬ IsPow2 0 := by
  rintro ⟨e, he⟩
  exact absurd he.symm (by positivity)

/-- State 2 is absorbing. -/
lemma pow2_evalFrom_two (w : List ℕ) : pow2DFA.evalFrom 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [DFA.evalFrom_cons]
    have : pow2DFA.step 2 d = 2 := by simp [pow2DFA]
    rw [this, ih]

/-- Reading a run of 0 from state 1 stays at 1. -/
lemma pow2_evalFrom_one_replicate (p : ℕ) : pow2DFA.evalFrom 1 (List.replicate p 0) = 1 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons]
    have : pow2DFA.step 1 0 = 1 := by simp [pow2DFA]
    rw [this, ih]

/-- Reading a run of 0 from state 0 stays at 0. -/
lemma pow2_evalFrom_zero_replicate (p : ℕ) : pow2DFA.evalFrom 0 (List.replicate p 0) = 0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons]
    have : pow2DFA.step 0 0 = 0 := by simp [pow2DFA]
    rw [this, ih]

/-- Reading the digits of `m` from state 1: 1 if `m = 0`, otherwise 2. -/
lemma pow2_evalFrom_one_digits (m : ℕ) :
    pow2DFA.evalFrom 1 (Nat.digits 2 m) = if m = 0 then 1 else 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    · rw [Nat.digits_def' (by norm_num) hm, DFA.evalFrom_cons, if_neg (by omega)]
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · have hs : pow2DFA.step 1 (m % 2) = 1 := by rw [h]; simp [pow2DFA]
        rw [hs, ih (m / 2) (by omega), if_neg (by omega)]
      · have hs : pow2DFA.step 1 (m % 2) = 2 := by rw [h]; simp [pow2DFA]
        rw [hs, pow2_evalFrom_two]

open Classical in
/-- Reading the digits of `y` from state 0: 0 if `y = 0`, 1 if `y` is a power of 2, otherwise 2. -/
lemma pow2_evalFrom_zero_digits (y : ℕ) :
    pow2DFA.evalFrom 0 (Nat.digits 2 y) = if y = 0 then 0 else if IsPow2 y then 1 else 2 := by
  classical
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · rfl
    · rw [Nat.digits_def' (by norm_num) hy, DFA.evalFrom_cons, if_neg (by omega)]
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · have hs : pow2DFA.step 0 (y % 2) = 0 := by rw [h]; simp [pow2DFA]
        have hy2 : y = 2 * (y / 2) := by omega
        rw [hs, ih (y / 2) (by omega), if_neg (by omega)]
        have hiff : IsPow2 y ↔ IsPow2 (y / 2) := by
          conv_lhs => rw [hy2]
          exact isPow2_two_mul _
        by_cases hp : IsPow2 (y / 2)
        · rw [if_pos hp, if_pos (hiff.mpr hp)]
        · rw [if_neg hp, if_neg (fun h' => hp (hiff.mp h'))]
      · have hs : pow2DFA.step 0 (y % 2) = 1 := by rw [h]; simp [pow2DFA]
        rw [hs, pow2_evalFrom_one_digits]
        have hiff := isPow2_odd y h
        by_cases hy1 : y = 1
        · subst hy1
          rw [if_pos (by norm_num), if_pos (hiff.mpr rfl)]
        · rw [if_neg (by omega), if_neg (fun h' => hy1 (hiff.mp h'))]

end UA1

open UA1

/-- The empty case of the pair word. -/
theorem encPair_zero_zero (k : ℕ) : encPair k 0 0 = [] := by
  simp [encPair, padTo]

/-- Strip the first letter of the pair word (minimal padding, from the low end). -/
theorem encPair_cons {k : ℕ} (hk : 2 ≤ k) (y x : ℕ) (h : y ≠ 0 ∨ x ≠ 0) :
    encPair k y x = (y % k, x % k) :: encPair k (y / k) (x / k) := by
  set L := max (Nat.digits k y).length (Nat.digits k x).length with hL
  have hL1 : 1 ≤ L := by
    rcases h with h | h
    · have := length_digits_pos hk y h; omega
    · have := length_digits_pos hk x h; omega
  have hL' : max (Nat.digits k (y / k)).length (Nat.digits k (x / k)).length = L - 1 := by
    rw [length_digits_div hk, length_digits_div hk]; omega
  unfold encPair
  rw [← hL, hL']
  clear_value L
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [padTo_succ_digits hk y L' (by omega), padTo_succ_digits hk x L' (by omega)]
  simp

/-- A machine reading only the right band (`x`). `D` recognizes `P` independently of padding zeros. -/
theorem l4_rec_xband {k : ℕ} {σ : Type} [Fintype σ] (D : DFA ℕ σ) (P : ℕ → Prop)
    (hD : ∀ x p : ℕ, Nat.digits k x ++ List.replicate p 0 ∈ D.accepts ↔ P x) :
    l4_Rec k (fun _ x => P x) := by
  refine ⟨σ, inferInstance, D.comap Prod.snd, fun y x => ?_⟩
  rw [DFA.mem_accepts, DFA.eval_comap, map_snd_encPair]
  exact hD x _

/-- A machine reading only the left band (`y`). -/
theorem l4_rec_yband {k : ℕ} {σ : Type} [Fintype σ] (D : DFA ℕ σ) (P : ℕ → Prop)
    (hD : ∀ y p : ℕ, Nat.digits k y ++ List.replicate p 0 ∈ D.accepts ↔ P y) :
    l4_Rec k (fun y _ => P y) := by
  refine ⟨σ, inferInstance, D.comap Prod.fst, fun y x => ?_⟩
  rw [DFA.mem_accepts, DFA.eval_comap, map_fst_encPair]
  exact hD y _

/-- Correctness of the machine for powers of 2 (base 2, independent of padding zeros). -/
theorem pow2DFA_spec (y p : ℕ) :
    Nat.digits 2 y ++ List.replicate p 0 ∈ pow2DFA.accepts ↔ IsPow2 y := by
  classical
  rw [DFA.mem_accepts]
  unfold DFA.eval
  rw [DFA.evalFrom_of_append]
  show pow2DFA.evalFrom (pow2DFA.evalFrom 0 (Nat.digits 2 y)) _ ∈ _ ↔ _
  rw [pow2_evalFrom_zero_digits]
  show _ ∈ ({1} : Set (Fin 3)) ↔ _
  rw [Set.mem_singleton_iff]
  by_cases hy : y = 0
  · subst hy
    rw [if_pos rfl, pow2_evalFrom_zero_replicate]
    exact iff_of_false (by decide) not_isPow2_zero
  · rw [if_neg hy]
    by_cases hp : IsPow2 y
    · rw [if_pos hp, pow2_evalFrom_one_replicate]
      simp [hp]
    · rw [if_neg hp, pow2_evalFrom_two]
      simp [hp]

theorem rec_pow2_y : l4_Rec 2 (fun y _ => IsPow2 y) :=
  l4_rec_yband pow2DFA IsPow2 pow2DFA_spec

theorem rec_pow2_x : l4_Rec 2 (fun _ x => IsPow2 x) :=
  l4_rec_xband pow2DFA IsPow2 pow2DFA_spec

end Collatz.Buchi.R3.H2
