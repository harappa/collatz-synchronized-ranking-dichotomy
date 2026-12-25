import CollatzProof.Buchi.R3.H5.Statements

/-! # Statement check SH5 (H5)

A sanity check of the statements of `R3/H5`.
Its declarations are in the namespace `Collatz.Buchi.R3.Sanity2` (except the auxiliaries of H1, H3).
These are finite checks and counterexamples, not a proof of the main theorem. -/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Sanity2.SH5
open Collatz.Buchi Collatz.Buchi.R3.H5

/-! ## 1. Concrete examples satisfying the hypotheses together -/

-- In the even bases 2, 4, with R = (<) and ltDFA. The hypotheses of `H5.cnt`, of `H5.opt*` (c) and of the lower side of the remark can be met together.
example : ∃ (k : ℕ) (R : ℕ → ℕ → Prop) (N : DFA (ℕ × ℕ) (Fin 2)),
    2 ≤ k ∧ Even k ∧ RelRecognizedBy k R N ∧ (∀ x y z, R x y → R y z → R x z) ∧ WellFounded R :=
  ⟨2, (· < ·), ltDFA, le_rfl, even_two, lt_relRecognized le_rfl,
    fun _ _ _ h1 h2 => lt_trans h1 h2, wellFounded_lt⟩

example : ∃ (k : ℕ) (R : ℕ → ℕ → Prop) (N : DFA (ℕ × ℕ) (Fin 2)),
    2 ≤ k ∧ Even k ∧ RelRecognizedBy k R N ∧ (∀ x y z, R x y → R y z → R x z) ∧ WellFounded R :=
  ⟨4, (· < ·), ltDFA, by norm_num, ⟨2, rfl⟩, lt_relRecognized (by norm_num),
    fun _ _ _ h1 h2 => lt_trans h1 h2, wellFounded_lt⟩

-- The hypotheses of `OddNL.oddNL` in the odd base 3.
example : ∃ (k : ℕ) (R : ℕ → ℕ → Prop) (N : DFA (ℕ × ℕ) (Fin 2)),
    3 ≤ k ∧ Odd k ∧ RelRecognizedBy k R N ∧ (∀ x y z, R x y → R y z → R x z) ∧ WellFounded R :=
  ⟨3, (· < ·), ltDFA, le_rfl, ⟨1, rfl⟩, lt_relRecognized (by norm_num),
    fun _ _ _ h1 h2 => lt_trans h1 h2, wellFounded_lt⟩

-- An example that is not a total order: the empty relation (the automaton whose set of accepted inputs is empty) is also in the class.
def emptyDFA : DFA (ℕ × ℕ) (Fin 1) where
  step _ _ := 0
  start := 0
  accept := ∅

example (k : ℕ) : RelRecognizedBy k (fun _ _ => False) emptyDFA := by
  intro y x; simp [emptyDFA, DFA.mem_accepts]

example : WellFounded (fun _ _ : ℕ => False) := ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩

/-! ## 2. Values of kn (compared with $k_n$ of the written proof) -/
example : kn 0 = 0 := by decide
example : kn 1 = 1 := by decide
example : kn 2 = 2 := by decide
example : kn 3 = 2 := by decide
example : kn 5 = 4 := by decide
example : kn 8 = 6 := by decide   -- 3^5 = 243 < 256 ≤ 729

lemma kn_le (n : ℕ) : kn n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.pow_le_pow_left (by norm_num) n)

/-! ## 3. A statement with a short trivial proof: `H5.opt*` (a) -/
theorem optA : optA_stmt := fun _ hk _ =>
  ⟨lt_relRecognized hk, fun _ _ _ h1 h2 => lt_trans h1 h2, wellFounded_lt⟩

/-! ## 4. Contrast by replacing the map: copies with the map as an argument (for T, definitionally the same as the originals) -/

def FailsTestF (f : ℕ → ℕ) (k B : ℕ) (R : ℕ → ℕ → Prop) (n z : ℕ) : Prop :=
  k ^ (n - 1) ≤ z ∧ z < k ^ n ∧ (∀ t, t ≤ n → B < f^[t] z) ∧
    ∀ t, 1 ≤ t → t ≤ n → ¬ R (f^[t] z) z

noncomputable def FCountF (f : ℕ → ℕ) (k B : ℕ) (R : ℕ → ℕ → Prop) (n : ℕ) : ℕ :=
  Set.ncard {z | FailsTestF f k B R n z}

def cntF_stmt.{u} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, ∃ C d T0 : ℕ, ∀ Ts : ℕ, T0 ≤ Ts → ∃ n, Ts ≤ n ∧ n ≤ Ts + C ∧
        (k / 2) ^ n * n.choose (kn n) ≤ n ^ d * FCountF f k B R n

def oddNLF_stmt.{u} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 3 ≤ k → Odd k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, ∃ N0 C0 : ℕ, ∃ c1 : ℝ, 0 < c1 ∧ ∀ Nw : ℕ, N0 ≤ Nw → ∃ z r : ℕ,
        (Nat.digits k z).length ≤ Nw + C0 ∧ Nw ≤ (Nat.digits k z).length + C0 ∧
        c1 * Nw / Real.log Nw ≤ r ∧ (∀ t, t ≤ r → B < f^[t] z) ∧
        ∀ d, 1 ≤ d → d ≤ r → ¬ R (f^[d] z) z

-- The copy agrees definitionally with the original statement (for T).
example : cntF_stmt.{0} T ↔ cnt_stmt.{0} := Iff.rfl
example : oddNLF_stmt.{0} T ↔ oddNL_stmt.{0} := Iff.rfl

/-- With the map replaced by ⌊n/2⌋, there are no failing seeds for R = (<). -/
lemma FCountF_half_zero (k B n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    FCountF (· / 2) k B (· < ·) n = 0 := by
  unfold FCountF
  have : {z | FailsTestF (· / 2) k B (· < ·) n z} = ∅ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hz1, -, -, hR⟩
    have hz : 1 ≤ z := le_trans (Nat.one_le_pow _ _ hk) hz1
    exact hR 1 le_rfl hn (by simp; omega)
  rw [this, Set.ncard_empty]

/-- The statement of `H5.cnt` is false with the map replaced by ⌊n/2⌋. -/
theorem not_cntF_half : ¬ cntF_stmt.{0} (· / 2) := by
  intro h
  obtain ⟨C, d, T0, hT⟩ := @h (Fin 2) _ 2 le_rfl even_two (· < ·) ltDFA
    (lt_relRecognized le_rfl) (fun _ _ _ h1 h2 => lt_trans h1 h2) wellFounded_lt 0
  obtain ⟨n, hn1, -, hineq⟩ := hT (T0 + 1) (Nat.le_succ _)
  rw [FCountF_half_zero 2 0 n (by norm_num) (by omega), mul_zero] at hineq
  have hpos : 0 < (2 / 2) ^ n * n.choose (kn n) := by
    norm_num
    exact Nat.choose_pos (kn_le n)
  omega

/-- The statement of `OddNL.oddNL` is false with the map replaced by ⌊n/2⌋. -/
theorem not_oddNLF_half : ¬ oddNLF_stmt.{0} (· / 2) := by
  intro h
  obtain ⟨N0, C0, c1, hc1, hN⟩ := @h (Fin 2) _ 3 le_rfl ⟨1, rfl⟩ (· < ·) ltDFA
    (lt_relRecognized (by norm_num)) (fun _ _ _ h1 h2 => lt_trans h1 h2) wellFounded_lt 0
  obtain ⟨z, r, -, hlen, hr, -, hR⟩ := hN (N0 + C0 + 2) (by omega)
  have hz : z ≠ 0 := by
    rintro rfl
    simp at hlen
    omega
  have hNw : (2 : ℝ) ≤ ((N0 + C0 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N0 + C0 + 2)
  have hlog : 0 < Real.log ((N0 + C0 + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlhs : 0 < c1 * ((N0 + C0 + 2 : ℕ) : ℝ) / Real.log ((N0 + C0 + 2 : ℕ) : ℝ) :=
    div_pos (mul_pos hc1 (by linarith)) hlog
  have hr1 : 1 ≤ r := by
    have : (0 : ℝ) < r := lt_of_lt_of_le hlhs hr
    exact_mod_cast this
  exact hR 1 le_rfl hr1 (by simp; omega)

end Collatz.Buchi.R3.Sanity2.SH5
