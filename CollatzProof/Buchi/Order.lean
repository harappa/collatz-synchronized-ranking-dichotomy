/-
Corollary 3.5 with a more general comparison (Theorem 3.7 of the paper).

Instead of the usual order of numbers, one may use a strict partial order `R` that is automatic in base `k` (the language of its pair words is recognized
by a finite automaton) and whose down-sets `{y | R y x}` are all finite: the Collatz map `T` still has no synchronized ranking function.
The case `R = (<)` is Corollary 3.5 (`lemmaB`).

Outline of the proof:
1. Since the down-sets are finite, `R y x` implies that the number of digits of `y` is at most the number of digits of `x` plus the number of states (pumping).
2. `ψ n :=` the number of elements of the down-set of `Φ n` is a strict natural-number-valued ranking function (transitivity and irreflexivity).
   Hence `n ≤ 2^(ψ n + 1)`, the fibres of `Φ` are finite, and `Φ → ∞`.
3. Apply Lemmas 3.1 and 3.2 (`len_phi_le`, `len_le_len_phi`) and step 1 to the climb `2^a - 1 → 3^a - 1` (comparing at once by transitivity).
-/
import CollatzProof.Buchi.LemmaB
import Mathlib.Data.Set.Card

namespace Collatz.Buchi

/-- The relation `R` is recognized by `N` (on minimally padded pair words). -/
def RelRecognizedBy {τ : Type*} (k : ℕ) (R : ℕ → ℕ → Prop) (N : DFA (ℕ × ℕ) τ) : Prop :=
  ∀ y x, encPair k y x ∈ N.accepts ↔ R y x

/-- The set of values of a family whose number of digits grows without bound is infinite. -/
lemma not_finite_of_len {k : ℕ} (f : ℕ → ℕ)
    (hlen : ∀ t, t ≤ (Nat.digits k (f t)).length) : ¬ (Set.range f).Finite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hB' : ∀ t, f t ≤ B := fun t => hB ⟨t, rfl⟩
  set t := (Nat.digits k B).length + 1
  have h1 := hlen t
  have h2 : (Nat.digits k (f t)).length ≤ (Nat.digits k B).length :=
    Nat.le_length_digits_le k (f t) B (hB' t)
  omega

/-- Step 1: if all down-sets are finite, every `y` with `R y x` has its number of digits bounded in terms of `x`. -/
theorem len_lt_of_rel {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) (hfin : ∀ x, {y | R y x}.Finite)
    {y x : ℕ} (hyx : R y x) :
    (Nat.digits k y).length ≤ (Nat.digits k x).length + Fintype.card τ := by
  by_contra hcon
  replace hcon := Nat.lt_of_not_le hcon
  obtain ⟨f, hf, hflen, -⟩ := pump_pad hk N ((hN y x).mpr hyx) hcon
  apply not_finite_of_len f hflen
  apply (hfin x).subset
  rintro _ ⟨t, rfl⟩
  exact (hN (f t) x).mp (hf t)

/-- Chaining the relation along the orbit of `T` (transitivity). -/
lemma rel_iter_mersenne {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    {Φ : ℕ → ℕ} (hdesc : ∀ n, 2 < n → R (Φ (T n)) (Φ n)) (a : ℕ) (ha : 2 ≤ a) :
    ∀ j, 1 ≤ j → j ≤ a → R (Φ (T^[j] (2 ^ a - 1))) (Φ (2 ^ a - 1)) := by
  have hbig : ∀ i, i ≤ a → 2 < T^[i] (2 ^ a - 1) := by
    intro i hi
    have := two_pow_le_T_iter a i hi
    have h4 : 4 ≤ 2 ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    omega
  intro j hj1 hja
  induction j with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hstep := hdesc _ (hbig j (by omega))
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simpa using hstep
    · exact htrans _ _ _ hstep (ih hpos (by omega))

/-- **Theorem 3.7 (order form)**: there are no `Φ` with graph recognizable in base `k` and strict partial order `R` automatic in base `k`
(irreflexive and transitive, with finite down-sets) such that `R (Φ (T n)) (Φ n)` for all `n > 2`. -/
theorem lemmaB_order {σ τ : Type*} [Fintype σ] [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hM : GraphRecognizedBy k Φ M)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hfin : ∀ x, {y | R y x}.Finite) :
    ¬ ∀ n, 2 < n → R (Φ (T n)) (Φ n) := by
  intro hdesc
  -- step 2: the number of elements of the down-set is a strict ranking function
  let d : ℕ → ℕ := fun x => {y | R y x}.ncard
  have hd : ∀ y x, R y x → d y < d x := by
    intro y x hyx
    apply Set.ncard_lt_ncard _ (hfin x)
    constructor
    · intro z hz; exact htrans _ _ _ hz hyx
    · intro hsub
      exact hirr y (hsub hyx)
  have hrank : ∀ n, 2 < n → d (Φ (T n)) < d (Φ n) := fun n hn => hd _ _ (hdesc n hn)
  have hgrow := le_two_pow_of_rank (Φ := fun n => d (Φ n)) hrank
  have htend : ∀ B, ∃ N, ∀ n, N ≤ n → B < Φ n := by
    intro B
    let D := (Finset.range (B + 1)).sup d
    refine ⟨2 ^ (D + 1) + 1, fun n hn => ?_⟩
    by_contra hle
    replace hle := Nat.le_of_not_lt hle
    have hdle : d (Φ n) ≤ D := Finset.le_sup (f := d) (Finset.mem_range.mpr (by omega))
    have := hgrow n
    have : 2 ^ (d (Φ n) + 1) ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- step 3: apply to the climb
  set s := Fintype.card σ
  set u := Fintype.card τ
  obtain ⟨a, ha, hbig⟩ := exists_three_pow_gt (k ^ (2 * s + u) * (k + 1))
  have hrel := rel_iter_mersenne htrans hdesc a ha a (by omega) le_rfl
  rw [T_iter_mersenne a a le_rfl] at hrel
  simp only [Nat.sub_self, pow_zero, mul_one] at hrel
  have l1 := len_le_len_phi hk hM htend (3 ^ a - 1)
  have l2 := len_lt_of_rel hk hN hfin hrel
  have l3 := len_phi_le hk hM (2 ^ a - 1)
  have hlen : (Nat.digits k (3 ^ a - 1)).length ≤
      (Nat.digits k (2 ^ a - 1)).length + (2 * s + u) := by omega
  have hval := lt_of_len_le hk hlen
  have hn : 2 ^ a - 1 < 2 ^ a := by have := Nat.one_le_two_pow (n := a); omega
  have hn1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have e : k * (2 ^ a - 1) + 1 ≤ (k + 1) * 2 ^ a := by nlinarith
  have : 3 ^ a - 1 < k ^ (2 * s + u) * (k + 1) * 2 ^ a := by
    calc 3 ^ a - 1 < k ^ (2 * s + u) * (k * (2 ^ a - 1) + 1) := hval
      _ ≤ k ^ (2 * s + u) * ((k + 1) * 2 ^ a) := Nat.mul_le_mul_left _ e
      _ = k ^ (2 * s + u) * (k + 1) * 2 ^ a := by ring
  omega

/-- The usual order of numbers is an example of an automatic strict order with finite down-sets (Corollary 3.5 is a special case of the order form). -/
def ltDFA : DFA (ℕ × ℕ) (Fin 2) where
  -- state 1: y < x on the low digits read so far; state 0: y ≥ x. Higher digits take precedence, so the last difference decides.
  step q p := if p.1 < p.2 then 1 else if p.2 < p.1 then 0 else q
  start := 0
  accept := {1}

end Collatz.Buchi

namespace Collatz.Buchi

lemma ltDFA_step_eq_one (q : Fin 2) (p : ℕ × ℕ) :
    ltDFA.step q p = 1 ↔ p.1 < p.2 ∨ (p.1 = p.2 ∧ q = 1) := by
  simp only [ltDFA]
  split_ifs with h1 h2
  · simp [h1]
  · constructor
    · intro h; exact absurd h (by decide)
    · rintro (h | ⟨h, -⟩) <;> omega
  · constructor
    · intro h; right; exact ⟨by omega, h⟩
    · rintro (h | ⟨-, h⟩)
      · omega
      · exact h

/-- Invariant of the digit comparison: reading from the low digits, state `1` means "`y < x`, or equal and the start state is `1`". -/
lemma ltDFA_evalFrom {k : ℕ} (w : List (ℕ × ℕ)) (hw : ∀ p ∈ w, p.1 < k ∧ p.2 < k) (q : Fin 2) :
    ltDFA.evalFrom q w = 1 ↔
      Nat.ofDigits k (w.map Prod.fst) < Nat.ofDigits k (w.map Prod.snd) ∨
      (Nat.ofDigits k (w.map Prod.fst) = Nat.ofDigits k (w.map Prod.snd) ∧ q = 1) := by
  induction w generalizing q with
  | nil => simp [DFA.evalFrom_nil]
  | cons p w ih =>
    rw [DFA.evalFrom_cons, ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)), ltDFA_step_eq_one]
    have hp := hw p List.mem_cons_self
    simp only [List.map_cons, Nat.ofDigits_cons]
    set Y := Nat.ofDigits k (w.map Prod.fst)
    set X := Nat.ofDigits k (w.map Prod.snd)
    obtain ⟨h1, h2⟩ := hp
    rcases lt_trichotomy Y X with hYX | hYX | hYX
    · have : k * Y + k ≤ k * X := by
        have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hYX); simpa [Nat.mul_succ] using this
      constructor
      · intro _; left; omega
      · intro _; left; exact hYX
    · rw [hYX]
      constructor
      · rintro (h | ⟨-, h⟩)
        · omega
        · rcases h with h | ⟨h, hq⟩
          · left; omega
          · right; exact ⟨by omega, hq⟩
      · rintro (h | ⟨h, hq⟩)
        · right; exact ⟨rfl, Or.inl (by omega)⟩
        · right; exact ⟨rfl, Or.inr ⟨by omega, hq⟩⟩
    · have : k * X + k ≤ k * Y := by
        have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hYX); simpa [Nat.mul_succ] using this
      constructor
      · rintro (h | ⟨h, -⟩) <;> omega
      · rintro (h | ⟨h, -⟩) <;> omega

lemma encPair_digits_lt {k : ℕ} (hk : 2 ≤ k) (y x : ℕ) :
    ∀ p ∈ encPair k y x, p.1 < k ∧ p.2 < k := by
  intro p hp
  have hmem : ∀ (n : ℕ) (L : ℕ) (d : ℕ), d ∈ padTo L (Nat.digits k n) → d < k := by
    intro n L d hd
    simp only [padTo, List.mem_append, List.mem_replicate] at hd
    rcases hd with hd | ⟨-, rfl⟩
    · exact Nat.digits_lt_base (by omega) hd
    · omega
  unfold encPair at hp
  exact ⟨hmem y _ _ (List.of_mem_zip hp).1, hmem x _ _ (List.of_mem_zip hp).2⟩

/-- `ltDFA` recognizes the usual order of numbers. -/
theorem lt_relRecognized {k : ℕ} (hk : 2 ≤ k) : RelRecognizedBy k (· < ·) ltDFA := by
  intro y x
  rw [DFA.mem_accepts]
  unfold DFA.eval
  change ltDFA.evalFrom 0 (encPair k y x) ∈ ({1} : Set (Fin 2)) ↔ y < x
  rw [Set.mem_singleton_iff, ltDFA_evalFrom _ (encPair_digits_lt hk y x), map_fst_encPair,
    map_snd_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_append_replicate_zero,
    Nat.ofDigits_digits, Nat.ofDigits_digits]
  simp

/-- Corollary 3.5 rederived from the order form (`R = (<)`). -/
theorem lemmaB_via_order {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ}
    {M : DFA (ℕ × ℕ) σ} (hM : GraphRecognizedBy k Φ M) :
    ¬ ∀ n, 2 < n → Φ (T n) < Φ n :=
  lemmaB_order hk hM (lt_relRecognized hk) (fun x => lt_irrefl x)
    (fun _ _ _ h1 h2 => lt_trans h1 h2) (fun x => Set.finite_lt_nat x)

end Collatz.Buchi
