import CollatzProof.Buchi.R3.H3.Defs
import CollatzProof.Buchi.R3.H3.U_L1
import CollatzProof.Buchi.R3.H3.U_L2

/-!
# Implementation of module `U_K` of `R3/H3`: the lemmas `fM_eq`, `catalyst`, `pair_quot` (from the written proof)

It uses module `U_L1` (`pseq_antitone`, `conjP_addL`, `lam_two_mul`,
`lam_mersenne`) and module `U_L2` (`lam_sep`). The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H3.UK`.

Tools: the value `val` of a word (from the least significant digit) and `pseq (val l) = stages l` (trailing 0s do not change the stages). Instead of writing
the binary word of a number directly with `Nat.digits`, a word is built and its value is computed.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3.UK

open Collatz.Buchi Collatz.Buchi.R3.H3

/-! ## Correspondence between words and numbers -/

/-- The value of a word (from the least significant digit). -/
def val : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * val l

theorem val_nil : val [] = 0 := rfl

theorem val_cons (b : Bool) (l : List Bool) : val (b :: l) = (if b then 1 else 0) + 2 * val l := rfl

theorem val_append (l₁ l₂ : List Bool) : val (l₁ ++ l₂) = val l₁ + 2 ^ l₁.length * val l₂ := by
  induction l₁ with
  | nil => simp [val]
  | cons b l ih => simp only [List.cons_append, val_cons, ih, List.length_cons, pow_succ]; ring

theorem bitsL_add (b : Bool) (n : ℕ) (h : b = true ∨ n ≠ 0) :
    bitsL ((if b then 1 else 0) + 2 * n) = b :: bitsL n := by
  unfold bitsL
  rw [Nat.digits_add 2 (by norm_num) _ _ (by cases b <;> simp)
    (by cases b <;> simp_all)]
  cases b <;> simp

theorem bitsL_zero : bitsL 0 = [] := by simp [bitsL]

theorem val_bitsL (n : ℕ) : val (bitsL n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [bitsL_zero, val]
    · have hd : bitsL n = decide (n % 2 = 1) :: bitsL (n / 2) := by
        unfold bitsL; rw [Nat.digits_def' (by norm_num) hn]; simp
      rw [hd, val_cons, ih _ (Nat.div_lt_self hn (by norm_num))]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

theorem exists_bitsL_val (l : List Bool) : ∃ n, l = bitsL (val l) ++ List.replicate n false := by
  induction l with
  | nil => exact ⟨0, by simp [val, bitsL_zero]⟩
  | cons b l ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases h : b = true ∨ val l ≠ 0
    · refine ⟨n, ?_⟩
      rw [val_cons, bitsL_add b _ h, List.cons_append, ← hn]
    · rw [not_or, not_not] at h
      obtain ⟨hb, hv⟩ := h
      have hb' : b = false := by simpa using hb
      subst hb'
      refine ⟨n + 1, ?_⟩
      rw [hv, bitsL_zero, List.nil_append] at hn
      rw [val_cons, hv]
      simp [bitsL_zero, hn, List.replicate_succ]

/-! ## Computing one stage -/

theorem elimStep_false (t : List Bool) :
    elimStep (false :: t) = (false :: (elimStep t).1, (elimStep t).2) := by
  simp [elimStep]

theorem elimStep_tt (t : List Bool) :
    elimStep (true :: true :: t) = (true :: (elimStep (true :: t)).1, (elimStep (true :: t)).2) := by
  simp [elimStep]

theorem elimStep_tf (t : List Bool) :
    elimStep (true :: false :: t) = ((elimStep t).1, (elimStep t).2 + 1) := by
  simp [elimStep]

theorem elimStep_repF (k : ℕ) :
    elimStep (List.replicate k false) = (List.replicate k false, 0) := by
  induction k with
  | zero => simp [elimStep]
  | succ k ih => rw [List.replicate_succ, elimStep_false, ih]

theorem elimStep_append_repF (l : List Bool) (n : ℕ) :
    ∃ j, elimStep (l ++ List.replicate n false) =
      ((elimStep l).1 ++ List.replicate j false, (elimStep l).2) := by
  induction l using elimStep.induct with
  | case1 t ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j, by rw [List.cons_append, List.cons_append, elimStep_tf, elimStep_tf, hj]⟩
  | case2 =>
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      refine ⟨k, ?_⟩
      rw [List.replicate_succ, List.cons_append, List.nil_append, elimStep_tf, elimStep_repF]
      simp [elimStep]
  | case3 b t h1 h2 ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨j, ?_⟩
    cases b with
    | false => rw [List.cons_append, elimStep_false, elimStep_false, hj]; simp
    | true =>
      cases t with
      | nil => exact absurd rfl (h2 rfl)
      | cons c t' =>
        cases c with
        | false => exact absurd rfl (h1 t' rfl)
        | true =>
          rw [List.cons_append, List.cons_append, elimStep_tt, elimStep_tt, ← List.cons_append, hj]
          simp
  | case4 => exact ⟨n, by simp [elimStep_repF, elimStep]⟩

theorem stages_nil_of (l : List Bool) (h : true ∉ l) : stages l = [] := by
  rw [stages]; simp [h]

theorem stages_cons_of (l : List Bool) (h : true ∈ l) :
    stages l = (elimStep l).2 :: stages (elimStep l).1 := by
  rw [stages]; simp [h]

theorem stages_append_repF (l : List Bool) (n : ℕ) :
    stages (l ++ List.replicate n false) = stages l := by
  induction hc : l.count true using Nat.strong_induction_on generalizing l n with
  | _ c ih =>
    by_cases ht : true ∈ l
    · have ht' : true ∈ l ++ List.replicate n false := List.mem_append_left _ ht
      obtain ⟨j, hj⟩ := elimStep_append_repF l n
      rw [stages_cons_of _ ht', stages_cons_of _ ht, hj]
      have h1 := elimStep_count l
      have h2 := elimStep_pos l ht
      simp only
      rw [ih ((elimStep l).1.count true) (by omega) _ j rfl]
    · have ht' : true ∉ l ++ List.replicate n false := by
        simp [List.mem_append, ht, List.mem_replicate]
      rw [stages_nil_of _ ht', stages_nil_of _ ht]

theorem pseq_val (l : List Bool) : pseq (val l) = stages l := by
  obtain ⟨n, hn⟩ := exists_bitsL_val l
  conv_rhs => rw [hn]
  rw [stages_append_repF]; rfl

/-! ## Alternating words and runs of 1s -/

/-- `alt m = (1,0)^m` (from the least significant digit). -/
def alt : ℕ → List Bool
  | 0 => []
  | m + 1 => true :: false :: alt m

theorem alt_length (m : ℕ) : (alt m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [alt, ih]; ring

theorem three_val_alt (m : ℕ) : 3 * val (alt m) + 1 = 4 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [alt, val_cons, pow_succ]; simp; omega

theorem val_alt (m : ℕ) : val (alt m) = (4 ^ m - 1) / 3 := by
  have := three_val_alt m; omega

theorem elimStep_alt (m : ℕ) (t : List Bool) :
    elimStep (alt m ++ t) = ((elimStep t).1, (elimStep t).2 + m) := by
  induction m with
  | zero => simp [alt]
  | succ m ih => simp only [alt, List.cons_append]; rw [elimStep_tf, ih]; simp; omega

theorem elimStep_repT (k : ℕ) :
    elimStep (List.replicate (k + 1) true) = (List.replicate k true, 1) := by
  induction k with
  | zero => simp [elimStep]
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, elimStep_tt, ← List.replicate_succ, ih]
    simp [List.replicate_succ]

theorem elimStep_repT_false (k : ℕ) (t : List Bool) :
    elimStep (List.replicate (k + 1) true ++ false :: t) =
      (List.replicate k true ++ (elimStep t).1, (elimStep t).2 + 1) := by
  induction k with
  | zero => simp [elimStep]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append, elimStep_tt,
      ← List.cons_append, ← List.replicate_succ, ih]
    simp [List.replicate_succ]

theorem stages_repT (k : ℕ) : stages (List.replicate k true) = List.replicate k 1 := by
  induction k with
  | zero => exact stages_nil_of _ (by simp)
  | succ k ih =>
    rw [stages_cons_of _ (by simp), elimStep_repT, ih]; simp [List.replicate_succ]

/-! ## Small computations of conjugates -/

theorem conjP_single (m : ℕ) : conjP [m] = Multiset.replicate m 1 := by
  unfold conjP
  simp only [List.foldr_cons, List.foldr_nil, Nat.max_def]
  have : (List.map (fun i => (List.filter (fun c => decide (i + 1 ≤ c)) [m]).length)
      (List.range (if m ≤ 0 then 0 else m))) = List.replicate m 1 := by
    split_ifs with hm
    · have : m = 0 := by omega
      subst this; rfl
    · rw [List.eq_replicate_iff]
      refine ⟨by simp, fun b hb => ?_⟩
      simp only [List.mem_map, List.mem_range] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      simp [hi]
  rw [this, Multiset.coe_replicate]

theorem conjP_repOne (k : ℕ) (hk : 1 ≤ k) : conjP (List.replicate k 1) = {k} := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold conjP
  have hf : (List.replicate (k + 1) 1).foldr max 0 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.foldr_cons, ih (by omega)]; rfl
  rw [hf]
  simp [List.filter_replicate]

theorem pw_single (m : ℕ) : [m].Pairwise (· ≥ ·) := List.pairwise_singleton _ _

theorem pw_repOne (k : ℕ) : (List.replicate k 1).Pairwise (· ≥ ·) := by
  rw [List.pairwise_replicate]; right; exact le_refl 1

theorem val_repT (k : ℕ) : val (List.replicate k true) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, val_cons, ih, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp; omega

theorem bitsL_mersenne (a : ℕ) : bitsL (2 ^ a - 1) = List.replicate a true := by
  induction a with
  | zero => simp [bitsL_zero]
  | succ a ih =>
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have : 2 ^ (a + 1) - 1 = (if true then 1 else 0) + 2 * (2 ^ a - 1) := by
      rw [pow_succ]; simp; omega
    rw [this, bitsL_add true _ (Or.inl rfl), ih, List.replicate_succ]

theorem lam_two_pow_mul (j n : ℕ) : lam (2 ^ j * n) = lam n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc, lam_two_mul, ih]

theorem lam_val (l : List Bool) : lam (val l) = conjP (stages l) := by
  rw [lam, pseq_val]

end Collatz.Buchi.R3.H3.UK

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi Collatz.Buchi.R3.H3.UK

/-- K-1: $\lambda(3B_\mu) = (\mu - 2, 1, 1)$ ($\mu \ge 3$). -/
theorem lam_three_mersenne (μ : ℕ) (hμ : 3 ≤ μ) : lam (3 * (2 ^ μ - 1)) = {μ - 2, 1, 1} := by
  obtain ⟨n, rfl⟩ : ∃ n, μ = n + 3 := ⟨μ - 3, by omega⟩
  have hv : val (alt 1 ++ (List.replicate (n + 1) true ++ false :: [true])) = 3 * (2 ^ (n + 3) - 1) := by
    rw [val_append, val_append, val_repT]
    simp only [alt, List.length_replicate, val_cons, val_nil]
    have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 3) = 4 * 2 ^ (n + 1) := by rw [pow_add, pow_add]; ring
    rw [h2]; simp; omega
  have he : elimStep (alt 1 ++ (List.replicate (n + 1) true ++ false :: [true])) =
      (List.replicate n true, 3) := by
    rw [elimStep_alt, elimStep_repT_false]; simp [elimStep]
  have hs : stages (alt 1 ++ (List.replicate (n + 1) true ++ false :: [true])) =
      addL [2] (List.replicate (n + 1) 1) := by
    rw [stages_cons_of _ (by simp [alt]), he, stages_repT]
    simp [List.replicate_succ, addL]
  rw [← hv, lam_val, hs, conjP_addL _ _ (pw_single 2) (pw_repOne _), conjP_single,
    conjP_repOne _ (by omega)]
  simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add, Multiset.zero_add,
]
  show 1 ::ₘ 1 ::ₘ (n + 1) ::ₘ 0 = (n + 1) ::ₘ 1 ::ₘ 1 ::ₘ 0
  rw [Multiset.cons_swap 1 (n + 1), Multiset.cons_swap 1 (n + 1)]

/-- K-1′: `fM μ = λ(3 B_μ)` ($\mu \ge 1$). -/
theorem fM_eq (μ : ℕ) (hμ : 1 ≤ μ) : fM μ = lam (3 * (2 ^ μ - 1)) := by
  rcases (show μ = 1 ∨ μ = 2 ∨ 3 ≤ μ by omega) with rfl | rfl | h3
  · have h : pseq 3 = [1, 1] := by simp [pseq, bitsL, stages, elimStep]
    simp only [fM]
    show {2} = conjP (pseq 3)
    rw [h]; decide
  · have h : pseq 9 = [2] := by simp [pseq, bitsL, stages, elimStep]
    simp only [fM]
    show {1, 1} = conjP (pseq 9)
    rw [h]; decide
  · rw [lam_three_mersenne μ h3]; simp [fM, show μ ≠ 1 by omega, show μ ≠ 2 by omega]

/-- K-2: $\lambda(3B_a + 1) = (a - 1, 1)$ ($a \ge 2$). -/
theorem lam_three_mersenne_succ (a : ℕ) (ha : 2 ≤ a) :
    lam (3 * (2 ^ a - 1) + 1) = {a - 1, 1} := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 2 := ⟨a - 2, by omega⟩
  have hv : 3 * (2 ^ (n + 2) - 1) + 1 = 2 * val (List.replicate (n + 1) true ++ [false, true]) := by
    rw [val_append, val_repT]
    simp only [List.length_replicate, val_cons, val_nil]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
    have h3 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_add]; ring
    rw [h2, h3]; simp; omega
  have he : elimStep (List.replicate (n + 1) true ++ [false, true]) = (List.replicate n true, 2) := by
    rw [elimStep_repT_false]; simp [elimStep]
  have hs : stages (List.replicate (n + 1) true ++ [false, true]) =
      addL [1] (List.replicate (n + 1) 1) := by
    rw [stages_cons_of _ (by simp), he, stages_repT]
    simp [List.replicate_succ, addL]
  rw [hv, lam_two_mul, lam_val, hs, conjP_addL _ _ (pw_single 1) (pw_repOne _), conjP_single,
    conjP_repOne _ (by omega)]
  show 1 ::ₘ (n + 1) ::ₘ 0 = (n + 2 - 1) ::ₘ 1 ::ₘ 0
  rw [Multiset.cons_swap, show n + 2 - 1 = n + 1 by omega]

/-- The stage sequence of `alt m ++ t` is that of `t` with `m` added to the first term ($m \ge 1$). -/
theorem UK.stages_alt (m : ℕ) (hm : 1 ≤ m) (t : List Bool) :
    stages (alt m ++ t) = addL [m] (stages t) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [stages_cons_of _ (by simp [alt]), elimStep_alt]
  by_cases ht : true ∈ t
  · rw [stages_cons_of t ht]; simp [addL]; omega
  · have h0 := elimStep_count t
    have hc : t.count true = 0 := List.count_eq_zero.mpr ht
    have hn : true ∉ (elimStep t).1 := by
      intro h; have := List.count_pos_iff.mpr h; omega
    rw [stages_nil_of t ht, stages_nil_of _ hn]
    simp [addL]; omega

/-- K-3: **the catalyst lemma**. -/
theorem catalyst (h m : ℕ) (hm : 1 ≤ m) :
    (4 ^ m * h + (4 ^ m - 1) / 3) % 2 = 1 ∧
    lam (4 ^ m * h + (4 ^ m - 1) / 3) = Multiset.replicate m 1 + lam h ∧
    lam (T (4 ^ m * h + (4 ^ m - 1) / 3)) = lam (3 * h + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h3 := three_val_alt (k + 1)
  have hq : (4 ^ (k + 1) - 1) / 3 = val (alt (k + 1)) := by omega
  have hx : 4 ^ (k + 1) * h + (4 ^ (k + 1) - 1) / 3 = val (alt (k + 1) ++ bitsL h) := by
    rw [val_append, val_bitsL, alt_length, hq, pow_mul]; norm_num; ring
  have hodd : val (alt (k + 1)) % 2 = 1 := by simp [alt, val_cons]
  have h4 : 4 ^ (k + 1) = 2 * 2 ^ (2 * k + 1) := by
    rw [pow_succ, pow_succ, pow_mul]; norm_num; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hq, h4, mul_assoc]; omega
  · rw [hx, lam_val, UK.stages_alt _ (by omega), show stages (bitsL h) = pseq h from rfl, conjP_addL _ _ (pw_single _) (pseq_antitone h),
      conjP_single]
    rfl
  · have hT : T (4 ^ (k + 1) * h + (4 ^ (k + 1) - 1) / 3) = 2 ^ (2 * k + 1) * (3 * h + 1) := by
      have hne : ¬ (4 ^ (k + 1) * h + (4 ^ (k + 1) - 1) / 3) % 2 = 0 := by
        rw [hq, h4, mul_assoc]; omega
      unfold T
      simp only [hne, ↓reduceIte]
      rw [hq]
      have : 3 * (4 ^ (k + 1) * h + val (alt (k + 1))) + 1 = 2 * (2 ^ (2 * k + 1) * (3 * h + 1)) := by
        rw [← mul_assoc, ← h4]; nlinarith
      rw [this]; omega
    rw [hT, lam_two_pow_mul]

theorem UK.elimStep_pair (t : ℕ) (Z : List Bool) :
    elimStep (true :: (alt t ++ true :: false :: Z)) = (true :: (elimStep Z).1, (elimStep Z).2 + t + 1) := by
  cases t with
  | zero => simp only [alt, List.nil_append]; rw [elimStep_tt, elimStep_tf]
  | succ k =>
    simp only [alt, List.cons_append]
    rw [elimStep_tt, elimStep_tf, elimStep_alt, elimStep_tf]; simp; omega

/-- K-4: **the lemma on quotients of pairs**. (iii) is in the form "the parts are one 2 and otherwise 1s" (only this is used downstream). -/
theorem pair_quot (a b g : ℕ) (ha : Odd a) (hb : Odd b) (hg : Even g) (hg2 : 2 ≤ g) :
    ((2 ^ a - 1) + 2 ^ (a + g) * (2 ^ b - 1)) % 3 = 0 ∧
    (∃ n, lam (((2 ^ a - 1) + 2 ^ (a + g) * (2 ^ b - 1)) / 3) = {2} + Multiset.replicate n 1) ∧
    (a ≤ g → lam ((2 ^ a - 1) + 2 ^ (a + g) * (2 ^ b - 1)) = {a, b}) := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨r, rfl⟩ := hb
  obtain ⟨t, rfl⟩ : ∃ t, g = 2 * t + 2 := by
    obtain ⟨g', hg'⟩ := hg; exact ⟨g' - 1, by omega⟩
  have hA := three_val_alt s
  have hB := three_val_alt t
  have hC := three_val_alt r
  have e1 : 2 ^ (2 * s + 1) - 1 = 6 * val (alt s) + 1 := by
    rw [pow_succ, pow_mul]; norm_num; omega
  have e3 : 2 ^ (2 * r + 1) - 1 = 6 * val (alt r) + 1 := by
    rw [pow_succ, pow_mul]; norm_num; omega
  have e2 : 2 ^ (2 * s + 1 + (2 * t + 2)) = 8 * (3 * val (alt s) + 1) * (3 * val (alt t) + 1) := by
    rw [hA, hB, show 2 * s + 1 + (2 * t + 2) = 2 * s + 2 * t + 3 by ring, pow_add, pow_add, pow_mul,
      pow_mul]; norm_num; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, e3]; ring_nf; omega
  · set w : List Bool := alt s ++ true :: (alt t ++ true :: false :: false :: alt r) with hw
    have hv : 3 * val w = (2 ^ (2 * s + 1) - 1) + 2 ^ (2 * s + 1 + (2 * t + 2)) * (2 ^ (2 * r + 1) - 1) := by
      rw [e1, e2, e3, hw, val_append, alt_length, val_cons, val_append, alt_length]
      simp only [val_cons, ite_true, Bool.false_eq_true, ite_false]
      rw [pow_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, ← hA, ← hB]; ring
    have he : elimStep w = ([true, false], s + t + r + 1) := by
      rw [hw, elimStep_alt, UK.elimStep_pair, elimStep_false]
      have := elimStep_alt r []
      simp only [List.append_nil] at this
      rw [this]; simp [elimStep]; omega
    have hs : stages w = addL [s + t + r] [1, 1] := by
      rw [stages_cons_of _ (by simp [hw]), he, stages_cons_of _ (by simp)]
      simp [elimStep, stages_nil_of, addL]
    refine ⟨s + t + r, ?_⟩
    rw [← hv, Nat.mul_div_cancel_left _ (by norm_num), lam_val, hs,
      conjP_addL _ _ (pw_single _) (by decide), conjP_single, add_comm]
    congr 1
  · intro hag
    have hG : (bitsL (2 ^ (2 * s + 1) - 1)).length + (bitsL (2 ^ (2 * s + 1) - 1)).count true ≤
        2 * s + 1 + (2 * t + 2) := by
      rw [bitsL_mersenne, List.length_replicate, List.count_replicate_self]; omega
    rw [lam_sep _ _ _ hG, lam_mersenne _ (by omega), lam_mersenne _ (by omega)]
    rfl

end Collatz.Buchi.R3.H3
