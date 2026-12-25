-- Namespace: Collatz.Buchi.R3.Half.
import CollatzProof.Buchi.R3.F34.Order
import CollatzProof.Buchi.R3.F34.Sanity
import CollatzProof.Buchi.R3.C.Main
import CollatzProof.Buchi.R3.Sanity2.SH5Check
import CollatzProof.Buchi.R3.Sanity2.SH3Check

/-!
# Theorems whose statements remain true when the map `T` is replaced by `⌊n/2⌋`

Each statement is rewritten as `*_for f` with the map `f` as a parameter; `*_stmt ↔ *_for T` is checked by `Iff.rfl`,
and `*_for` is proved at `f = ⌊n/2⌋` (`F34.Sanity.half`, or `(· / 2)`).

* The seven statements on `R_T`: `orderRecLow`, `orderRecTop`, `orderWF`, `orderK`, `orderK0`, `orderExists`,
  `orderExistsAll`. Most-significant-digit alignment comes from the general lemma `recTop_of_low`, which transfers the proof of `F34.orderRecTop`
  to a form with `R` as an argument (the parts specific to `R_T` are made into hypotheses).
* `lem27b` and `lem27c`.
* The two upper bounds of `H5`: `optB` and `noteFracUpper` (with `⌊n/2⌋` and `<` there is no seed of failure: `SH5.FCountF_half_zero`).
* The implication `r6bar_of_r6g` of `H3`: at `⌊n/2⌋` its antecedent is false (`SH3.not_gGen_half`), so it is vacuously true.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Half.Holds

open Collatz.Buchi Collatz.Buchi.R3 Collatz.Buchi.R3.F34

/-! ## The statements on `R_T` with the map as an argument -/

def RTf (f : ℕ → ℕ) : ℕ → ℕ → Prop := fun y x => 2 < x ∧ y = f x

def RKf (f : ℕ → ℕ) (K : ℕ) : ℕ → ℕ → Prop :=
  fun y x => ∃ j, 1 ≤ j ∧ j ≤ K ∧ (∀ i, i < j → 2 < f^[i] x) ∧ y = f^[j] x

def RK0f (f : ℕ → ℕ) (K : ℕ) : ℕ → ℕ → Prop :=
  fun y x => ∃ j, 1 ≤ j ∧ j ≤ K ∧ 2 < x ∧ y = f^[j] x

def ConjF (f : ℕ → ℕ) : Prop := ∀ n, 1 ≤ n → ∃ j, f^[j] n = 1

def orderRecLow_for (f : ℕ → ℕ) : Prop :=
  ∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ), RelRecognizedBy k (RTf f) N

def orderRecTop_for (f : ℕ → ℕ) : Prop :=
  ∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (A : DFA (Option ℕ × Option ℕ) σ),
    TopShort.RelRecognizedTop k (RTf f) A

def orderWF_for (f : ℕ → ℕ) : Prop := WellFounded (RTf f) ↔ ConjF f

def orderK_for (f : ℕ → ℕ) : Prop :=
  ∀ K, 1 ≤ K → (∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ),
      RelRecognizedBy k (RKf f K) N) ∧ (WellFounded (RKf f K) ↔ ConjF f)

def orderK0_for (f : ℕ → ℕ) : Prop :=
  ∀ K, 1 ≤ K → (∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ),
      RelRecognizedBy k (RK0f f K) N) ∧ (WellFounded (RK0f f K) ↔ ConjF f)

def orderExists_for (f : ℕ → ℕ) : Prop :=
  (∃ k, 2 ≤ k ∧ ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop),
      RelRecognizedBy k R N ∧ WellFounded R ∧ ∀ n, 2 < n → R (f n) n) ↔ ConjF f

def orderExistsAll_for (f : ℕ → ℕ) : Prop :=
  (∀ k, 2 ≤ k → ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop),
      RelRecognizedBy k R N ∧ WellFounded R ∧ ∀ n, 2 < n → R (f n) n) ↔ ConjF f

/-- At `f = T`, the statements with the map as an argument agree with the statements by definition. -/
example : orderRecLow_stmt ↔ orderRecLow_for T := Iff.rfl
example : orderRecTop_stmt ↔ orderRecTop_for T := Iff.rfl
example : orderWF_stmt ↔ orderWF_for T := Iff.rfl
example : orderK_stmt ↔ orderK_for T := Iff.rfl
example : orderK0_stmt ↔ orderK0_for T := Iff.rfl
example : orderExists_stmt ↔ orderExists_for T := Iff.rfl
example : orderExistsAll_stmt ↔ orderExistsAll_for T := Iff.rfl

/-! ## The statements on `R_T` at `⌊n/2⌋` -/

open Collatz.Buchi.R3.F34.Sanity (half half_iter half_iter_le half_iter_lt)

/-- `y = ⌊x / 2^j⌋` is recognized with least-significant-digit alignment in every base `k ≥ 2` (a finite union over `2^j y + r = x`, `r < 2^j`). -/
lemma rec_half_iter {k : ℕ} (hk : 2 ≤ k) (j : ℕ) : l4_Rec k (fun y x => y = half^[j] x) := by
  have h := l4_rec_bigor (k := k) (fun r y x => 2 ^ j * y + r = 1 * x + 0) (2 ^ j)
    (fun r _ => l4_rec_lin hk (2 ^ j) 1 r 0)
  refine l4_rec_congr (fun y x => ?_) h
  rw [half_iter]
  have hp : 0 < 2 ^ j := Nat.two_pow_pos j
  constructor
  · rintro ⟨r, hr, e⟩
    rw [one_mul, add_zero] at e
    subst e
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]
  · intro e
    refine ⟨x % 2 ^ j, Nat.mod_lt _ hp, ?_⟩
    rw [one_mul, add_zero, e]
    exact Nat.div_add_mod x (2 ^ j)

theorem orderRecLow_half : orderRecLow_for half := by
  intro k hk
  have h := l4_rec_and (l4_rec_xpred hk (fun x => 2 < x) 3 (fun x hx => by omega))
    (rec_half_iter hk 1)
  exact l4_rec_congr (fun y x => by simp [RTf]) h

lemma conj_half : ConjF half := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · obtain ⟨j, hj⟩ := ih (n / 2) (by omega) (by omega)
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

lemma wf_of_lt {R : ℕ → ℕ → Prop} (h : ∀ y x, R y x → y < x) : WellFounded R :=
  Subrelation.wf (fun {y x} hyx => h y x hyx) wellFounded_lt

theorem orderWF_half : orderWF_for half :=
  iff_of_true (wf_of_lt fun y x h => by
    obtain ⟨hx, rfl⟩ := h
    show x / 2 < x
    omega) conj_half

lemma gt_two_of_big (j x : ℕ) (hx : 3 * 2 ^ j ≤ x) : ∀ i, i < j → 2 < half^[i] x := by
  intro i hi
  rw [half_iter]
  have h2 : 3 * 2 ^ j = 3 * 2 ^ (j - i) * 2 ^ i := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi.le]
  have h3 : 3 * 2 ^ (j - i) ≤ x / 2 ^ i :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).mpr (h2 ▸ hx)
  have h4 : 2 ≤ 2 ^ (j - i) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (j - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma rec_RKf_half {k : ℕ} (hk : 2 ≤ k) (K : ℕ) : l4_Rec k (RKf half K) := by
  have h := l4_rec_bigor (k := k)
    (fun j y x => (1 ≤ j ∧ ∀ i, i < j → 2 < half^[i] x) ∧ y = half^[j] x) (K + 1) (fun j _ => by
      refine l4_rec_and ?_ (rec_half_iter hk j)
      by_cases hj : 1 ≤ j
      · exact l4_rec_xpred hk (fun x => 1 ≤ j ∧ ∀ i, i < j → 2 < half^[i] x) (3 * 2 ^ j)
          (fun x hx => ⟨hj, gt_two_of_big j x hx⟩)
      · exact l4_rec_congr (fun y x => by simp [hj]) (l4_rec_false k))
  refine l4_rec_congr (fun y x => ?_) h
  constructor
  · rintro ⟨j, hj, ⟨h1, h2⟩, h3⟩
    exact ⟨j, h1, by omega, h2, h3⟩
  · rintro ⟨j, h1, hjK, h2, h3⟩
    exact ⟨j, by omega, ⟨h1, h2⟩, h3⟩

lemma rec_RK0f_half {k : ℕ} (hk : 2 ≤ k) (K : ℕ) : l4_Rec k (RK0f half K) := by
  have h := l4_rec_bigor (k := k)
    (fun j y x => (1 ≤ j ∧ 2 < x) ∧ y = half^[j] x) (K + 1) (fun j _ => by
      refine l4_rec_and ?_ (rec_half_iter hk j)
      by_cases hj : 1 ≤ j
      · exact l4_rec_xpred hk (fun x => 1 ≤ j ∧ 2 < x) 3 (fun x hx => ⟨hj, by omega⟩)
      · exact l4_rec_congr (fun y x => by simp [hj]) (l4_rec_false k))
  refine l4_rec_congr (fun y x => ?_) h
  constructor
  · rintro ⟨j, hj, ⟨h1, h2⟩, h3⟩
    exact ⟨j, h1, by omega, h2, h3⟩
  · rintro ⟨j, h1, hjK, h2, h3⟩
    exact ⟨j, by omega, ⟨h1, h2⟩, h3⟩

theorem orderK_half : orderK_for half := by
  intro K _
  refine ⟨fun k hk => rec_RKf_half hk K, iff_of_true (wf_of_lt fun y x h => ?_) conj_half⟩
  obtain ⟨j, hj1, -, hgt, rfl⟩ := h
  have hx : 2 < x := by simpa using hgt 0 (by omega)
  exact half_iter_lt hj1 (by omega)

theorem orderK0_half : orderK0_for half := by
  intro K _
  refine ⟨fun k hk => rec_RK0f_half hk K, iff_of_true (wf_of_lt fun y x h => ?_) conj_half⟩
  obtain ⟨j, hj1, -, hx, rfl⟩ := h
  exact half_iter_lt hj1 (by omega)

theorem orderExists_half : orderExists_for half :=
  iff_of_true ⟨2, le_rfl, Fin 2, inferInstance, ltDFA, (· < ·), lt_relRecognized le_rfl,
    wellFounded_lt, fun n hn => show n / 2 < n by omega⟩ conj_half

theorem orderExistsAll_half : orderExistsAll_for half :=
  iff_of_true (fun k hk => ⟨Fin 2, inferInstance, ltDFA, (· < ·), lt_relRecognized hk,
    wellFounded_lt, fun n hn => show n / 2 < n by omega⟩) conj_half

/-! ### Most-significant-digit alignment: transfer the proof of `F34.orderRecTop` to a form with the relation as an argument

The proof of `F34.orderRecTop` uses only three things about `R_T`: (1) recognition with least-significant-digit alignment, (2) recognition with
least-significant-digit alignment of the relation `R10` for one blank on the left track only (`R10 (k y) x ↔ R y x`) and of the relation `R01` for one
blank on the right track only (`R01 y (k x) ↔ R y x`), and (3) if `R y x`, the numbers of digits differ by at most 1. These are made into hypotheses. -/

theorem recTop_of_low {k : ℕ} (hk : 2 ≤ k) {R R10 R01 : ℕ → ℕ → Prop}
    (h0 : l4_Rec k R) (h10 : l4_Rec k R10) (h01 : l4_Rec k R01)
    (e10 : ∀ y x, R10 (k * y) x ↔ R y x) (e01 : ∀ y x, R01 y (k * x) ↔ R y x)
    (hlen : ∀ y x, R y x → (Nat.digits k y).length ≤ (Nat.digits k x).length + 1 ∧
      (Nat.digits k x).length ≤ (Nat.digits k y).length + 1) :
    ∃ (σ : Type) (_ : Fintype σ) (A : DFA (Option ℕ × Option ℕ) σ),
      TopShort.RelRecognizedTop k R A := by
  obtain ⟨σ₁, h₁, N₁, hN₁⟩ := h0
  obtain ⟨σ₂, h₂, N₂, hN₂⟩ := h10
  obtain ⟨σ₃, h₃, N₃, hN₃⟩ := h01
  have hreg : (l4_topLow N₁ N₂ N₃).accepts.reverse.IsRegular :=
    Language.IsRegular.reverse ⟨_, inferInstance, l4_topLow N₁ N₂ N₃, rfl⟩
  obtain ⟨σ, hσ, A, hA⟩ := hreg
  refine ⟨σ, hσ, A, fun y x => ?_⟩
  rw [hA]
  show (TopShort.encTop k y x).reverse ∈ (l4_topLow N₁ N₂ N₃).accepts ↔ R y x
  rw [DFA.mem_accepts]
  unfold DFA.eval
  rw [l4_topLow_evalFrom, l4_rev_fst, l4_rev_snd, l4_rev_blank0 hk]
  set Ly := (Nat.digits k y).length
  set Lx := (Nat.digits k x).length
  set dy := max Ly Lx - Ly with hdy
  set dx := max Ly Lx - Lx with hdx
  have e1 := hN₁ (k ^ dy * y) (k ^ dx * x)
  have e2 := hN₂ (k ^ dy * y) (k ^ dx * x)
  have e3 := hN₃ (k ^ dy * y) (k ^ dx * x)
  rw [DFA.mem_accepts] at e1 e2 e3
  unfold DFA.eval at e1 e2 e3
  simp only [l4_topLow, Set.mem_setOf_eq, List.foldl_append, l4_bump_some, e1, e2, e3,
    Prod.mk.injEq, Fin.ext_iff, l4_bump_none, Fin.val_zero, Fin.val_one, zero_add]
  have hd : dy = 0 ∨ dx = 0 := by omega
  constructor
  · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩)
    · have h1 : dy = 0 := by omega
      have h2 : dx = 0 := by omega
      rw [h1, h2] at h; simpa using h
    · have h1 : dy = 1 := by omega
      have h2 : dx = 0 := by omega
      rw [h1, h2, pow_one, pow_zero, one_mul] at h
      exact (e10 y x).mp h
    · have h1 : dy = 0 := by omega
      have h2 : dx = 1 := by omega
      rw [h1, h2, pow_one, pow_zero, one_mul] at h
      exact (e01 y x).mp h
  · intro h
    have hl := hlen y x h
    have hdy1 : dy ≤ 1 := by omega
    have hdx1 : dx ≤ 1 := by omega
    rcases hd with h0 | h0
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdx1 with h1 | h1
      · left
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [h0, h1]; simpa using h
      · right; right
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [h0, h1, pow_one, pow_zero, one_mul]
        exact (e01 y x).mpr h
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdy1 with h1 | h1
      · left
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [h0, h1]; simpa using h
      · right; left
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [h0, h1, pow_one, pow_zero, one_mul]
        exact (e10 y x).mpr h

/-- The general lemma also applies to `R_T` (rederiving `F34.orderRecTop` by another route: a check that the general lemma was transferred correctly). -/
example : orderRecTop_stmt := fun k hk =>
  recTop_of_low hk (orderRecLow k hk) (l4_rec_R10 hk) (l4_rec_R01 hk) (l4_R10_iff hk) (l4_R01_iff hk)
    (fun _ _ h => l4_len_RT hk h)

lemma RTf_half_iff (y x : ℕ) : RTf half y x ↔ 2 < x ∧ (2 * y = x ∨ 2 * y + 1 = x) := by
  show (2 < x ∧ y = x / 2) ↔ _
  omega

/-- The case of one blank on the left track only (`Y = k y`). -/
def R10h (k Y X : ℕ) : Prop := 2 < X ∧ (2 * Y + 0 = k * X + 0 ∨ 2 * Y + k = k * X + 0)

/-- The case of one blank on the right track only (`X = k x`). Since `⌊x/2⌋ ≤ x` it does not actually occur, but the correct relation is given. -/
def R01h (k Y X : ℕ) : Prop := 3 * k ≤ X ∧ (k * 2 * Y + 0 = 1 * X + 0 ∨ k * 2 * Y + k = 1 * X + 0)

lemma R10h_iff {k : ℕ} (hk : 2 ≤ k) (y x : ℕ) : R10h k (k * y) x ↔ RTf half y x := by
  have hk0 : 0 < k := by omega
  rw [RTf_half_iff]
  unfold R10h
  have e1 : 2 * (k * y) + 0 = k * x + 0 ↔ 2 * y = x := by
    rw [add_zero, add_zero, show 2 * (k * y) = k * (2 * y) by ring]
    exact Nat.mul_left_cancel_iff hk0
  have e2 : 2 * (k * y) + k = k * x + 0 ↔ 2 * y + 1 = x := by
    rw [add_zero, show 2 * (k * y) + k = k * (2 * y + 1) by ring]
    exact Nat.mul_left_cancel_iff hk0
  rw [e1, e2]

lemma R01h_iff {k : ℕ} (hk : 2 ≤ k) (y x : ℕ) : R01h k y (k * x) ↔ RTf half y x := by
  have hk0 : 0 < k := by omega
  rw [RTf_half_iff]
  unfold R01h
  have e0 : 3 * k ≤ k * x ↔ 2 < x := by
    rw [show 3 * k = k * 3 by ring]
    exact (Nat.mul_le_mul_left_iff hk0).trans (by omega)
  have e1 : k * 2 * y + 0 = 1 * (k * x) + 0 ↔ 2 * y = x := by
    rw [add_zero, add_zero, one_mul, mul_assoc]
    exact Nat.mul_left_cancel_iff hk0
  have e2 : k * 2 * y + k = 1 * (k * x) + 0 ↔ 2 * y + 1 = x := by
    rw [add_zero, one_mul, show k * 2 * y + k = k * (2 * y + 1) by ring]
    exact Nat.mul_left_cancel_iff hk0
  rw [e0, e1, e2]

lemma rec_R10h {k : ℕ} (hk : 2 ≤ k) : l4_Rec k (R10h k) :=
  l4_rec_and (l4_rec_xpred hk (fun X => 2 < X) 3 (fun X hX => by omega))
    (l4_rec_or (l4_rec_lin hk 2 k 0 0) (l4_rec_lin hk 2 k k 0))

lemma rec_R01h {k : ℕ} (hk : 2 ≤ k) : l4_Rec k (R01h k) :=
  l4_rec_and (l4_rec_xpred hk (fun X => 3 * k ≤ X) (3 * k) (fun _ hX => hX))
    (l4_rec_or (l4_rec_lin hk (k * 2) 1 0 0) (l4_rec_lin hk (k * 2) 1 k 0))

lemma len_RTf_half {k : ℕ} (hk : 2 ≤ k) {y x : ℕ} (h : RTf half y x) :
    (Nat.digits k y).length ≤ (Nat.digits k x).length + 1 ∧
      (Nat.digits k x).length ≤ (Nat.digits k y).length + 1 := by
  obtain ⟨hx, rfl⟩ := h
  show (Nat.digits k (x / 2)).length ≤ (Nat.digits k x).length + 1 ∧
    (Nat.digits k x).length ≤ (Nat.digits k (x / 2)).length + 1
  have hy0 : x / 2 ≠ 0 := by omega
  constructor
  · have := Nat.le_length_digits_le k (x / 2) x (Nat.div_le_self _ _)
    omega
  · have hle : x ≤ (k - 1) + k * (x / 2) := by
      have : 2 * (x / 2) ≤ k * (x / 2) := Nat.mul_le_mul_right _ hk
      omega
    have h1 := Nat.le_length_digits_le k x ((k - 1) + k * (x / 2)) hle
    rw [Nat.digits_add k (by omega) (k - 1) (x / 2) (by omega) (Or.inr hy0)] at h1
    simpa using h1

theorem orderRecTop_half : orderRecTop_for half := fun k hk =>
  recTop_of_low hk (orderRecLow_half k hk) (rec_R10h hk) (rec_R01h hk) (R10h_iff hk) (R01h_iff hk)
    (fun _ _ h => len_RTf_half hk h)

/-! ## `lem27b` and `lem27c` -/

def lem27b_for (f : ℕ → ℕ) : Prop := ∀ n : ℕ, f n ≤ 2 * n

def lem27c_for (f : ℕ → ℕ) : Prop :=
  (∀ z : ℕ, z ≤ 2 → ∀ i, f^[i] z ≤ 2) ∧ (∀ z i : ℕ, 2 < f^[i] z → ∀ m, m ≤ i → 2 < f^[m] z)

example : C.lem27b_stmt ↔ lem27b_for T := Iff.rfl
example : C.lem27c_stmt ↔ lem27c_for T := Iff.rfl

theorem lem27b_half : lem27b_for half := fun n => show n / 2 ≤ 2 * n by omega

theorem lem27c_half : lem27c_for half := by
  refine ⟨fun z hz i => (half_iter_le i z).trans hz, fun z i h m hm => ?_⟩
  have e : half^[i] z = half^[i - m] (half^[m] z) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]
  rw [e] at h
  exact lt_of_lt_of_le h (half_iter_le _ _)

/-! ## The two upper bounds of `H5` (`SH5.FCountF` is the form of `H5.FCount` with the map as an argument, checked against `cnt` in `SH5Check`) -/

open Collatz.Buchi.R3.H5 in
def optB_for (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k → ∀ B n : ℕ, 200 ≤ n →
    Sanity2.SH5.FCountF f k B (· < ·) n ≤ 5 * ((k / 2) ^ n + 1) * n.choose (kn n)

open Collatz.Buchi.R3.H5 in
def noteFracUpper_for (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k → ∃ C : ℝ, ∀ B n : ℕ, 200 ≤ n →
    (Sanity2.SH5.FCountF f k B (· < ·) n : ℝ) ≤
      (2 : ℝ) ^ (-(1 - hEnt) * n + C) * ((k : ℝ) ^ n - (k : ℝ) ^ (n - 1))

example : H5.optB_stmt ↔ optB_for T := Iff.rfl
example : H5.noteFracUpper_stmt ↔ noteFracUpper_for T := Iff.rfl

theorem optB_half : optB_for (· / 2) := by
  intro k hk _ B n hn
  rw [Sanity2.SH5.FCountF_half_zero k B n (by omega) (by omega)]
  exact Nat.zero_le _

theorem noteFracUpper_half : noteFracUpper_for (· / 2) := by
  intro k hk _
  refine ⟨0, fun B n hn => ?_⟩
  rw [Sanity2.SH5.FCountF_half_zero k B n (by omega) (by omega), Nat.cast_zero]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hpow : (k : ℝ) ^ (n - 1) ≤ (k : ℝ) ^ n := pow_le_pow_right₀ hk1 (by omega)
  exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)

/-! ## The implication `r6bar_of_r6g` of `H3` (vacuously true at `⌊n/2⌋`) -/

universe u v

def r6bar_of_r6g_for (f : ℕ → ℕ) : Prop := H3.SH3.gGen f → H3.SH3.barGen.{u, v} f

example : H3.r6bar_of_r6g_stmt.{u, v} ↔ r6bar_of_r6g_for.{u, v} T := Iff.rfl

theorem r6bar_of_r6g_half : r6bar_of_r6g_for.{u, v} (· / 2) :=
  fun h => absurd h H3.SH3.not_gGen_half

end Collatz.Buchi.R3.Half.Holds
