/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_B4b`: the two-stage machine (joining stage 1 and stage 2 of LEXMAX 4 in the written proof).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UB4b`.
Uses the upstream module `U_B4a` (`pad_of_val`, `carry_run`).

* The machine `UB4b.tsDFA`: the stage-1 state `⟨i, (a, b)⟩` (`i < m`) means "a prefix of length `i` has been read, and the values of its two tracks are `a` and
  `b`". On the next letter `p`, move to `a + 2^i (p.1 % 2)` and `b + 2^i (p.2 % 2)` (on digit words `p.1 % 2 = p.1`). When `i + 1 = m`, move to the stage-2
  state `(idx r s, thr r s)` (`thr` is stored truncated to `[-W, W]`, but by `ht` the truncation has no effect). Stage 2 keeps the index, and
  the threshold follows the transitions of `carryDFA (cA j) (cB j) W`. Acceptance is `R a b` in stage 1 and `0 < t` in stage 2.
* `twoStage_val`: if the digit word `w` is shorter than `m` letters, the machine stays in stage 1 (acceptance is `R (val₁ w) (val₂ w)` itself). If it has at
  least `m` letters, split `w = u ++ v` (`u` the first `m` letters); the state after `u` is `(idx r s, thr r s)` (`r = val₁ u`, `s = val₂ u`), `carry_run`
  applies to `v`, and `val₁ w = r + 2^m val₁ v` together with `hR` conclude. Instead of the stage-1 acceptance `0 < thr a b`, `R a b` is placed directly (a
  machine of the same type, which avoids using `y = x = 0` in `hR`).
* `card_TwoStageState`: `Fintype.card_sum`, `card_sigma`, `card_prod` and `Int.card_fintype_Icc_of_le`.
* `OClass_of_val`: just puts `pad_of_val` into the definition of `OClass`.
-/
import CollatzProof.Buchi.R3.LexMax.U_B4a

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UB4b

/-- Truncation (without halving): `max (-W) (min W z)`. -/
def clampI (W : ℕ) (z : ℤ) : Set.Icc (-(W : ℤ)) W :=
  ⟨max (-(W : ℤ)) (min (W : ℤ) z), by constructor <;> omega⟩

lemma clampI_val (W : ℕ) (z : ℤ) (h1 : -(W : ℤ) ≤ z) (h2 : z ≤ W) : ((clampI W z : Set.Icc (-(W : ℤ)) W) : ℤ) = z := by
  show max (-(W : ℤ)) (min (W : ℤ) z) = z
  omega

/-- Adding the next digit to the value of a prefix stays below `2^(i+1)`. -/
lemma digit_lt {i a : ℕ} (ha : a < 2 ^ i) (d : ℕ) : a + 2 ^ i * (d % 2) < 2 ^ (i + 1) := by
  have hd : d % 2 ≤ 1 := by omega
  have : 2 ^ i * (d % 2) ≤ 2 ^ i := by
    calc 2 ^ i * (d % 2) ≤ 2 ^ i * 1 := Nat.mul_le_mul_left _ hd
      _ = 2 ^ i := by ring
  rw [pow_succ]
  omega

/-- The transitions of the two-stage machine. -/
def tsStep (m W : ℕ) (ι : Type) (idx : ℕ → ℕ → ι) (cA cB : ι → ℕ) (thr : ℕ → ℕ → ℤ) :
    TwoStageState m W ι → ℕ × ℕ → TwoStageState m W ι
  | Sum.inl ⟨i, (a, b)⟩, p =>
    if h : (i : ℕ) + 1 < m then
      Sum.inl ⟨⟨(i : ℕ) + 1, h⟩, (⟨(a : ℕ) + 2 ^ (i : ℕ) * (p.1 % 2), digit_lt a.2 p.1⟩,
        ⟨(b : ℕ) + 2 ^ (i : ℕ) * (p.2 % 2), digit_lt b.2 p.2⟩)⟩
    else
      Sum.inr (idx ((a : ℕ) + 2 ^ (i : ℕ) * (p.1 % 2)) ((b : ℕ) + 2 ^ (i : ℕ) * (p.2 % 2)),
        clampI W (thr ((a : ℕ) + 2 ^ (i : ℕ) * (p.1 % 2)) ((b : ℕ) + 2 ^ (i : ℕ) * (p.2 % 2))))
  | Sum.inr (j, t), p => Sum.inr (j, (carryDFA (cA j) (cB j) W).step t p)

/-- The acceptance predicate: `R a b` in stage 1, `0 < t` in stage 2. -/
def tsAcc (m W : ℕ) (ι : Type) (R : ℕ → ℕ → Prop) : TwoStageState m W ι → Prop
  | Sum.inl ⟨_, (a, b)⟩ => R a b
  | Sum.inr (_, t) => 0 < (t : ℤ)

/-- The two-stage machine. -/
def tsDFA (m W : ℕ) (hm : 1 ≤ m) (ι : Type) (idx : ℕ → ℕ → ι) (cA cB : ι → ℕ)
    (thr : ℕ → ℕ → ℤ) (R : ℕ → ℕ → Prop) : DFA (ℕ × ℕ) (TwoStageState m W ι) where
  step := tsStep m W ι idx cA cB thr
  start := Sum.inl ⟨⟨0, hm⟩, (⟨0, by simp⟩, ⟨0, by simp⟩)⟩
  accept := {q | tsAcc m W ι R q}

/-- The value of a concatenation (track 1): the later word is multiplied by `2^(length of the earlier one)`. -/
lemma val1_append (u v : List (ℕ × ℕ)) : val1 (u ++ v) = val1 u + 2 ^ u.length * val1 v := by
  simp [val1, Nat.ofDigits_append]

/-- The value of a concatenation (track 2): the later word is multiplied by `2^(length of the earlier one)`. -/
lemma val2_append (u v : List (ℕ × ℕ)) : val2 (u ++ v) = val2 u + 2 ^ u.length * val2 v := by
  simp [val2, Nat.ofDigits_append]

lemma val1_lt (u : List (ℕ × ℕ)) (hu : BitWord u) : val1 u < 2 ^ u.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := u.map Prod.fst) (by norm_num) (by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
    exact (hu q hq).1)
  simpa [val1] using this

lemma val2_lt (u : List (ℕ × ℕ)) (hu : BitWord u) : val2 u < 2 ^ u.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := u.map Prod.snd) (by norm_num) (by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
    exact (hu q hq).2)
  simpa [val2] using this

lemma val1_singleton (p : ℕ × ℕ) : val1 [p] = p.1 := by simp [val1]

lemma val2_singleton (p : ℕ × ℕ) : val2 [p] = p.2 := by simp [val2]

/-- Stage 1: after reading a digit word shorter than `m` letters, the state holds the length of the prefix and the pair of values. -/
lemma eval_stage1 (m W : ℕ) (hm : 1 ≤ m) (ι : Type) (idx : ℕ → ℕ → ι) (cA cB : ι → ℕ)
    (thr : ℕ → ℕ → ℤ) (R : ℕ → ℕ → Prop) (u : List (ℕ × ℕ)) (hu : BitWord u)
    (hlen : u.length < m) :
    ∃ (i : Fin m) (a b : Fin (2 ^ (i : ℕ))),
      (tsDFA m W hm ι idx cA cB thr R).evalFrom (tsDFA m W hm ι idx cA cB thr R).start u =
        Sum.inl ⟨i, (a, b)⟩ ∧ (i : ℕ) = u.length ∧ (a : ℕ) = val1 u ∧ (b : ℕ) = val2 u := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨⟨0, hm⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, rfl, rfl, by simp [val1], by simp [val2]⟩
  | append_singleton u p ih =>
    have hu' : BitWord u := fun q hq => hu q (List.mem_append_left _ hq)
    have hp : p.1 < 2 ∧ p.2 < 2 := hu p (List.mem_append_right _ (List.mem_singleton_self p))
    have hl : (u ++ [p]).length = u.length + 1 := by simp
    rw [hl] at hlen
    obtain ⟨i, a, b, he, hi, ha, hb⟩ := ih hu' (by omega)
    have h : (i : ℕ) + 1 < m := by omega
    refine ⟨⟨(i : ℕ) + 1, h⟩, ⟨(a : ℕ) + 2 ^ (i : ℕ) * (p.1 % 2), digit_lt a.2 p.1⟩,
      ⟨(b : ℕ) + 2 ^ (i : ℕ) * (p.2 % 2), digit_lt b.2 p.2⟩, ?_, ?_, ?_, ?_⟩
    · rw [DFA.evalFrom_append_singleton, he]
      show tsStep m W ι idx cA cB thr (Sum.inl ⟨i, (a, b)⟩) p = _
      simp only [tsStep, h, ↓reduceDIte]
    · simp [hi]
    · simp only [val1_append, val1_singleton, ← hi, ← ha]
      rw [Nat.mod_eq_of_lt hp.1]
    · simp only [val2_append, val2_singleton, ← hi, ← hb]
      rw [Nat.mod_eq_of_lt hp.2]

/-- From stage 1 to stage 2: after reading a digit word of exactly `m` letters, the state is `(idx r s, thr r s)`. -/
lemma eval_stage_m (m W : ℕ) (hm : 1 ≤ m) (ι : Type) (idx : ℕ → ℕ → ι) (cA cB : ι → ℕ)
    (thr : ℕ → ℕ → ℤ) (R : ℕ → ℕ → Prop) (u : List (ℕ × ℕ)) (hu : BitWord u)
    (hlen : u.length = m) :
    (tsDFA m W hm ι idx cA cB thr R).evalFrom (tsDFA m W hm ι idx cA cB thr R).start u =
      Sum.inr (idx (val1 u) (val2 u), clampI W (thr (val1 u) (val2 u))) := by
  induction u using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton u p _ =>
    have hu' : BitWord u := fun q hq => hu q (List.mem_append_left _ hq)
    have hp : p.1 < 2 ∧ p.2 < 2 := hu p (List.mem_append_right _ (List.mem_singleton_self p))
    have hl : (u ++ [p]).length = u.length + 1 := by simp
    rw [hl] at hlen
    obtain ⟨i, a, b, he, hi, ha, hb⟩ :=
      eval_stage1 m W hm ι idx cA cB thr R u hu' (by omega)
    have h : ¬ ((i : ℕ) + 1 < m) := by omega
    rw [DFA.evalFrom_append_singleton, he]
    show tsStep m W ι idx cA cB thr (Sum.inl ⟨i, (a, b)⟩) p = _
    have e1 : val1 (u ++ [p]) = (a : ℕ) + 2 ^ (i : ℕ) * (p.1 % 2) := by
      rw [val1_append, val1_singleton, ← hi, ← ha, Nat.mod_eq_of_lt hp.1]
    have e2 : val2 (u ++ [p]) = (b : ℕ) + 2 ^ (i : ℕ) * (p.2 % 2) := by
      rw [val2_append, val2_singleton, ← hi, ← hb, Nat.mod_eq_of_lt hp.2]
    rw [e1, e2]
    simp only [tsStep, h, ↓reduceDIte]

/-- Stage 2: the index is kept, and the threshold moves by the carry machine. -/
lemma eval_stage2 (m W : ℕ) (hm : 1 ≤ m) (ι : Type) (idx : ℕ → ℕ → ι) (cA cB : ι → ℕ)
    (thr : ℕ → ℕ → ℤ) (R : ℕ → ℕ → Prop) (j : ι) (t : Set.Icc (-(W : ℤ)) W) (v : List (ℕ × ℕ)) :
    (tsDFA m W hm ι idx cA cB thr R).evalFrom (Sum.inr (j, t)) v =
      Sum.inr (j, (carryDFA (cA j) (cB j) W).evalFrom t v) := by
  induction v generalizing t with
  | nil => rfl
  | cons p v ih =>
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
    exact ih _

end UB4b

open UB4b in
theorem card_TwoStageState (m W : ℕ) (ι : Type) [Fintype ι] :
    Fintype.card (TwoStageState m W ι) = (∑ i ∈ Finset.range m, 4 ^ i) + Fintype.card ι * (2 * W + 1) := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod]
  congr 1
  · simp only [Fintype.card_prod, Fintype.card_fin]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← mul_pow]
    norm_num
  · congr 1
    have h := Int.card_fintype_Icc_of_le (a := -(W : ℤ)) (b := (W : ℤ)) (by omega)
    omega

/-- The construction of the two-stage machine (generic): if for each pair of classes `(r, s)` of the low `m` digits the relation on the remainder `(y, x)` is a
linear inequality `cA y - cB x < thr` with coefficients and threshold bounded by `W`, then there is a machine on `TwoStageState m W ι` recognizing by values. -/
theorem twoStage_val (m W : ℕ) (hm : 1 ≤ m) (ι : Type) [Fintype ι] (idx : ℕ → ℕ → ι)
    (cA cB : ι → ℕ) (thr : ℕ → ℕ → ℤ) (R : ℕ → ℕ → Prop)
    (hA : ∀ r s, r < 2 ^ m → s < 2 ^ m → cA (idx r s) ≤ W + 1)
    (hB : ∀ r s, r < 2 ^ m → s < 2 ^ m → cB (idx r s) ≤ W)
    (ht : ∀ r s, r < 2 ^ m → s < 2 ^ m → -(W : ℤ) ≤ thr r s ∧ thr r s ≤ W)
    (hR : ∀ r s y x, r < 2 ^ m → s < 2 ^ m →
      (R (r + 2 ^ m * y) (s + 2 ^ m * x) ↔
        (cA (idx r s) : ℤ) * (y : ℤ) - (cB (idx r s) : ℤ) * (x : ℤ) < thr r s)) :
    ∃ M : DFA (ℕ × ℕ) (TwoStageState m W ι), ValRecognizedBy R M := by
  refine ⟨UB4b.tsDFA m W hm ι idx cA cB thr R, ?_⟩
  intro w hw
  rw [DFA.mem_accepts]
  by_cases hlen : w.length < m
  · obtain ⟨i, a, b, he, -, ha, hb⟩ := UB4b.eval_stage1 m W hm ι idx cA cB thr R w hw hlen
    show (UB4b.tsDFA m W hm ι idx cA cB thr R).evalFrom (UB4b.tsDFA m W hm ι idx cA cB thr R).start w ∈
      (UB4b.tsDFA m W hm ι idx cA cB thr R).accept ↔ _
    rw [he]
    show R a b ↔ _
    rw [ha, hb]
  · rw [not_lt] at hlen
    obtain ⟨u, v, rfl, hul⟩ : ∃ u v : List (ℕ × ℕ), w = u ++ v ∧ u.length = m :=
      ⟨w.take m, w.drop m, (List.take_append_drop m w).symm, by simp [hlen]⟩
    have hu : BitWord u := fun q hq => hw q (List.mem_append_left _ hq)
    have hv : BitWord v := fun q hq => hw q (List.mem_append_right _ hq)
    have hr := UB4b.val1_lt u hu
    have hs := UB4b.val2_lt u hu
    rw [hul] at hr hs
    show (UB4b.tsDFA m W hm ι idx cA cB thr R).evalFrom (UB4b.tsDFA m W hm ι idx cA cB thr R).start
      (u ++ v) ∈ (UB4b.tsDFA m W hm ι idx cA cB thr R).accept ↔ _
    rw [DFA.evalFrom_of_append, UB4b.eval_stage_m m W hm ι idx cA cB thr R u hu hul,
      UB4b.eval_stage2]
    show (carryDFA (cA (idx (val1 u) (val2 u))) (cB (idx (val1 u) (val2 u))) W).evalFrom
        (UB4b.clampI W (thr (val1 u) (val2 u))) v ∈
      (carryDFA (cA (idx (val1 u) (val2 u))) (cB (idx (val1 u) (val2 u))) W).accept ↔ _
    rw [carry_run _ _ _ (hA _ _ hr hs) (hB _ _ hr hs) _ v hv,
      UB4b.clampI_val W _ (ht _ _ hr hs).1 (ht _ _ hr hs).2,
      UB4b.val1_append, UB4b.val2_append, hul]
    exact (hR _ _ _ _ hr hs).symm

/-- From a machine recognizing by values to the class $\mathcal O$ (together with transitivity and well-foundedness). -/
theorem OClass_of_val {τ : Type} [Fintype τ] (N : ℕ) (R : ℕ → ℕ → Prop) (M : DFA (ℕ × ℕ) τ)
    (hM : ValRecognizedBy R M) (hN : Fintype.card τ ≤ N) (htr : ∀ x y z, R x y → R y z → R x z)
    (hwf : WellFounded R) : OClass 2 N R :=
  ⟨τ, inferInstance, M, hN, pad_of_val R M hM, htr, hwf⟩

end Collatz.Buchi.R3.LexMax
