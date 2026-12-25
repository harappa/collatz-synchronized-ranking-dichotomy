import CollatzProof.Buchi.R3.F56.Statements

/-!
# `W1i` and `W1ii`

Proves `W1i` and `W1ii`.

Route of proof (common to both): in a walk of length `L ≥ N := 2^c`, the vertices `p 0, …, p N` are all `< 2^c`, so by pigeonhole
two are equal (`p i = p (i + ℓ)`, `1 ≤ ℓ ≤ N`). Cut that part out as a closed walk (`OutCycle`) and make the rest a walk of length `L - ℓ`
(`f56f_split`). The number of odd steps splits into the sum of the two. For `W1i`, `TypeT1` is a statement about all closed walks,
so the cut-out cycle is contracting; for `W1ii`, if the cut-out cycle were contracting it would contradict `hnc` (reflexive reachability).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi

/-- Write `oddCount` as a sum. -/
private lemma f56f_oddCount_sum (L : ℕ) (p : ℕ → ℕ) :
    oddCount L p = ∑ k ∈ Finset.range L, (if p k % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [Finset.card_filter]

/-- The vertices of a walk are all `< 2^c` (for length `≥ 1`). -/
private lemma f56f_lt {D : Set ℕ} {c L : ℕ} {p : ℕ → ℕ} (hw : OutWalk D c L p) (hL : 1 ≤ L)
    {k : ℕ} (hk : k ≤ L) : p k < 2 ^ c := by
  rcases Nat.lt_or_ge k L with h | h
  · exact (hw k h).1
  · have hkL : k = L := le_antisymm hk h
    have h1 := (hw (L - 1) (by omega)).2.1
    have : L - 1 + 1 = k := by omega
    rw [this] at h1
    exact h1

/-- Cutting out a cycle: a walk of length `L ≥ 2^c` splits into a closed walk (of length `1 ≤ ℓ ≤ 2^c`) and a walk of length `i + r = L - ℓ`,
and the numbers of odd steps add up. The vertices of the remaining walk are vertices of the original walk. -/
private lemma f56f_split {D : Set ℕ} {c L : ℕ} {p : ℕ → ℕ} (hw : OutWalk D c L p) (hL : 2 ^ c ≤ L) :
    ∃ i ℓ r : ℕ, L = i + ℓ + r ∧ 1 ≤ ℓ ∧ ℓ ≤ 2 ^ c ∧
      OutCycle D c ℓ (fun k => p (i + k)) ∧
      ∃ p' : ℕ → ℕ, OutWalk D c (i + r) p' ∧
        oddCount L p = oddCount (i + r) p' + oddCount ℓ (fun k => p (i + k)) ∧
        ∀ k, k ≤ i + r → ∃ m, m ≤ L ∧ p' k = p m := by
  have hN : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  -- Pigeonhole
  obtain ⟨x, hx, y, hy, hxy, hpxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (2 ^ c + 1))
      (t := Finset.range (2 ^ c)) (f := p) (by simp)
      (by
        intro a ha
        rw [Finset.mem_coe, Finset.mem_range] at ha ⊢
        exact f56f_lt hw (by omega) (by omega))
  rw [Finset.mem_range] at hx hy
  -- Order them as `i < j`
  obtain ⟨i, j, hij, hjN, hpij⟩ : ∃ i j, i < j ∧ j ≤ 2 ^ c ∧ p i = p j := by
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, by omega, hpxy⟩
    · exact ⟨y, x, h, by omega, hpxy.symm⟩
  refine ⟨i, j - i, L - j, by omega, by omega, by omega, ?_, ?_⟩
  · refine ⟨by omega, ?_, ?_⟩
    · show p (i + (j - i)) = p (i + 0)
      rw [show i + (j - i) = j by omega, Nat.add_zero]
      exact hpij.symm
    · intro k hk
      have := hw (i + k) (by omega)
      simpa [Nat.add_assoc] using this
  · set ℓ := j - i with hℓ
    set r := L - j with hr
    refine ⟨fun k => if k ≤ i then p k else p (k + ℓ), ?_, ?_, ?_⟩
    · intro k hk
      show OutEdge D c (if k ≤ i then p k else p (k + ℓ))
        (if k + 1 ≤ i then p (k + 1) else p (k + 1 + ℓ))
      by_cases hk1 : k + 1 ≤ i
      · rw [ite_eq_left (by omega), ite_eq_left hk1]
        exact hw k (by omega)
      · rw [ite_eq_right hk1]
        by_cases hk2 : k ≤ i
        · rw [ite_eq_left hk2]
          have hki : k = i := by omega
          subst hki
          have := hw (k + ℓ) (by omega)
          rw [show k + ℓ = j by omega] at this
          rw [hpij, show k + 1 + ℓ = j + 1 by omega]
          exact this
        · rw [ite_eq_right hk2, show k + 1 + ℓ = k + ℓ + 1 by omega]
          exact hw (k + ℓ) (by omega)
    · rw [f56f_oddCount_sum, f56f_oddCount_sum, f56f_oddCount_sum,
        show L = i + ℓ + r by omega, Finset.sum_range_add, Finset.sum_range_add,
        Finset.sum_range_add]
      have h1 : ∑ k ∈ Finset.range i,
          (if (if k ≤ i then p k else p (k + ℓ)) % 2 = 1 then 1 else 0) =
          ∑ k ∈ Finset.range i, (if p k % 2 = 1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ite_eq_left hk.le]
      have h2 : ∑ k ∈ Finset.range r,
          (if (if i + k ≤ i then p (i + k) else p (i + k + ℓ)) % 2 = 1 then 1 else 0) =
          ∑ k ∈ Finset.range r, (if p (i + ℓ + k) % 2 = 1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk0 : i + k ≤ i
        · have : k = 0 := by omega
          subst this
          rw [ite_eq_left hk0, Nat.add_zero, Nat.add_zero, show i + ℓ = j by omega, hpij]
        · rw [ite_eq_right hk0, show i + k + ℓ = i + ℓ + k by omega]
      rw [h1, h2]
      ring
    · intro k hk
      by_cases hki : k ≤ i
      · exact ⟨k, by omega, by simp [hki]⟩
      · exact ⟨k + ℓ, by omega, by simp [hki]⟩

/-- Bernoulli (natural-number form): `(a+1)·(a+1)^n ≤ (a+1)·a^n + n·(a+1)^n`. -/
private lemma f56f_bernoulli (a n : ℕ) :
    (a + 1) * (a + 1) ^ n ≤ (a + 1) * a ^ n + n * (a + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : a ^ n ≤ (a + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ a) n
    have e1 : (a + 1) ^ (n + 1) = (a + 1) ^ n * (a + 1) := pow_succ _ _
    have e2 : a ^ (n + 1) = a ^ n * a := pow_succ _ _
    rw [e1, e2]
    nlinarith [ih, hpow]

/-- Estimate for one contracting cycle: if `3^q < 2^ℓ` and `ℓ·2^ℓ ≤ a + 1`, then `3^q (a+1)^ℓ ≤ 2^ℓ a^ℓ`. -/
private lemma f56f_cyc (a ℓ q : ℕ) (hq : 3 ^ q < 2 ^ ℓ) (hb : ℓ * 2 ^ ℓ ≤ a + 1) :
    3 ^ q * (a + 1) ^ ℓ ≤ 2 ^ ℓ * a ^ ℓ := by
  have hB := f56f_bernoulli a ℓ
  have hq' : 3 ^ q + 1 ≤ 2 ^ ℓ := hq
  set X := 2 ^ ℓ
  set B := (a + 1) ^ ℓ
  set A := a ^ ℓ
  set Q := 3 ^ q
  -- `(a+1)·Q·B + (a+1)·B ≤ (a+1)·X·B ≤ X·((a+1)A + ℓB) = (a+1)XA + ℓXB ≤ (a+1)XA + (a+1)B`
  have h1 : (a + 1) * (Q * B) + (a + 1) * B ≤ (a + 1) * (X * B) := by
    have := Nat.mul_le_mul_right ((a + 1) * B) hq'
    nlinarith [this]
  have h2 : (a + 1) * (X * B) ≤ (a + 1) * (X * A) + (ℓ * X) * B := by
    have := Nat.mul_le_mul_left X hB
    nlinarith [this]
  have h3 : (ℓ * X) * B ≤ (a + 1) * B := Nat.mul_le_mul_right B hb
  have h4 : (a + 1) * (Q * B) ≤ (a + 1) * (X * A) := by omega
  exact Nat.le_of_mul_le_mul_left h4 (Nat.succ_pos a)

/-- **`W1i`**: for type T1, the stretch of an outer walk is exponentially small (`3^q b^L ≤ K0 2^L a^L`, `a < b`). -/
theorem W1i {D : Set ℕ} {c : ℕ} (h1 : TypeT1 D c) :
    ∃ K0 a b : ℕ, 1 ≤ K0 ∧ a < b ∧
      ∀ L p, OutWalk D c L p → 3 ^ oddCount L p * b ^ L ≤ K0 * 2 ^ L * a ^ L := by
  set N := 2 ^ c with hNdef
  have hN : 1 ≤ N := Nat.one_le_two_pow
  set a := N * 2 ^ N - 1 with ha
  have hb2 : 2 ≤ N * 2 ^ N := by
    have : 2 ≤ 2 ^ N := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    calc 2 ≤ 2 ^ N := this
      _ = 1 * 2 ^ N := by ring
      _ ≤ N * 2 ^ N := Nat.mul_le_mul_right _ hN
  have hab : a + 1 = N * 2 ^ N := by omega
  have ha1 : 1 ≤ a := by omega
  refine ⟨3 ^ N * (a + 1) ^ N, a, a + 1, ?_, by omega, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro p hw
    rcases Nat.lt_or_ge L N with hLN | hLN
    · -- Short walks
      have hq : oddCount L p ≤ L := by
        unfold oddCount
        exact (Finset.card_filter_le _ _).trans (Finset.card_range L).le
      have hA : 1 ≤ 2 ^ L * a ^ L := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 3 ^ oddCount L p * (a + 1) ^ L ≤ 3 ^ N * (a + 1) ^ N :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.pow_le_pow_right (by omega) hLN.le)
        _ = 3 ^ N * (a + 1) ^ N * 1 := by ring
        _ ≤ 3 ^ N * (a + 1) ^ N * (2 ^ L * a ^ L) := Nat.mul_le_mul_left _ hA
        _ = 3 ^ N * (a + 1) ^ N * 2 ^ L * a ^ L := by ring
    · obtain ⟨i, ℓ, r, hL, hℓ1, hℓN, hcyc, p', hw', hodd, -⟩ := f56f_split hw hLN
      have hcon : 3 ^ oddCount ℓ (fun k => p (i + k)) < 2 ^ ℓ := h1 _ _ hcyc
      have hb : ℓ * 2 ^ ℓ ≤ a + 1 := by
        rw [hab]
        exact Nat.mul_le_mul hℓN (Nat.pow_le_pow_right (by norm_num) hℓN)
      have hC := f56f_cyc a ℓ _ hcon hb
      have hR := ih (i + r) (by omega) p' hw'
      rw [hodd, hL, show i + ℓ + r = (i + r) + ℓ by ring, pow_add 3, pow_add (a + 1) (i + r) ℓ,
        pow_add 2 (i + r) ℓ, pow_add a (i + r) ℓ]
      calc 3 ^ oddCount (i + r) p' * 3 ^ oddCount ℓ (fun k => p (i + k)) *
            ((a + 1) ^ (i + r) * (a + 1) ^ ℓ)
          = (3 ^ oddCount (i + r) p' * (a + 1) ^ (i + r)) *
            (3 ^ oddCount ℓ (fun k => p (i + k)) * (a + 1) ^ ℓ) := by ring
        _ ≤ (3 ^ N * (a + 1) ^ N * 2 ^ (i + r) * a ^ (i + r)) * (2 ^ ℓ * a ^ ℓ) :=
            Nat.mul_le_mul hR hC
        _ = 3 ^ N * (a + 1) ^ N * (2 ^ (i + r) * 2 ^ ℓ) * (a ^ (i + r) * a ^ ℓ) := by ring

/-- The body of `W1ii`: the form of `hnc` generalized over the length of the walk. -/
private lemma f56f_W1ii_aux {D : Set ℕ} {c : ℕ} :
    ∀ L (p : ℕ → ℕ), OutWalk D c L p →
      (∀ L' p', OutCycle D c L' p' → Contracting L' p' →
        ∀ i, i ≤ L → ¬ (OutReach D c (p i) (p' 0) ∧ OutReach D c (p' 0) (p i))) →
      2 ^ L ≤ 2 ^ (2 ^ c) * 3 ^ oddCount L p := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro p hw hnc
    rcases Nat.lt_or_ge L (2 ^ c) with hLN | hLN
    · calc 2 ^ L ≤ 2 ^ (2 ^ c) := Nat.pow_le_pow_right (by norm_num) hLN.le
        _ = 2 ^ (2 ^ c) * 1 := by ring
        _ ≤ 2 ^ (2 ^ c) * 3 ^ oddCount L p :=
            Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by norm_num))
    · obtain ⟨i, ℓ, r, hL, hℓ1, hℓN, hcyc, p', hw', hodd, hsub⟩ := f56f_split hw hLN
      -- The cut-out cycle is not contracting
      have hC : 2 ^ ℓ ≤ 3 ^ oddCount ℓ (fun k => p (i + k)) := by
        by_contra hlt
        push Not at hlt
        have := hnc ℓ (fun k => p (i + k)) hcyc hlt i (by omega)
        apply this
        simp only [Nat.add_zero]
        exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      have hnc' : ∀ L'' p'', OutCycle D c L'' p'' → Contracting L'' p'' →
          ∀ k, k ≤ i + r → ¬ (OutReach D c (p' k) (p'' 0) ∧ OutReach D c (p'' 0) (p' k)) := by
        intro L'' p'' hc hct k hk
        obtain ⟨m, hm, hpm⟩ := hsub k hk
        rw [hpm]
        exact hnc L'' p'' hc hct m hm
      have hR := ih (i + r) (by omega) p' hw' hnc'
      rw [hodd, hL, show i + ℓ + r = (i + r) + ℓ by ring, pow_add 3, pow_add 2 (i + r) ℓ]
      calc 2 ^ (i + r) * 2 ^ ℓ
          ≤ (2 ^ (2 ^ c) * 3 ^ oddCount (i + r) p') * 3 ^ oddCount ℓ (fun k => p (i + k)) :=
            Nat.mul_le_mul hR hC
        _ = 2 ^ (2 ^ c) * (3 ^ oddCount (i + r) p' * 3 ^ oddCount ℓ (fun k => p (i + k))) := by
            ring

/-- **`W1ii`**: if a walk does not pass through the strongly connected component of a contracting cycle, its stretch is at least `2^{-|V|}`.
The hypothesis `TypeT2b` is not needed: splitting the walk into a simple path (at most `2^c` vertices, stretch
`≥ 1/2` per vertex) and simple cycles, the cycles lie in strongly connected components of vertices of the walk, which
contain no contracting cycle, and the stretch `3^q = 2^L` cannot occur, so every cycle is expanding with stretch `≥ 1`. -/
theorem W1ii {D : Set ℕ} {c : ℕ} {L : ℕ} {p : ℕ → ℕ} (hw : OutWalk D c L p)
    (hnc : ∀ L' p', OutCycle D c L' p' → Contracting L' p' →
      ∀ i, i ≤ L → ¬ (OutReach D c (p i) (p' 0) ∧ OutReach D c (p' 0) (p i))) :
    2 ^ L ≤ 2 ^ (2 ^ c) * 3 ^ oddCount L p :=
  f56f_W1ii_aux L p hw hnc

end Collatz.Buchi.R3.F56
