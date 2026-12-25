import CollatzProof.Buchi.R3.H4.Defs
import CollatzProof.Buchi.R3.H4.U_U1
import CollatzProof.Buchi.R3.H4.U_U3
import CollatzProof.Buchi.R3.H4.U_U5

/-!
# Implementation `U_U14` of `R3/H4`: bounded waiting, least-significant-digit alignment

No `sorry`. Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H4.UU14`.
Upstream it imports `U_U1`, `U_U3`, `U_U5` (`U_U4` comes in through the import of `U_U5`).

Route (a copy of `U_U6.lower_step` with the following three additions):
1. The upper window `Kv` (`top_window_multi`, `Δ = 0`): `Kv ≥ 1`, and for every `j < K`, `2^j` times `[Kv k^s, (Kv+1) k^s)` lies in
   the window `[val K'_j k^{m'}, (val K'_j + 1) k^{m'})` (`m' ≥ s`) of a killing word `K'_j`. It is built by refining the windows in a nested way for each `j`
   (`refine_one`: extend the digits of `2^j a` to a killing word by `killL_ext`, and fit the window of `2^j` times using the slack `k^{j+1} ≥ 2^{j+1}`).
2. Take the `d` of `steer_candidates` to be `K`: for each candidate `K ≤ n`, and the last `K` steps are even (`T^[i] x = 2^(n-i) T^[n] x`).
3. The chain is `wait_chain` (the same proof as in `U_U7`, copied): landing at `t ∈ (n - K, n]` with `T^[t] x ≺ x`. `T^[t] x = 2^(n-t) T^[n] x`
   and `n - t < K`, so by the upper window `T^[t] x` lies in the window of a killing word, and it is a good point by `goodPtL_of_top`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

namespace UU14

/-- Nested windows: if `a k^r ≤ a' < (a+1) k^r`, then the window of `a'` (scale `s`) lies in the window of `a` (scale `r + s`). -/
lemma window_nest {k a a' r s y : ℕ} (h1 : a * k ^ r ≤ a') (h2 : a' < (a + 1) * k ^ r)
    (hy1 : a' * k ^ s ≤ y) (hy2 : y < (a' + 1) * k ^ s) :
    a * k ^ (r + s) ≤ y ∧ y < (a + 1) * k ^ (r + s) := by
  rw [pow_add]
  constructor
  · calc a * (k ^ r * k ^ s) = a * k ^ r * k ^ s := by ring
      _ ≤ a' * k ^ s := Nat.mul_le_mul_right _ h1
      _ ≤ y := hy1
  · calc y < (a' + 1) * k ^ s := hy2
      _ ≤ (a + 1) * k ^ r * k ^ s := Nat.mul_le_mul_right _ h2
      _ = (a + 1) * (k ^ r * k ^ s) := by ring

/-- Refinement for one `j`: refine the window `a` so that the window of `2^j` times lies in the window of a killing word. -/
lemma refine_one {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ)
    (a j : ℕ) (ha : 1 ≤ a) :
    ∃ a' r, a * k ^ r ≤ a' ∧ a' < (a + 1) * k ^ r ∧
      ∀ s y, a' * k ^ s ≤ y → y < (a' + 1) * k ^ s →
        ∃ (K' : List ℕ) (m' : ℕ), KillAllL k N K' ∧ Dig k K' ∧ NzLast K' ∧ s ≤ m' ∧
          Nat.ofDigits k K' * k ^ m' ≤ 2 ^ j * y ∧ 2 ^ j * y < (Nat.ofDigits k K' + 1) * k ^ m' := by
  have hk1 : 1 ≤ k := by omega
  set w := Nat.digits k (2 ^ j * a) with hw
  have hne0 : 2 ^ j * a ≠ 0 := by positivity
  have hwd : Dig k w := digits_dig hk _
  have hwnz : NzLast w := ⟨Nat.digits_ne_nil_iff_ne_zero.mpr hne0, Nat.getLast_digit_ne_zero k hne0⟩
  obtain ⟨z, hz, hK⟩ := killL_ext N w hwd hwnz
  set zv := Nat.ofDigits k z with hzv
  have hzvlt : zv < k ^ z.length := Nat.ofDigits_lt_base_pow_length (by omega) hz
  set V := Nat.ofDigits k (z ++ w) with hV
  have hVeq : V = zv + k ^ z.length * (2 ^ j * a) := by
    rw [hV, Nat.ofDigits_append, hw, Nat.ofDigits_digits]
  set g := j + 1 with hg
  have hkg : 2 * 2 ^ j ≤ k ^ g := by
    rw [hg, pow_succ, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hk j) hk
  have hP : 0 < 2 ^ j := by positivity
  obtain ⟨b, hb1, hb2⟩ : ∃ b, zv * k ^ g ≤ 2 ^ j * b ∧ 2 ^ j * b ≤ zv * k ^ g + 2 ^ j := by
    refine ⟨zv * k ^ g / 2 ^ j + 1, ?_, ?_⟩
    · have := Nat.lt_div_mul_add (a := zv * k ^ g) hP
      rw [mul_add, mul_one, mul_comm (2 ^ j)]
      omega
    · have := Nat.div_mul_le_self (zv * k ^ g) (2 ^ j)
      rw [mul_add, mul_one, mul_comm (2 ^ j)]
      omega
  have hb3 : 2 ^ j * b + 2 ^ j ≤ (zv + 1) * k ^ g := by rw [add_mul, one_mul]; omega
  set r := z.length + g with hr
  have hkr : k ^ r = k ^ z.length * k ^ g := by rw [hr, pow_add]
  have hzk : (zv + 1) * k ^ g ≤ k ^ r := by
    rw [hkr]; exact Nat.mul_le_mul_right _ hzvlt
  have hbr : b < k ^ r := by
    have : b ≤ 2 ^ j * b := Nat.le_mul_of_pos_left _ hP
    have : 2 ^ j * b < k ^ r := by omega
    omega
  refine ⟨a * k ^ r + b, r, by omega, by rw [add_mul, one_mul]; omega, ?_⟩
  intro s y hy1 hy2
  refine ⟨z ++ w, g + s, hK, hz.append hwd, ?_, by omega, ?_, ?_⟩
  · obtain ⟨hne, hl⟩ := hwnz
    have hne' : z ++ w ≠ [] := by simp [hne]
    exact ⟨hne', by rw [List.getLast_append_of_ne_nil hne' hne]; exact hl⟩
  · rw [← hV, hVeq, pow_add]
    calc (zv + k ^ z.length * (2 ^ j * a)) * (k ^ g * k ^ s)
        = (2 ^ j * a * k ^ r + zv * k ^ g) * k ^ s := by rw [hkr]; ring
      _ ≤ (2 ^ j * a * k ^ r + 2 ^ j * b) * k ^ s := by
          apply Nat.mul_le_mul_right; omega
      _ = 2 ^ j * ((a * k ^ r + b) * k ^ s) := by ring
      _ ≤ 2 ^ j * y := Nat.mul_le_mul_left _ hy1
  · rw [← hV, hVeq, pow_add]
    have hy2' : 2 ^ j * y < 2 ^ j * ((a * k ^ r + b + 1) * k ^ s) := Nat.mul_lt_mul_of_pos_left hy2 hP
    calc 2 ^ j * y < 2 ^ j * ((a * k ^ r + b + 1) * k ^ s) := hy2'
      _ = (2 ^ j * a * k ^ r + (2 ^ j * b + 2 ^ j)) * k ^ s := by ring
      _ ≤ (2 ^ j * a * k ^ r + (zv + 1) * k ^ g) * k ^ s := by
          apply Nat.mul_le_mul_right; omega
      _ = (zv + k ^ z.length * (2 ^ j * a) + 1) * (k ^ g * k ^ s) := by rw [hkr]; ring

/-- The upper window (`top_window_multi`, the form with `Δ = 0`): one window `P ≥ 1` such that for every `j < K`
the window of `2^j` times lies in the window of a killing word (the scale does not decrease). -/
lemma top_window_multi {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ) :
    ∀ K : ℕ, ∃ P : ℕ, 1 ≤ P ∧ ∀ j, j < K → ∀ s y, P * k ^ s ≤ y → y < (P + 1) * k ^ s →
      ∃ (K' : List ℕ) (m' : ℕ), KillAllL k N K' ∧ Dig k K' ∧ NzLast K' ∧ s ≤ m' ∧
        Nat.ofDigits k K' * k ^ m' ≤ 2 ^ j * y ∧ 2 ^ j * y < (Nat.ofDigits k K' + 1) * k ^ m' := by
  intro K
  induction K with
  | zero => exact ⟨1, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ K ih =>
    obtain ⟨P, hP1, hP⟩ := ih
    obtain ⟨a', r, h1, h2, hnew⟩ := refine_one hk N P K hP1
    have hk1 : 1 ≤ k ^ r := Nat.one_le_pow _ _ (by omega)
    refine ⟨a', le_trans (Nat.le_mul_of_pos_right _ hk1 |>.trans' hP1) h1, ?_⟩
    intro j hj s y hy1 hy2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · obtain ⟨hz1, hz2⟩ := window_nest h1 h2 hy1 hy2
      obtain ⟨K', m', h1', h2', h3', h4', h5', h6'⟩ := hP j hj (r + s) y hz1 hz2
      exact ⟨K', m', h1', h2', h3', by omega, h5', h6'⟩
    · exact hnew s y hy1 hy2

/-- The bound from above (integer form). -/
lemma upper_arith (P3 P2 kj kE kL V0 X q W s B Kv k2 : ℕ) (h2 : P3 * kj * V0 < B * kE * P2)
    (hq : q < kj) (hX : X < V0 * kL + W) (hBW : B * W ≤ kL) (hs : s ≤ kL) (hP2 : 1 ≤ P2)
    (hkE : 1 ≤ kE) (hB : B + 2 ≤ (Kv + 1) * k2) (hV0 : 1 ≤ V0) (hP3 : 1 ≤ P3) :
    P3 * (q + kj * X) + s < P2 * ((Kv + 1) * (k2 * kE * kL)) := by
  have e1 : P3 * (q + kj * X) < P3 * kj * (X + 1) := by nlinarith
  have e2 : P3 * kj * (X + 1) ≤ P3 * kj * V0 * kL + P3 * kj * W := by
    have : X + 1 ≤ V0 * kL + W := hX
    calc P3 * kj * (X + 1) ≤ P3 * kj * (V0 * kL + W) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have e3 : P3 * kj * V0 * kL ≤ B * kE * P2 * kL := Nat.mul_le_mul_right _ h2.le
  have e4 : P3 * kj * W ≤ B * kE * P2 * W := by
    calc P3 * kj * W ≤ P3 * kj * V0 * W := by
          apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_right _ hV0
      _ ≤ B * kE * P2 * W := Nat.mul_le_mul_right _ h2.le
  have e5 : B * kE * P2 * W ≤ kE * P2 * kL := by
    calc B * kE * P2 * W = kE * P2 * (B * W) := by ring
      _ ≤ kE * P2 * kL := Nat.mul_le_mul_left _ hBW
  have e6 : s ≤ kE * P2 * kL := by
    calc s ≤ kL := hs
      _ = 1 * 1 * kL := by ring
      _ ≤ kE * P2 * kL := Nat.mul_le_mul_right _ (Nat.mul_le_mul hkE hP2)
  have e7 : B * kE * P2 * kL + kE * P2 * kL + kE * P2 * kL ≤ P2 * ((Kv + 1) * (k2 * kE * kL)) := by
    calc B * kE * P2 * kL + kE * P2 * kL + kE * P2 * kL = (B + 2) * (kE * P2 * kL) := by ring
      _ ≤ ((Kv + 1) * k2) * (kE * P2 * kL) := Nat.mul_le_mul_right _ hB
      _ = _ := by ring
  omega

/-- The bound from below (integer form). -/
lemma lower_arith (P3 P2 kj kE kL V0 X q s A Kv k2 : ℕ) (h1 : A * kE * P2 < P3 * kj * V0)
    (hX : V0 * kL ≤ X) (hA : Kv * k2 + 1 = A) (hkL : 1 ≤ kL) :
    P2 * (Kv * (k2 * kE * kL)) < P3 * (q + kj * X) + s := by
  have e1 : P2 * (Kv * (k2 * kE * kL)) ≤ A * kE * P2 * kL := by
    rw [← hA]
    calc P2 * (Kv * (k2 * kE * kL)) = (Kv * k2) * kE * P2 * kL := by ring
      _ ≤ (Kv * k2 + 1) * kE * P2 * kL := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
  have e2 : A * kE * P2 * kL < P3 * kj * V0 * kL := Nat.mul_lt_mul_of_pos_right h1 hkL
  have e3 : P3 * kj * V0 * kL ≤ P3 * (q + kj * X) := by
    calc P3 * kj * V0 * kL = P3 * (kj * (V0 * kL)) := by ring
      _ ≤ P3 * (kj * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX)
      _ ≤ P3 * (q + kj * X) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The value of a digit word (most significant digit nonzero) is at least 1. -/
lemma one_le_ofDigits {k : ℕ} (hk : 1 ≤ k) {v : List ℕ} (hnz : NzLast v) : 1 ≤ Nat.ofDigits k v := by
  obtain ⟨hne, hl⟩ := hnz
  rw [← List.dropLast_append_getLast hne, Nat.ofDigits_append, Nat.ofDigits_singleton]
  have h1 : 1 ≤ k ^ v.dropLast.length := Nat.one_le_pow _ _ hk
  have h2 : 1 ≤ v.getLast hne := Nat.one_le_iff_ne_zero.mpr hl
  have h3 := Nat.mul_le_mul h1 h2
  omega

lemma nzLast_append {z w : List ℕ} (h : NzLast w) : NzLast (z ++ w) := by
  obtain ⟨hne, hl⟩ := h
  have hne' : z ++ w ≠ [] := by simp [hne]
  exact ⟨hne', by rw [List.getLast_append_of_ne_nil hne' hne]; exact hl⟩

lemma nzLast_one : NzLast [1] := ⟨by simp, by simp⟩

lemma dig_one {k : ℕ} (hk : 2 ≤ k) : Dig k [1] := by
  intro d hd; simp at hd; omega

/-- A digit word (most significant digit nonzero) is recovered as the digit sequence of its value. -/
lemma digits_ofDigits_nz {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hw : Dig k w) (hnz : NzLast w) :
    Nat.digits k (Nat.ofDigits k w) = w := by
  apply Nat.digits_ofDigits k (by omega) w hw
  intro h
  obtain ⟨h', hl⟩ := hnz
  exact hl

/-- The list of candidates. -/
lemma mem_cands {k Bc : ℕ} (p : ℕ × ℕ) :
    p ∈ (List.range (Bc + 1)).flatMap (fun j => (List.range (k ^ j)).map (fun q => (j, q))) ↔
      p.1 ≤ Bc ∧ p.2 < k ^ p.1 := by
  obtain ⟨j, q⟩ := p
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', q', hq', rfl, rfl⟩; exact ⟨by omega, hq'⟩
  · rintro ⟨hj, hq⟩; exact ⟨j, by omega, q, hq, rfl, rfl⟩

/-- The chain with waiting (the same proof as `wait_chain` of `U_U7`; copied since `U_U7` is not imported). -/
lemma wait_chain {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    {K : ℕ} {E : Set ℕ} (hD : DescWaitOff R K E) (y M : ℕ) (hKM : K ≤ M)
    (hgood : ∀ i, i + K ≤ M → 2 < T^[i] y ∧ T^[i] y ∉ E) :
    ∃ t, M < t + K ∧ t ≤ M ∧ R (T^[t] y) y := by
  have key : ∀ n, ∀ s, M - s = n → s + K ≤ M → (s = 0 ∨ R (T^[s] y) y) →
      ∃ t, M < t + K ∧ t ≤ M ∧ R (T^[t] y) y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs hsK hR
      obtain ⟨h2, hE⟩ := hgood s hsK
      obtain ⟨j, hj1, hjK, hRj⟩ := hD _ h2 hE
      have hRj' : R (T^[s + j] y) (T^[s] y) := by
        rw [Nat.add_comm, Function.iterate_add_apply]; exact hRj
      have hR' : R (T^[s + j] y) y := by
        rcases hR with rfl | hR
        · simpa using hRj'
        · exact htrans _ _ _ hRj' hR
      by_cases hlt : s + j + K ≤ M
      · exact ih (M - (s + j)) (by omega) (s + j) rfl hlt (Or.inr hR')
      · exact ⟨s + j, by omega, by omega, hR'⟩
  exact key (M - 0) 0 rfl (by omega) (Or.inl rfl)

end UU14

open UU14

/-- The version with waiting of one stage of pumping (make the last `d := K` steps of `lower_step` even, and use the landing `t ∈ (n-K, n]` of the chain;
the upper window is chosen so that for every `j < K` the upper digits of `2^j y` form a killing word). -/
theorem lower_step_wait {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) (htrans : ∀ x y z, R x y → R y z → R x z)
    {K : ℕ} (hK : 1 ≤ K) {E : Set ℕ} (hE : UDZero E) (hD : DescWaitOff R K E) {D : Set ℕ}
    (hDr : LRich k D) : ∃ x ∈ D, LRich k {y | R y x} := by
  classical
  obtain ⟨c, v, Bc, hv, hvnz, hc, hDm⟩ := hDr
  have hk1 : 1 ≤ k := by omega
  -- The upper window `Kv` (for every `j < K`, `2^j` times it lies in the window of a killing word), the window counts `A < B`, and the growth `G`
  obtain ⟨Kv, -, hKw⟩ := top_window_multi hk N K
  set V0 := Nat.ofDigits k v with hV0def
  have hV0 : 1 ≤ V0 := one_le_ofDigits hk1 hvnz
  set A := Kv * k ^ 2 + 1 with hA
  set B := Kv * k ^ 2 + 2 with hB
  set G := B * k ^ (Bc + v.length) with hG
  set cands : List (ℕ × ℕ) :=
    (List.range (Bc + 1)).flatMap (fun j => (List.range (k ^ j)).map (fun q => (j, q))) with hcands
  have hcl : ∀ p ∈ cands, p.2 < k ^ p.1 := fun p hp => ((mem_cands p).mp hp).2
  obtain ⟨Nm, X0, hst⟩ := steer_candidates hk cands hcl V0 A B G K hV0 (by omega) (by omega)
  have hst' : ∀ p : ℕ × ℕ, ∃ n e s E' : ℕ, p ∈ cands → (K ≤ n ∧ G * 2 ^ n ≤ 3 ^ e ∧
      A * k ^ E' * 2 ^ n < 3 ^ e * k ^ p.1 * V0 ∧ 3 ^ e * k ^ p.1 * V0 < B * k ^ E' * 2 ^ n ∧
      ∀ X, X ≡ X0 [MOD 2 ^ Nm] →
        2 ^ n * T^[n] (p.2 + k ^ p.1 * X) = 3 ^ e * (p.2 + k ^ p.1 * X) + s ∧
        ∀ i, n - K ≤ i → i ≤ n →
          T^[i] (p.2 + k ^ p.1 * X) = 2 ^ (n - i) * T^[n] (p.2 + k ^ p.1 * X)) := by
    intro p
    by_cases hp : p ∈ cands
    · obtain ⟨n, e, s, E', h1, h2, h3, h4, h5⟩ := hst p hp
      exact ⟨n, e, s, E', fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hp⟩
  choose nf ef sf Ef hP using hst'
  set Mx := cands.toFinset.sup nf + 1 with hMx
  set Sx := cands.toFinset.sup sf with hSx
  have hnM : ∀ p ∈ cands, nf p < Mx := fun p hp =>
    Nat.lt_succ_of_le (Finset.le_sup (f := nf) (List.mem_toFinset.mpr hp))
  have hsS : ∀ p ∈ cands, sf p ≤ Sx := fun p hp => Finset.le_sup (f := sf) (List.mem_toFinset.mpr hp)
  -- The scale that avoids the exceptions
  have hQ1 : 1 ≤ B * 2 ^ Nm := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨L0, hL0⟩ := exists_avoid hk (udzero_orbit hE Mx) (2 * (B * 2 ^ Nm)) (Bc + v.length)
    (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = L0 + 2 * (B * 2 ^ Nm) + Sx + 3 * 2 ^ Mx := ⟨_, rfl⟩
  have hkL : L < k ^ L := Nat.lt_pow_self (by omega)
  have hPc := count_progression (V0 * k ^ L) (k ^ L / B) (2 ^ Nm) X0 Nat.one_le_two_pow
  have hW : k ^ L / B ≤ k ^ L := Nat.div_le_self _ _
  have hBW : B * (k ^ L / B) ≤ k ^ L := Nat.mul_div_le (k ^ L) B
  have hzd : ∀ X, Dig k (lw k L X) := fun X => lw_dig hk1 L X
  have hwin : ∀ X, V0 * k ^ L ≤ X → X < V0 * k ^ L + k ^ L / B →
      Nat.ofDigits k (lw k L X ++ v) = X := by
    intro X h1 h2
    have hdiv : X / k ^ L = V0 := Nat.div_eq_of_lt_le h1 (by rw [add_mul, one_mul]; omega)
    rw [Nat.ofDigits_append, lw_length, ofDigits_lw hk, ← hV0def, ← hdiv, Nat.mod_add_div]
  have hxfe : ∀ X, V0 * k ^ L ≤ X → X < V0 * k ^ L + k ^ L / B →
      Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v) =
        Nat.ofDigits k (c (lw k L X)) + k ^ (c (lw k L X)).length * X := by
    intro X h1 h2
    rw [List.append_assoc, Nat.ofDigits_append, hwin X h1 h2]
  have hxdig : ∀ X, Dig k (c (lw k L X) ++ lw k L X ++ v) := fun X =>
    ((hc _ (hzd X)).1.append (hzd X)).append hv
  have hxnz : ∀ X, NzLast (c (lw k L X) ++ lw k L X ++ v) := fun X => nzLast_append hvnz
  have hxlen : ∀ X, (c (lw k L X) ++ lw k L X ++ v).length ≤ L + (Bc + v.length) := by
    intro X
    have := (hc _ (hzd X)).2
    simp only [List.length_append, lw_length]; omega
  have hxlt : ∀ X, Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v) < k ^ (L + (Bc + v.length)) := by
    intro X
    calc Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v)
        < k ^ (c (lw k L X) ++ lw k L X ++ v).length :=
          Nat.ofDigits_lt_base_pow_length (by omega) (hxdig X)
      _ ≤ k ^ (L + (Bc + v.length)) := Nat.pow_le_pow_right hk1 (hxlen X)
  have hinj : Set.InjOn (fun X => Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v))
      ((Finset.Ico (V0 * k ^ L) (V0 * k ^ L + k ^ L / B)).filter (fun X => X ≡ X0 [MOD 2 ^ Nm])) := by
    intro X hX X' hX' heq
    obtain ⟨hXI, -⟩ := Finset.mem_filter.mp hX
    obtain ⟨hX1, hX2⟩ := Finset.mem_Ico.mp hXI
    obtain ⟨hXI', -⟩ := Finset.mem_filter.mp hX'
    obtain ⟨hX1', hX2'⟩ := Finset.mem_Ico.mp hXI'
    have hd := congrArg (Nat.digits k) heq
    simp only at hd
    rw [digits_ofDigits_nz hk (hxdig X) (hxnz X), digits_ofDigits_nz hk (hxdig X') (hxnz X')] at hd
    have hlen := congrArg List.length hd
    simp only [List.length_append, lw_length] at hlen
    rw [List.append_assoc, List.append_assoc] at hd
    obtain ⟨-, h2⟩ := List.append_inj hd (by omega)
    rw [← hwin X hX1 hX2, ← hwin X' hX1' hX2', h2]
  have hFc := Finset.card_image_of_injOn hinj
  have hbig : k ^ L ≤ 2 * (B * 2 ^ Nm) *
      (((Finset.Ico (V0 * k ^ L) (V0 * k ^ L + k ^ L / B)).filter
        (fun X => X ≡ X0 [MOD 2 ^ Nm])).image
          (fun X => Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v))).card := by
    rw [hFc]
    have hWQ : k ^ L / B / 2 ^ Nm = k ^ L / (B * 2 ^ Nm) := Nat.div_div_eq_div_mul _ _ _
    rw [hWQ] at hPc
    have h2Q : 2 * (B * 2 ^ Nm) ≤ k ^ L := by omega
    have hdm := Nat.div_add_mod (k ^ L) (B * 2 ^ Nm)
    have hml := Nat.mod_lt (k ^ L) (show 0 < B * 2 ^ Nm by omega)
    have hm2 := Nat.mul_le_mul_left (2 * (B * 2 ^ Nm)) hPc
    have e : 2 * (B * 2 ^ Nm) * (k ^ L / (B * 2 ^ Nm)) = 2 * ((B * 2 ^ Nm) * (k ^ L / (B * 2 ^ Nm))) := by
      ring
    omega
  obtain ⟨x, hxF, hxS⟩ := hL0 L (by omega) _ hbig (fun x hx => by
    obtain ⟨X, -, rfl⟩ := Finset.mem_image.mp hx; exact hxlt X)
  obtain ⟨X, hXP, rfl⟩ := Finset.mem_image.mp hxF
  obtain ⟨hXI, hXmod⟩ := Finset.mem_filter.mp hXP
  obtain ⟨hXa, hXb⟩ := Finset.mem_Ico.mp hXI
  -- The chosen candidate
  have hcz := hc _ (hzd X)
  have hp : ((c (lw k L X)).length, Nat.ofDigits k (c (lw k L X))) ∈ cands :=
    (mem_cands _).mpr ⟨hcz.2, Nat.ofDigits_lt_base_pow_length (by omega) hcz.1⟩
  obtain ⟨hn1, hGe, hlo, hhi, hfor⟩ := hP _ hp
  have hT := (hfor X hXmod).1
  have hEv := (hfor X hXmod).2
  simp only at hT hEv hlo hhi
  rw [← hxfe X hXa hXb] at hT hEv
  set pp : ℕ × ℕ := ((c (lw k L X)).length, Nat.ofDigits k (c (lw k L X))) with hpp
  set x := Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v) with hxdef
  have hxeq : x = Nat.ofDigits k (c (lw k L X)) + k ^ (c (lw k L X)).length * X := hxfe X hXa hXb
  set n := nf pp with hn
  set e := ef pp with he
  set s := sf pp with hs
  set E' := Ef pp with hE'
  have hnMx : n < Mx := hnM pp hp
  have hsL : s ≤ k ^ L := by have := hsS pp hp; omega
  -- `E' > Bc + |v|`
  have hE'big : Bc + v.length < E' := by
    have hkjV : 1 ≤ k ^ (c (lw k L X)).length * V0 :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ hk1) hV0
    have h1 : B * 2 ^ n * k ^ (Bc + v.length) < B * 2 ^ n * k ^ E' := by
      calc B * 2 ^ n * k ^ (Bc + v.length) = G * 2 ^ n * 1 := by rw [hG]; ring
        _ ≤ G * 2 ^ n * (k ^ (c (lw k L X)).length * V0) := Nat.mul_le_mul_left _ hkjV
        _ ≤ 3 ^ e * (k ^ (c (lw k L X)).length * V0) := Nat.mul_le_mul_right _ hGe
        _ = 3 ^ e * k ^ (c (lw k L X)).length * V0 := by ring
        _ < B * k ^ E' * 2 ^ n := hhi
        _ = B * 2 ^ n * k ^ E' := by ring
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    exact (Nat.pow_lt_pow_iff_right (by omega)).mp h2
  -- For `n` steps the orbit stays above 2 and outside `E`
  have hxge : k ^ L ≤ x := by
    rw [hxeq]
    have : k ^ L ≤ X := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hXa
    have : X ≤ k ^ (c (lw k L X)).length * X := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have horb : ∀ i, i < n → 2 < T^[i] x ∧ T^[i] x ∉ E := by
    intro i hi
    constructor
    · have h1 := AutoWF.le_two_pow_T_iter i x
      have h2 : 2 ^ i ≤ 2 ^ Mx := Nat.pow_le_pow_right (by norm_num) (by omega)
      by_contra hle
      push Not at hle
      have h3 : 2 ^ i * T^[i] x ≤ 2 ^ i * 2 := Nat.mul_le_mul_left _ hle
      have h4 : 1 ≤ 2 ^ Mx := Nat.one_le_two_pow
      omega
    · intro hin; exact hxS ⟨i, by omega, hin⟩
  -- The landing `t ∈ (n - K, n]` of the chain with waiting, where `T^[t] x = 2^(n-t) T^[n] x`
  obtain ⟨t, ht1, ht2, hRt⟩ := wait_chain htrans hD x n hn1 (fun i hi => horb i (by omega))
  have hYeq : T^[t] x = 2 ^ (n - t) * T^[n] x := hEv t (by omega) ht2
  -- The upper digits of `y := T^n x` are `K'`
  have hm : (Nat.digits k x).length ≤ 2 + E' + L := by
    rw [Nat.digits_length_le_iff (by omega)]
    calc x < k ^ (L + (Bc + v.length)) := hxlt X
      _ ≤ k ^ (2 + E' + L) := Nat.pow_le_pow_right hk1 (by omega)
  have hkm : k ^ (2 + E' + L) = k ^ 2 * k ^ E' * k ^ L := by rw [pow_add, pow_add]
  have hy1 : Kv * k ^ (2 + E' + L) ≤ T^[n] x := by
    have h := lower_arith (3 ^ e) (2 ^ n) (k ^ (c (lw k L X)).length) (k ^ E') (k ^ L) V0 X
      (Nat.ofDigits k (c (lw k L X))) s A Kv (k ^ 2) hlo hXa rfl (Nat.one_le_pow _ _ (by omega))
    rw [← hxeq, ← hT, ← hkm] at h
    exact (Nat.lt_of_mul_lt_mul_left h).le
  have hy2 : T^[n] x < (Kv + 1) * k ^ (2 + E' + L) := by
    have hk2 : 4 ≤ k ^ 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    have h := upper_arith (3 ^ e) (2 ^ n) (k ^ (c (lw k L X)).length) (k ^ E') (k ^ L) V0 X
      (Nat.ofDigits k (c (lw k L X))) (k ^ L / B) s B Kv (k ^ 2) hhi
      (Nat.ofDigits_lt_base_pow_length (by omega) hcz.1) hXb hBW hsL Nat.one_le_two_pow
      (Nat.one_le_pow _ _ (by omega)) (by rw [add_mul, one_mul]; omega) hV0
      (Nat.one_le_pow _ _ (by norm_num))
    rw [← hxeq, ← hT, ← hkm] at h
    exact Nat.lt_of_mul_lt_mul_left h
  obtain ⟨K', m', hKill, hKd, hKnz, hmm', hz1, hz2⟩ :=
    hKw (n - t) (by omega) (2 + E' + L) (T^[n] x) hy1 hy2
  rw [← hYeq] at hz1 hz2
  have hgp := goodPtL_of_top hk hN hKill hKd hKnz (hm.trans hmm') hz1 hz2 hRt
  exact ⟨x, hDm _ (hzd X), lrich_of_goodPtL hk hN hgp⟩


/-- Main theorem. The proof is an assembly from `no_wf_of_lrich` and `lower_step_wait`. -/
theorem densS_wait : densS_wait_stmt.{u} := by
  intro σ _ k hk K hK R N hN htrans hwf E hE hD
  exact no_wf_of_lrich hk (fun _ hDr => lower_step_wait hk hN htrans hK hE hD hDr) hwf

end Collatz.Buchi.R3.H4
