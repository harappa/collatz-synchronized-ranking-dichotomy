import CollatzProof.Buchi.R3.H4.Defs

/-!
# Module `U_U1` of `R3/H4`: density foundations

Implementation.
The two bridges (`udzero_iff_limsup`, `ldge_liminf`) and the auxiliary `key_le_inv` are adapted from the independent check of the statements
(`key_le_inv` was moved to the namespace `UU1`). Auxiliary lemmas are in `Collatz.Buchi.R3.H4.UU1`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

namespace UU1

/-- `S ∩ [0, X)` is finite. -/
lemma fin_inter (S : Set ℕ) (X : ℕ) : (S ∩ Set.Iio X).Finite :=
  (Set.finite_Iio X).inter_of_right S

/-- Counting a union. -/
lemma cnt_union_le (S S' : Set ℕ) (X : ℕ) : cnt (S ∪ S') X ≤ cnt S X + cnt S' X := by
  unfold cnt
  rw [Set.union_inter_distrib_right]
  exact Set.ncard_union_le _ _

/-- Counting a subset. -/
lemma cnt_mono {S S' : Set ℕ} (h : S ⊆ S') (X : ℕ) : cnt S X ≤ cnt S' X := by
  unfold cnt
  exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ h) (fin_inter S' X)

/-- `cnt (T⁻¹S) X ≤ cnt S ((X+1)/2) + cnt S ((3X+2)/2)`. -/
lemma cnt_preimage_T_le (S : Set ℕ) (X : ℕ) :
    cnt (T ⁻¹' S) X ≤ cnt S ((X + 1) / 2) + cnt S ((3 * X + 2) / 2) := by
  unfold cnt
  set A : Set ℕ := {n | n < X ∧ n % 2 = 0 ∧ n / 2 ∈ S} with hA
  set B : Set ℕ := {n | n < X ∧ n % 2 = 1 ∧ (3 * n + 1) / 2 ∈ S} with hB
  have hsub : T ⁻¹' S ∩ Set.Iio X ⊆ A ∪ B := by
    rintro n ⟨hn, hnX⟩
    simp only [Set.mem_preimage, T] at hn
    simp only [Set.mem_Iio] at hnX
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · left; simp only [h, ↓reduceIte] at hn; exact ⟨hnX, h, hn⟩
    · right; simp only [h, Nat.one_ne_zero, ↓reduceIte] at hn; exact ⟨hnX, h, hn⟩
  have hfinAB : (A ∪ B).Finite :=
    (Set.finite_Iio X).subset (by
      rintro n (⟨h, -⟩ | ⟨h, -⟩) <;> exact h)
  have hAle : A.ncard ≤ (S ∩ Set.Iio ((X + 1) / 2)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun n => n / 2) ?_ ?_ (fin_inter S _)
    · rintro n ⟨hnX, -, hnS⟩
      refine ⟨hnS, ?_⟩
      simp only [Set.mem_Iio]
      omega
    · rintro a ⟨-, ha, -⟩ b ⟨-, hb, -⟩ hab
      simp only at hab
      omega
  have hBle : B.ncard ≤ (S ∩ Set.Iio ((3 * X + 2) / 2)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun n => (3 * n + 1) / 2) ?_ ?_ (fin_inter S _)
    · rintro n ⟨hnX, -, hnS⟩
      refine ⟨hnS, ?_⟩
      simp only [Set.mem_Iio]
      omega
    · rintro a ⟨-, ha, -⟩ b ⟨-, hb, -⟩ hab
      simp only at hab
      omega
  calc (T ⁻¹' S ∩ Set.Iio X).ncard ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub hfinAB
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add hAle hBle

/-- Upper density 0 is preserved by preimages under `T`. -/
lemma udzero_preimage_T {S : Set ℕ} (h : UDZero S) : UDZero (T ⁻¹' S) := by
  intro m hm
  obtain ⟨X0, hX0⟩ := h (4 * m) (by omega)
  refine ⟨2 * X0 + 2, fun X hX => ?_⟩
  have h1 := hX0 ((X + 1) / 2) (by omega)
  have h2 := hX0 ((3 * X + 2) / 2) (by omega)
  have hc := cnt_preimage_T_le S X
  have hmul : m * cnt (T ⁻¹' S) X ≤ m * (cnt S ((X + 1) / 2) + cnt S ((3 * X + 2) / 2)) :=
    Nat.mul_le_mul_left m hc
  rw [Nat.mul_add] at hmul
  rw [Nat.mul_assoc] at h1 h2
  omega

/-- One step of the induction on the orbit sets. -/
lemma orbit_succ (E : Set ℕ) (M : ℕ) :
    {n | ∃ i, i < M + 1 ∧ T^[i] n ∈ E} = E ∪ T ⁻¹' {n | ∃ i, i < M ∧ T^[i] n ∈ E} := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_preimage]
  constructor
  · rintro ⟨i, hi, hiE⟩
    rcases i with _ | i
    · left; simpa using hiE
    · right; exact ⟨i, by omega, by rwa [Function.iterate_succ_apply] at hiE⟩
  · rintro (hE | ⟨i, hi, hiE⟩)
    · exact ⟨0, by omega, by simpa using hE⟩
    · exact ⟨i + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

open Filter in
lemma key_le_inv (a X m : ℕ) (hX : 1 ≤ X) (hm : 1 ≤ m) :
    (a : ENNReal) / (X : ENNReal) ≤ (m : ENNReal)⁻¹ ↔ m * a ≤ X := by
  have hX0 : (X : ENNReal) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have hm0 : (m : ENNReal) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [ENNReal.div_le_iff hX0 (ENNReal.natCast_ne_top X), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl (ENNReal.natCast_ne_top m))]
  rw [mul_comm]; exact_mod_cast Iff.rfl

end UU1

open UU1

/-- The union of two sets of upper density 0 has upper density 0. -/
theorem udzero_union {S S' : Set ℕ} (h : UDZero S) (h' : UDZero S') : UDZero (S ∪ S') := by
  intro m hm
  obtain ⟨X0, hX0⟩ := h (2 * m) (by omega)
  obtain ⟨X1, hX1⟩ := h' (2 * m) (by omega)
  refine ⟨max X0 X1, fun X hX => ?_⟩
  have h1 := hX0 X (le_of_max_le_left hX)
  have h2 := hX1 X (le_of_max_le_right hX)
  have hc := cnt_union_le S S' X
  have hmul : m * cnt (S ∪ S') X ≤ m * (cnt S X + cnt S' X) := Nat.mul_le_mul_left m hc
  rw [Nat.mul_add] at hmul
  rw [Nat.mul_assoc] at h1 h2
  omega

/-- The set of points whose orbit meets `E` within the first `M` steps has upper density 0 (from `cnt (T⁻¹S) X ≤ cnt S ((X+1)/2) + cnt S ((3X+2)/2)`). -/
theorem udzero_orbit {E : Set ℕ} (h : UDZero E) (M : ℕ) :
    UDZero {n | ∃ i, i < M ∧ T^[i] n ∈ E} := by
  induction M with
  | zero =>
    have : {n | ∃ i, i < 0 ∧ T^[i] n ∈ E} = (∅ : Set ℕ) := by
      ext n; simp
    rw [this]; exact udzero_empty
  | succ M ih =>
    rw [orbit_succ]
    exact udzero_union h (udzero_preimage_T ih)

/-- Points avoiding a set of upper density 0: if `k^L ≤ c · #F` and `F ⊆ [0, k^(L+C))`, then `F ⊄ S` for large `L`. -/
theorem exists_avoid {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ} (hS : UDZero S) (c C : ℕ) (hc : 1 ≤ c) :
    ∃ L0, ∀ L, L0 ≤ L → ∀ F : Finset ℕ, k ^ L ≤ c * F.card → (∀ x ∈ F, x < k ^ (L + C)) →
      ∃ x ∈ F, x ∉ S := by
  obtain ⟨X0, hX0⟩ := hS (c * k ^ C + 1) (by omega)
  refine ⟨X0, fun L hL F hF hFlt => ?_⟩
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hLpow : L < k ^ L := Nat.lt_pow_self (by omega)
  have hpow1 : k ^ L ≤ k ^ (L + C) := Nat.pow_le_pow_right (by omega) (by omega)
  have hX := hX0 (k ^ (L + C)) (by omega)
  have hsub : (↑F : Set ℕ) ⊆ S ∩ Set.Iio (k ^ (L + C)) := fun x hx =>
    ⟨hcon x hx, hFlt x hx⟩
  have hcard : F.card ≤ cnt S (k ^ (L + C)) := by
    unfold cnt
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (fin_inter S _)
  have hpos : 1 ≤ k ^ L := Nat.one_le_pow _ _ (by omega)
  -- `(c k^C + 1) #F ≤ (c k^C + 1) cnt ≤ k^(L+C) = k^C k^L ≤ k^C c #F`
  have h1 : (c * k ^ C + 1) * F.card ≤ k ^ (L + C) :=
    (Nat.mul_le_mul_left _ hcard).trans hX
  have h2 : k ^ (L + C) ≤ k ^ C * (c * F.card) := by
    rw [pow_add, mul_comm (k ^ L)]
    exact Nat.mul_le_mul_left _ hF
  have h3 : (c * k ^ C + 1) * F.card = k ^ C * (c * F.card) + F.card := by ring
  have hF0 : F.card = 0 := by omega
  rw [hF0, mul_zero] at hF
  omega

open Filter in
/-- Main theorem (bridge): `UDZero` is equivalent to upper density (`limsup`) 0. -/
theorem udzero_iff_limsup : udzero_iff_limsup_stmt := by
  intro S
  set u : ℕ → ENNReal := fun X => (cnt S X : ENNReal) / (X : ENNReal) with hu
  constructor
  · intro h
    apply le_antisymm _ (zero_le)
    rw [Filter.limsup_le_iff]
    intro y hy
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hy)
    obtain ⟨X0, hX0⟩ := h (n + 1) (by omega)
    filter_upwards [Filter.eventually_ge_atTop (max X0 1)] with X hX
    have h1 : u X ≤ ((n + 1 : ℕ) : ENNReal)⁻¹ :=
      (key_le_inv _ _ _ (by omega) (by omega)).2 (hX0 X (by omega))
    have h2 : ((n + 1 : ℕ) : ENNReal)⁻¹ ≤ (n : ENNReal)⁻¹ :=
      ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ n)
    exact lt_of_le_of_lt (h1.trans h2) hn
  · intro h m hm
    have hlt : limsup u atTop < (m : ENNReal)⁻¹ := by
      rw [h]; exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top m)
    have hev := Filter.eventually_lt_of_limsup_lt hlt
    obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1
      (hev.and (Filter.eventually_ge_atTop 1))
    exact ⟨X0, fun X hX => (key_le_inv _ _ _ (hX0 X hX).2 hm).1 (hX0 X hX).1.le⟩

open Filter in
/-- Main theorem (bridge): if `LDGe S p q`, then the lower density (`liminf`) is at least `p/q`. -/
theorem ldge_liminf : ldge_liminf_stmt := by
  intro S p q hq ⟨X0, hX0⟩
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop (max X0 1)] with X hX
  have hX1 : 1 ≤ X := by omega
  have hX0' : (X : ENNReal) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have hq0 : (q : ENNReal) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hX0') (Or.inl (ENNReal.natCast_ne_top X)),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.div_le_iff hq0 (ENNReal.natCast_ne_top q)]
  have := hX0 X (by omega)
  rw [mul_comm q (cnt S X)] at this; exact_mod_cast this

end Collatz.Buchi.R3.H4
