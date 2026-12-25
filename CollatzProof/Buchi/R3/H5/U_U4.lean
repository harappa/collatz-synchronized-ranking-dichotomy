/-
Module `U_U4` of H5 (the shift lemma (S), pigeonhole, and from the family to the conclusion of `H5.cnt`). Proves the lemmas of this module
without `sorry`. Upstream: `U_U0` (`ell_T`, `preimage_finite`, `ncard_preimage_lt`) and
`U_U2` (`binomB_up`, `binomB_down`). Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H5.U4`.
Written proof: the shift lemma (S), the second half of step 5 (shift, width), step 6 (pigeonhole), step 7 (ii), step 8 (bands).

Constants of `cnt_of_family` (from `t0 b0 d0 N0` of `FamilyProp`): for the start `Ts` of a band, the family of width `Nw := Ts + t0` is used
($N := T_* + t_0 - 2$ of step 8 of the written proof, shifted by $t_0$ instead of $t_0 - 2$ to avoid natural-number subtraction).
The number of digits of a shifted point lies in `[Ts + 2, Ts + b0 + 2t0 - 1]`, with `C := b0 + 2t0` and `d := d0 + 1`.
-/
import CollatzProof.Buchi.R3.H5.U_U0
import CollatzProof.Buchi.R3.H5.U_U2

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort

/-- **The shift lemma (S)**. Transitivity is used only here. -/
lemma shift {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z) {x B ta tb : ℕ}
    (hta : 1 ≤ ta) (hab : ta ≤ tb) (hval : ∀ t, t ≤ tb → B < T^[t] x)
    (hno : ∀ t, ta ≤ t → t ≤ tb → ¬ R (T^[t] x) x) :
    ∃ i < ta, (∀ t, t ≤ tb - i → B < T^[t] (T^[i] x)) ∧
      ∀ d, 1 ≤ d → d ≤ tb - i → ¬ R (T^[d] (T^[i] x)) (T^[i] x) := by
  classical
  -- `i`: the largest `i` with `1 ≤ i < ta` and `R (T^[i] x) x` (0 if there is none).
  set P : ℕ → Prop := fun i => 1 ≤ i ∧ R (T^[i] x) x with hP
  set i := Nat.findGreatest P (ta - 1) with hi
  have hile : i ≤ ta - 1 := Nat.findGreatest_le _
  refine ⟨i, by omega, fun t ht => ?_, fun d hd1 hd2 hR => ?_⟩
  · rw [← Function.iterate_add_apply]; exact hval _ (by omega)
  · rw [← Function.iterate_add_apply] at hR
    -- `R (T^[d + i] x) x`.
    have hR' : R (T^[d + i] x) x := by
      by_cases hi0 : i = 0
      · rw [hi0, Function.iterate_zero_apply] at hR; rw [hi0]; exact hR
      · exact htrans _ _ _ hR (Nat.findGreatest_of_ne_zero hi.symm hi0).2
    by_cases hlt : d + i < ta
    · exact Nat.findGreatest_is_greatest (P := P) (n := ta - 1) (k := d + i) (by omega) (by omega)
        ⟨by omega, hR'⟩
    · exact hno (d + i) (by omega) (by omega) hR'

/-- Pigeonhole (step 6). -/
lemma pigeon {ι : Type*} (P : Finset ι) (I : Finset ℕ) (nf zf : ι → ℕ) (K : ℕ)
    (Q : ℕ → ℕ → Prop) (hfin : ∀ n, {z | Q n z}.Finite) (hne : I.Nonempty)
    (hI : ∀ p ∈ P, nf p ∈ I) (hQ : ∀ p ∈ P, Q (nf p) (zf p))
    (hfib : ∀ z, (P.filter (fun p => zf p = z)).card ≤ K) :
    ∃ n ∈ I, P.card ≤ K * I.card * Set.ncard {z | Q n z} := by
  classical
  obtain ⟨n, hnI, hmax⟩ := I.exists_max_image (fun n => Set.ncard {z | Q n z}) hne
  refine ⟨n, hnI, ?_⟩
  -- the number of elements of `P` is the sum of the fibres over the elements of the image.
  have h1 : P.card ≤ (P.image zf).card * K := by
    rw [Finset.card_eq_sum_card_image zf P]
    calc ∑ b ∈ P.image zf, (P.filter (fun a => zf a = b)).card
        ≤ ∑ _b ∈ P.image zf, K := Finset.sum_le_sum fun b _ => hfib b
      _ = (P.image zf).card * K := by rw [Finset.sum_const, smul_eq_mul]
  -- the image lies in `⋃_{n ∈ I} {z | Q n z}`.
  have h2 : P.image zf ⊆ I.biUnion (fun n => (hfin n).toFinset) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_biUnion.mpr ⟨nf p, hI p hp, (hfin _).mem_toFinset.mpr (hQ p hp)⟩
  have h3 : (P.image zf).card ≤ I.card * Set.ncard {z | Q n z} := by
    calc (P.image zf).card ≤ (I.biUnion (fun n => (hfin n).toFinset)).card := Finset.card_le_card h2
      _ ≤ ∑ m ∈ I, ((hfin m).toFinset).card := Finset.card_biUnion_le
      _ = ∑ m ∈ I, Set.ncard {z | Q m z} := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Set.ncard_eq_toFinset_card _ (hfin m)]
      _ ≤ I.card • Set.ncard {z | Q n z} := Finset.sum_le_card_nsmul _ _ _ hmax
      _ = I.card * Set.ncard {z | Q n z} := smul_eq_mul _ _
  calc P.card ≤ (P.image zf).card * K := h1
    _ ≤ (I.card * Set.ncard {z | Q n z}) * K := Nat.mul_le_mul_right K h3
    _ = K * I.card * Set.ncard {z | Q n z} := by ring

namespace U4

/-- Accumulated change of width: while the orbit values are positive, $\lvert\ell(T^jx) - \ell(x)\rvert \le j$. -/
lemma ell_iter {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    ∀ j, (∀ m, m < j → 1 ≤ T^[m] x) →
      ell k (T^[j] x) ≤ ell k x + j ∧ ell k x ≤ ell k (T^[j] x) + j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hpos
    obtain ⟨h1, h2⟩ := ih fun m hm => hpos m (by omega)
    obtain ⟨h3, h4⟩ := ell_T (y := T^[j] x) hk (hpos j (by omega))
    rw [Function.iterate_succ_apply']
    omega

/-- A positive number with `n` digits lies in $[k^{n-1}, k^n)$. -/
lemma bounds_of_ell {k z : ℕ} (hk : 2 ≤ k) (hz : 1 ≤ z) :
    k ^ (ell k z - 1) ≤ z ∧ z < k ^ ell k z := by
  refine ⟨?_, Nat.lt_base_pow_length_digits (by omega)⟩
  have h1 := Nat.base_pow_length_digits_le k z (by omega) (by omega)
  have hpos : 1 ≤ ell k z := by
    unfold ell
    have : Nat.digits k z ≠ [] := fun h => by
      have := Nat.digits_eq_nil_iff_eq_zero.mp h; omega
    exact List.length_pos_of_ne_nil this
  have h2 : k ^ ell k z = k * k ^ (ell k z - 1) := by
    rw [← pow_succ']; congr 1; omega
  unfold ell at h2 hpos
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

/-- The comparison of step 7 (ii): if `|n - Nw| ≤ c` (the upper side is `n ≤ Nw + c`), then $\binom n{k_n} \le 4\cdot 8^c\binom{N_w}{k_{N_w}}$. -/
lemma binom_band {Nw n c : ℕ} (hN : 400 ≤ Nw) (hc : 100 * c ≤ Nw) (hn : n ≤ Nw + c) :
    n.choose (kn n) ≤ 4 * 8 ^ c * Nw.choose (kn Nw) := by
  by_cases hle : Nw ≤ n
  · obtain ⟨j, rfl⟩ : ∃ j, n = Nw + j := ⟨n - Nw, by omega⟩
    calc (Nw + j).choose (kn (Nw + j)) ≤ 4 * 8 ^ j * Nw.choose (kn Nw) :=
          binomB_up Nw j hN (by omega)
      _ ≤ 4 * 8 ^ c * Nw.choose (kn Nw) := by
          gcongr
          · omega
  · have h := binomB_down Nw (Nw - n) (by omega)
    rw [show Nw - (Nw - n) = n by omega] at h
    calc n.choose (kn n) ≤ Nw.choose (kn Nw) := h
      _ ≤ 4 * 8 ^ c * Nw.choose (kn Nw) :=
          Nat.le_mul_of_pos_left _ (by positivity)

end U4

open U4 in
/-- Step 5 (shift) to step 8 (bands): if there is a family, the conclusion of `H5.cnt` holds. -/
lemma cnt_of_family {k B : ℕ} (hk : 2 ≤ k) (hev : Even k) {R : ℕ → ℕ → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z) (hfam : FamilyProp k B R) :
    ∃ C d T0 : ℕ, ∀ Ts : ℕ, T0 ≤ Ts → ∃ n, Ts ≤ n ∧ n ≤ Ts + C ∧
      (k / 2) ^ n * n.choose (kn n) ≤ n ^ d * FCount k B R n := by
  classical
  obtain ⟨t0, b0, d0, N0, ht0, hF⟩ := hfam
  have hk2 : 1 ≤ k / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  -- constants (none of them depends on `Ts`).
  obtain ⟨C, hC⟩ : ∃ C, C = b0 + 2 * t0 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (k / 2) ^ (b0 + t0) * (4 * 8 ^ (b0 + t0)) := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = A * 2 ^ t0 * C * 2 ^ d0 := ⟨_, rfl⟩
  refine ⟨C, d0 + 1, N0 + 400 + 100 * (b0 + t0) + t0 + K', fun Ts hTs => ?_⟩
  -- the family of width `Nw := Ts + t0`.
  obtain ⟨Xs, hXs, hcard⟩ := hF (Ts + t0) (by omega)
  -- step 5: shift.
  have hex : ∀ x ∈ Xs, ∃ i < t0,
      (∀ t, t ≤ Ts + t0 + b0 + 2 * t0 - i → B < T^[t] (T^[i] x)) ∧
      ∀ d, 1 ≤ d → d ≤ Ts + t0 + b0 + 2 * t0 - i → ¬ R (T^[d] (T^[i] x)) (T^[i] x) := by
    intro x hx
    obtain ⟨-, -, hv, hn⟩ := hXs x hx
    exact shift htrans ht0 (by omega) hv hn
  choose! ix hix hval hno using hex
  -- width in step 5: a shifted point fails the test with digit count `n ∈ [Ts + 2, Ts + C]`.
  have hz : ∀ x ∈ Xs, ell k (T^[ix x] x) ∈ Finset.Icc (Ts + 2) (Ts + C) ∧
      FailsTest k B R (ell k (T^[ix x] x)) (T^[ix x] x) := by
    intro x hx
    obtain ⟨hl1, hl2, hv, -⟩ := hXs x hx
    have hi := hix x hx
    have hpos : ∀ m, m < ix x → 1 ≤ T^[m] x := fun m hm => by
      have := hv m (by omega); omega
    obtain ⟨e1, e2⟩ := ell_iter hk x (ix x) hpos
    have hzpos : 1 ≤ T^[ix x] x := by have := hv (ix x) (by omega); omega
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (bounds_of_ell hk hzpos).1,
      (bounds_of_ell hk hzpos).2, fun t ht => hval x hx t (by omega),
      fun t ht1 ht2 => hno x hx t ht1 (by omega)⟩
  -- step 6: fewer than `2^t0` preimages.
  have hfib : ∀ z, (Xs.filter (fun x => T^[ix x] x = z)).card ≤ 2 ^ t0 := by
    intro z
    have hsub : ((Xs.filter (fun x => T^[ix x] x = z) : Finset ℕ) : Set ℕ) ⊆
        {x | ∃ i < t0, T^[i] x = z} := by
      intro x hx
      rw [Finset.coe_filter] at hx
      exact ⟨ix x, hix x hx.1, hx.2⟩
    have := Set.ncard_le_ncard hsub (preimage_finite t0 z)
    rw [Set.ncard_coe_finset] at this
    exact le_of_lt (lt_of_le_of_lt this (ncard_preimage_lt t0 z))
  have hfin : ∀ n, {z | FailsTest k B R n z}.Finite := fun n =>
    (Set.finite_Iio (k ^ n)).subset fun z hz => hz.2.1
  obtain ⟨n, hnI, hpig⟩ := pigeon Xs (Finset.Icc (Ts + 2) (Ts + C)) (fun x => ell k (T^[ix x] x))
    (fun x => T^[ix x] x) (2 ^ t0) (fun n z => FailsTest k B R n z) hfin
    ⟨Ts + 2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun x hx => (hz x hx).1)
    (fun x hx => (hz x hx).2) hfib
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnI
  refine ⟨n, by omega, hn2, ?_⟩
  -- step 7: comparison of sizes.
  have hIcard : (Finset.Icc (Ts + 2) (Ts + C)).card ≤ C := by rw [Nat.card_Icc]; omega
  have hpow : (k / 2) ^ n ≤ (k / 2) ^ (b0 + t0) * (k / 2) ^ (Ts + t0) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hk2 (by omega)
  have hbin : n.choose (kn n) ≤ 4 * 8 ^ (b0 + t0) * (Ts + t0).choose (kn (Ts + t0)) :=
    binom_band (by omega) (by omega) (by omega)
  have hNw : (Ts + t0) ^ d0 ≤ 2 ^ d0 * n ^ d0 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d0
  have hKn : K' ≤ n := by omega
  have hF' : FCount k B R n = Set.ncard {z | FailsTest k B R n z} := rfl
  rw [hF']
  calc (k / 2) ^ n * n.choose (kn n)
      ≤ ((k / 2) ^ (b0 + t0) * (k / 2) ^ (Ts + t0)) *
          (4 * 8 ^ (b0 + t0) * (Ts + t0).choose (kn (Ts + t0))) := Nat.mul_le_mul hpow hbin
    _ = A * ((k / 2) ^ (Ts + t0) * (Ts + t0).choose (kn (Ts + t0))) := by rw [hA]; ring
    _ ≤ A * ((Ts + t0) ^ d0 * Xs.card) := Nat.mul_le_mul_left A hcard
    _ ≤ A * ((Ts + t0) ^ d0 * (2 ^ t0 * (Finset.Icc (Ts + 2) (Ts + C)).card *
          Set.ncard {z | FailsTest k B R n z})) := by gcongr
    _ ≤ A * ((2 ^ d0 * n ^ d0) * (2 ^ t0 * C * Set.ncard {z | FailsTest k B R n z})) := by
          gcongr
    _ = K' * (n ^ d0 * Set.ncard {z | FailsTest k B R n z}) := by rw [hK']; ring
    _ ≤ n * (n ^ d0 * Set.ncard {z | FailsTest k B R n z}) := Nat.mul_le_mul_right _ hKn
    _ = n ^ (d0 + 1) * Set.ncard {z | FailsTest k B R n z} := by ring

end Collatz.Buchi.R3.H5
