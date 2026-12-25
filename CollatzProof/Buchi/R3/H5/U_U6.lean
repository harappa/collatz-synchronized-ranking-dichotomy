/-
Module `U_U6` of H5. Proves the lemmas of this module without `sorry`.
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H5.U6`. Upstream modules: `U_U0`, `U_U2`.
Written proof: Corollary `H5.opt*` (a)(b).
-/
import CollatzProof.Buchi.R3.H5.U_U0
import CollatzProof.Buchi.R3.H5.U_U2

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort

/-- A step for (b): the number of odd steps of a failing seed is at least $k_n - 1$. -/
lemma failLt_sig {k B n z : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hz : FailsTest k B (· < ·) n z) :
    kn n ≤ sig n z + 1 := by
  obtain ⟨hz1, _, _, hz4⟩ := hz
  have hge : z ≤ T^[n] z := Nat.le_of_not_lt (hz4 n (by omega) le_rfl)
  -- `2^n ≤ 2 z`
  have h2z : 2 ^ n ≤ 2 * z := by
    have : 2 ^ (n - 1) ≤ k ^ (n - 1) := Nat.pow_le_pow_left hk _
    have e : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hzpos : 0 < z := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  obtain ⟨c, hc, hle⟩ := sw_plus n z
  set σ := sig n z
  -- `2^σ 2^n z < (2^σ 3^σ + 2 3^σ) z`
  have key : 2 ^ σ * 2 ^ n * z < (2 ^ σ * 3 ^ σ + 2 * 3 ^ σ) * z := by
    have h1 : 2 ^ n * z ≤ 3 ^ σ * z + c := by
      calc 2 ^ n * z ≤ 2 ^ n * T^[n] z := Nat.mul_le_mul_left _ hge
        _ = _ := hc
    have hpos : 0 < 2 ^ n * 2 ^ σ := by positivity
    have h3 : 2 ^ n * 3 ^ σ ≤ 2 * z * 3 ^ σ := Nat.mul_le_mul_right _ h2z
    nlinarith [Nat.mul_le_mul_left (2 ^ σ) h1]
  have key2 : 2 ^ σ * 2 ^ n < 2 ^ σ * 3 ^ σ + 2 * 3 ^ σ := Nat.lt_of_mul_lt_mul_right key
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hfin : 2 ^ n ≤ 3 ^ (σ + 1) := by
    rcases Nat.eq_zero_or_pos σ with h0 | h0
    · rw [h0] at key2; simp at key2; omega
    · have h2s : 2 ≤ 2 ^ σ := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ σ := Nat.pow_le_pow_right (by norm_num) h0
      have : 2 * 3 ^ σ ≤ 2 ^ σ * 3 ^ σ := Nat.mul_le_mul_right _ h2s
      have h5 : 2 ^ σ * 2 ^ n < 2 ^ σ * (2 * 3 ^ σ) := by nlinarith
      have h6 : 2 ^ n < 2 * 3 ^ σ := Nat.lt_of_mul_lt_mul_left h5
      rw [pow_succ]; omega
  by_contra hcon
  have := (kn_spec n).2 (σ + 1) (by omega)
  omega

/-- A step for (b): each residue class modulo $2^n$ has at most $(k/2)^n + 1$ elements in $[k^{n-1}, k^n)$. -/
lemma count_resid {k : ℕ} (hk : 2 ≤ k) (hev : Even k) (n r : ℕ) :
    ((Finset.Ico (k ^ (n - 1)) (k ^ n)).filter (fun z => z % 2 ^ n = r)).card ≤ (k / 2) ^ n + 1 := by
  obtain ⟨h, rfl⟩ := hev
  have hk2 : (h + h) / 2 = h := by omega
  rw [hk2]
  have hpow : (h + h) ^ n = 2 ^ n * h ^ n := by rw [← mul_pow]; ring_nf
  have hD : 0 < 2 ^ n := by positivity
  calc _ ≤ (Finset.range (h ^ n)).card := by
        apply Finset.card_le_card_of_injOn (fun z => z / 2 ^ n)
        · intro z hz
          simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq, Finset.coe_range,
            Set.mem_Iio] at hz ⊢
          rw [Nat.div_lt_iff_lt_mul hD]
          rw [hpow] at hz; linarith [hz.1.2, mul_comm (2 ^ n) (h ^ n)]
        · intro z1 hz1 z2 hz2 heq
          simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hz1 hz2
          simp only at heq
          rw [← Nat.div_add_mod z1 (2 ^ n), ← Nat.div_add_mod z2 (2 ^ n), heq, hz1.2, hz2.2]
    _ ≤ h ^ n + 1 := by rw [Finset.card_range]; omega

namespace U6

/-- The parity set `ψ r`: the `i < n` with `T^[i] r` odd. -/
def psi (n r : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => T^[i] r % 2 = 1)

lemma card_psi (n r : ℕ) : (psi n r).card = sig n r := rfl

lemma pwL_of_psi {n r r' : ℕ} (h : psi n r = psi n r') : pwL n r = pwL n r' := by
  unfold pwL
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have : i ∈ psi n r ↔ i ∈ psi n r' := by rw [h]
  simp only [psi, Finset.mem_filter, Finset.mem_range, hi, true_and] at this
  exact decide_eq_decide.mpr this

lemma sig_mod (n z : ℕ) : sig n z = sig n (z % 2 ^ n) := by
  rw [sig_eq_count, sig_eq_count, (pwL_eq_iff n z (z % 2 ^ n)).mpr (Nat.mod_mod _ _).symm]

/-- The number of residues of weight `≥ j0`. -/
lemma resid_weight_card (n j0 : ℕ) :
    ((Finset.range (2 ^ n)).filter (fun r => j0 ≤ sig n r)).card ≤
      ∑ j ∈ Finset.Icc j0 n, n.choose j := by
  calc _ ≤ (((Finset.range n).powerset).filter (fun S => j0 ≤ S.card)).card := by
        apply Finset.card_le_card_of_injOn (psi n)
        · intro r hr
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hr ⊢
          refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
          rw [card_psi]; exact hr.2
        · intro r1 hr1 r2 hr2 heq
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hr1 hr2
          have := (pwL_eq_iff n r1 r2).mp (pwL_of_psi heq)
          rwa [Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at this
    _ ≤ ((Finset.Icc j0 n).biUnion (fun j => Finset.powersetCard j (Finset.range n))).card := by
        apply Finset.card_le_card
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
        have := Finset.card_le_card hS.1
        rw [Finset.card_range] at this
        exact ⟨S.card, ⟨hS.2, this⟩, hS.1, rfl⟩
    _ ≤ ∑ j ∈ Finset.Icc j0 n, (Finset.powersetCard j (Finset.range n)).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.Icc j0 n, n.choose j := by
        apply Finset.sum_congr rfl; intro j _; rw [Finset.card_powersetCard, Finset.card_range]

end U6

open U6

/-- The intermediate inequality of (b) ($n \ge 2$). -/
lemma failLt_inter {k : ℕ} (hk : 2 ≤ k) (hev : Even k) (B n : ℕ) (hn : 2 ≤ n) :
    FCount k B (· < ·) n ≤ ((k / 2) ^ n + 1) * ∑ j ∈ Finset.Icc (kn n - 1) n, n.choose j := by
  set S := (Finset.Ico (k ^ (n - 1)) (k ^ n)).filter (fun z => FailsTest k B (· < ·) n z)
  have hF : FCount k B (· < ·) n ≤ S.card := by
    rw [FCount_eq_card]; apply Finset.card_le_card; intro z hz
    simp only [S, Finset.mem_filter] at hz ⊢; exact hz
  have h1 := Finset.card_le_mul_card_image (f := fun z => z % 2 ^ n) S ((k / 2) ^ n + 1) (by
    intro r _
    calc _ ≤ ((Finset.Ico (k ^ (n - 1)) (k ^ n)).filter (fun z => z % 2 ^ n = r)).card := by
          apply Finset.card_le_card
          intro z hz
          simp only [S, Finset.mem_filter] at hz ⊢
          exact ⟨hz.1.1, hz.2⟩
      _ ≤ _ := count_resid hk hev n r)
  have h2 : (S.image (fun z => z % 2 ^ n)).card ≤
      ((Finset.range (2 ^ n)).filter (fun r => kn n - 1 ≤ sig n r)).card := by
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_image] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    simp only [S, Finset.mem_filter] at hz
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    rw [← sig_mod]
    have := failLt_sig hk hn hz.2
    omega
  calc FCount k B (· < ·) n ≤ S.card := hF
    _ ≤ ((k / 2) ^ n + 1) * (S.image (fun z => z % 2 ^ n)).card := h1
    _ ≤ ((k / 2) ^ n + 1) * ∑ j ∈ Finset.Icc (kn n - 1) n, n.choose j :=
        Nat.mul_le_mul_left _ (h2.trans (resid_weight_card n _))

namespace U6

lemma kn_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ kn n := by
  by_contra h
  have h0 : kn n = 0 := by omega
  have := (kn_spec n).1
  rw [h0] at this
  have : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  simp at *; omega

/-- $8k_n \ge 5n + 1$ (from $3^5 < 2^8$). -/
lemma kn_lower {n : ℕ} (hn : 1 ≤ n) : 5 * n + 1 ≤ 8 * kn n := by
  by_contra h
  have hkn := kn_pos hn
  have h1 : 2 ^ (5 * n) ≤ 3 ^ (5 * kn n) := by
    rw [pow_mul', pow_mul']; exact Nat.pow_le_pow_left (kn_spec n).1 5
  have h2 : 3 ^ (5 * kn n) < 2 ^ (8 * kn n) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h3 : 2 ^ (8 * kn n) ≤ 2 ^ (5 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- $3(k_n - 1) < 2n$ (from $8 \le 9$). -/
lemma kn_upper {n : ℕ} (hn : 1 ≤ n) : 3 * (kn n - 1) < 2 * n := by
  by_contra h
  have hkn := kn_pos hn
  have h1 : 3 ^ (kn n - 1) < 2 ^ n := (kn_spec n).2 _ (by omega)
  have h2 : 3 ^ (3 * (kn n - 1)) < 2 ^ (3 * n) := by
    rw [pow_mul', pow_mul']; exact Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : 2 ^ (3 * n) ≤ 3 ^ (2 * n) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have h4 : 3 ^ (2 * n) ≤ 3 ^ (3 * (kn n - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma ratio {n j : ℕ} (hn : 1 ≤ n) (hj : kn n ≤ j) : 5 * n.choose (j + 1) ≤ 3 * n.choose j := by
  have hl := kn_lower hn
  have e := Nat.choose_succ_right_eq n j
  have h5 : 5 * (n - j) ≤ 3 * (j + 1) := by omega
  have : 5 * n.choose (j + 1) * (j + 1) ≤ 3 * n.choose j * (j + 1) := by
    calc 5 * n.choose (j + 1) * (j + 1) = 5 * (n - j) * n.choose j := by rw [mul_assoc, e]; ring
      _ ≤ 3 * (j + 1) * n.choose j := Nat.mul_le_mul_right _ h5
      _ = 3 * n.choose j * (j + 1) := by ring
  exact Nat.le_of_mul_le_mul_right this (by omega)

lemma geom {n : ℕ} (hn : 1 ≤ n) : ∀ d j, kn n ≤ j →
    2 * ∑ i ∈ Finset.range d, n.choose (j + i) ≤ 5 * n.choose j := by
  intro d
  induction d with
  | zero => intro j _; simp
  | succ d ih =>
    intro j hj
    rw [Finset.sum_range_succ']
    have h1 := ih (j + 1) (by omega)
    have h2 := ratio hn hj
    have e : ∑ i ∈ Finset.range d, n.choose (j + (i + 1)) = ∑ i ∈ Finset.range d, n.choose (j + 1 + i) := by
      apply Finset.sum_congr rfl; intro i _; congr 1; ring
    rw [e]; simp only [add_zero]
    omega

end U6

/-- The sum of binomial coefficients in (b) ($n \ge 200$). -/
lemma tail_le (n : ℕ) (hn : 200 ≤ n) : ∑ j ∈ Finset.Icc (kn n - 1) n, n.choose j ≤ 5 * n.choose (kn n) := by
  have hn1 : 1 ≤ n := by omega
  have hkn := kn_pos hn1
  have hup := kn_upper hn1
  set kk := kn n with hkk
  have hkn_le : kk ≤ n := by omega
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have hd : n + 1 - (kk - 1) = (n + 1 - kk) + 1 := by omega
  rw [hd, Finset.sum_range_succ']
  have e : ∑ i ∈ Finset.range (n + 1 - kk), n.choose (kk - 1 + (i + 1)) =
      ∑ i ∈ Finset.range (n + 1 - kk), n.choose (kk + i) := by
    apply Finset.sum_congr rfl; intro i _; congr 1; omega
  rw [e]
  have hg := geom hn1 (n + 1 - kk) kk le_rfl
  -- `C(kk-1) ≤ 2 C(kk)`
  have hprev : n.choose (kk - 1) ≤ 2 * n.choose kk := by
    have e2 := Nat.choose_succ_right_eq n (kk - 1)
    rw [Nat.sub_add_cancel hkn] at e2
    have hpos : 0 < n - (kk - 1) := by omega
    have : n.choose (kk - 1) * (n - (kk - 1)) ≤ 2 * n.choose kk * (n - (kk - 1)) := by
      rw [← e2]
      calc n.choose kk * kk ≤ n.choose kk * (2 * (n - (kk - 1))) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * n.choose kk * (n - (kk - 1)) := by ring
    exact Nat.le_of_mul_le_mul_right this hpos
  simp only [add_zero]
  omega

/-- **Corollary `H5.opt*` (a)**. -/
theorem optA : optA_stmt := by
  intro k hk _
  exact ⟨lt_relRecognized hk, fun _ _ _ h1 h2 => Nat.lt_trans h1 h2, wellFounded_lt⟩

/-- **Corollary `H5.opt*` (b)**. -/
theorem optB : optB_stmt := by
  intro k hk hev B n hn
  calc FCount k B (· < ·) n ≤ ((k / 2) ^ n + 1) * ∑ j ∈ Finset.Icc (kn n - 1) n, n.choose j :=
        failLt_inter hk hev B n (by omega)
    _ ≤ ((k / 2) ^ n + 1) * (5 * n.choose (kn n)) := Nat.mul_le_mul_left _ (tail_le n hn)
    _ = 5 * ((k / 2) ^ n + 1) * n.choose (kn n) := by ring

end Collatz.Buchi.R3.H5
