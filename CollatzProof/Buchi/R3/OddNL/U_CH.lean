/-
Implementation of module `U_CH` (stages 1 and 2 of the proof of `OddNL.coverL`). The declarations are proved without leaving placeholder proofs.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.OddNL.CH`.

- `cosSum_anti`: since each factor satisfies $\lvert\cos\rvert \le 1$, $\Sigma(M)$ is decreasing in $M$.
- `cosSum_block_le`: the written proof's Hölder inequality in stage 2 (all exponents $m$) is replaced by the AM-GM inequality
  $\prod_{j<m}a_j \le \frac1m\sum_{j<m}a_j^m$ ($a_j \ge 0$). $\prod_{i<mn_0} = \prod_{j<m}F(hU^{jn_0})$;
  $F$ depends only on $h \bmod q$ (periodicity), and $h \mapsto hU^{jn_0} \bmod q$ is a permutation of `Finset.Ioo 0 q` ($\gcd(U,q) = 1$).
-/
import CollatzProof.Buchi.R3.OddNL.Defs
import Mathlib.Analysis.MeanInequalities

set_option autoImplicit false

namespace Collatz.Buchi.R3.OddNL

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

namespace CH

lemma cosF_nonneg (U q n h : ℕ) : 0 ≤ cosF U q n h :=
  Finset.prod_nonneg fun _ _ => abs_nonneg _

lemma cosF_succ (U q n h : ℕ) :
    cosF U q (n + 1) h = cosF U q n h * |Real.cos (Real.pi * h * (U : ℝ) ^ n / q)| := by
  unfold cosF
  rw [Finset.prod_range_succ]

/-- The factors are at most 1, so the product $F$ is decreasing in the length. -/
lemma cosF_mono (U q h : ℕ) {M M' : ℕ} (hMM : M ≤ M') : cosF U q M' h ≤ cosF U q M h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMM
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, cosF_succ]
    calc cosF U q (M + d) h * |Real.cos (Real.pi * h * (U : ℝ) ^ (M + d) / q)|
        ≤ cosF U q (M + d) h * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (cosF_nonneg _ _ _ _)
      _ ≤ cosF U q M h := by rw [mul_one]; exact ih (by omega)

/-- Splitting into blocks: $\prod_{i<mn_0} = \prod_{j<m}F(hU^{jn_0})$. -/
lemma cosF_block (U q n0 h : ℕ) (m : ℕ) :
    cosF U q (m * n0) h = ∏ j ∈ Finset.range m, cosF U q n0 (h * U ^ (j * n0)) := by
  induction m with
  | zero => simp [cosF]
  | succ m ih =>
    rw [Nat.succ_mul, Finset.prod_range_succ, ← ih]
    unfold cosF
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    push_cast
    rw [pow_add]
    ring

/-- Periodicity: $F(a + qk) = F(a)$ ($q \ne 0$). -/
lemma cosF_add_mul (U q n a k : ℕ) (hq : q ≠ 0) : cosF U q n (a + q * k) = cosF U q n a := by
  unfold cosF
  refine Finset.prod_congr rfl fun i _ => ?_
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have e : Real.pi * ((a + q * k : ℕ) : ℝ) * (U : ℝ) ^ i / q
      = Real.pi * a * (U : ℝ) ^ i / q + ((k * U ^ i : ℕ) : ℝ) * Real.pi := by
    push_cast
    field_simp
  rw [e, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma cosF_mod (U q n x : ℕ) (hq : q ≠ 0) : cosF U q n x = cosF U q n (x % q) := by
  conv_lhs => rw [← Nat.mod_add_div x q]
  exact cosF_add_mul U q n (x % q) (x / q) hq

/-- If $y < q$ and $cu \equiv 1 \pmod q$, then $((yu \bmod q)\,c) \bmod q = y$. -/
lemma mod_inv_aux {q c u y : ℕ} (hcu : c * u % q = 1) (hy : y < q) :
    y * u % q * c % q = y := by
  rw [Nat.mod_mul_mod, mul_assoc, mul_comm u c, ← Nat.mul_mod_mod, hcu, mul_one,
    Nat.mod_eq_of_lt hy]

/-- $h \mapsto hc \bmod q$ is a permutation of `Finset.Ioo 0 q` ($\gcd(c, q) = 1$). -/
lemma sum_Ioo_perm (q c : ℕ) (hcop : Nat.Coprime c q) (g : ℕ → ℝ) :
    ∑ h ∈ Finset.Ioo 0 q, g (h * c % q) = ∑ h ∈ Finset.Ioo 0 q, g h := by
  rcases Nat.lt_or_ge 1 q with hq1 | hq1
  · obtain ⟨u, -, hcu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hq1
    have huc : u * c % q = 1 := by rw [mul_comm]; exact hcu
    refine Finset.sum_nbij' (fun h => h * c % q) (fun y => y * u % q) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_Ioo] at hh ⊢
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ (by omega)⟩
      have : h * c % q * u % q = h := mod_inv_aux huc hh.2
      rw [h0, zero_mul, Nat.zero_mod] at this
      omega
    · intro y hy
      rw [Finset.mem_Ioo] at hy ⊢
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ (by omega)⟩
      have : y * u % q * c % q = y := mod_inv_aux hcu hy.2
      rw [h0, zero_mul, Nat.zero_mod] at this
      omega
    · intro h hh
      rw [Finset.mem_Ioo] at hh
      exact mod_inv_aux huc hh.2
    · intro y hy
      rw [Finset.mem_Ioo] at hy
      exact mod_inv_aux hcu hy.2
    · intro h _
      rfl
  · have : Finset.Ioo 0 q = ∅ := by
      ext h
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]
      omega
    simp [this]

/-- AM-GM: $\prod_{j<m}a_j \le \frac1m\sum_{j<m}a_j^m$ ($a_j \ge 0$, $m \ge 1$). -/
lemma prod_le_mean_pow (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∏ j ∈ Finset.range m, a j ≤ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, a j ^ m := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have key := Real.geom_mean_le_arith_mean_weighted (Finset.range m) (fun _ => (m : ℝ)⁻¹)
    (fun j => a j ^ m) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hmR])
    (fun j _ => pow_nonneg (ha j) m)
  rw [Finset.mul_sum]
  calc ∏ j ∈ Finset.range m, a j
      = ∏ j ∈ Finset.range m, (a j ^ m) ^ (m : ℝ)⁻¹ :=
        Finset.prod_congr rfl fun j _ => (Real.pow_rpow_inv_natCast (ha j) hm0).symm
    _ ≤ _ := key

end CH

/-! ## Module `U_CH` (the Hölder step, stages 1 and 2 of the proof of `OddNL.coverL`) -/

/-- The factors are at most 1, so $\Sigma$ is decreasing in $M$ ("the factors for $M > mn_0$ are at most 1" in stage 1). -/
lemma cosSum_anti (U q : ℕ) {M M' : ℕ} (h : M ≤ M') : cosSum U q M' ≤ cosSum U q M :=
  Finset.sum_le_sum fun x _ => CH.cosF_mono U q x h

/-- **Stage 2** (Hölder's inequality via AM-GM, with the permutation $r \mapsto U^{jn_0}r$). The written proof has $q = 2^\kappa$ and $U$ odd.
Here it is written with $\gcd(U, q) = 1$ (which includes the written proof's case). -/
lemma cosSum_block_le {U q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime U q) (n0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    cosSum U q (m * n0) ≤ ∑ h ∈ Finset.Ioo 0 q, cosF U q n0 h ^ m := by
  have hq0 : q ≠ 0 := by omega
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  -- for each $j$, the permutation $h \mapsto hU^{jn_0} \bmod q$ and periodicity leave the sum unchanged
  have hperm : ∀ j, ∑ h ∈ Finset.Ioo 0 q, cosF U q n0 (h * U ^ (j * n0)) ^ m
      = ∑ h ∈ Finset.Ioo 0 q, cosF U q n0 h ^ m := by
    intro j
    rw [← CH.sum_Ioo_perm q (U ^ (j * n0)) (Nat.Coprime.pow_left _ hcop)
      (fun h => cosF U q n0 h ^ m)]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [CH.cosF_mod U q n0 (h * U ^ (j * n0)) hq0]
  unfold cosSum
  calc ∑ h ∈ Finset.Ioo 0 q, cosF U q (m * n0) h
      = ∑ h ∈ Finset.Ioo 0 q, ∏ j ∈ Finset.range m, cosF U q n0 (h * U ^ (j * n0)) :=
        Finset.sum_congr rfl fun h _ => CH.cosF_block U q n0 h m
    _ ≤ ∑ h ∈ Finset.Ioo 0 q,
          (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, cosF U q n0 (h * U ^ (j * n0)) ^ m :=
        Finset.sum_le_sum fun h _ =>
          CH.prod_le_mean_pow m hm _ fun j => CH.cosF_nonneg _ _ _ _
    _ = (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
          ∑ h ∈ Finset.Ioo 0 q, cosF U q n0 (h * U ^ (j * n0)) ^ m := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (m : ℝ)⁻¹ * ∑ _j ∈ Finset.range m, ∑ h ∈ Finset.Ioo 0 q, cosF U q n0 h ^ m := by
        rw [Finset.sum_congr rfl fun j _ => hperm j]
    _ = ∑ h ∈ Finset.Ioo 0 q, cosF U q n0 h ^ m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm0,
          one_mul]

end Collatz.Buchi.R3.OddNL
