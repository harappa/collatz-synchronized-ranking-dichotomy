/-
Synchronized ranking functions bound excursions: a theorem for a general map `f`, stated in value form,
and its corollary for the Collatz map. Below, `s` is the number of states of the automaton.

* Lemma 3.1 (value form): `Φ m < k^s (k m + 1)`.
* Lemma 3.2 (b) (value form, assuming finite fibres): if every value has a finite preimage, then `m < k^s (k Φ(m) + 1)`.
* Theorem: if `Φ (f n) < Φ n` outside a finite set `F` and `n ≤ c f n`, then the values of the orbit before it enters `F` satisfy
  `f^j n < k^s (k (k^s (k n + 1)) + 1)` (excursions are linearly bounded).
* Corollary 3.5: the Collatz map `T` (`F = {0,1,2}`, `c = 2`).
The constants are slightly coarser than `k^s` and `k^{2s}` (because of the factor `k n + 1` in passing from digit bounds to value bounds).
-/
import CollatzProof.Buchi.LemmaB
import Mathlib.Data.Set.Finite.Basic

namespace Collatz.Buchi

variable {σ : Type*} [Fintype σ] {k : ℕ}

/-- Lemma 3.1 (value form). -/
theorem phi_lt {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k) (hM : GraphRecognizedBy k Φ M)
    (m : ℕ) : Φ m < k ^ Fintype.card σ * (k * m + 1) :=
  lt_of_len_le hk (len_phi_le hk hM m)

/-- If every fibre is finite, then `Φ → ∞`. -/
lemma tendsto_of_fibers {Φ : ℕ → ℕ} (hfib : ∀ v, (Φ ⁻¹' {v}).Finite) :
    ∀ B, ∃ N, ∀ n, N ≤ n → B < Φ n := by
  intro B
  have hfin : {n | Φ n ≤ B}.Finite := by
    have : {n | Φ n ≤ B} = ⋃ v ∈ Finset.range (B + 1), Φ ⁻¹' {v} := by
      ext n; simp
    rw [this]
    exact Set.Finite.biUnion (Finset.finite_toSet _) (fun v _ => hfib v)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra h
  have : n ≤ N := hN (Nat.le_of_not_lt h)
  omega

/-- Lemma 3.2 (b) (value form). -/
theorem lt_phi {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k) (hM : GraphRecognizedBy k Φ M)
    (hfib : ∀ v, (Φ ⁻¹' {v}).Finite) (m : ℕ) :
    m < k ^ Fintype.card σ * (k * Φ m + 1) :=
  lt_of_len_le hk (len_le_len_phi hk hM (tendsto_of_fibers hfib) m)

/-- From (H1) and (H2), every value `m` is at most `c^{Φ m} max F`. -/
lemma le_pow_rank (f : ℕ → ℕ) (F : Finset ℕ) {c : ℕ} (hc : 1 ≤ c) {Φ : ℕ → ℕ}
    (H1 : ∀ n, n ∉ F → Φ (f n) < Φ n) (H2 : ∀ n, n ≤ c * f n) :
    ∀ m, m ≤ c ^ Φ m * F.sup id := by
  have key : ∀ v, ∀ m, Φ m = v → m ≤ c ^ v * F.sup id := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro m hv
      by_cases hm : m ∈ F
      · have h1 : m ≤ F.sup id := Finset.le_sup (f := id) hm
        have h2 : 1 ≤ c ^ v := Nat.one_le_pow _ _ hc
        calc m ≤ F.sup id := h1
          _ = 1 * F.sup id := (one_mul _).symm
          _ ≤ c ^ v * F.sup id := Nat.mul_le_mul_right _ h2
      · have hlt : Φ (f m) < v := hv ▸ H1 m hm
        have hf := ih _ hlt (f m) rfl
        have hpow : c * c ^ Φ (f m) ≤ c ^ v := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right hc hlt
        calc m ≤ c * f m := H2 m
          _ ≤ c * (c ^ Φ (f m) * F.sup id) := Nat.mul_le_mul_left _ hf
          _ = (c * c ^ Φ (f m)) * F.sup id := by ring
          _ ≤ c ^ v * F.sup id := Nat.mul_le_mul_right _ hpow
  exact fun m => key _ m rfl

/-- **Theorem C = Theorem 3.4**: a synchronized ranking function bounds excursions linearly. -/
theorem excursion_bound {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k)
    (hM : GraphRecognizedBy k Φ M) (f : ℕ → ℕ) (F : Finset ℕ) {c : ℕ} (hc : 1 ≤ c)
    (H1 : ∀ n, n ∉ F → Φ (f n) < Φ n) (H2 : ∀ n, n ≤ c * f n) (n j : ℕ)
    (hout : ∀ i, i < j → f^[i] n ∉ F) :
    f^[j] n < k ^ Fintype.card σ * (k * (k ^ Fintype.card σ * (k * n + 1)) + 1) := by
  -- finiteness of the fibres
  have hfib : ∀ v, (Φ ⁻¹' {v}).Finite := by
    intro v
    apply (Set.finite_le_nat (c ^ v * F.sup id)).subset
    intro m hm
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hm
    have := le_pow_rank f F hc H1 H2 m
    rw [hm] at this
    exact this
  -- Φ does not increase along the orbit
  have hmono : ∀ i, i ≤ j → Φ (f^[i] n) ≤ Φ n := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      exact le_trans (le_of_lt (H1 _ (hout i (by omega)))) (ih (by omega))
  have h1 := lt_phi hk hM hfib (f^[j] n)
  have h2 := phi_lt hk hM n
  have h3 := hmono j le_rfl
  calc f^[j] n < k ^ Fintype.card σ * (k * Φ (f^[j] n) + 1) := h1
    _ ≤ k ^ Fintype.card σ * (k * (k ^ Fintype.card σ * (k * n + 1)) + 1) := by
        apply Nat.mul_le_mul_left; apply Nat.add_le_add_right; apply Nat.mul_le_mul_left; omega

/-- **Corollary 3.5**: the Collatz map `T` has no natural-number-valued ranking function synchronized in base `k` (derived from the theorem `excursion_bound`). -/
theorem lemmaB_via_general {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k)
    (hM : GraphRecognizedBy k Φ M) : ¬ ∀ n, 2 < n → Φ (T n) < Φ n := by
  intro hdesc
  have H1 : ∀ n, n ∉ ({0, 1, 2} : Finset ℕ) → Φ (T n) < Φ n := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact hdesc n (by omega)
  have H2 : ∀ n, n ≤ 2 * T n := by intro n; unfold T; split_ifs <;> omega
  set K := k ^ Fintype.card σ * (k * (k ^ Fintype.card σ * (k + 1)) + 1) with hK
  obtain ⟨a, ha, hbig⟩ := exists_three_pow_gt K
  have hout : ∀ i, i < a → T^[i] (2 ^ a - 1) ∉ ({0, 1, 2} : Finset ℕ) := by
    intro i hi
    have := two_pow_le_T_iter a i (by omega)
    have h4 : 4 ≤ 2 ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have hb := excursion_bound hk hM T {0, 1, 2} (by norm_num) H1 H2 (2 ^ a - 1) a hout
  rw [T_iter_mersenne a a le_rfl] at hb
  simp only [Nat.sub_self, pow_zero, mul_one] at hb
  have hn1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have e : k * (2 ^ a - 1) + 1 ≤ (k + 1) * 2 ^ a := by
    have : k * (2 ^ a - 1) ≤ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  have hKbound : k ^ Fintype.card σ * (k * (k ^ Fintype.card σ * (k * (2 ^ a - 1) + 1)) + 1)
      ≤ K * 2 ^ a := by
    have e2 : k ^ Fintype.card σ * (k * (2 ^ a - 1) + 1) ≤ k ^ Fintype.card σ * (k + 1) * 2 ^ a := by
      calc k ^ Fintype.card σ * (k * (2 ^ a - 1) + 1)
          ≤ k ^ Fintype.card σ * ((k + 1) * 2 ^ a) := Nat.mul_le_mul_left _ e
        _ = k ^ Fintype.card σ * (k + 1) * 2 ^ a := by ring
    calc k ^ Fintype.card σ * (k * (k ^ Fintype.card σ * (k * (2 ^ a - 1) + 1)) + 1)
        ≤ k ^ Fintype.card σ * (k * (k ^ Fintype.card σ * (k + 1) * 2 ^ a) + 2 ^ a) := by
          apply Nat.mul_le_mul_left; apply Nat.add_le_add _ hn1
          exact Nat.mul_le_mul_left _ e2
      _ = K * 2 ^ a := by rw [hK]; ring
  omega

end Collatz.Buchi
