/-
Implementation of module `U_3T` of the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
Written proof: steps 0–2 and the total of the proof of Lemma `ChainDio.chain3TP`.
Steps 3 and 4 (the count of $\mathcal K_C$) are `p3_KC_count` of module `U_3TC`; nonnegativity of the rate and $\varphi'(t)/t \to 0$ are
`phi3T_spec` of module `U_Rate`; steps 1 and 2 use Lemma `ChainDio.chainDioInhP` of module `U_DioC` (`chainDioInhP`) and `gP_mono`.
All hypotheses: as in the statement `chain3TP_stmt` ($D \ge 8$, $a \ge 1$, $0 \le b \le D/2$, $c > 0$, $\alpha, \beta$ odd,
(P3′), Matveev's Cor. 2.3). `≺` does not appear.
Difference from the written proof: in step 0, "the elements with $k \le K'_\Delta$ are at most $\max(0, K'_\Delta)$" is counted as a subset of `[1, t]`.
Step 2 is split into two not by the value of $\sigma_k$ but by the order of the exponents ($\sigma_k = \alpha$ if $m'_k < m_k$, $\sigma_k = \beta$
if $m_k < m'_k$) (the same split; when $\alpha = \beta$ the two groups are still counted separately, so the bound is the same as in the written proof).
-/
import CollatzProof.Buchi.R3.ChainDio.Statements
import CollatzProof.Buchi.R3.ChainDio.U_3TC
import CollatzProof.Buchi.R3.ChainDio.U_Rate

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

namespace U3T

/-- Step 0, the count: in a subset of `[1, t]`, the elements with `(k : ℤ) ≤ K` number at most `max 0 K`. -/
theorem card_filter_le_ceil (s : Finset ℕ) (t : ℕ) (hs : s ⊆ Finset.Icc 1 t) (K : ℤ) :
    (((s.filter (fun k : ℕ => (k : ℤ) ≤ K)).card : ℕ) : ℝ) ≤ max 0 (K : ℝ) := by
  have hsub : s.filter (fun k : ℕ => (k : ℤ) ≤ K) ⊆ Finset.Icc 1 K.toNat := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have h1 := (Finset.mem_Icc.mp (hs hk.1)).1
    have h2 := hk.2
    rw [Finset.mem_Icc]
    omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hK : ((K.toNat : ℕ) : ℝ) ≤ max 0 (K : ℝ) := by
    rcases le_or_gt 0 K with h | h
    · have h' : ((K.toNat : ℕ) : ℤ) = K := Int.toNat_of_nonneg h
      have h'' : ((K.toNat : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast h'
      rw [h'']
      exact le_max_right _ _
    · have h0 : K.toNat = 0 := by omega
      rw [h0]
      simp
  have hc' : (((s.filter (fun k : ℕ => (k : ℤ) ≤ K)).card : ℕ) : ℝ) ≤ ((K.toNat : ℕ) : ℝ) := by
    exact_mod_cast (le_trans hc (by omega))
  exact le_trans hc' hK

/-- Step 0, the threshold: if `⌈log_D X⌉ < k`, `X > 0`, `D ≥ 8`, then `X < D^k`. -/
theorem lt_pow_of_ceil_logb_lt {D : ℕ} (hD : 8 ≤ D) {X : ℝ} (hX : 0 < X) {k : ℕ}
    (hk : ⌈Real.logb D X⌉ < (k : ℤ)) : X < (D : ℝ) ^ k := by
  have h1 : Real.logb D X < k := by
    have hle := Int.le_ceil (Real.logb D X)
    have h2 : ((⌈Real.logb D X⌉ : ℤ) : ℝ) < ((k : ℤ) : ℝ) := by exact_mod_cast hk
    push_cast at h2
    linarith
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (by omega : 1 < D)
  rw [Real.logb_lt_iff_lt_rpow hD1 hX, Real.rpow_natCast] at h1
  exact h1

/-- Step 0, the form of ($*'$): if the chain point `y k` (`1 ≤ k ≤ t`) is near $a3^n$ and $2aY < D^k$, then
$Y(x+1) < 3^n$ (step 0 of the written proof: $3^{n_k} \ge y_k/(2a) \ge D^k(x+1)/(2a)$). -/
theorem three_pow_gt {D a : ℕ} {b : ℝ} {x t : ℕ} {y : ℕ → ℕ} (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hch : IsChain D x t y) {k n : ℕ} (hk1 : 1 ≤ k)
    (hkt : k ≤ t) (hw : |(y k : ℝ) - a * (3 : ℝ) ^ n| ≤ b * (x + 1)) {Y : ℝ}
    (hY : 2 * a * Y < (D : ℝ) ^ k) : Y * (x + 1) < (3 : ℝ) ^ n := by
  have hFD : D * (x + 1) ≤ y k := isChain_FD hch k hk1 hkt
  have hsc := (dioP_scale (a := a) hb0 hb hFD hw).1
  have hlow := isChain_lower hch k hk1 hkt
  have hlowR : (D : ℝ) ^ k * (x + 1) ≤ (y k : ℝ) := by exact_mod_cast hlow
  have hx : (0 : ℝ) < x + 1 := by positivity
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : 2 * a * Y * (x + 1) < (D : ℝ) ^ k * (x + 1) := mul_lt_mul_of_pos_right hY hx
  have h2 : (2 * a) * (Y * (x + 1)) < (2 * a) * (3 : ℝ) ^ n := by
    have : 2 * a * Y * (x + 1) = (2 * a) * (Y * (x + 1)) := by ring
    linarith
  exact lt_of_mul_lt_mul_left h2 (by positivity)

end U3T

open U3T in
theorem chain3TP : chain3TP_stmt := by
  intro hM D a b c α β hD ha hb0 hb hc hα hβ H hH
  obtain ⟨hφ0, hφt⟩ := phi3T_spec (D := D) (a := a) (c := c) hD ha hc hα hβ
  refine ⟨hφ0, hφt, ?_⟩
  intro x t y ht hch s hs hsH
  classical
  -- Witnesses (from (P3′); 0 outside `s`)
  have hw0 : ∀ k, ∃ n m m' : ℕ, k ∈ s → (|(y k : ℝ) - a * (3 : ℝ) ^ n| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n - α * (2 : ℝ) ^ m - β * (2 : ℝ) ^ m'| ≤ c * x) := by
    intro k
    by_cases hk : k ∈ s
    · have hk' := Finset.mem_Icc.mp (hs hk)
      obtain ⟨n, m, m', h⟩ := hH (y k) x (hsH k hk) (isChain_FD hch k hk'.1 hk'.2)
      exact ⟨n, m, m', fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose n m m' hw using hw0
  -- Quantities ($\Delta$, $\mu$, $M'_\Delta$, $K'_\Delta$, $A'^*_\Delta$)
  set Δ : ℕ := Delta t with hΔ
  set μ : ℝ := max |(α : ℝ)| |(β : ℝ)| with hμ
  set M : ℝ := c * (6 * (2 * (D : ℝ)) ^ Δ + 1) with hMdef
  set K : ℤ := ⌈Real.logb D (2 * a * (c + μ * M))⌉ with hK
  set Astar : ℝ := Real.logb 2 (μ * (1 + 6 * (2 * (D : ℝ)) ^ Δ)) + 2 +
    Real.logb 2 (2 + (Δ : ℝ) * Real.logb 3 (2 * D)) with hAstar
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hcμM : 0 < c + μ * M := by have := mul_nonneg hμ0 hM0; linarith
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hx0 : (0 : ℝ) ≤ x := by positivity
  -- Step 0, ($*'$): if `K < k` then $(c + \mu M)(x+1) < 3^{n_k}$
  have hstar : ∀ k ∈ s, K < (k : ℤ) → (c + μ * M) * (x + 1) < (3 : ℝ) ^ n k := by
    intro k hk hKk
    have hk' := Finset.mem_Icc.mp (hs hk)
    have hX : 0 < 2 * (a : ℝ) * (c + μ * M) := by positivity
    have hlt := lt_pow_of_ceil_logb_lt hD hX hKk
    exact three_pow_gt ha hb0 hb hch hk'.1 hk'.2 (hw k hk).1 hlt
  -- The five groups (step 0, $\mathcal K_A$ of step 1, two parts of $\mathcal K_B$ of step 2, $\mathcal K_C$ of step 3)
  set s0 := s.filter (fun k : ℕ => (k : ℤ) ≤ K) with hs0
  set sA := s.filter (fun k : ℕ => K < (k : ℤ) ∧ m k = m' k) with hsA
  set sB1 := s.filter (fun k : ℕ => K < (k : ℤ) ∧ m' k < m k ∧ (2 : ℝ) ^ m' k ≤ M * x) with hsB1
  set sB2 := s.filter (fun k : ℕ => K < (k : ℤ) ∧ m k < m' k ∧ (2 : ℝ) ^ m k ≤ M * x) with hsB2
  set sC := s.filter (fun k : ℕ => K < (k : ℤ) ∧ m k ≠ m' k ∧ M * x < (2 : ℝ) ^ min (m k) (m' k))
    with hsC
  have hcover : s ⊆ s0 ∪ sA ∪ sB1 ∪ sB2 ∪ sC := by
    intro k hk
    simp only [hs0, hsA, hsB1, hsB2, hsC, Finset.mem_union, Finset.mem_filter]
    by_cases h0 : (k : ℤ) ≤ K
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hk, h0⟩)))
    · have hKk : K < (k : ℤ) := lt_of_not_ge h0
      by_cases hmm : m k = m' k
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hk, hKk, hmm⟩)))
      · rcases lt_or_gt_of_ne hmm with hlt | hgt
        · by_cases hB : (2 : ℝ) ^ m k ≤ M * x
          · exact Or.inl (Or.inr ⟨hk, hKk, hlt, hB⟩)
          · refine Or.inr ⟨hk, hKk, hmm, ?_⟩
            rw [min_eq_left (le_of_lt hlt)]
            exact lt_of_not_ge hB
        · by_cases hB : (2 : ℝ) ^ m' k ≤ M * x
          · exact Or.inl (Or.inl (Or.inr ⟨hk, hKk, hgt, hB⟩))
          · refine Or.inr ⟨hk, hKk, hmm, ?_⟩
            rw [min_eq_right (le_of_lt hgt)]
            exact lt_of_not_ge hB
  have hcard : s.card ≤ s0.card + sA.card + sB1.card + sB2.card + sC.card := by
    refine le_trans (Finset.card_le_card hcover) ?_
    refine le_trans (Finset.card_union_le _ _) ?_
    refine Nat.add_le_add_right (le_trans (Finset.card_union_le _ _) ?_) _
    refine Nat.add_le_add_right (le_trans (Finset.card_union_le _ _) ?_) _
    exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hsub : ∀ {P : ℕ → Prop} [DecidablePred P], s.filter P ⊆ Finset.Icc 1 t :=
    fun {_} [_] => le_trans (Finset.filter_subset _ _) hs
  -- Step 0
  have h0 : (s0.card : ℝ) ≤ max 0 (K : ℝ) := card_filter_le_ceil s t hs K
  -- Step 1 ($\mathcal K_A$: $m_k = m'_k$, $\gamma = \alpha + \beta$, $c' = c$)
  have hA : (sA.card : ℝ) ≤ 1 + max 0 (gP D t a c) := by
    rcases sA.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
    · rw [he]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hwA : ∀ k ∈ sA, |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
        |(3 : ℝ) ^ n k - ((α : ℝ) + β) * (2 : ℝ) ^ m k| ≤ c * x := by
      intro k hk
      rw [hsA, Finset.mem_filter] at hk
      obtain ⟨h1, h2⟩ := hw k hk.1
      refine ⟨h1, ?_⟩
      have he : (3 : ℝ) ^ n k - ((α : ℝ) + β) * (2 : ℝ) ^ m k =
          (3 : ℝ) ^ n k - α * (2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k := by rw [hk.2.2]; ring
      rw [he]; exact h2
    have hγ : 0 < (α : ℝ) + β := by
      have hk0' := hk0
      rw [hsA, Finset.mem_filter] at hk0'
      have hs1 := hstar k0 hk0'.1 hk0'.2.1
      have hab := abs_le.mp (hwA k0 hk0).2
      have hcx : c * x ≤ (c + μ * M) * (x + 1) := by nlinarith [mul_nonneg hμ0 hM0]
      have hpos : 0 < ((α : ℝ) + β) * (2 : ℝ) ^ m k0 := by linarith [hab.2]
      exact pos_of_mul_pos_left hpos (by positivity)
    exact (chainDioInhP hM D a b ((α : ℝ) + β) c hD ha hb0 hb hγ hc x t y ht hch sA n m hsub
      hwA).2
  -- Step 2 ($\mathcal K_B$, $m'_k < m_k$: $\sigma_k = \alpha$, $c' = c + \mu M$)
  have hB1 : (sB1.card : ℝ) ≤ 1 + max 0 (gP D t a (c + μ * M)) := by
    rcases sB1.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
    · rw [he]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hwB : ∀ k ∈ sB1, |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
        |(3 : ℝ) ^ n k - (α : ℝ) * (2 : ℝ) ^ m k| ≤ (c + μ * M) * x := by
      intro k hk
      rw [hsB1, Finset.mem_filter] at hk
      obtain ⟨h1, h2⟩ := hw k hk.1
      refine ⟨h1, ?_⟩
      have hβμ : |(β : ℝ)| * (2 : ℝ) ^ m' k ≤ μ * (M * x) :=
        mul_le_mul (le_max_right _ _) hk.2.2.2 (by positivity) hμ0
      have htri : |(3 : ℝ) ^ n k - (α : ℝ) * (2 : ℝ) ^ m k| ≤
          |(3 : ℝ) ^ n k - α * (2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k| + |(β : ℝ) * (2 : ℝ) ^ m' k| := by
        have := abs_add_le ((3 : ℝ) ^ n k - α * (2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k)
          ((β : ℝ) * (2 : ℝ) ^ m' k)
        have he : (3 : ℝ) ^ n k - α * (2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k +
            (β : ℝ) * (2 : ℝ) ^ m' k = (3 : ℝ) ^ n k - (α : ℝ) * (2 : ℝ) ^ m k := by ring
        rw [he] at this; exact this
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m' k)] at htri
      nlinarith
    have hγ : 0 < (α : ℝ) := by
      have hk0' := hk0
      rw [hsB1, Finset.mem_filter] at hk0'
      have hs1 := hstar k0 hk0'.1 hk0'.2.1
      have hab := abs_le.mp (hwB k0 hk0).2
      have hpos : 0 < (α : ℝ) * (2 : ℝ) ^ m k0 := by nlinarith
      exact pos_of_mul_pos_left hpos (by positivity)
    exact (chainDioInhP hM D a b (α : ℝ) (c + μ * M) hD ha hb0 hb hγ hcμM x t y ht hch sB1 n m
      hsub hwB).2
  -- Step 2 ($\mathcal K_B$, $m_k < m'_k$: $\sigma_k = \beta$, $c' = c + \mu M$)
  have hB2 : (sB2.card : ℝ) ≤ 1 + max 0 (gP D t a (c + μ * M)) := by
    rcases sB2.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
    · rw [he]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hwB : ∀ k ∈ sB2, |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
        |(3 : ℝ) ^ n k - (β : ℝ) * (2 : ℝ) ^ m' k| ≤ (c + μ * M) * x := by
      intro k hk
      rw [hsB2, Finset.mem_filter] at hk
      obtain ⟨h1, h2⟩ := hw k hk.1
      refine ⟨h1, ?_⟩
      have hαμ : |(α : ℝ)| * (2 : ℝ) ^ m k ≤ μ * (M * x) :=
        mul_le_mul (le_max_left _ _) hk.2.2.2 (by positivity) hμ0
      have htri : |(3 : ℝ) ^ n k - (β : ℝ) * (2 : ℝ) ^ m' k| ≤
          |(3 : ℝ) ^ n k - α * (2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k| + |(α : ℝ) * (2 : ℝ) ^ m k| := by
        have := abs_add_le ((3 : ℝ) ^ n k - α * (2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k)
          ((α : ℝ) * (2 : ℝ) ^ m k)
        have he : (3 : ℝ) ^ n k - α * (2 : ℝ) ^ m k - β * (2 : ℝ) ^ m' k +
            (α : ℝ) * (2 : ℝ) ^ m k = (3 : ℝ) ^ n k - (β : ℝ) * (2 : ℝ) ^ m' k := by ring
        rw [he] at this; exact this
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m k)] at htri
      nlinarith
    have hγ : 0 < (β : ℝ) := by
      have hk0' := hk0
      rw [hsB2, Finset.mem_filter] at hk0'
      have hs1 := hstar k0 hk0'.1 hk0'.2.1
      have hab := abs_le.mp (hwB k0 hk0).2
      have hpos : 0 < (β : ℝ) * (2 : ℝ) ^ m' k0 := by nlinarith
      exact pos_of_mul_pos_left hpos (by positivity)
    exact (chainDioInhP hM D a b (β : ℝ) (c + μ * M) hD ha hb0 hb hγ hcμM x t y ht hch sB2 n m'
      hsub hwB).2
  -- Steps 3 and 4 ($\mathcal K_C$: module `U_3TC`)
  have hC : (sC.card : ℝ) ≤ (⌈(t : ℝ) / (Δ : ℝ)⌉₊ : ℝ) + 2 * Astar * (1 + max 0 (gP D t a c)) := by
    refine p3_KC_count hM hD ha hb0 hb hc hα hβ ht hch sC hsub n m m' ?_ ?_ ?_ ?_
    · intro k hk
      rw [hsC, Finset.mem_filter] at hk
      exact hw k hk.1
    · intro k hk
      rw [hsC, Finset.mem_filter] at hk
      exact hk.2.2.1
    · intro k hk
      rw [hsC, Finset.mem_filter] at hk
      exact hk.2.2.2
    · intro k hk
      rw [hsC, Finset.mem_filter] at hk
      exact hstar k hk.1 hk.2.1
  -- Total (steps 1 and 2 are aligned to $c' = c + \mu M$ by `gP_mono`)
  have hmono : max 0 (gP D t a c) ≤ max 0 (gP D t a (c + μ * M)) :=
    max_le_max le_rfl (gP_mono D hD t t a a c (c + μ * M) le_rfl ha0 le_rfl hc
      (by have := mul_nonneg hμ0 hM0; linarith))
  have hcardR : (s.card : ℝ) ≤ (s0.card : ℝ) + sA.card + sB1.card + sB2.card + sC.card := by
    exact_mod_cast hcard
  show (s.card : ℝ) ≤ max 0 (K : ℝ) + 3 * (1 + max 0 (gP D t a (c + μ * M))) +
    2 * Astar * (1 + max 0 (gP D t a c)) + (⌈(t : ℝ) / (Δ : ℝ)⌉₊ : ℝ)
  linarith

end Collatz.Buchi.R3.ChainDio
