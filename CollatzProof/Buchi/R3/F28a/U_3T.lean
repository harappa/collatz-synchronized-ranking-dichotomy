/-
Implementation of module `U_3T` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: stages 0–2 of the proof of lemma `F28a.chain3T_stmt` in the written proof and the total, and corollary `F28a.chain3TEx_stmt`. The original orientation of the mirror image `ChainDio.U_3T`.
Stages 3 and 4 (counting $\mathcal K_C$) use `p3o_KC_count` of module `U_3TC`, the nonnegativity of the rate and $\varphi(t)/t \to 0$ use `phi3o_spec` of module `U_RATEO`,
stages 1 and 2 use lemma `F28a.chainDioInh_stmt` of module `U_DIO2B` (`chainDioInh_thm`) and `gO_mono_thm`, and ($*$) of stage 0 uses
`dio_scale` of module `U_DIO2A` and the base lemma `isChain_lower`.
All hypotheses: as in the statement `chain3T_stmt` ($D \ge 8$, $a \ge 1$, $0 \le b \le D/2$, $c > 0$, $3 \nmid \alpha$, $3 \nmid \beta$,
(P3), and Matveev's Corollary 2.3). `≺` does not occur.
Differences from the written proof: "the elements with $k \le K_\Delta$ number at most $K_\Delta$" in stage 0 is counted for a subset of `[1, t]`, giving at most $\max(0, K_\Delta)$
(the adjusted rate). Stage 2 is split into two not by the value of $\sigma_k$ but by the comparison of the exponents ($\sigma_k = \alpha$ if $n'_k < n_k$,
$\sigma_k = \beta$ if $n_k < n'_k$) (the same split; even when $\alpha = \beta$ the two sets are counted separately, so the bound is
the same as in the written proof). Corollary `F28a.chain3TEx_stmt` just checks (P3) and passes it to lemma `F28a.chain3T_stmt` (as in the written proof).
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_3TC
import CollatzProof.Buchi.R3.F28a.U_DIO2A
import CollatzProof.Buchi.R3.F28a.U_DIO2B
import CollatzProof.Buchi.R3.F28a.U_RATEO
import CollatzProof.Buchi.R3.TransCh.U_Count

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a.U3T

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh
open Collatz.Buchi.R3.F28a

/-- Count for stage 0: a subset of `[1, t]` has at most `max 0 K` elements `k` with `(k : ℤ) ≤ K`. -/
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

/-- Threshold for stage 0: if `⌈log_D X⌉ < k`, `X > 0` and `D ≥ 8`, then `X < D^k`. -/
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

/-- The form of ($*$) in stage 0: if a chain point `y k` (`1 ≤ k ≤ t`) is near $a2^m$ and $2aY < D^k$, then
$Y(x+1) < 2^m$ (stage 0 of the paper's proof: $2^{m_k} \ge y_k/(2a) \ge D^k(x+1)/(2a)$). -/
theorem two_pow_gt {D a : ℕ} {b : ℝ} {x t : ℕ} {y : ℕ → ℕ} (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ (D : ℝ) / 2) (hch : IsChain D x t y) {k m : ℕ} (hk1 : 1 ≤ k)
    (hkt : k ≤ t) (hw : |(y k : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1)) {Y : ℝ}
    (hY : 2 * a * Y < (D : ℝ) ^ k) : Y * (x + 1) < (2 : ℝ) ^ m := by
  have hFD : D * (x + 1) ≤ y k := isChain_FD hch k hk1 hkt
  have hsc := (dio_scale (a := a) hb0 hb hFD hw).1
  have hlow := isChain_lower hch k hk1 hkt
  have hlowR : (D : ℝ) ^ k * (x + 1) ≤ (y k : ℝ) := by exact_mod_cast hlow
  have hx : (0 : ℝ) < x + 1 := by positivity
  have h1 : 2 * a * Y * (x + 1) < (D : ℝ) ^ k * (x + 1) := mul_lt_mul_of_pos_right hY hx
  have h2 : (2 * a) * (Y * (x + 1)) < (2 * a) * (2 : ℝ) ^ m := by
    have : 2 * a * Y * (x + 1) = (2 * a) * (Y * (x + 1)) := by ring
    linarith
  exact lt_of_mul_lt_mul_left h2 (by positivity)

/-- An integer prime to 3 is nonzero. -/
theorem ne_zero_of_not_dvd {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) : z ≠ 0 := by
  rintro rfl
  exact hz (dvd_zero 3)

end Collatz.Buchi.R3.F28a.U3T

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

open U3T in
theorem chain3T_thm : chain3T_stmt := by
  intro hM D a b c α β hD ha hb0 hb hc hα hβ H hH
  obtain ⟨hφ0, hφt⟩ := phi3o_spec (D := D) (a := a) (c := c) hD ha hc (ne_zero_of_not_dvd hα)
    (ne_zero_of_not_dvd hβ)
  refine ⟨hφ0, hφt, ?_⟩
  intro x t y ht hch s hs hsH
  classical
  -- witnesses (from (P3); 0 outside `s`)
  have hw0 : ∀ k, ∃ m n n' : ℕ, k ∈ s → (|(y k : ℝ) - a * (2 : ℝ) ^ m| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ m - α * (3 : ℝ) ^ n - β * (3 : ℝ) ^ n'| ≤ c * x) := by
    intro k
    by_cases hk : k ∈ s
    · have hk' := Finset.mem_Icc.mp (hs hk)
      obtain ⟨m, n, n', h⟩ := hH (y k) x (hsH k hk) (isChain_FD hch k hk'.1 hk'.2)
      exact ⟨m, n, n', fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose m n n' hw using hw0
  -- the quantities ($\Delta$, $\mu$, $M_\Delta$, $K_\Delta$, $A^*_\Delta$ of the paper's proof of `F28a.chain3T_stmt`)
  set Δ : ℕ := ChainDio.Delta t with hΔ
  set μ : ℝ := max |(α : ℝ)| |(β : ℝ)| with hμ
  set M : ℝ := c * (6 * (2 * (D : ℝ)) ^ Δ + 1) with hMdef
  set K : ℤ := ⌈Real.logb D (2 * a * (c + μ * M))⌉ with hK
  set Astar : ℝ := Real.logb 3 (μ * (1 + 6 * (2 * (D : ℝ)) ^ Δ)) + 1 +
    Real.logb 3 (3 + (Δ : ℝ) * Real.logb 2 (2 * D)) with hAstar
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hcμM : 0 < c + μ * M := by have := mul_nonneg hμ0 hM0; linarith
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hx0 : (0 : ℝ) ≤ x := by positivity
  -- ($*$) of stage 0: if `K < k`, then $(c + \mu M)(x+1) < 2^{m_k}$
  have hstar : ∀ k ∈ s, K < (k : ℤ) → (c + μ * M) * (x + 1) < (2 : ℝ) ^ m k := by
    intro k hk hKk
    have hk' := Finset.mem_Icc.mp (hs hk)
    have hX : 0 < 2 * (a : ℝ) * (c + μ * M) := by positivity
    have hlt := lt_pow_of_ceil_logb_lt hD hX hKk
    exact two_pow_gt ha hb0 hb hch hk'.1 hk'.2 (hw k hk).1 hlt
  -- the five sets (stage 0, $\mathcal K_A$ of stage 1, two sets $\mathcal K_B$ of stage 2, $\mathcal K_C$ of stage 3)
  set s0 := s.filter (fun k : ℕ => (k : ℤ) ≤ K) with hs0
  set sA := s.filter (fun k : ℕ => K < (k : ℤ) ∧ n k = n' k) with hsA
  set sB1 := s.filter (fun k : ℕ => K < (k : ℤ) ∧ n' k < n k ∧ (3 : ℝ) ^ n' k ≤ M * x) with hsB1
  set sB2 := s.filter (fun k : ℕ => K < (k : ℤ) ∧ n k < n' k ∧ (3 : ℝ) ^ n k ≤ M * x) with hsB2
  set sC := s.filter (fun k : ℕ => K < (k : ℤ) ∧ n k ≠ n' k ∧ M * x < (3 : ℝ) ^ min (n k) (n' k))
    with hsC
  have hcover : s ⊆ s0 ∪ sA ∪ sB1 ∪ sB2 ∪ sC := by
    intro k hk
    simp only [hs0, hsA, hsB1, hsB2, hsC, Finset.mem_union, Finset.mem_filter]
    by_cases h0 : (k : ℤ) ≤ K
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hk, h0⟩)))
    · have hKk : K < (k : ℤ) := lt_of_not_ge h0
      by_cases hnn : n k = n' k
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hk, hKk, hnn⟩)))
      · rcases lt_or_gt_of_ne hnn with hlt | hgt
        · by_cases hB : (3 : ℝ) ^ n k ≤ M * x
          · exact Or.inl (Or.inr ⟨hk, hKk, hlt, hB⟩)
          · refine Or.inr ⟨hk, hKk, hnn, ?_⟩
            rw [min_eq_left (le_of_lt hlt)]
            exact lt_of_not_ge hB
        · by_cases hB : (3 : ℝ) ^ n' k ≤ M * x
          · exact Or.inl (Or.inl (Or.inr ⟨hk, hKk, hgt, hB⟩))
          · refine Or.inr ⟨hk, hKk, hnn, ?_⟩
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
  -- stage 0
  have h0 : (s0.card : ℝ) ≤ max 0 (K : ℝ) := card_filter_le_ceil s t hs K
  -- stage 1 ($\mathcal K_A$: $n_k = n'_k$, $\gamma = \alpha + \beta$, $c' = c$)
  have hA : (sA.card : ℝ) ≤ 1 + max 0 (gO D t a c) := by
    rcases sA.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
    · rw [he]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hwA : ∀ k ∈ sA, |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
        |(2 : ℝ) ^ m k - ((α : ℝ) + β) * (3 : ℝ) ^ n k| ≤ c * x := by
      intro k hk
      rw [hsA, Finset.mem_filter] at hk
      obtain ⟨h1, h2⟩ := hw k hk.1
      refine ⟨h1, ?_⟩
      have he : (2 : ℝ) ^ m k - ((α : ℝ) + β) * (3 : ℝ) ^ n k =
          (2 : ℝ) ^ m k - α * (3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k := by rw [hk.2.2]; ring
      rw [he]; exact h2
    have hγ : 0 < (α : ℝ) + β := by
      have hk0' := hk0
      rw [hsA, Finset.mem_filter] at hk0'
      have hs1 := hstar k0 hk0'.1 hk0'.2.1
      have hab := abs_le.mp (hwA k0 hk0).2
      have hcx : c * x ≤ (c + μ * M) * (x + 1) := by nlinarith [mul_nonneg hμ0 hM0]
      have hpos : 0 < ((α : ℝ) + β) * (3 : ℝ) ^ n k0 := by linarith [hab.2]
      exact pos_of_mul_pos_left hpos (by positivity)
    exact (chainDioInh_thm hM D a b ((α : ℝ) + β) c hD ha hb0 hb hγ hc x t y ht hch sA m n hsub
      hwA).2
  -- stage 2 ($\mathcal K_B$, $n'_k < n_k$: $\sigma_k = \alpha$, $c' = c + \mu M$)
  have hB1 : (sB1.card : ℝ) ≤ 1 + max 0 (gO D t a (c + μ * M)) := by
    rcases sB1.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
    · rw [he]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hwB : ∀ k ∈ sB1, |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
        |(2 : ℝ) ^ m k - (α : ℝ) * (3 : ℝ) ^ n k| ≤ (c + μ * M) * x := by
      intro k hk
      rw [hsB1, Finset.mem_filter] at hk
      obtain ⟨h1, h2⟩ := hw k hk.1
      refine ⟨h1, ?_⟩
      have hβμ : |(β : ℝ)| * (3 : ℝ) ^ n' k ≤ μ * (M * x) :=
        mul_le_mul (le_max_right _ _) hk.2.2.2 (by positivity) hμ0
      have htri : |(2 : ℝ) ^ m k - (α : ℝ) * (3 : ℝ) ^ n k| ≤
          |(2 : ℝ) ^ m k - α * (3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k| + |(β : ℝ) * (3 : ℝ) ^ n' k| := by
        have := abs_add_le ((2 : ℝ) ^ m k - α * (3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k)
          ((β : ℝ) * (3 : ℝ) ^ n' k)
        have he : (2 : ℝ) ^ m k - α * (3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k +
            (β : ℝ) * (3 : ℝ) ^ n' k = (2 : ℝ) ^ m k - (α : ℝ) * (3 : ℝ) ^ n k := by ring
        rw [he] at this; exact this
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ n' k)] at htri
      nlinarith
    have hγ : 0 < (α : ℝ) := by
      have hk0' := hk0
      rw [hsB1, Finset.mem_filter] at hk0'
      have hs1 := hstar k0 hk0'.1 hk0'.2.1
      have hab := abs_le.mp (hwB k0 hk0).2
      have hpos : 0 < (α : ℝ) * (3 : ℝ) ^ n k0 := by nlinarith
      exact pos_of_mul_pos_left hpos (by positivity)
    exact (chainDioInh_thm hM D a b (α : ℝ) (c + μ * M) hD ha hb0 hb hγ hcμM x t y ht hch sB1 m n
      hsub hwB).2
  -- stage 2 ($\mathcal K_B$, $n_k < n'_k$: $\sigma_k = \beta$, $c' = c + \mu M$)
  have hB2 : (sB2.card : ℝ) ≤ 1 + max 0 (gO D t a (c + μ * M)) := by
    rcases sB2.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
    · rw [he]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hwB : ∀ k ∈ sB2, |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
        |(2 : ℝ) ^ m k - (β : ℝ) * (3 : ℝ) ^ n' k| ≤ (c + μ * M) * x := by
      intro k hk
      rw [hsB2, Finset.mem_filter] at hk
      obtain ⟨h1, h2⟩ := hw k hk.1
      refine ⟨h1, ?_⟩
      have hαμ : |(α : ℝ)| * (3 : ℝ) ^ n k ≤ μ * (M * x) :=
        mul_le_mul (le_max_left _ _) hk.2.2.2 (by positivity) hμ0
      have htri : |(2 : ℝ) ^ m k - (β : ℝ) * (3 : ℝ) ^ n' k| ≤
          |(2 : ℝ) ^ m k - α * (3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k| + |(α : ℝ) * (3 : ℝ) ^ n k| := by
        have := abs_add_le ((2 : ℝ) ^ m k - α * (3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k)
          ((α : ℝ) * (3 : ℝ) ^ n k)
        have he : (2 : ℝ) ^ m k - α * (3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k +
            (α : ℝ) * (3 : ℝ) ^ n k = (2 : ℝ) ^ m k - (β : ℝ) * (3 : ℝ) ^ n' k := by ring
        rw [he] at this; exact this
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ n k)] at htri
      nlinarith
    have hγ : 0 < (β : ℝ) := by
      have hk0' := hk0
      rw [hsB2, Finset.mem_filter] at hk0'
      have hs1 := hstar k0 hk0'.1 hk0'.2.1
      have hab := abs_le.mp (hwB k0 hk0).2
      have hpos : 0 < (β : ℝ) * (3 : ℝ) ^ n' k0 := by nlinarith
      exact pos_of_mul_pos_left hpos (by positivity)
    exact (chainDioInh_thm hM D a b (β : ℝ) (c + μ * M) hD ha hb0 hb hγ hcμM x t y ht hch sB2 m n'
      hsub hwB).2
  -- stages 3 and 4 ($\mathcal K_C$: module `U_3TC`)
  have hC : (sC.card : ℝ) ≤ (⌈(t : ℝ) / (Δ : ℝ)⌉₊ : ℝ) + 2 * Astar * (1 + max 0 (gO D t a c)) := by
    refine p3o_KC_count hM hD ha hb0 hb hc hα hβ ht hch sC hsub m n n' ?_ ?_ ?_ ?_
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
  -- total (stages 1 and 2 are aligned to $c' = c + \mu M$ with `gO_mono_thm`)
  have hmono : max 0 (gO D t a c) ≤ max 0 (gO D t a (c + μ * M)) :=
    max_le_max le_rfl (gO_mono_thm D hD t t a a c (c + μ * M) le_rfl ha0 le_rfl hc
      (by have := mul_nonneg hμ0 hM0; linarith))
  have hcardR : (s.card : ℝ) ≤ (s0.card : ℝ) + sA.card + sB1.card + sB2.card + sC.card := by
    exact_mod_cast hcard
  show (s.card : ℝ) ≤ max 0 (K : ℝ) + 3 * (1 + max 0 (gO D t a (c + μ * M))) +
    2 * Astar * (1 + max 0 (gO D t a c)) + (⌈(t : ℝ) / (Δ : ℝ)⌉₊ : ℝ)
  linarith

theorem chain3TEx_thm : chain3TEx_stmt := by
  intro hM
  refine ⟨?_, ?_⟩
  · -- subsets of $\mathcal H_3$: (P3) ($a = 1$, $b = 0$, $c = 1$, $\alpha = \beta = 1$)
    intro D hD H hH
    refine chain3T_thm hM D 1 0 1 1 1 hD le_rfl le_rfl (by positivity) one_pos (by norm_num)
      (by norm_num) H ?_
    intro y x hy _
    obtain ⟨m, n, n', rfl, h⟩ := hH y x hy
    refine ⟨m, n, n', ?_, ?_⟩
    · simp
    · have hR : |((((2 : ℤ) ^ m - 3 ^ n - 3 ^ n' : ℤ)) : ℝ)| ≤ ((x : ℤ) : ℝ) := by
        exact_mod_cast h
      push_cast at hR
      simpa using hR
  · -- the relaxed form: (P3) ($\alpha = 1$, $\beta = s = \pm1$, $b \le D/2$)
    intro D a b c s hD ha hb0 hb2 hc hs H hH
    have hs3 : ¬ (3 : ℤ) ∣ s := by rcases hs with rfl | rfl <;> norm_num
    refine chain3T_thm hM D a b c 1 s hD ha hb0 (by linarith) hc (by norm_num) hs3 H ?_
    intro y x hy _
    obtain ⟨m, n, n', h1, h2⟩ := hH y x hy
    exact ⟨m, n, n', h1, by simpa using h2⟩

end Collatz.Buchi.R3.F28a
