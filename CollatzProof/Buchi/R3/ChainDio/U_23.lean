/-
Implementation of module `U_23` of the mirror lemmas (`ChainDio.chainDioInhP`, `ChainDio.chain3TP`, `ChainDio.chain23P`).
Written proof: steps 0–2 and the total of the proof of Lemma `ChainDio.chain23P`.
Steps 3 and 4 (the count of $\mathcal K_C$) are `p23_KC_count` of module `U_23C`; nonnegativity of the rate and $\varphi''(t)/t \to 0$ are
`phi23_spec` of module `U_Rate`; $0 < \eta_\beta$ is `etaBeta_spec` of module `U_P23core`; steps 1 and 2 use Lemma `ChainDio.chainDioInhP` of module `U_DioC`
(`chainDioInhP`) and `gP_mono`.
All hypotheses: as in the statement `chain23P_stmt` ($D \ge 8$, $a \ge 1$, $0 \le b \le D/2$, $c > 0$, $\alpha \ne 0$, $3 \nmid \beta$,
(P23′), Matveev's Cor. 2.3). `≺` does not appear.
Difference from the written proof: in step 0, "the elements with $k \le K''_\Delta$ are at most $\max(0, K''_\Delta)$" is counted as a subset of `[1, t]`.
In step 1, $\lvert 3^{n_k} - \gamma2^{m_k}\rvert \le cx$ ($\gamma = \alpha/(1-\beta)$) is shown in the form
$\lvert(1-\beta)3^{n_k} - \alpha2^{m_k}\rvert / \lvert 1-\beta\rvert$ (the same).
-/
import CollatzProof.Buchi.R3.ChainDio.Statements
import CollatzProof.Buchi.R3.ChainDio.U_23C
import CollatzProof.Buchi.R3.ChainDio.U_Rate

set_option autoImplicit false

namespace Collatz.Buchi.R3.ChainDio

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

namespace U23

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

/-- Step 0, the form of ($**'$): if the chain point `y k` (`1 ≤ k ≤ t`) is near $a3^n$ and $2aY < D^k$, then
$Y(x+1) < 3^n$ (step 0 of the written proof: $3^{n_k} \ge D^k(x+1)/(2a)$). -/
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

/-- Step 1, a reformulation: if $\beta \ne 1$ (an integer), then $\lvert(1-\beta)z - \alpha w\rvert \le r$ gives
$\lvert z - (\alpha/(1-\beta))w\rvert \le r$ ($\lvert 1 - \beta\rvert \ge 1$, $r \ge 0$). -/
theorem abs_sub_div_le {β : ℤ} (hβ : β ≠ 1) {α z w r : ℝ} (hr : 0 ≤ r)
    (h : |(1 - (β : ℝ)) * z - α * w| ≤ r) : |z - α / (1 - (β : ℝ)) * w| ≤ r := by
  have h1 : (1 : ℝ) ≤ |(1 : ℝ) - β| := by
    have : (1 - β : ℤ) ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs this
  have hne : (1 : ℝ) - β ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h1; linarith
  have he : z - α / (1 - (β : ℝ)) * w = ((1 - (β : ℝ)) * z - α * w) / (1 - (β : ℝ)) := by
    field_simp
  rw [he, abs_div, div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg ((1 - (β : ℝ)) * z - α * w)]

end U23

open U23 in
theorem chain23P : chain23P_stmt := by
  intro hM D a b c α β hD ha hb0 hb hc hα hβ H hH
  obtain ⟨hφ0, hφt⟩ := phi23_spec (D := D) (a := a) (c := c) hD ha hc hβ
  refine ⟨hφ0, hφt, ?_⟩
  intro x t y ht hch s hs hsH
  classical
  -- Witnesses (from (P23′); 0 outside `s`)
  have hw0 : ∀ k, ∃ n n' m : ℕ, k ∈ s → (|(y k : ℝ) - a * (3 : ℝ) ^ n| ≤ b * (x + 1) ∧
      |(3 : ℝ) ^ n - β * (3 : ℝ) ^ n' - α * (2 : ℝ) ^ m| ≤ c * x ∧
      (n' < n ∨ (n' = n ∧ β ≠ 1))) := by
    intro k
    by_cases hk : k ∈ s
    · have hk' := Finset.mem_Icc.mp (hs hk)
      obtain ⟨n, n', m, h⟩ := hH (y k) x (hsH k hk) (isChain_FD hch k hk'.1 hk'.2)
      exact ⟨n, n', m, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose n n' m hw using hw0
  -- Quantities ($\Delta$, $\eta_\beta$, $M''_\Delta$, $K''_\Delta$, $\lfloor U''^*_\Delta\rfloor^+$)
  obtain ⟨hη0, -, -⟩ := etaBeta_spec β hβ
  set Δ : ℕ := Delta t with hΔ
  set η : ℝ := etaBeta β with hη
  set M : ℝ := c * (6 * CBeta β * (2 * (D : ℝ)) ^ Δ + 1) with hMdef
  set K : ℤ := ⌈Real.logb D (2 * a * (c + |(β : ℝ)| * M) * (1 + 2 / η))⌉ with hK
  set Up : ℕ := (⌊1 + Real.logb 3 (Real.logb 2 (6 * CBeta β) + (Δ : ℝ) * Real.logb 2 (2 * D))⌋).toNat
    with hUp
  have hCβ : 0 < CBeta β := by
    show 0 < (4 + |(β : ℝ)|) / etaBeta β
    exact div_pos (by positivity) hη0
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hβM : 0 ≤ |(β : ℝ)| * M := mul_nonneg (abs_nonneg _) hM0
  have hcβM : 0 < c + |(β : ℝ)| * M := by linarith
  have hη2 : 1 ≤ 1 + 2 / η := by
    have : 0 < 2 / η := div_pos two_pos hη0
    linarith
  set Y : ℝ := (c + |(β : ℝ)| * M) * (1 + 2 / η) with hY
  have hYge : c + |(β : ℝ)| * M ≤ Y := le_mul_of_one_le_right hcβM.le hη2
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hx0 : (0 : ℝ) ≤ x := by positivity
  -- Step 0, ($**'$): if `K < k` then $(c + \lvert\beta\rvert M)(1 + 2/\eta_\beta)(x+1) < 3^{n_k}$
  have hstar : ∀ k ∈ s, K < (k : ℤ) → Y * (x + 1) < (3 : ℝ) ^ n k := by
    intro k hk hKk
    have hk' := Finset.mem_Icc.mp (hs hk)
    have hX : 0 < 2 * (a : ℝ) * (c + |(β : ℝ)| * M) * (1 + 2 / η) :=
      mul_pos (mul_pos (by positivity) hcβM) (by linarith)
    have hlt := lt_pow_of_ceil_logb_lt hD hX hKk
    have hlt' : 2 * (a : ℝ) * Y < (D : ℝ) ^ k := by
      rw [hY, ← mul_assoc]; exact hlt
    exact three_pow_gt ha hb0 hb hch hk'.1 hk'.2 (hw k hk).1 hlt'
  -- The four groups (step 0, $\mathcal K_A$ of step 1, $\mathcal K_B$ of step 2, $\mathcal K_C$ of step 3)
  set s0 := s.filter (fun k : ℕ => (k : ℤ) ≤ K) with hs0
  set sA := s.filter (fun k : ℕ => K < (k : ℤ) ∧ n' k = n k) with hsA
  set sB := s.filter (fun k : ℕ => K < (k : ℤ) ∧ n' k < n k ∧ (3 : ℝ) ^ n' k ≤ M * x) with hsB
  set sC := s.filter (fun k : ℕ => K < (k : ℤ) ∧ n' k < n k ∧ M * x < (3 : ℝ) ^ n' k) with hsC
  have hcover : s ⊆ s0 ∪ sA ∪ sB ∪ sC := by
    intro k hk
    simp only [hs0, hsA, hsB, hsC, Finset.mem_union, Finset.mem_filter]
    by_cases h0 : (k : ℤ) ≤ K
    · exact Or.inl (Or.inl (Or.inl ⟨hk, h0⟩))
    · have hKk : K < (k : ℤ) := lt_of_not_ge h0
      rcases (hw k hk).2.2 with hlt | ⟨heq, -⟩
      · by_cases hB : (3 : ℝ) ^ n' k ≤ M * x
        · exact Or.inl (Or.inr ⟨hk, hKk, hlt, hB⟩)
        · exact Or.inr ⟨hk, hKk, hlt, lt_of_not_ge hB⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hk, hKk, heq⟩))
  have hcard : s.card ≤ s0.card + sA.card + sB.card + sC.card := by
    refine le_trans (Finset.card_le_card hcover) ?_
    refine le_trans (Finset.card_union_le _ _) ?_
    refine Nat.add_le_add_right (le_trans (Finset.card_union_le _ _) ?_) _
    exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hsub : ∀ {P : ℕ → Prop} [DecidablePred P], s.filter P ⊆ Finset.Icc 1 t :=
    fun {_} [_] => le_trans (Finset.filter_subset _ _) hs
  -- Step 0
  have h0 : (s0.card : ℝ) ≤ max 0 (K : ℝ) := card_filter_le_ceil s t hs K
  -- Step 1 ($\mathcal K_A$: $n'_k = n_k$, $\beta \ne 1$, $\gamma = \alpha/(1-\beta)$, $c' = c$)
  have hA : (sA.card : ℝ) ≤ 1 + max 0 (gP D t a c) := by
    rcases sA.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
    · rw [he]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hβ1 : β ≠ 1 := by
      have hk0' := hk0
      rw [hsA, Finset.mem_filter] at hk0'
      rcases (hw k0 hk0'.1).2.2 with hlt | ⟨-, h1⟩
      · exact absurd hk0'.2.2 (Nat.ne_of_lt hlt)
      · exact h1
    have hwA : ∀ k ∈ sA, |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
        |(3 : ℝ) ^ n k - (α : ℝ) / (1 - (β : ℝ)) * (2 : ℝ) ^ m k| ≤ c * x := by
      intro k hk
      rw [hsA, Finset.mem_filter] at hk
      obtain ⟨h1, h2, -⟩ := hw k hk.1
      refine ⟨h1, ?_⟩
      refine abs_sub_div_le hβ1 (by positivity) ?_
      have he : (1 - (β : ℝ)) * (3 : ℝ) ^ n k - α * (2 : ℝ) ^ m k =
          (3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k - α * (2 : ℝ) ^ m k := by rw [hk.2.2]; ring
      rw [he]; exact h2
    have hγ : 0 < (α : ℝ) / (1 - (β : ℝ)) := by
      have hk0' := hk0
      rw [hsA, Finset.mem_filter] at hk0'
      have hs1 := hstar k0 hk0'.1 hk0'.2.1
      have hab := abs_le.mp (hwA k0 hk0).2
      have hcx : c * x ≤ Y * (x + 1) := by nlinarith
      have hpos : 0 < (α : ℝ) / (1 - (β : ℝ)) * (2 : ℝ) ^ m k0 := by linarith [hab.2]
      exact pos_of_mul_pos_left hpos (by positivity)
    exact (chainDioInhP hM D a b ((α : ℝ) / (1 - (β : ℝ))) c hD ha hb0 hb hγ hc x t y ht hch sA n m
      hsub hwA).2
  -- Step 2 ($\mathcal K_B$: $n'_k < n_k$, $3^{n'_k} \le Mx$, $\gamma = \alpha$, $c' = c + \lvert\beta\rvert M$)
  have hB : (sB.card : ℝ) ≤ 1 + max 0 (gP D t a (c + |(β : ℝ)| * M)) := by
    rcases sB.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
    · rw [he]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hwB : ∀ k ∈ sB, |(y k : ℝ) - a * (3 : ℝ) ^ n k| ≤ b * (x + 1) ∧
        |(3 : ℝ) ^ n k - (α : ℝ) * (2 : ℝ) ^ m k| ≤ (c + |(β : ℝ)| * M) * x := by
      intro k hk
      rw [hsB, Finset.mem_filter] at hk
      obtain ⟨h1, h2, -⟩ := hw k hk.1
      refine ⟨h1, ?_⟩
      have hβM' : |(β : ℝ)| * (3 : ℝ) ^ n' k ≤ |(β : ℝ)| * (M * x) :=
        mul_le_mul_of_nonneg_left hk.2.2.2 (abs_nonneg _)
      have htri : |(3 : ℝ) ^ n k - (α : ℝ) * (2 : ℝ) ^ m k| ≤
          |(3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k - α * (2 : ℝ) ^ m k| + |(β : ℝ) * (3 : ℝ) ^ n' k| := by
        have := abs_add_le ((3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k - α * (2 : ℝ) ^ m k)
          ((β : ℝ) * (3 : ℝ) ^ n' k)
        have he : (3 : ℝ) ^ n k - β * (3 : ℝ) ^ n' k - α * (2 : ℝ) ^ m k +
            (β : ℝ) * (3 : ℝ) ^ n' k = (3 : ℝ) ^ n k - (α : ℝ) * (2 : ℝ) ^ m k := by ring
        rw [he] at this; exact this
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ n' k)] at htri
      nlinarith
    have hγ : 0 < (α : ℝ) := by
      have hk0' := hk0
      rw [hsB, Finset.mem_filter] at hk0'
      have hs1 := hstar k0 hk0'.1 hk0'.2.1
      have hab := abs_le.mp (hwB k0 hk0).2
      have hYx : (c + |(β : ℝ)| * M) * (x + 1) ≤ Y * (x + 1) :=
        mul_le_mul_of_nonneg_right hYge (by positivity)
      have hpos : 0 < (α : ℝ) * (2 : ℝ) ^ m k0 := by nlinarith
      exact pos_of_mul_pos_left hpos (by positivity)
    exact (chainDioInhP hM D a b (α : ℝ) (c + |(β : ℝ)| * M) hD ha hb0 hb hγ hcβM x t y ht hch sB n
      m hsub hwB).2
  -- Steps 3 and 4 ($\mathcal K_C$: module `U_23C`)
  have hC : (sC.card : ℝ) ≤ (⌈(t : ℝ) / (Δ : ℝ)⌉₊ : ℝ) +
      (Up : ℝ) * (1 + max 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ Up) c)) := by
    refine p23_KC_count hM hD ha hb0 hb hc hα hβ ht hch sC hsub n n' m ?_ ?_ ?_ ?_
    · intro k hk
      rw [hsC, Finset.mem_filter] at hk
      exact ⟨(hw k hk.1).1, (hw k hk.1).2.1⟩
    · intro k hk
      rw [hsC, Finset.mem_filter] at hk
      exact hk.2.2.1
    · intro k hk
      rw [hsC, Finset.mem_filter] at hk
      exact hk.2.2.2
    · intro k hk
      rw [hsC, Finset.mem_filter] at hk
      exact hstar k hk.1 hk.2.1
  -- Total (steps 1 and 2 are aligned to $c' = c + \lvert\beta\rvert M$ by `gP_mono`)
  have hmono : max 0 (gP D t a c) ≤ max 0 (gP D t a (c + |(β : ℝ)| * M)) :=
    max_le_max le_rfl (gP_mono D hD t t a a c (c + |(β : ℝ)| * M) le_rfl ha0 le_rfl hc
      (by linarith))
  have hcardR : (s.card : ℝ) ≤ (s0.card : ℝ) + sA.card + sB.card + sC.card := by
    exact_mod_cast hcard
  show (s.card : ℝ) ≤ max 0 (K : ℝ) + 2 * (1 + max 0 (gP D t a (c + |(β : ℝ)| * M))) +
    (⌈(t : ℝ) / (Δ : ℝ)⌉₊ : ℝ) + (Up : ℝ) * (1 + max 0 (gP D t ((a : ℝ) * (3 : ℝ) ^ Up) c))
  linarith

end Collatz.Buchi.R3.ChainDio
