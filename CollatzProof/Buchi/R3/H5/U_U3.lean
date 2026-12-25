/-
Module `U_U3` of H5: counting of windows (the two window lemmas, $\lvert\Omega_w\rvert$, the amount of decay, the number of bad windows).
No upstream modules are used (only `Defs`).
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H5.U3`.
Written proof: the window lemma of step 3 (here with integer slopes with denominator $D$), the primed window lemma, and the bound for $\Omega_w$.
-/
import CollatzProof.Buchi.R3.H5.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5.U3

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

/-! ## Parts of the window lemma -/

/-- Preimages of one value: the number of $s$ with $\lfloor(\nu s + c)/D\rfloor = Q$ is at most $D/\nu + 1$. -/
lemma fiber_card {ν c D : ℕ} (hν : 0 < ν) (hD : 0 < D) (n Q : ℕ) :
    ν * ((Finset.range n).filter (fun s => (ν * s + c) / D = Q)).card ≤ D + ν := by
  set F := (Finset.range n).filter (fun s => (ν * s + c) / D = Q) with hF
  rcases F.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  · set s0 := F.min' h
    have hs0 : s0 ∈ F := F.min'_mem h
    have hsub : F ⊆ Finset.Ico s0 (s0 + ((D - 1) / ν + 1)) := by
      intro s hs
      have hle : s0 ≤ s := F.min'_le s hs
      have e0 := (Finset.mem_filter.mp hs0).2
      have e1 := (Finset.mem_filter.mp hs).2
      have a0 : (ν * s0 + c) / D * D ≤ ν * s0 + c := Nat.div_mul_le_self _ _
      have a1 : ν * s + c < (ν * s + c) / D * D + D := Nat.lt_div_mul_add hD
      rw [e0] at a0
      rw [e1] at a1
      have hlt : ν * s < ν * s0 + D := by omega
      have hm : D - 1 < ν * ((D - 1) / ν + 1) := Nat.lt_mul_div_succ _ hν
      refine Finset.mem_Ico.mpr ⟨hle, ?_⟩
      by_contra hcon
      push Not at hcon
      have : ν * (s0 + ((D - 1) / ν + 1)) ≤ ν * s := Nat.mul_le_mul_left _ hcon
      rw [Nat.mul_add] at this
      omega
    calc ν * F.card ≤ ν * (Finset.Ico s0 (s0 + ((D - 1) / ν + 1))).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ = ν * ((D - 1) / ν) + ν := by rw [Nat.card_Ico, Nat.add_sub_cancel_left, Nat.mul_add, mul_one]
      _ ≤ (D - 1) + ν := Nat.add_le_add_right (Nat.mul_div_le _ _) _
      _ ≤ D + ν := by omega

/-- The number of integers in an interval that lie in one residue class modulo $M$. -/
lemma resid_count (A R M ω : ℕ) (hM : 0 < M) :
    ((Finset.Icc A (A + R)).filter (fun Q => Q % M = ω)).card ≤ R / M + 1 := by
  have h := Finset.card_le_card_of_injOn (s := (Finset.Icc A (A + R)).filter (fun Q => Q % M = ω))
    (t := Finset.range (R / M + 1)) (fun Q => (Q - A) / M) ?_ ?_
  · simpa using h
  · intro Q hQ
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hQ
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · intro Q1 h1 Q2 h2 heq
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at h1 h2
    simp only at heq
    have hr : (Q1 - A) % M = (Q2 - A) % M := by
      have : (Q1 - A) + A ≡ (Q2 - A) + A [MOD M] := by
        rw [Nat.sub_add_cancel h1.1.1, Nat.sub_add_cancel h2.1.1]
        show Q1 % M = Q2 % M
        rw [h1.2, h2.2]
      exact Nat.ModEq.add_right_cancel' A this
    have d1 := Nat.div_add_mod (Q1 - A) M
    have d2 := Nat.div_add_mod (Q2 - A) M
    rw [heq, hr] at d1
    omega

/-! ## The amount of decay -/

lemma bern (n : ℕ) : ∀ m, n ^ m * (n + m) ≤ n * (n + 1) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bern n m
    calc n ^ (m + 1) * (n + (m + 1)) = n ^ m * (n * (n + m + 1)) := by ring
      _ ≤ n ^ m * ((n + 1) * (n + m)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (n + 1) * (n ^ m * (n + m)) := by ring
      _ ≤ (n + 1) * (n * (n + 1) ^ m) := Nat.mul_le_mul_left _ ih
      _ = n * (n + 1) ^ (m + 1) := by ring

/-- $2(K-1)^K \le K^K$ ($K \ge 2$). -/
lemma two_mul_pred_pow_le {K : ℕ} (hK : 2 ≤ K) : 2 * (K - 1) ^ K ≤ K ^ K := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hb := bern n (n + 1)
  simp only [Nat.add_sub_cancel]
  have : n * (2 * n ^ (n + 1)) ≤ n * (n + 1) ^ (n + 1) := by
    calc n * (2 * n ^ (n + 1)) ≤ n ^ (n + 1) * (n + (n + 1)) := by nlinarith [Nat.zero_le (n ^ (n + 1))]
      _ ≤ _ := hb
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-! ## Blocks in a word -/

lemma wd_cons (k n x : ℕ) : wd k (n + 1) x = x % k :: wd k n (x / k) := by
  simp only [wd, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, Nat.div_one]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Nat.succ_eq_add_one, pow_succ', Nat.div_div_eq_div_mul]

lemma wd_ofDigits {k : ℕ} (hk : 0 < k) : ∀ u : List ℕ, Dig k u → wd k u.length (Nat.ofDigits k u) = u
  | [], _ => by simp [wd]
  | d :: u, h => by
    have hd : d < k := h d (by simp)
    have hu : Dig k u := fun x hx => h x (by simp [hx])
    rw [List.length_cons, wd_cons, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hd, zero_add, wd_ofDigits hk u hu]

/-- For $i < \lambda$, the $i$-th digit from the bottom of $(x \bmod k^\lambda)$ is the $i$-th digit from the bottom of $x$. -/
lemma digit_mod (k lam x i : ℕ) (hk : 0 < k) (hi : i < lam) :
    x % k ^ lam / k ^ i % k = x / k ^ i % k := by
  have hsplit : k ^ lam = k ^ i * k ^ (lam - i) := by rw [← pow_add, Nat.add_sub_cancel' hi.le]
  rw [hsplit, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self k (by omega))]

lemma block_infix (k lam w ω j : ℕ) (hk : 0 < k) (hj : lam * (j + 1) ≤ w) :
    HasFactor (wd k lam (ω / k ^ (lam * j) % k ^ lam)) (wd k w ω) := by
  have heq : wd k lam (ω / k ^ (lam * j) % k ^ lam) = ((wd k w ω).drop (lam * j)).take lam := by
    apply List.ext_getElem
    · simp only [wd, List.length_map, List.length_range, List.length_take, List.length_drop]
      rw [Nat.mul_add, mul_one] at hj
      omega
    · intro i h1 _
      simp only [wd, List.length_map, List.length_range] at h1
      simp only [wd, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      rw [digit_mod k lam _ i hk h1, Nat.div_div_eq_div_mul, ← pow_add]
  rw [heq]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- Counting blocks: the numbers none of whose lowest $q$ base-$K$ digits is $\beta$. -/
lemma block_count {K β : ℕ} (hK : 0 < K) (hβ : β < K) (R : ℕ) : ∀ q,
    ((Finset.range (K ^ q * R)).filter (fun ω => ∀ j < q, ω / K ^ j % K ≠ β)).card ≤ (K - 1) ^ q * R
  | 0 => by
    simp
  | q + 1 => by
    have ih := block_count hK hβ R q
    calc ((Finset.range (K ^ (q + 1) * R)).filter (fun ω => ∀ j < q + 1, ω / K ^ j % K ≠ β)).card
        ≤ (((Finset.range K).erase β) ×ˢ
            ((Finset.range (K ^ q * R)).filter (fun ω => ∀ j < q, ω / K ^ j % K ≠ β))).card := by
          apply Finset.card_le_card_of_injOn (fun ω => (ω % K, ω / K))
          · intro ω hω
            simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hω
            simp only [Finset.coe_product, Finset.coe_erase, Finset.coe_range, Finset.coe_filter,
              Set.mem_prod, Set.mem_diff, Set.mem_Iio, Set.mem_singleton_iff, Finset.mem_range,
              Set.mem_setOf_eq]
            refine ⟨⟨Nat.mod_lt _ hK, ?_⟩, ?_, ?_⟩
            · have := hω.2 0 (by omega)
              simpa using this
            · rw [Nat.div_lt_iff_lt_mul hK]
              calc ω < K ^ (q + 1) * R := hω.1
                _ = K ^ q * R * K := by ring
            · intro j hj
              have := hω.2 (j + 1) (by omega)
              rwa [Nat.div_div_eq_div_mul, ← pow_succ']
          · intro ω1 _ ω2 _ h
            simp only [Prod.mk.injEq] at h
            rw [← Nat.div_add_mod ω1 K, ← Nat.div_add_mod ω2 K, h.1, h.2]
      _ = (K - 1) * ((Finset.range (K ^ q * R)).filter (fun ω => ∀ j < q, ω / K ^ j % K ≠ β)).card := by
          rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_range.mpr hβ), Finset.card_range]
      _ ≤ (K - 1) * ((K - 1) ^ q * R) := Nat.mul_le_mul_left _ ih
      _ = (K - 1) ^ (q + 1) * R := by ring

/-- Position at the top of the interval: if $4Dk^w \le \nu k^L$ and $\nu \le D$, then $w < L$. -/
lemma w_lt_L {k : ℕ} (hk : 2 ≤ k) {ν D L w : ℕ} (hD : 0 < D) (hν : ν ≤ D)
    (h4 : 4 * D * k ^ w ≤ ν * k ^ L) : w < L := by
  have h1 : D * (4 * k ^ w) ≤ D * k ^ L := by
    calc D * (4 * k ^ w) = 4 * D * k ^ w := by ring
      _ ≤ ν * k ^ L := h4
      _ ≤ D * k ^ L := Nat.mul_le_mul_right _ hν
  have h2 : 4 * k ^ w ≤ k ^ L := Nat.le_of_mul_le_mul_left h1 hD
  have h3 : k ^ w < k ^ L := by have := pow_pos (show 0 < k by omega) w; omega
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp h3

end Collatz.Buchi.R3.H5.U3

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5.U3

/-- **The window lemma** (in the form with an integer slope $\nu/D$). The conditions $\nu \le k^g$, $4k^{g+w-L} \le \nu$ of the written proof are generalized to a denominator $D = k^g$
($D = 2^tk^g$ in step 4) and written as $\nu \le D$, $4Dk^w \le \nu k^L$. -/
lemma winCount {k : ℕ} (hk : 2 ≤ k) {ν c D L w : ℕ} (ω : ℕ) (hD : 0 < D) (hν : ν ≤ D)
    (h4 : 4 * D * k ^ w ≤ ν * k ^ L) (hw : 1 ≤ w) :
    ((Finset.range (k ^ L)).filter (fun s => (ν * s + c) / D % k ^ w = ω)).card ≤ 3 * k ^ (L - w) := by
  have hwL := w_lt_L hk hD hν h4
  set M := k ^ w with hMdef
  set n := k ^ L with hndef
  have hM2 : 2 ≤ M := le_trans hk (Nat.le_self_pow (by omega) k)
  have hνpos : 0 < ν := by
    rcases Nat.eq_zero_or_pos ν with h | h
    · rw [h, zero_mul] at h4
      have : 0 < 4 * D * M := by positivity
      omega
    · exact h
  have hnM : k ^ (L - w) * M = n := by rw [hMdef, hndef, ← pow_add, Nat.sub_add_cancel hwL.le]
  set S := (Finset.range n).filter (fun s => (ν * s + c) / D % M = ω) with hS
  set A := c / D
  set Bq := (ν * n + c) / D
  set Qs := (Finset.Icc A (A + (Bq - A))).filter (fun Q => Q % M = ω) with hQs
  have hAB : A ≤ Bq := Nat.div_le_div_right (by omega)
  have hmaps : Set.MapsTo (fun s => (ν * s + c) / D) (S : Set ℕ) (Qs : Set ℕ) := by
    intro s hs
    simp only [hS, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hs
    simp only [hQs, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
    refine ⟨⟨Nat.div_le_div_right (by omega), ?_⟩, hs.2⟩
    rw [Nat.add_sub_cancel' hAB]
    exact Nat.div_le_div_right (by have := Nat.mul_le_mul_left ν hs.1.le; omega)
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hsum : ν * S.card ≤ Qs.card * (D + ν) := by
    rw [hcard, Finset.mul_sum]
    calc ∑ Q ∈ Qs, ν * (S.filter (fun s => (ν * s + c) / D = Q)).card
        ≤ ∑ _Q ∈ Qs, (D + ν) := by
          apply Finset.sum_le_sum
          intro Q _
          refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) (fiber_card (c := c) hνpos hD n Q)
          intro s hs
          simp only [Finset.mem_filter] at hs ⊢
          exact ⟨(Finset.mem_filter.mp hs.1).1, hs.2⟩
      _ = Qs.card * (D + ν) := by rw [Finset.sum_const, smul_eq_mul]
  have hQ := resid_count A (Bq - A) M ω (by omega)
  have hBD : (Bq - A) * D < ν * n + D := by
    have b1 : Bq * D ≤ ν * n + c := Nat.div_mul_le_self _ _
    have b2 : c < A * D + D := Nat.lt_div_mul_add hD
    rw [Nat.sub_mul]
    omega
  have hX : (Bq - A) / M * M ≤ Bq - A := Nat.div_mul_le_self _ _
  have hDM : 2 * D ≤ D * M := by nlinarith
  have key : S.card * (ν * M) < 3 * k ^ (L - w) * (ν * M) := by
    have e1 : S.card * (ν * M) ≤ ((Bq - A) / M + 1) * (D + D) * M := by
      calc S.card * (ν * M) = (ν * S.card) * M := by ring
        _ ≤ (Qs.card * (D + ν)) * M := Nat.mul_le_mul_right _ hsum
        _ ≤ (((Bq - A) / M + 1) * (D + D)) * M :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hQ (by omega))
    have e2 : ((Bq - A) / M + 1) * (D + D) * M = 2 * (((Bq - A) / M * M) * D) + 2 * (D * M) := by ring
    have e3 : ((Bq - A) / M * M) * D ≤ (Bq - A) * D := Nat.mul_le_mul_right _ hX
    have e4 : 3 * k ^ (L - w) * (ν * M) = 3 * (ν * n) := by rw [← hnM]; ring
    have h4' : 4 * (D * M) ≤ ν * n := by rw [← mul_assoc]; exact h4
    rw [e4]
    omega
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right key)

/-- **The primed window lemma** (with perturbation; also handles "$Q_0$ or $Q_0 + 1$" in step 4 of the written proof). -/
lemma winCountPert {k : ℕ} (hk : 2 ≤ k) {ν c D L w : ℕ} (ω : ℕ) (hD : 0 < D) (hν : ν ≤ D)
    (h4 : 4 * D * k ^ w ≤ ν * k ^ L) (hw : 1 ≤ w) (e : ℕ → ℕ) (he : ∀ s, e s < D) :
    ((Finset.range (k ^ L)).filter (fun s => (ν * s + c + e s) / D % k ^ w = ω)).card
      ≤ 6 * k ^ (L - w) := by
  set M := k ^ w with hMdef
  have hM : 0 < M := by positivity
  set ω' := (ω + M - 1) % M
  have hsub : (Finset.range (k ^ L)).filter (fun s => (ν * s + c + e s) / D % M = ω) ⊆
      (Finset.range (k ^ L)).filter (fun s => (ν * s + c) / D % M = ω) ∪
        (Finset.range (k ^ L)).filter (fun s => (ν * s + c) / D % M = ω') := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_union] at hs ⊢
    obtain ⟨hs1, hs2⟩ := hs
    have hlo : (ν * s + c) / D ≤ (ν * s + c + e s) / D := Nat.div_le_div_right (by omega)
    have hhi : (ν * s + c + e s) / D ≤ (ν * s + c) / D + 1 := by
      rw [← Nat.add_div_right _ hD]
      exact Nat.div_le_div_right (by have := he s; omega)
    have hωM : ω < M := hs2 ▸ Nat.mod_lt _ hM
    rcases (show (ν * s + c + e s) / D = (ν * s + c) / D ∨
        (ν * s + c + e s) / D = (ν * s + c) / D + 1 by omega) with h | h
    · left; exact ⟨hs1, by rw [← h]; exact hs2⟩
    · right
      refine ⟨hs1, ?_⟩
      rw [h] at hs2
      set Q := (ν * s + c) / D
      calc Q % M = (Q + M) % M := (Nat.add_mod_right Q M).symm
        _ = ((Q + 1) + (M - 1)) % M := by congr 1; omega
        _ = ((Q + 1) % M + (M - 1) % M) % M := Nat.add_mod _ _ _
        _ = (ω + (M - 1)) % M := by rw [hs2, Nat.mod_eq_of_lt (show M - 1 < M by omega)]
        _ = ω' := by congr 1; omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 3 * k ^ (L - w) + 3 * k ^ (L - w) :=
      Nat.add_le_add (winCount hk ω hD hν h4 hw) (winCount hk ω' hD hν h4 hw)
    _ = 6 * k ^ (L - w) := by ring

/-- $\lvert\Omega_w\rvert \le k^w\varrho^{\lfloor w/\lambda\rfloor}$, $\varrho = 1 - k^{-\lambda}$, in natural numbers. -/
lemma avoid_card {k : ℕ} (hk : 2 ≤ k) {u : List ℕ} (hu : u ≠ []) (hD : Dig k u) (w : ℕ) :
    (avoidSet k w u).card * k ^ (u.length * (w / u.length)) ≤
      k ^ w * (k ^ u.length - 1) ^ (w / u.length) := by
  set lam := u.length with hlamdef
  set q := w / lam with hqdef
  set K := k ^ lam with hKdef
  have hk0 : 0 < k := by omega
  have hK : 0 < K := by positivity
  set β := Nat.ofDigits k u
  have hβ : β < K := Nat.ofDigits_lt_base_pow_length (by omega) hD
  have hqw : lam * q ≤ w := Nat.mul_div_le w lam
  have hkw : k ^ w = K ^ q * k ^ (w - lam * q) := by
    rw [hKdef, ← pow_mul, ← pow_add]; congr 1; omega
  have hsub : avoidSet k w u ⊆
      (Finset.range (K ^ q * k ^ (w - lam * q))).filter (fun ω => ∀ j < q, ω / K ^ j % K ≠ β) := by
    intro ω hω
    simp only [avoidSet, Finset.mem_filter, Finset.mem_range] at hω ⊢
    refine ⟨hkw ▸ hω.1, fun j hj hb => hω.2 ?_⟩
    have hj' : lam * (j + 1) ≤ w := le_trans (Nat.mul_le_mul_left _ hj) hqw
    have hinf := block_infix k lam w ω j hk0 hj'
    rw [hKdef, ← pow_mul] at hb
    rw [hb, wd_ofDigits hk0 u hD] at hinf
    exact hinf
  calc (avoidSet k w u).card * k ^ (lam * q)
      ≤ ((K - 1) ^ q * k ^ (w - lam * q)) * k ^ (lam * q) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (block_count hK hβ _ q))
    _ = k ^ w * (K - 1) ^ q := by
        rw [show k ^ w = k ^ (w - lam * q) * k ^ (lam * q) by rw [← pow_add]; congr 1; omega]
        ring

/-- Existence of the amount of decay (in place of the $\ln$ formula of the written proof): if $K \ge 2$, then for some $j \le K(\lfloor\log_2X\rfloor + 1)$,
$X(K-1)^j \le K^j$. -/
lemma decay_exists (K X : ℕ) (hK : 2 ≤ K) : ∃ j, j ≤ K * (Nat.log 2 X + 1) ∧ X * (K - 1) ^ j ≤ K ^ j := by
  refine ⟨K * (Nat.log 2 X + 1), le_rfl, ?_⟩
  set l := Nat.log 2 X + 1
  have hX : X < 2 ^ l := Nat.lt_pow_succ_log_self (by norm_num) X
  have h2 := two_mul_pred_pow_le hK
  calc X * (K - 1) ^ (K * l) ≤ 2 ^ l * ((K - 1) ^ K) ^ l := by
        rw [← pow_mul]; exact Nat.mul_le_mul_right _ hX.le
    _ = (2 * (K - 1) ^ K) ^ l := by rw [mul_pow]
    _ ≤ (K ^ K) ^ l := Nat.pow_le_pow_left h2 l
    _ = K ^ (K * l) := by rw [← pow_mul]

/-- When the window number `V s / k^g` is given by a linear form (denominator `D`, perturbation `e s < D`), the number of `s` whose window does not contain `u`.
Used both for step 3 ($D = k^{g_t}$, $e = 0$) and for step 4 ($D = 2^tk^g$, $e = c_t$). -/
lemma badWindow_count {k : ℕ} (hk : 2 ≤ k) {u : List ℕ} (hu : u ≠ []) (hDu : Dig k u)
    {ν c D L w g : ℕ} (hD : 0 < D) (hν : ν ≤ D) (h4 : 4 * D * k ^ w ≤ ν * k ^ L) (hw : 1 ≤ w)
    (V e : ℕ → ℕ) (he : ∀ s, e s < D) (hV : ∀ s, s < k ^ L → V s / k ^ g = (ν * s + c + e s) / D) :
    ((Finset.range (k ^ L)).filter (fun s => ¬ HasFactor u (wd k w (V s / k ^ g % k ^ w)))).card *
        k ^ (u.length * (w / u.length)) ≤ 6 * k ^ L * (k ^ u.length - 1) ^ (w / u.length) := by
  have hwL := w_lt_L hk hD hν h4
  set S := (Finset.range (k ^ L)).filter (fun s => ¬ HasFactor u (wd k w (V s / k ^ g % k ^ w))) with hS
  have hmaps : Set.MapsTo (fun s => (ν * s + c + e s) / D % k ^ w) (S : Set ℕ) (avoidSet k w u : Set ℕ) := by
    intro s hs
    simp only [hS, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hs
    simp only [avoidSet, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    rw [← hV s hs.1]
    exact ⟨Nat.mod_lt _ (by positivity), hs.2⟩
  have hcard : S.card ≤ (avoidSet k w u).card * (6 * k ^ (L - w)) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ ω ∈ avoidSet k w u, (S.filter (fun s => (ν * s + c + e s) / D % k ^ w = ω)).card
        ≤ ∑ _ω ∈ avoidSet k w u, 6 * k ^ (L - w) := by
          apply Finset.sum_le_sum
          intro ω _
          refine le_trans (Finset.card_le_card ?_) (winCountPert (c := c) hk ω hD hν h4 hw e he)
          intro s hs
          simp only [Finset.mem_filter] at hs ⊢
          exact ⟨(Finset.mem_filter.mp hs.1).1, hs.2⟩
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hav := avoid_card hk hu hDu w
  calc S.card * k ^ (u.length * (w / u.length))
      ≤ ((avoidSet k w u).card * (6 * k ^ (L - w))) * k ^ (u.length * (w / u.length)) :=
        Nat.mul_le_mul_right _ hcard
    _ = 6 * k ^ (L - w) * ((avoidSet k w u).card * k ^ (u.length * (w / u.length))) := by ring
    _ ≤ 6 * k ^ (L - w) * (k ^ w * (k ^ u.length - 1) ^ (w / u.length)) := Nat.mul_le_mul_left _ hav
    _ = 6 * (k ^ (L - w) * k ^ w) * (k ^ u.length - 1) ^ (w / u.length) := by ring
    _ = 6 * k ^ L * (k ^ u.length - 1) ^ (w / u.length) := by
        rw [← pow_add, Nat.sub_add_cancel hwL.le]

end Collatz.Buchi.R3.H5
