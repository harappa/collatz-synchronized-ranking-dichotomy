/-
Module `U_U2` of H5 (no `sorry`).
Written proof: the balance lemma (`bal_card`, `bal_gain`: the minimum point of a rotation) and the binomial lemma (`binomB_up`, `binomB_down`; proved with Vandermonde's identity), properties of $k_n$, and the gains (G2)(G3) of step 2.
Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H5.U2`. Only `Defs` is imported (the bridge between `sig` and parity words is written here).
-/
import CollatzProof.Buchi.R3.H5.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort

namespace U2

/-! ## Properties of $k_n$ -/

lemma kn_spec' (n : ℕ) : 2 ^ n ≤ 3 ^ kn n ∧ ∀ j, j < kn n → 3 ^ j < 2 ^ n := by
  refine ⟨Nat.le_pow_clog (by norm_num) _, fun j hj => ?_⟩
  exact (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hj

lemma kn_le' (n : ℕ) : kn n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.pow_le_pow_left (by norm_num) n)

/-- $M \le 2k_M$. -/
lemma kn_ge_half (M : ℕ) : M ≤ 2 * kn M := by
  by_contra h
  replace h := not_le.1 h
  have h1 := (kn_spec' M).1
  have h2 : 2 ^ (2 * kn M + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 3 ^ kn M ≤ 4 ^ kn M := Nat.pow_le_pow_left (by norm_num) _
  have h4 : 2 ^ (2 * kn M + 1) = 2 * 4 ^ kn M := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have h5 : 0 < 4 ^ kn M := by positivity
  omega

/-- $5k_M \le 4M + 4$. -/
lemma kn_le_five (M : ℕ) : 5 * kn M ≤ 4 * M + 4 := by
  rcases Nat.eq_zero_or_pos (kn M) with h0 | hpos
  · omega
  by_contra h
  replace h := not_le.1 h
  have h1 := (kn_spec' M).2 (kn M - 1) (by omega)
  have h2 : (3 ^ (kn M - 1)) ^ 5 < (2 ^ M) ^ 5 := Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : (2 ^ M) ^ 5 ≤ (3 ^ 4) ^ M := by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h4 : (3 ^ 4) ^ M ≤ (3 ^ (kn M - 1)) ^ 5 := by
    rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma kn_mono {m n : ℕ} (h : m ≤ n) : kn m ≤ kn n :=
  Nat.clog_mono_right _ (Nat.pow_le_pow_right (by norm_num) h)

/-- $k_{n+j} \le k_n + j$. -/
lemma kn_add_le (n j : ℕ) : kn (n + j) ≤ kn n + j := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (kn_spec' n).1 (Nat.pow_le_pow_left (by norm_num) j)

/-! ## Ratios of neighbouring binomial coefficients -/

/-- Decreasing side: if $2x + 1 \ge M$, then $\binom M{x+1} \le \binom Mx$. -/
lemma choose_succ_le {M x : ℕ} (h : M ≤ 2 * x + 1) : M.choose (x + 1) ≤ M.choose x := by
  have e := Nat.choose_succ_right_eq M x
  have h1 : M.choose (x + 1) * (x + 1) ≤ M.choose x * (x + 1) := by
    rw [e]; exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right h1 (by omega)

lemma choose_le_of_half {M x : ℕ} (hx : M ≤ 2 * x) : ∀ d, M.choose (x + d) ≤ M.choose x := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (choose_succ_le (by omega)).trans ih

/-- Increasing side (the ratio is at least $1/4$): if $x + 1 \le 4(M - x)$, then $\binom Mx \le 4\binom M{x+1}$. -/
lemma choose_le_four_mul {M x : ℕ} (h : x + 1 ≤ 4 * (M - x)) :
    M.choose x ≤ 4 * M.choose (x + 1) := by
  have e := Nat.choose_succ_right_eq M x
  have hpos : 0 < M - x := by omega
  have h1 : M.choose x * (M - x) ≤ (4 * M.choose (x + 1)) * (M - x) := by
    rw [← e]
    calc M.choose (x + 1) * (x + 1) ≤ M.choose (x + 1) * (4 * (M - x)) :=
          Nat.mul_le_mul_left _ h
      _ = 4 * M.choose (x + 1) * (M - x) := by ring
  exact Nat.le_of_mul_le_mul_right h1 hpos

lemma choose_le_pow_four {M a : ℕ} :
    ∀ d, (∀ x, a ≤ x → x < a + d → 5 * x + 1 ≤ 4 * M) →
      M.choose a ≤ 4 ^ d * M.choose (a + d) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    have h1 := ih (fun x hx1 hx2 => h x hx1 (by omega))
    have h2 : M.choose (a + d) ≤ 4 * M.choose (a + d + 1) :=
      choose_le_four_mul (by have := h (a + d) (by omega) (by omega); omega)
    calc M.choose a ≤ 4 ^ d * M.choose (a + d) := h1
      _ ≤ 4 ^ d * (4 * M.choose (a + d + 1)) := Nat.mul_le_mul_left _ h2
      _ = 4 ^ (d + 1) * M.choose (a + (d + 1)) := by rw [pow_succ]; ring_nf

/-- The sum $\sum_{b < n}\binom jb \le 2^j$. -/
lemma sum_range_choose_le (j n : ℕ) : ∑ b ∈ Finset.range n, j.choose b ≤ 2 ^ j := by
  calc ∑ b ∈ Finset.range n, j.choose b ≤ ∑ b ∈ Finset.range (j + 1 + n), j.choose b :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    _ = 2 ^ j := by
        rw [Finset.sum_range_add, Nat.sum_range_choose]
        simp only [add_eq_left]
        exact Finset.sum_eq_zero (fun x _ => Nat.choose_eq_zero_of_lt (by omega))

/-- General form of the first part of **the binomial lemma**: $\binom{M+j}{k_{M+j}} \le 8^j\binom M{k_M}$ (no hypotheses on $M$, $j$). -/
lemma binomB_up_gen (M j : ℕ) : (M + j).choose (kn (M + j)) ≤ 8 ^ j * M.choose (kn M) := by
  set K := kn (M + j) with hK
  set C := M.choose (kn M) with hC
  have hmono : kn M ≤ K := kn_mono (by omega)
  have hKadd : K ≤ kn M + j := kn_add_le M j
  have hhalf := kn_ge_half M
  have hfive := kn_le_five M
  have hterm : ∀ ab ∈ Finset.antidiagonal K,
      M.choose ab.1 * j.choose ab.2 ≤ 4 ^ j * C * j.choose ab.2 := by
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    simp only at hab ⊢
    rcases Nat.lt_or_ge j b with hb | hb
    · simp [Nat.choose_eq_zero_of_lt hb]
    apply Nat.mul_le_mul_right
    rcases Nat.lt_or_ge a (kn M) with ha | ha
    · -- $a < k_M$, $k_M - a \le j$
      have hd : kn M - a ≤ j := by omega
      have h1 := choose_le_pow_four (M := M) (a := a) (kn M - a)
        (fun x hx1 hx2 => by omega)
      rw [show a + (kn M - a) = kn M by omega] at h1
      calc M.choose a ≤ 4 ^ (kn M - a) * C := h1
        _ ≤ 4 ^ j * C := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hd)
    · have h1 := choose_le_of_half hhalf (a - kn M)
      rw [show kn M + (a - kn M) = a by omega] at h1
      calc M.choose a ≤ C := h1
        _ = 1 * C := (one_mul _).symm
        _ ≤ 4 ^ j * C := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
  have hsum : ∑ ab ∈ Finset.antidiagonal K, j.choose ab.2 ≤ 2 ^ j := by
    have hs : ∑ ab ∈ Finset.antidiagonal K, j.choose ab.2
        = ∑ ab ∈ Finset.antidiagonal K, j.choose ab.1 := by
      rw [← Finset.Nat.sum_antidiagonal_swap]; rfl
    rw [hs, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => j.choose a) K]
    exact sum_range_choose_le j _
  calc (M + j).choose K = ∑ ab ∈ Finset.antidiagonal K, M.choose ab.1 * j.choose ab.2 :=
        Nat.add_choose_eq M j K
    _ ≤ ∑ ab ∈ Finset.antidiagonal K, 4 ^ j * C * j.choose ab.2 := Finset.sum_le_sum hterm
    _ = 4 ^ j * C * ∑ ab ∈ Finset.antidiagonal K, j.choose ab.2 := by rw [Finset.mul_sum]
    _ ≤ 4 ^ j * C * 2 ^ j := Nat.mul_le_mul_left _ hsum
    _ = 8 ^ j * C := by
        rw [show (8 : ℕ) = 4 * 2 by norm_num, mul_pow]; ring

/-! ## Bridge between parity words and `sig` -/

lemma sig_eq_count' (t y : ℕ) : sig t y = (pwL t y).count true := by
  induction t with
  | zero => simp [sig, pwL]
  | succ t ih =>
    have hs : sig (t + 1) y = sig t y + (if T^[t] y % 2 = 1 then 1 else 0) := by
      unfold sig
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    have hp : pwL (t + 1) y = pwL t y ++ [decide (T^[t] y % 2 = 1)] := by
      simp [pwL, List.range_succ]
    rw [hs, hp, List.count_append, ih]
    by_cases h : T^[t] y % 2 = 1 <;> simp [h]

lemma pwL_take {i j : ℕ} (h : i ≤ j) (y : ℕ) : pwL i y = (pwL j y).take i := by
  unfold pwL
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

/-! ## The balance lemma (`bal_card`, `bal_gain`) -/

/-- A word of length `M` is in the image of `List.ofFn`. -/
lemma mem_image_ofFn {M : ℕ} (w : List Bool) :
    w ∈ (Finset.univ : Finset (Fin M → Bool)).image List.ofFn ↔ w.length = M := by
  constructor
  · intro hw
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hw
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.2 ⟨fun i => w[i], Finset.mem_univ _, List.ofFn_getElem⟩

lemma count_ofFn {M : ℕ} (f : Fin M → Bool) :
    (List.ofFn f).count true = (Finset.univ.filter (fun i => f i = true)).card := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    by_cases h : f 0 = true <;> simp [h, add_comm]

/-- Words of length `M` and weight `k`. -/
def wordsK (M k : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin M → Bool)).image List.ofFn).filter (fun w => w.count true = k)

lemma choose_le_card_wordsK (M k : ℕ) : M.choose k ≤ (wordsK M k).card := by
  have h1 : ((Finset.univ : Finset (Fin M)).powersetCard k).card = M.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← h1]
  apply Finset.card_le_card_of_injOn (fun S => List.ofFn (fun i => decide (i ∈ S)))
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
    simp only [Finset.mem_coe, wordsK, Finset.mem_filter]
    refine ⟨(mem_image_ofFn _).2 List.length_ofFn, ?_⟩
    rw [count_ofFn]
    simp only [decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hS.2
  · intro S _ S' _ h
    have h' := List.ofFn_injective h
    ext i
    have := congrFun h' i
    simpa using this

/-- Minimum point of a rotation: every word of weight $k_M$ can be rotated into $\mathcal W_M$. -/
lemma exists_rotate_mem {M : ℕ} (hM : 1 ≤ M) {w : List Bool} (hw : w ∈ wordsK M (kn M)) :
    ∃ r, r < M ∧ w.rotate r ∈ Wset M := by
  simp only [wordsK, Finset.mem_filter, mem_image_ofFn] at hw
  obtain ⟨hlen, hcnt⟩ := hw
  set k := kn M
  let φ : ℕ → ℤ := fun i => (M : ℤ) * (pre w i : ℤ) - (i : ℤ) * (k : ℤ)
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image (Finset.range M) φ
    ⟨0, Finset.mem_range.2 (by omega)⟩
  rw [Finset.mem_range] at hr
  have hpreM : pre w M = k := by
    unfold pre; rw [← hlen, List.take_length, hcnt]
  have hmin' : ∀ x, x ≤ M → φ r ≤ φ x := by
    intro x hx
    rcases Nat.lt_or_ge x M with h | h
    · exact hmin x (Finset.mem_range.2 h)
    · have hx' : x = M := by omega
      have h0 := hmin 0 (Finset.mem_range.2 (by omega))
      have e0 : φ 0 = 0 := by simp [φ, pre]
      have eM : φ x = 0 := by simp only [φ, hx', hpreM]; ring
      rw [eM]; rw [e0] at h0; exact h0
  refine ⟨r, hr, ?_⟩
  have hrot : w.rotate r = w.drop r ++ w.take r := List.rotate_eq_drop_append_take (by omega)
  have hdlen : (w.drop r).length = M - r := by rw [List.length_drop, hlen]
  -- `pre w (r + i) = pre w r + count (take i (drop r w))`
  have hadd : ∀ i, pre w (r + i) = pre w r + ((w.drop r).take i).count true := by
    intro i; unfold pre; rw [List.take_add, List.count_append]
  simp only [Wset, Finset.mem_filter, mem_image_ofFn]
  refine ⟨by rw [List.length_rotate, hlen], ?_, ?_⟩
  · rw [(List.rotate_perm w r).count_eq, hcnt]
  · intro i hi
    rcases le_or_gt i (M - r) with hi1 | hi1
    · have hp : pre (w.rotate r) i = ((w.drop r).take i).count true := by
        unfold pre; rw [hrot, List.take_append_of_le_length (by omega)]
      rw [hp]
      have h1 := hmin' (r + i) (by omega)
      have h2 := hadd i
      simp only [φ] at h1
      rw [h2] at h1
      push_cast at h1
      have : (i : ℤ) * k ≤ (M : ℤ) * (((w.drop r).take i).count true : ℕ) := by nlinarith
      exact_mod_cast this
    · set i' := i - (M - r) with hi'
      have hp : pre (w.rotate r) i = (w.drop r).count true + pre w i' := by
        unfold pre
        rw [hrot, List.take_append, hdlen, List.take_of_length_le (by omega), List.count_append,
          List.take_take, Nat.min_eq_left (by omega)]
      have hsplit : pre w r + (w.drop r).count true = k := by
        unfold pre; rw [← List.count_append, List.take_append_drop, hcnt]
      rw [hp]
      have h1 := hmin' i' (by omega)
      simp only [φ] at h1
      have hi2 : (i : ℤ) = i' + M - r := by omega
      have hs' : ((w.drop r).count true : ℤ) = k - pre w r := by omega
      have : (i : ℤ) * k ≤ (M : ℤ) * (((w.drop r).count true + pre w i' : ℕ) : ℤ) := by
        push_cast
        rw [hi2, hs']
        nlinarith
      exact_mod_cast this

end U2

open U2 in
lemma kn_spec (n : ℕ) : 2 ^ n ≤ 3 ^ kn n ∧ ∀ j, j < kn n → 3 ^ j < 2 ^ n := kn_spec' n

lemma kn_le (n : ℕ) : kn n ≤ n := U2.kn_le' n

/-- The counting part of **the balance lemma**. -/
lemma bal_card (M : ℕ) (hM : 1 ≤ M) : M.choose (kn M) ≤ M * (Wset M).card := by
  have hsub : U2.wordsK M (kn M) ⊆
      (Finset.range M ×ˢ Wset M).image (fun p : ℕ × List Bool => p.2.rotate p.1) := by
    intro w hw
    obtain ⟨r, hr, hmem⟩ := U2.exists_rotate_mem hM hw
    have hlen : w.length = M := by
      simp only [U2.wordsK, Finset.mem_filter, U2.mem_image_ofFn] at hw; exact hw.1
    refine Finset.mem_image.2 ⟨((M - r) % M, w.rotate r), ?_, ?_⟩
    · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (by omega)), hmem⟩
    · simp only
      have hl : (w.rotate r).length = M := by rw [List.length_rotate, hlen]
      rw [← hl, List.rotate_mod, hl, List.rotate_rotate, show r + (M - r) = w.length by omega,
        List.rotate_length]
  calc M.choose (kn M) ≤ (U2.wordsK M (kn M)).card := U2.choose_le_card_wordsK M _
    _ ≤ ((Finset.range M ×ˢ Wset M).image (fun p : ℕ × List Bool => p.2.rotate p.1)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range M ×ˢ Wset M).card := Finset.card_image_le
    _ = M * (Wset M).card := by rw [Finset.card_product, Finset.card_range]

/-- The gain part of **the balance lemma**. -/
lemma bal_gain {M : ℕ} {w : List Bool} (hw : w ∈ Wset M) {i : ℕ} (hi : i ≤ M) : 2 ^ i ≤ 3 ^ pre w i := by
  simp only [Wset, Finset.mem_filter] at hw
  have hc := hw.2.2 i hi
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · have : i = 0 := by omega
    subst this; simpa using Nat.one_le_pow (pre w 0) 3 (by norm_num)
  have hk := (kn_spec M).1
  rw [← Nat.pow_le_pow_iff_left (Nat.pos_iff_ne_zero.1 hpos)]
  calc (2 ^ i) ^ M = (2 ^ M) ^ i := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (3 ^ kn M) ^ i := Nat.pow_le_pow_left hk _
    _ = 3 ^ (i * kn M) := by rw [← pow_mul, mul_comm]
    _ ≤ 3 ^ (M * pre w i) := Nat.pow_le_pow_right (by norm_num) hc
    _ = (3 ^ pre w i) ^ M := by rw [← pow_mul, mul_comm]

/-- (G2), (G3) of step 2: a gain if the parity word is $1^Jw$ ($w \in \mathcal W_{M'}$). -/
lemma gain_of_word {y J M' : ℕ} {w : List Bool} (hw : w ∈ Wset M')
    (hpw : pwL (J + M') y = List.replicate J true ++ w) :
    ∀ i, i ≤ J + M' → min i J ≤ sig i y ∧ (J ≤ i → 3 ^ J * 2 ^ (i - J) ≤ 3 ^ sig i y) := by
  intro i hi
  have hs : sig i y = (List.take i (List.replicate J true ++ w)).count true := by
    rw [U2.sig_eq_count', U2.pwL_take hi, hpw]
  rcases le_or_gt i J with h | h
  · have ht : List.take i (List.replicate J true ++ w) = List.replicate i true := by
      rw [List.take_append_of_le_length (by simpa using h), List.take_replicate,
        Nat.min_eq_left h]
    rw [hs, ht, List.count_replicate_self, Nat.min_eq_left h]
    refine ⟨le_rfl, fun hJ => ?_⟩
    have : i = J := le_antisymm h hJ
    subst this; simp
  · have ht : (List.take i (List.replicate J true ++ w)).count true = J + pre w (i - J) := by
      rw [List.take_append, List.length_replicate, List.take_replicate, Nat.min_eq_right h.le,
        List.count_append, List.count_replicate_self]
      rfl
    rw [hs, ht, Nat.min_eq_right h.le]
    refine ⟨Nat.le_add_right _ _, fun _ => ?_⟩
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (bal_gain hw (by omega))

/-- The first part of **the binomial lemma** ($M \ge 400$, $0 \le j \le M/100$). -/
lemma binomB_up (M j : ℕ) (hM : 400 ≤ M) (hj : 100 * j ≤ M) :
    (M + j).choose (kn (M + j)) ≤ 4 * 8 ^ j * M.choose (kn M) := by
  have h := U2.binomB_up_gen M j
  calc (M + j).choose (kn (M + j)) ≤ 8 ^ j * M.choose (kn M) := h
    _ ≤ 4 * 8 ^ j * M.choose (kn M) := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)

/-- The second part of **the binomial lemma**. The written proof assumes $M \ge 400$, $j \le M/100$, but the proof (Vandermonde) uses only $j \le M$.
This is the form with fewer hypotheses (it contains the form of the written proof). -/
lemma binomB_down (M j : ℕ) (hj : j ≤ M) : (M - j).choose (kn (M - j)) ≤ M.choose (kn M) := by
  set n := M - j with hn
  have hM : M = n + j := by omega
  rw [hM]
  have hmono : kn n ≤ kn (n + j) := U2.kn_mono (by omega)
  have hadd : kn (n + j) ≤ kn n + j := U2.kn_add_le n j
  rw [Nat.add_choose_eq]
  have hmem : (kn n, kn (n + j) - kn n) ∈ Finset.antidiagonal (kn (n + j)) := by
    rw [Finset.mem_antidiagonal]; omega
  calc n.choose (kn n) = n.choose (kn n) * 1 := (mul_one _).symm
    _ ≤ n.choose (kn n) * j.choose (kn (n + j) - kn n) :=
        Nat.mul_le_mul_left _ (Nat.choose_pos (by omega))
    _ ≤ ∑ ij ∈ Finset.antidiagonal (kn (n + j)), n.choose ij.1 * j.choose ij.2 :=
        Finset.single_le_sum (f := fun ij : ℕ × ℕ => n.choose ij.1 * j.choose ij.2)
          (fun _ _ => Nat.zero_le _) hmem

end Collatz.Buchi.R3.H5
