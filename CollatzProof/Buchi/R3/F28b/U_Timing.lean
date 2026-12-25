/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_Timing`.
Written proof: claim (i) of the alternating chain (the times $J_k$ of the first long points), rewritten as integer
estimates.

Route:
* `Jsum_succ`, `UTiming.Jsum_le`: the recursion and the monotonicity of the sums of block lengths.
* `UTiming.blockWord_in`: at position $J_k + i$ ($i < s_k$) inside block $k < t$, the word is 1 if and only if $i \ge s_k - q_k$
  (the block intervals $[J_k, J_{k+1})$ are disjoint).
* `UTiming.qw_inner`, `qw_blockWord_J`, `qw_blockWord`: $Q(J_k + i) = Q_k + (i - (s_k - q_k))$ by induction on $i$, and
  $Q(J_k) = Q_k$ by induction on $k$.
* `chain_value`: read the second half of lemma `F28b.shadowX` (`shadowX`) at $i := J_k$, and use $Q(J_k) = Q_k$ from `qw_blockWord_J`.
* `timing`: for each block $k$ take the witness of `FirstLong` to be $j := s_k$. With $A_k := 3^{Q_k}2^{J-J_k}$,
  $A_kh \le y_k < A_k(h+2)$. At the end ($i = s_k$), $A_{k+1}2^{s_k} = A_k3^{q_k}$ and `hh1` give
  $D(y_k + 1) \le DA_k(h+2) \le A_{k+1}h \le y_{k+1}$. In between ($1 \le i < s_k$), with $a := (i - (s_k - q_k))_+$ and
  $B := 3^{Q_k + a}2^{J - J_k - i}$: $T^{J_k+i}(x) < B(h+2)$, $B2^i = A_k3^a$, and the natural-number inequality
  $3^a(h+2) \le Dh2^i$ (`UTiming.mid_ineq`: for $a = 0$ from $h \ge 1$, $D \ge 2$, $i \ge 1$; for $a \ge 1$ from $m := s_k - i \ge 1$,
  $3\cdot2^m \le 2\cdot3^m$ and `hh2`) give $B(h+2) \le DA_kh \le Dy_k < D(y_k+1)$. For $i = 0$, $y_k < D(y_k+1)$.
  $h \ge 1$ follows from `hh1` (if $h = 0$, the left side is positive and the right side is 0).
-/
import CollatzProof.Buchi.R3.F28b.Defs
import CollatzProof.Buchi.R3.F28b.U_ShadowX
import CollatzProof.Buchi.R3.TransCh.U_ChainA

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

theorem Jsum_succ (s : ℕ → ℕ) (k : ℕ) : Jsum s (k + 1) = Jsum s k + s k := by
  unfold Jsum
  rw [Finset.sum_range_succ]

namespace UTiming

lemma Jsum_zero (s : ℕ → ℕ) : Jsum s 0 = 0 := by
  simp [Jsum]

lemma Jsum_add (s : ℕ → ℕ) (k : ℕ) : ∀ d, Jsum s k ≤ Jsum s (k + d) := by
  intro d
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [show k + (d + 1) = (k + d) + 1 by omega, Jsum_succ]
    omega

/-- $J_k$ is monotone in $k$. -/
lemma Jsum_le (s : ℕ → ℕ) {k k' : ℕ} (h : k ≤ k') : Jsum s k ≤ Jsum s k' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact Jsum_add s k d

/-- At position $J_k + i$ ($i < s_k$) inside block $k < t$, the value of the word is "$i \ge s_k - q_k$". -/
lemma blockWord_in {q s : ℕ → ℕ} {t k : ℕ} (hk : k < t) {i : ℕ} (hi : i < s k) :
    blockWord q s t (Jsum s k + i) = decide (s k - q k ≤ i) := by
  unfold blockWord
  rw [decide_eq_decide]
  constructor
  · rintro ⟨k', _, h1, h2⟩
    rcases lt_trichotomy k' k with hlt | heq | hgt
    · have := Jsum_le s (show k' + 1 ≤ k by omega)
      omega
    · subst heq
      omega
    · have := Jsum_le s (show k + 1 ≤ k' by omega)
      rw [Jsum_succ] at this
      omega
  · intro hc
    refine ⟨k, Finset.mem_range.mpr hk, by omega, ?_⟩
    rw [Jsum_succ]
    omega

/-- The number of 1s inside block $k$ (induction on $i$, assuming $Q(J_k) = Q_k$). -/
lemma qw_inner {q s : ℕ → ℕ} {t k : ℕ} (hk : k < t)
    (hJ : Qw (blockWord q s t) (Jsum s k) = Jsum q k) :
    ∀ i, i ≤ s k → Qw (blockWord q s t) (Jsum s k + i) = Jsum q k + (i - (s k - q k)) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.add_zero, hJ, Nat.zero_sub, Nat.add_zero]
  | succ i ih =>
    intro hi
    rw [show Jsum s k + (i + 1) = (Jsum s k + i) + 1 by omega, Qw_succ, ih (by omega),
      blockWord_in hk (show i < s k by omega)]
    simp only [decide_eq_true_eq]
    split_ifs with hc <;> omega

/-- $Q(J_k) = Q_k$ at the block boundaries ($k \le t$). -/
lemma qwJ {q s : ℕ → ℕ} {t : ℕ} (hqs : ∀ k, k < t → q k ≤ s k) :
    ∀ k, k ≤ t → Qw (blockWord q s t) (Jsum s k) = Jsum q k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Jsum_zero, Jsum_zero, Qw_zero]
  | succ k ih =>
    intro hk
    have hJ := ih (by omega)
    rw [Jsum_succ s k, qw_inner (show k < t by omega) hJ (s k) le_rfl, Jsum_succ q k]
    have := hqs k (by omega)
    omega

end UTiming

/-- The number of 1s inside block $k$: $Q(J_k + i) = Q_k + (i - (s_k - q_k))_+$ ($i \le s_k$). -/
theorem qw_blockWord {q s : ℕ → ℕ} {t : ℕ} (hqs : ∀ k, k < t → q k ≤ s k) :
    ∀ k, k < t → ∀ i, i ≤ s k →
      Qw (blockWord q s t) (Jsum s k + i) = Jsum q k + (i - (s k - q k)) := by
  intro k hk i hi
  exact UTiming.qw_inner hk (UTiming.qwJ hqs k (le_of_lt hk)) i hi

/-- $Q(J_k) = Q_k$ at the block boundaries ($k \le t$). -/
theorem qw_blockWord_J {q s : ℕ → ℕ} {t : ℕ} (hqs : ∀ k, k < t → q k ≤ s k) :
    ∀ k, k ≤ t → Qw (blockWord q s t) (Jsum s k) = Jsum q k :=
  UTiming.qwJ hqs

namespace UTiming

/-- $3\cdot2^m \le 2\cdot3^m$ ($m \ge 1$). -/
lemma three_two_pow : ∀ m : ℕ, 1 ≤ m → 3 * 2 ^ m ≤ 2 * 3 ^ m := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      norm_num
    · have := ih h0
      rw [pow_succ, pow_succ]
      omega

/-- $h \ge 1$ from `hh1`. -/
lemma one_le_h {D h qk sk : ℕ} (hD : 2 ≤ D) (hh1 : D * (h + 2) * 2 ^ sk ≤ 3 ^ qk * h) : 1 ≤ h := by
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · exfalso
    rw [h0, Nat.mul_zero] at hh1
    have hpos : 0 < D * (0 + 2) * 2 ^ sk :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.two_pow_pos sk)
    omega
  · exact h0

/-- The ratio estimate at intermediate times: $3^{(i - (s - q))_+}(h + 2) \le Dh2^i$ ($1 \le i < s$, $q \le s$, $h \ge 1$, `hh2`). -/
lemma mid_ineq {D q s i h : ℕ} (hD : 2 ≤ D) (hq : q ≤ s) (hi1 : 1 ≤ i) (his : i < s) (hh : 1 ≤ h)
    (hh2 : 2 * 3 ^ q * (h + 2) ≤ 3 * D * h * 2 ^ s) :
    3 ^ (i - (s - q)) * (h + 2) ≤ D * h * 2 ^ i := by
  by_cases hc : i ≤ s - q
  · have ha : i - (s - q) = 0 := by omega
    rw [ha, pow_zero, Nat.one_mul]
    have h2i : 2 ≤ 2 ^ i := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
    have h4 : 2 * 2 ≤ D * 2 ^ i := Nat.mul_le_mul hD h2i
    calc h + 2 ≤ h * (2 * 2) := by omega
      _ ≤ h * (D * 2 ^ i) := Nat.mul_le_mul_left _ h4
      _ = D * h * 2 ^ i := by ring
  · have hq' : q = (i - (s - q)) + (s - i) := by omega
    have hs' : s = i + (s - i) := by omega
    have h32 := three_two_pow (s - i) (by omega)
    have h3q : 3 ^ q = 3 ^ (i - (s - q)) * 3 ^ (s - i) := by
      rw [← pow_add, ← hq']
    have h2s : 2 ^ s = 2 ^ i * 2 ^ (s - i) := by
      rw [← pow_add, ← hs']
    rw [h3q, h2s] at hh2
    have key : (3 * 2 ^ (s - i)) * (3 ^ (i - (s - q)) * (h + 2)) ≤
        (3 * 2 ^ (s - i)) * (D * h * 2 ^ i) := by
      calc (3 * 2 ^ (s - i)) * (3 ^ (i - (s - q)) * (h + 2))
          ≤ (2 * 3 ^ (s - i)) * (3 ^ (i - (s - q)) * (h + 2)) := Nat.mul_le_mul_right _ h32
        _ = 2 * (3 ^ (i - (s - q)) * 3 ^ (s - i)) * (h + 2) := by ring
        _ ≤ 3 * D * h * (2 ^ i * 2 ^ (s - i)) := hh2
        _ = (3 * 2 ^ (s - i)) * (D * h * 2 ^ i) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- The value estimate at intermediate times: $Bh + \theta' < D(Ah + \theta + 1)$ ($A = ab$, $B = cd$, $B2^i = A3^e$). -/
lemma mid_bound {a b c d D h θ θi e i : ℕ} (hBA : c * d * 2 ^ i = a * b * 3 ^ e)
    (hmid : 3 ^ e * (h + 2) ≤ D * h * 2 ^ i) (hθi : θi < 2 * c * d) :
    c * d * h + θi < D * (a * b * h + θ + 1) := by
  have h1 : c * d * (h + 2) * 2 ^ i ≤ D * (a * b) * h * 2 ^ i := by
    calc c * d * (h + 2) * 2 ^ i = (c * d * 2 ^ i) * (h + 2) := by ring
      _ = a * b * (3 ^ e * (h + 2)) := by rw [hBA]; ring
      _ ≤ a * b * (D * h * 2 ^ i) := Nat.mul_le_mul_left _ hmid
      _ = D * (a * b) * h * 2 ^ i := by ring
  have h2 : c * d * (h + 2) ≤ D * (a * b) * h := Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos i)
  have h3 : D * (a * b * h) ≤ D * (a * b * h + θ + 1) := Nat.mul_le_mul_left _ (by omega)
  calc c * d * h + θi < c * d * h + 2 * c * d := by omega
    _ = c * d * (h + 2) := by ring
    _ ≤ D * (a * b) * h := h2
    _ = D * (a * b * h) := by ring
    _ ≤ D * (a * b * h + θ + 1) := h3

/-- The value estimate at the end time: $D(Ah + \theta + 1) \le A'h + \theta'$ ($A = ab$, $A' = cd$, $A3^{q_k} = A'2^{s_k}$). -/
lemma end_bound {a b c d D h θ θ' qk sk : ℕ} (hAA : a * b * 3 ^ qk = c * d * 2 ^ sk)
    (hh1 : D * (h + 2) * 2 ^ sk ≤ 3 ^ qk * h) (hθ : θ < 2 * a * b) :
    D * (a * b * h + θ + 1) ≤ c * d * h + θ' := by
  have h0 : a * b * h + θ + 1 ≤ a * b * (h + 2) := by
    have : a * b * (h + 2) = a * b * h + 2 * a * b := by ring
    omega
  have h1 : D * (a * b * (h + 2)) * 2 ^ sk ≤ c * d * h * 2 ^ sk := by
    calc D * (a * b * (h + 2)) * 2 ^ sk = a * b * (D * (h + 2) * 2 ^ sk) := by ring
      _ ≤ a * b * (3 ^ qk * h) := Nat.mul_le_mul_left _ hh1
      _ = (a * b * 3 ^ qk) * h := by ring
      _ = c * d * h * 2 ^ sk := by rw [hAA]; ring
  have h2 : D * (a * b * (h + 2)) ≤ c * d * h := Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos sk)
  calc D * (a * b * h + θ + 1) ≤ D * (a * b * (h + 2)) := Nat.mul_le_mul_left _ h0
    _ ≤ c * d * h := h2
    _ ≤ c * d * h + θ' := Nat.le_add_right _ _

end UTiming

/-- The values of the chain points (lemma `F28b.shadowX` read at the block boundaries): $y_k = 3^{Q_k}2^{J-J_k}h + T^{J_k}(v)$,
$0 \le T^{J_k}(v) < 2\cdot3^{Q_k}2^{J-J_k}$. -/
theorem chain_value {t : ℕ} {q s : ℕ → ℕ} (hqs : ∀ k, k < t → q k ≤ s k)
    {v : ℕ} (hv : v < 2 ^ Jsum s t)
    (hpar : ∀ i, i < Jsum s t → T^[i] v % 2 = (if blockWord q s t i then 1 else 0)) (h : ℕ) :
    ∀ k, k ≤ t →
      T^[Jsum s k] (v + 2 ^ Jsum s t * h) = 3 ^ Jsum q k * 2 ^ (Jsum s t - Jsum s k) * h + T^[Jsum s k] v ∧
      T^[Jsum s k] v < 2 * 3 ^ Jsum q k * 2 ^ (Jsum s t - Jsum s k) := by
  intro k hk
  have hsx := (shadowX (Jsum s t) (blockWord q s t)).2 v hv hpar h (Jsum s k) (UTiming.Jsum_le s hk)
  rw [qw_blockWord_J hqs k hk] at hsx
  exact hsx

/-- **The timing lemma** (claim (i) in the written proof, rewritten as integer estimates): if the ratio $\rho_k = 3^{q_k}/2^{s_k}$ of block $k$ satisfies
$D(1 + 2/h) \le \rho_k$ and $\rho_k(1 + 2/h) \le 1.5D$, then the first long points of $x := v + 2^Jh$ are
$y_k = T^{J_k}(x)$ ($k \le t$). The written proof shows the same with $g$ and $h \ge 8/(g\ln2)$ (this form is an integer version of the estimate of (i) in the written proof, and
it holds for large $h$ when $\rho_k \in (D, 1.5D)$). -/
theorem timing {D t : ℕ} (hD : 2 ≤ D) {q s : ℕ → ℕ} (hqs : ∀ k, k < t → 1 ≤ q k ∧ q k ≤ s k)
    {v : ℕ} (hv : v < 2 ^ Jsum s t)
    (hpar : ∀ i, i < Jsum s t → T^[i] v % 2 = (if blockWord q s t i then 1 else 0))
    {h : ℕ} (hh1 : ∀ k, k < t → D * (h + 2) * 2 ^ s k ≤ 3 ^ q k * h)
    (hh2 : ∀ k, k < t → 2 * 3 ^ q k * (h + 2) ≤ 3 * D * h * 2 ^ s k) :
    TransCh.IsChain D (v + 2 ^ Jsum s t * h) t (fun k => T^[Jsum s k] (v + 2 ^ Jsum s t * h)) := by
  have hqs' : ∀ k, k < t → q k ≤ s k := fun k hk => (hqs k hk).2
  have hcv := chain_value hqs' hv hpar h
  unfold TransCh.IsChain
  refine ⟨?_, fun k hk => ?_⟩
  · simp only [UTiming.Jsum_zero, Function.iterate_zero, id_eq]
  unfold Y2U.FirstLong
  beta_reduce
  have hqk := (hqs k hk).2
  have hh : 1 ≤ h := UTiming.one_le_h hD (hh1 k hk)
  obtain ⟨hyk, hθk⟩ := hcv k hk.le
  obtain ⟨hyk1, hθk1⟩ := hcv (k + 1) (by omega)
  have hJk1 : Jsum s k + s k ≤ Jsum s t := by
    rw [← Jsum_succ]
    exact UTiming.Jsum_le s (by omega)
  have hit : ∀ j, T^[j] (T^[Jsum s k] (v + 2 ^ Jsum s t * h)) =
      T^[Jsum s k + j] (v + 2 ^ Jsum s t * h) := by
    intro j
    rw [Nat.add_comm (Jsum s k) j, Function.iterate_add_apply]
  refine ⟨s k, ?_, ?_, ?_⟩
  · rw [hit, Jsum_succ]
  · rw [hit, ← Jsum_succ, hyk1, hyk]
    have hAA : 3 ^ Jsum q k * 2 ^ (Jsum s t - Jsum s k) * 3 ^ q k =
        3 ^ Jsum q (k + 1) * 2 ^ (Jsum s t - Jsum s (k + 1)) * 2 ^ s k := by
      rw [Jsum_succ q k, Jsum_succ s k,
        show Jsum s t - Jsum s k = (Jsum s t - (Jsum s k + s k)) + s k by omega, pow_add, pow_add]
      ring
    exact UTiming.end_bound hAA (hh1 k hk) hθk
  · intro i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      simp only [Function.iterate_zero, id_eq]
      have : 2 * (T^[Jsum s k] (v + 2 ^ Jsum s t * h) + 1) ≤
          D * (T^[Jsum s k] (v + 2 ^ Jsum s t * h) + 1) := Nat.mul_le_mul_right _ hD
      omega
    · rw [hit]
      have hpos : Jsum s k + i ≤ Jsum s t := by omega
      obtain ⟨he, hlt⟩ :=
        (shadowX (Jsum s t) (blockWord q s t)).2 v hv hpar h (Jsum s k + i) hpos
      rw [qw_blockWord hqs' k hk i hi.le] at he hlt
      rw [he, hyk]
      have hBA : 3 ^ (Jsum q k + (i - (s k - q k))) * 2 ^ (Jsum s t - (Jsum s k + i)) * 2 ^ i =
          3 ^ Jsum q k * 2 ^ (Jsum s t - Jsum s k) * 3 ^ (i - (s k - q k)) := by
        rw [show Jsum s t - Jsum s k = (Jsum s t - (Jsum s k + i)) + i by omega, pow_add, pow_add]
        ring
      exact UTiming.mid_bound hBA (UTiming.mid_ineq hD hqk hi0 hi hh (hh2 k hk)) hlt

end Collatz.Buchi.R3.F28b
