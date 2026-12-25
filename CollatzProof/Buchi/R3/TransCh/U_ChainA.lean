/-
Implementation of module `U_ChainA` of the base theorem `TransCh.transCh`.
Written proof: the properties of the "sequence of first long points"
($y_{k+1} \ge D(y_k+1)$, $y_{k+1}+1 \le 2D(y_k+1)$, $y_k+1 \le (2D)^k(x+1)$), and Lemma `F28a.win_stmt`.
Difference from the written proof: the written proof derives $y_{k+1}+1 \le 2D(y_k+1)$ from $T(n) \le 2n$; here it is derived from $2T(n) \le 3n+1$ (the form of Lemma `F28a.win_stmt`)
(`F28a.win_stmt` gives $2(y+1) \le 3D(x+1) \le 4D(x+1)$).
-/
import CollatzProof.Buchi.R3.TransCh.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.TransCh

open Collatz.Buchi

namespace UChainA

/-- $2T(n) \le 3n + 1$ ($T(n) \le (3n+1)/2$). -/
theorem two_mul_T_le (n : ℕ) : 2 * T n ≤ 3 * n + 1 := by
  unfold T
  split_ifs <;> omega

end UChainA

open UChainA

theorem firstLong_unique {D y y' x : ℕ} (h : Y2U.FirstLong D y x) (h' : Y2U.FirstLong D y' x) :
    y = y' := by
  obtain ⟨j, rfl, hj, hjmin⟩ := h
  obtain ⟨j', rfl, hj', hjmin'⟩ := h'
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd hj (not_le.mpr (hjmin' j hlt))
  · rw [heq]
  · exact absurd hj' (not_le.mpr (hjmin j' hgt))

theorem firstLong_pos {D y x : ℕ} (hD : 1 ≤ D) (h : Y2U.FirstLong D y x) :
    ∃ j, 1 ≤ j ∧ y = T^[j] x ∧ ∀ i, i < j → T^[i] x < D * (x + 1) := by
  obtain ⟨j, hy, hj, hjmin⟩ := h
  refine ⟨j, ?_, hy, hjmin⟩
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    simp only [Function.iterate_zero, id_eq] at hj
    have hx : x + 1 ≤ D * (x + 1) := Nat.le_mul_of_pos_left (x + 1) hD
    omega
  · exact hpos

/-- Lemma `F28a.win_stmt` of the paper: $y' \le 1.5D(y+1) - 1$ (used by `F28a.saPow_stmt`; not used by the mirror lemmas). -/
theorem firstLong_win {D y x : ℕ} (hD : 1 ≤ D) (h : Y2U.FirstLong D y x) :
    2 * y + 2 ≤ 3 * D * (x + 1) := by
  obtain ⟨j, hj1, rfl, hmin⟩ := firstLong_pos hD h
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h1 := hmin i (by omega)
  have h2 := two_mul_T_le (T^[i] x)
  rw [Function.iterate_succ_apply']
  have e : 3 * D * (x + 1) = 3 * (D * (x + 1)) := by ring
  rw [e]
  generalize D * (x + 1) = M at h1 ⊢
  omega

theorem firstLong_exists {D x : ℕ} (h : ∃ j, D * (x + 1) ≤ T^[j] x) :
    ∃ y, Y2U.FirstLong D y x := by
  classical
  refine ⟨T^[Nat.find h] x, Nat.find h, rfl, Nat.find_spec h, fun i hi => ?_⟩
  exact not_le.mp (Nat.find_min h hi)

theorem firstLong_none {D x : ℕ} (h : ¬ ∃ y, Y2U.FirstLong D y x) :
    ∀ i, T^[i] x < D * (x + 1) := by
  intro i
  by_contra hc
  exact h (firstLong_exists ⟨i, not_lt.mp hc⟩)

theorem isChain_lower {D x t : ℕ} {y : ℕ → ℕ} (h : IsChain D x t y) :
    ∀ k, 1 ≤ k → k ≤ t → D ^ k * (x + 1) ≤ y k := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
    intro _ hkt
    obtain ⟨j, hy, hj, -⟩ := h.2 k (by omega)
    rw [← hy] at hj
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      rw [h.1] at hj
      simpa using hj
    · have hk := ih hpos (by omega)
      calc D ^ (k + 1) * (x + 1) = D * (D ^ k * (x + 1)) := by ring
        _ ≤ D * (y k + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ y (k + 1) := hj

theorem firstLong_le {D y x : ℕ} (hD : 1 ≤ D) (h : Y2U.FirstLong D y x) :
    y + 1 ≤ 2 * D * (x + 1) := by
  have hw := firstLong_win hD h
  have e1 : 3 * D * (x + 1) = 3 * (D * (x + 1)) := by ring
  have e2 : 2 * D * (x + 1) = 2 * (D * (x + 1)) := by ring
  rw [e1] at hw
  rw [e2]
  generalize D * (x + 1) = M at hw ⊢
  omega

theorem isChain_upper {D x t : ℕ} {y : ℕ → ℕ} (hD : 1 ≤ D) (h : IsChain D x t y) :
    ∀ k k', k ≤ k' → k' ≤ t → y k' + 1 ≤ (2 * D) ^ (k' - k) * (y k + 1) := by
  intro k k' hkk'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  clear hkk'
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := firstLong_le hD (h.2 (k + m) (by omega))
    rw [show k + m - k = m by omega] at h1
    rw [show k + (m + 1) - k = m + 1 by omega, show k + (m + 1) = k + m + 1 by omega]
    calc y (k + m + 1) + 1 ≤ 2 * D * (y (k + m) + 1) := h2
      _ ≤ 2 * D * ((2 * D) ^ m * (y k + 1)) := Nat.mul_le_mul_left _ h1
      _ = (2 * D) ^ (m + 1) * (y k + 1) := by ring

theorem isChain_le_len {D x t t' : ℕ} {y : ℕ → ℕ} (h : IsChain D x t y) (ht : t' ≤ t) :
    IsChain D x t' y :=
  ⟨h.1, fun k hk => h.2 k (by omega)⟩

theorem isChain_unique {D x t : ℕ} {y y' : ℕ → ℕ} (h : IsChain D x t y) (h' : IsChain D x t y') :
    ∀ k, k ≤ t → y k = y' k := by
  intro k
  induction k with
  | zero => intro _; rw [h.1, h'.1]
  | succ k ih =>
    intro hk
    have e := ih (by omega)
    have h1 := h.2 k (by omega)
    have h2 := h'.2 k (by omega)
    rw [← e] at h2
    exact firstLong_unique h1 h2

theorem chain_exists_or_stop (D x t : ℕ) :
    (∃ y, IsChain D x t y) ∨
      ∃ L, L < t ∧ ∃ y, IsChain D x L y ∧ ∀ i, T^[i] (y L) < D * (y L + 1) := by
  induction t with
  | zero => exact Or.inl ⟨fun _ => x, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ t ih =>
    rcases ih with ⟨y, hy⟩ | ⟨L, hL, y, hy, hstop⟩
    · by_cases hex : ∃ y', Y2U.FirstLong D y' (y t)
      · obtain ⟨y', hy'⟩ := hex
        left
        refine ⟨fun k => if k ≤ t then y k else y', ?_, ?_⟩
        · show (if 0 ≤ t then y 0 else y') = x
          rw [ite_eq_left (Nat.zero_le _)]
          exact hy.1
        · intro k hk
          show Y2U.FirstLong D (if k + 1 ≤ t then y (k + 1) else y') (if k ≤ t then y k else y')
          by_cases hkt : k < t
          · rw [ite_eq_left (by omega : k + 1 ≤ t), ite_eq_left (by omega : k ≤ t)]
            exact hy.2 k hkt
          · have hk' : k = t := by omega
            subst hk'
            rw [ite_eq_right (by omega : ¬ k + 1 ≤ k), ite_eq_left le_rfl]
            exact hy'
      · exact Or.inr ⟨t, Nat.lt_succ_self t, y, hy, firstLong_none hex⟩
    · exact Or.inr ⟨L, by omega, y, hy, hstop⟩

theorem isChain_FD {D x t : ℕ} {y : ℕ → ℕ} (h : IsChain D x t y) :
    ∀ k, 1 ≤ k → k ≤ t → FD D (y k) x := by
  intro k hk1 hkt
  have h1 := isChain_lower h k hk1 hkt
  have h2 : D ≤ D ^ k := Nat.le_self_pow (by omega) D
  unfold FD
  calc D * (x + 1) ≤ D ^ k * (x + 1) := Nat.mul_le_mul_right _ h2
    _ ≤ y k := h1

end Collatz.Buchi.R3.TransCh
