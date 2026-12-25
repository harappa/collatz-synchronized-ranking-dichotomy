/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_L3a`: normalization and lifting (stage 2 of LEXMAX 4 in the written proof;
coefficients $A_0, B_0 \le 3^m$ and threshold $\lvert t_0\rvert \le 3^m$).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UL3a`. The lemmas of the upstream module `U_L1` (`T_iter_lift`, `T_iter_bound`, `jstar_le`,
`jstar_mod`) are used. `oddCnt_le` (`U_B1a`) is not used; it is shown directly here.
Of the hypotheses of these declarations, `hm` of `lexRel_lift` and `hr`, `hs` of `normA_le`, `normB_le`, `normIdx_lt` are not needed by the
proofs (they are kept in the types; the unused-variable warnings are turned off with `set_option … in`).
-/
import CollatzProof.Buchi.R3.LexMax.U_L1

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UL3a

/-- $a_j \le j$. -/
theorem oddCnt_le' (x j : ℕ) : oddCnt x j ≤ j := by
  unfold oddCnt
  calc _ ≤ (Finset.range j).card := Finset.card_filter_le _ _
    _ = j := Finset.card_range j

/-- $a_{j^*} \le j^* \le m$. -/
theorem oddCnt_jstar_le (x m : ℕ) : oddCnt x (jstar x m) ≤ m :=
  le_trans (oddCnt_le' x _) (jstar_le x m)

/-- Decomposition of the coefficient (the side of `y`): $g \cdot A_0 = 3^{a_y}2^{m-j_y}$. -/
theorem g_mul_A (m jr js ar as : ℕ) (hjr : jr ≤ m) (hjs : js ≤ m) :
    3 ^ min ar as * 2 ^ (m - max jr js) * (3 ^ (ar - as) * 2 ^ (js - jr)) = 3 ^ ar * 2 ^ (m - jr) := by
  calc _ = 3 ^ (min ar as + (ar - as)) * 2 ^ (m - max jr js + (js - jr)) := by ring
    _ = _ := by
      rw [show min ar as + (ar - as) = ar by omega, show m - max jr js + (js - jr) = m - jr by omega]

/-- Decomposition of the coefficient (the side of `x`): $g \cdot B_0 = 3^{a_x}2^{m-j_x}$. -/
theorem g_mul_B (m jr js ar as : ℕ) (hjr : jr ≤ m) (hjs : js ≤ m) :
    3 ^ min ar as * 2 ^ (m - max jr js) * (3 ^ (as - ar) * 2 ^ (jr - js)) = 3 ^ as * 2 ^ (m - js) := by
  calc _ = 3 ^ (min ar as + (as - ar)) * 2 ^ (m - max jr js + (jr - js)) := by ring
    _ = _ := by
      rw [show min ar as + (as - ar) = as by omega, show m - max jr js + (jr - js) = m - js by omega]

/-- Ceiling: if $g > 0$, then $g z < c \iff z < \lceil c/g\rceil$ (`-((-c)/g)`). -/
theorem ceil_iff (g z c : ℤ) (hg : 0 < g) : g * z < c ↔ z < -((-c) / g) := by
  rw [lt_neg, Int.ediv_lt_iff_lt_mul hg]
  constructor <;> intro h <;> linarith

/-- The lexicographic comparison as a single integer inequality: $(u + gAy, j_y) <_{\mathrm{lex}} (v + gBx, j_x)$
$\iff Ay - Bx < \lceil (v - u + [j_y < j_x])/g\rceil$. -/
theorem lex_iff (u v g A B y x jr js : ℕ) (hg : 0 < g) :
    (u + g * A * y < v + g * B * x ∨ (u + g * A * y = v + g * B * x ∧ jr < js)) ↔
      (A : ℤ) * y - (B : ℤ) * x <
        -((-((v : ℤ) - (u : ℤ) + (if jr < js then 1 else 0))) / (g : ℤ)) := by
  rw [← ceil_iff _ _ _ (by exact_mod_cast hg)]
  have e : (g : ℤ) * ((A : ℤ) * y - (B : ℤ) * x) = ((g * A * y : ℕ) : ℤ) - ((g * B * x : ℕ) : ℤ) := by
    push_cast; ring
  rw [e]
  generalize g * A * y = P
  generalize g * B * x = Q
  split_ifs with h <;> omega

/-- $T^j r + 1 \le 3^m$ (`r < 2^m`, `j ≤ m`). -/
theorem iter_succ_le (r j m : ℕ) (hr : r < 2 ^ m) (hj : j ≤ m) :
    Collatz.Buchi.T^[j] r + 1 ≤ 3 ^ m := by
  have h1 := T_iter_bound r j
  have hm : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← pow_add]; congr 1; omega
  have h4 : Collatz.Buchi.T^[j] r + 1 ≤ 3 ^ j * 2 ^ (m - j) := by
    have h5 : 2 ^ j * (Collatz.Buchi.T^[j] r + 1) ≤ 2 ^ j * (3 ^ j * 2 ^ (m - j)) :=
      calc 2 ^ j * (Collatz.Buchi.T^[j] r + 1) ≤ 3 ^ j * (r + 1) := h1
        _ ≤ 3 ^ j * 2 ^ m := Nat.mul_le_mul_left _ hr
        _ = 2 ^ j * (3 ^ j * 2 ^ (m - j)) := by rw [hm]; ring
    exact Nat.le_of_mul_le_mul_left h5 (by positivity)
  calc _ ≤ 3 ^ j * 2 ^ (m - j) := h4
    _ ≤ 3 ^ j * 3 ^ (m - j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = 3 ^ m := by rw [← pow_add]; congr 1; omega

/-- If `r < 2^m`, then $j^*(r + 2^m y) = j^*(r)$. -/
theorem jstar_lift (m r y : ℕ) (hr : r < 2 ^ m) : jstar (r + 2 ^ m * y) m = jstar r m := by
  rw [jstar_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

end UL3a

set_option linter.unusedVariables false in
theorem lexRel_lift (m r s y x : ℕ) (hm : 1 ≤ m) (hr : r < 2 ^ m) (hs : s < 2 ^ m) :
    lexRel m (r + 2 ^ m * y) (s + 2 ^ m * x) ↔
      (normA m r s : ℤ) * y - (normB m r s : ℤ) * x < thr0 m r s := by
  have hjr := jstar_le r m
  have hjs := jstar_le s m
  simp only [lexRel, key]
  rw [UL3a.jstar_lift m r y hr, UL3a.jstar_lift m s x hs, T_iter_lift m r y _ hjr,
    T_iter_lift m s x _ hjs]
  rw [← UL3a.g_mul_A m (jstar r m) (jstar s m) (oddCnt r (jstar r m)) (oddCnt s (jstar s m)) hjr hjs,
    ← UL3a.g_mul_B m (jstar r m) (jstar s m) (oddCnt r (jstar r m)) (oddCnt s (jstar s m)) hjr hjs]
  have hg : 0 < normG m r s := by unfold normG; positivity
  exact UL3a.lex_iff _ _ (normG m r s) (normA m r s) (normB m r s) y x _ _ hg

set_option linter.unusedVariables false in
theorem normA_le (m r s : ℕ) (hr : r < 2 ^ m) (hs : s < 2 ^ m) : normA m r s ≤ 3 ^ m := by
  have hjr := jstar_le r m
  have hjs := jstar_le s m
  have har := UL3a.oddCnt_le' r (jstar r m)
  unfold normA
  calc 3 ^ (oddCnt r (jstar r m) - oddCnt s (jstar s m)) * 2 ^ (jstar s m - jstar r m)
      ≤ 3 ^ (oddCnt r (jstar r m) - oddCnt s (jstar s m)) * 3 ^ (jstar s m - jstar r m) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = 3 ^ (oddCnt r (jstar r m) - oddCnt s (jstar s m) + (jstar s m - jstar r m)) := by
        rw [pow_add]
    _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)

set_option linter.unusedVariables false in
theorem normB_le (m r s : ℕ) (hr : r < 2 ^ m) (hs : s < 2 ^ m) : normB m r s ≤ 3 ^ m := by
  have hjr := jstar_le r m
  have hjs := jstar_le s m
  have has := UL3a.oddCnt_le' s (jstar s m)
  unfold normB
  calc 3 ^ (oddCnt s (jstar s m) - oddCnt r (jstar r m)) * 2 ^ (jstar r m - jstar s m)
      ≤ 3 ^ (oddCnt s (jstar s m) - oddCnt r (jstar r m)) * 3 ^ (jstar r m - jstar s m) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = 3 ^ (oddCnt s (jstar s m) - oddCnt r (jstar r m) + (jstar r m - jstar s m)) := by
        rw [pow_add]
    _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem thr0_bound (m r s : ℕ) (hr : r < 2 ^ m) (hs : s < 2 ^ m) :
    -((3 : ℤ) ^ m) ≤ thr0 m r s ∧ thr0 m r s ≤ (3 : ℤ) ^ m := by
  have hu := UL3a.iter_succ_le r (jstar r m) m hr (jstar_le r m)
  have hv := UL3a.iter_succ_le s (jstar s m) m hs (jstar_le s m)
  have hg : (0 : ℤ) < (normG m r s : ℤ) := by
    have : 0 < normG m r s := by unfold normG; positivity
    exact_mod_cast this
  have hg1 : (1 : ℤ) ≤ (normG m r s : ℤ) := hg
  unfold thr0
  generalize (normG m r s : ℤ) = g at hg hg1 ⊢
  generalize Collatz.Buchi.T^[jstar r m] r = u at hu ⊢
  generalize Collatz.Buchi.T^[jstar s m] s = v at hv ⊢
  have hu' : ((u : ℤ) + 1) ≤ (3 : ℤ) ^ m := by exact_mod_cast hu
  have hv' : ((v : ℤ) + 1) ≤ (3 : ℤ) ^ m := by exact_mod_cast hv
  generalize ((3 : ℤ) ^ m) = M at hu' hv' ⊢
  generalize hc : ((v : ℤ) - (u : ℤ) + (if jstar r m < jstar s m then 1 else 0)) = c
  have hc1 : -(u : ℤ) ≤ c := by rw [← hc]; split_ifs <;> omega
  have hc2 : c ≤ (v : ℤ) + 1 := by rw [← hc]; split_ifs <;> omega
  have hu0 : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
  constructor
  · -- `(-c)/g < M + 1`
    have h : (-c) / g < M + 1 := by
      rw [Int.ediv_lt_iff_lt_mul hg]
      nlinarith
    omega
  · -- `-M ≤ (-c)/g`
    have h : -M ≤ (-c) / g := by
      rw [Int.le_ediv_iff_mul_le hg]
      nlinarith
    omega

set_option linter.unusedVariables false in
theorem normIdx_lt (m r s : ℕ) (hr : r < 2 ^ m) (hs : s < 2 ^ m) :
    (normIdx m r s).1 < 2 * m + 1 ∧ (normIdx m r s).2 < 2 * m + 1 := by
  have hjr := jstar_le r m
  have hjs := jstar_le s m
  have har := UL3a.oddCnt_jstar_le r m
  simp only [normIdx]
  constructor <;> omega

theorem normA_idx (m r s : ℕ) : normA m r s = idxA m (normIdx m r s) := by
  simp only [normA, idxA, normIdx]
  rw [show oddCnt r (jstar r m) + m - oddCnt s (jstar s m) - m =
      oddCnt r (jstar r m) - oddCnt s (jstar s m) by omega,
    show jstar s m + m - jstar r m - m = jstar s m - jstar r m by omega]

theorem normB_idx (m r s : ℕ) : normB m r s = idxB m (normIdx m r s) := by
  have hjr := jstar_le r m
  have has := UL3a.oddCnt_jstar_le s m
  simp only [normB, idxB, normIdx]
  rw [show m - (oddCnt r (jstar r m) + m - oddCnt s (jstar s m)) =
      oddCnt s (jstar s m) - oddCnt r (jstar r m) by omega,
    show m - (jstar s m + m - jstar r m) = jstar r m - jstar s m by omega]

end Collatz.Buchi.R3.LexMax
