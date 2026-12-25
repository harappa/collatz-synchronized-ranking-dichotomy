/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_L2`: the set of failures (LEXMAX 2 in the written proof).
Uses the upstream modules `U_L1`, `U_B1b` and `U_B3`.
The auxiliary definitions and lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UL2`.

Route (instead of the written proof's case split (a)(b)(c)): writing the points of the class `u` (modulo $2^{m+1}$) as $x = u + 2^{m+1}y$, `T_iter_lift` gives
$T^j x = T^j u + 3^{a_j(u)}2^{m+1-j}y$ for $j \le m+1$. $J := j^*(u)$ and $K := j^*(Tu)$ are determined by the class alone (`jstar_mod`), and
$\kappa_m(x) = (T^J u + d_J y, J)$, $\kappa_m(Tx) = (T^{K+1}u + d_{K+1}y, K)$ ($d_j := 3^{a_j(u)}2^{m+1-j}$).
$d_i < d_j \iff S_i < S_j$. $K + 1$ is the position of the maximum of $S_1, \ldots, S_{m+1}$, so `LamRes (m+1) u` $\iff S_J < S_{K+1}$.
- $S_J < S_{K+1}$: for large $y$ the first component increases, so the point fails (finitely many points do not fail).
- $S_{K+1} < S_J$: for large $y$ the first component decreases, so the point descends (finitely many failures).
- $S_{K+1} = S_J$: by `S_inj`, $K + 1 = J$; the first components are equal and the second is $K < J$, so every point descends.
Real logarithms are not used (comparisons are comparisons of the rationals $3^{a_i}/2^i$). `Collatz.dual` is not used either.
-/
import CollatzProof.Buchi.R3.LexMax.U_L1
import CollatzProof.Buchi.R3.LexMax.U_B1b
import CollatzProof.Buchi.R3.LexMax.U_B3

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UL2

/-! ## 1. The rational form of $S_i < S_j$ -/

theorem cross_lt (P Q i j : ℕ) : P * 2 ^ j < Q * 2 ^ i ↔ (P : ℚ) / 2 ^ i < (Q : ℚ) / 2 ^ j := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

theorem cross_le (P Q i j : ℕ) : P * 2 ^ j ≤ Q * 2 ^ i ↔ (P : ℚ) / 2 ^ i ≤ (Q : ℚ) / 2 ^ j := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

theorem cross_eq (P Q i j : ℕ) : P * 2 ^ j = Q * 2 ^ i ↔ (P : ℚ) / 2 ^ i = (Q : ℚ) / 2 ^ j := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

/-- The slope ratio $3^{a_i(x)}/2^i$ of $T^i$ ($S_i = \log$ of this value). -/
def w (x i : ℕ) : ℚ := ((3 ^ oddCnt x i : ℕ) : ℚ) / 2 ^ i

theorem w_lt (x i j : ℕ) : 3 ^ oddCnt x i * 2 ^ j < 3 ^ oddCnt x j * 2 ^ i ↔ w x i < w x j :=
  cross_lt _ _ i j

theorem w_le (x i j : ℕ) : 3 ^ oddCnt x i * 2 ^ j ≤ 3 ^ oddCnt x j * 2 ^ i ↔ w x i ≤ w x j :=
  cross_le _ _ i j

theorem w_eq (x i j : ℕ) : 3 ^ oddCnt x i * 2 ^ j = 3 ^ oddCnt x j * 2 ^ i ↔ w x i = w x j :=
  cross_eq _ _ i j

theorem lamRes_iff (n u : ℕ) : LamRes n u ↔ ∀ i, i < n → w u i < w u n := by
  unfold LamRes
  exact forall_congr' fun i => imp_congr_right fun _ => w_lt u i n

/-- Shifting by one step: $3^{a_{i+1}(u)}/2^{i+1} = (3^{a_i(Tu)}/2^i)\cdot 3^{u \bmod 2}/2$ (`oddCnt_T`). -/
theorem w_succ (u i : ℕ) :
    w u (i + 1) = w (Collatz.Buchi.T u) i * ((3 : ℚ) ^ (u % 2) / 2) := by
  unfold w
  rw [← oddCnt_T u i]
  push_cast
  ring

theorem jstar_max (u m i : ℕ) (hi : i ≤ m) : w u i ≤ w u (jstar u m) :=
  (w_le _ _ _).1 (S_le_jstar u m i hi)

/-- $K + 1 = j^*(Tu) + 1$ is the position of the maximum of $S_1(u), \ldots, S_{m+1}(u)$. -/
theorem jstar_T_max (u m i : ℕ) (hi : i ≤ m) :
    w u (i + 1) ≤ w u (jstar (Collatz.Buchi.T u) m + 1) := by
  rw [w_succ, w_succ]
  have h := (w_le _ _ _).1 (S_le_jstar (Collatz.Buchi.T u) m i hi)
  have hpos : (0 : ℚ) < (3 : ℚ) ^ (u % 2) / 2 := by positivity
  exact mul_le_mul_of_nonneg_right h hpos.le

/-- Characterization of the classes: `LamRes (m+1) u` $\iff S_{j^*(u)}(u) < S_{j^*(Tu)+1}(u)$. -/
theorem lamRes_iff_slope (m u : ℕ) :
    LamRes (m + 1) u ↔ w u (jstar u m) < w u (jstar (Collatz.Buchi.T u) m + 1) := by
  rw [lamRes_iff]
  have hJ := jstar_le u m
  have hK := jstar_le (Collatz.Buchi.T u) m
  constructor
  · intro hL
    have hKm : jstar (Collatz.Buchi.T u) m = m := by
      by_contra hne
      have h1 := jstar_T_max u m m le_rfl
      have h2 := hL _ (by omega : jstar (Collatz.Buchi.T u) m + 1 < m + 1)
      linarith
    rw [hKm]
    exact hL _ (by omega)
  · intro h i hi
    have hKm : jstar (Collatz.Buchi.T u) m = m := by
      by_contra hne
      have h1 := jstar_max u m (jstar (Collatz.Buchi.T u) m + 1) (by omega)
      linarith
    rw [hKm] at h
    have := jstar_max u m i (by omega)
    linarith

/-! ## 2. The linear representation within a class -/

/-- The constant term $T^j u$ of the first component of the key on the class `u`. -/
def cst (u j : ℕ) : ℕ := Collatz.Buchi.T^[j] u

/-- The slope $d_j = 3^{a_j(u)}2^{m+1-j}$ of the first component of the key on the class `u` (modulo $2^{m+1}$). -/
def slp (m u j : ℕ) : ℕ := 3 ^ oddCnt u j * 2 ^ (m + 1 - j)

theorem slp_cast (m u j : ℕ) (hj : j ≤ m + 1) : (slp m u j : ℚ) = w u j * 2 ^ (m + 1) := by
  unfold slp w
  push_cast
  rw [pow_sub₀ (2 : ℚ) two_ne_zero hj]
  field_simp

theorem slp_lt (m u i j : ℕ) (hi : i ≤ m + 1) (hj : j ≤ m + 1) :
    slp m u i < slp m u j ↔ w u i < w u j := by
  have hp : (0 : ℚ) < 2 ^ (m + 1) := by positivity
  rw [← Nat.cast_lt (α := ℚ), slp_cast m u i hi, slp_cast m u j hj]
  exact mul_lt_mul_iff_of_pos_right hp

theorem slp_eq (m u i j : ℕ) (hi : i ≤ m + 1) (hj : j ≤ m + 1) (h : slp m u i = slp m u j) :
    w u i = w u j := by
  have hp : (2 : ℚ) ^ (m + 1) ≠ 0 := by positivity
  have h' : (slp m u i : ℚ) = (slp m u j : ℚ) := by rw [h]
  rw [slp_cast m u i hi, slp_cast m u j hj] at h'
  exact mul_right_cancel₀ hp h'

theorem jstar_class (m u y : ℕ) : jstar (u + 2 ^ (m + 1) * y) m = jstar u m := by
  rw [jstar_mod (u + 2 ^ (m + 1) * y) m, jstar_mod u m]
  congr 1
  rw [pow_succ, mul_assoc, Nat.add_mul_mod_self_left]

theorem T_class (m u y : ℕ) :
    Collatz.Buchi.T (u + 2 ^ (m + 1) * y) = Collatz.Buchi.T u + 2 ^ m * (3 ^ oddCnt u 1 * y) := by
  have h := T_iter_lift (m + 1) u y 1 (by omega)
  simp only [Function.iterate_one, Nat.add_sub_cancel] at h
  rw [h]
  ring

theorem jstar_T_class (m u y : ℕ) :
    jstar (Collatz.Buchi.T (u + 2 ^ (m + 1) * y)) m = jstar (Collatz.Buchi.T u) m := by
  rw [T_class, jstar_mod (Collatz.Buchi.T u + 2 ^ m * (3 ^ oddCnt u 1 * y)) m,
    jstar_mod (Collatz.Buchi.T u) m]
  congr 1
  rw [Nat.add_mul_mod_self_left]

theorem key_class (m u y : ℕ) :
    key m (u + 2 ^ (m + 1) * y) = (cst u (jstar u m) + slp m u (jstar u m) * y, jstar u m) := by
  unfold key cst slp
  rw [jstar_class, T_iter_lift (m + 1) u y (jstar u m) (by have := jstar_le u m; omega)]

theorem key_T_class (m u y : ℕ) :
    key m (Collatz.Buchi.T (u + 2 ^ (m + 1) * y)) =
      (cst u (jstar (Collatz.Buchi.T u) m + 1) + slp m u (jstar (Collatz.Buchi.T u) m + 1) * y,
        jstar (Collatz.Buchi.T u) m) := by
  unfold key cst slp
  rw [jstar_T_class, ← Function.iterate_succ_apply,
    T_iter_lift (m + 1) u y (jstar (Collatz.Buchi.T u) m + 1)
      (by have := jstar_le (Collatz.Buchi.T u) m; omega)]

/-- The linear form of `lexRel m (T x) x` within a class. -/
theorem lexRel_class (m u y : ℕ) :
    lexRel m (Collatz.Buchi.T (u + 2 ^ (m + 1) * y)) (u + 2 ^ (m + 1) * y) ↔
      (cst u (jstar (Collatz.Buchi.T u) m + 1) + slp m u (jstar (Collatz.Buchi.T u) m + 1) * y <
          cst u (jstar u m) + slp m u (jstar u m) * y ∨
        (cst u (jstar (Collatz.Buchi.T u) m + 1) + slp m u (jstar (Collatz.Buchi.T u) m + 1) * y =
            cst u (jstar u m) + slp m u (jstar u m) * y ∧
          jstar (Collatz.Buchi.T u) m < jstar u m)) := by
  unfold lexRel
  rw [key_class, key_T_class]

/-- With the larger slope, the value is strictly larger once $y$ exceeds the constant term. -/
theorem lin_lt (c d c' d' y : ℕ) (hd : d < d') (hy : c < y) : c + d * y < c' + d' * y := by
  have h1 : (d + 1) * y ≤ d' * y := Nat.mul_le_mul_right y hd
  rw [add_mul, one_mul] at h1
  omega

theorem class_rep (m u x : ℕ) (hx : x % 2 ^ (m + 1) = u) :
    x = u + 2 ^ (m + 1) * (x / 2 ^ (m + 1)) := by
  have := Nat.mod_add_div x (2 ^ (m + 1))
  omega

/-- The exceptional points of the class `u` (the finitely many exceptions of (b) in the written proof, and the descending points of the class in (c)). -/
def excSet (m u : ℕ) : Set ℕ :=
  {x | x % 2 ^ (m + 1) = u ∧
    ((LamRes (m + 1) u ∧ x ∉ EPrec (lexRel m)) ∨ (¬ LamRes (m + 1) u ∧ x ∈ EPrec (lexRel m)))}

end UL2

open UL2

theorem Lam_iff (n x : ℕ) : x ∈ Lam n ↔ 1 ≤ x ∧ LamRes n (x % 2 ^ n) := by
  unfold Lam LamRes
  show (1 ≤ x ∧ _) ↔ _
  refine and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [← oddCnt_mod x i n hi.le, ← oddCnt_mod x n n le_rfl]

/-- The outcome per class ((a)(b)(c) in the written proof): on the classes of $\Lambda$, finitely many points do not fail; on the other classes, finitely many fail. -/
theorem lexmax_E_class (m : ℕ) (hm : 1 ≤ m) (u : ℕ) (hu : u < 2 ^ (m + 1)) :
    (LamRes (m + 1) u → {x | x % 2 ^ (m + 1) = u ∧ x ∉ EPrec (lexRel m)}.Finite) ∧
    (¬ LamRes (m + 1) u → {x | x % 2 ^ (m + 1) = u ∧ x ∈ EPrec (lexRel m)}.Finite) := by
  have hJ := jstar_le u m
  have hK := jstar_le (Collatz.Buchi.T u) m
  refine ⟨fun hL => ?_, fun hL => ?_⟩
  · -- $S_J < S_{K+1}$: all large points fail
    have hs : slp m u (jstar u m) < slp m u (jstar (Collatz.Buchi.T u) m + 1) :=
      (slp_lt m u _ _ (by omega) (by omega)).2 ((lamRes_iff_slope m u).1 hL)
    refine (Set.finite_Iic (2 + u + 2 ^ (m + 1) * cst u (jstar u m))).subset ?_
    rintro x ⟨hx, hE⟩
    simp only [Set.mem_Iic]
    by_contra hbig
    have hbig := not_le.1 hbig
    apply hE
    have hxe := class_rep m u x hx
    have hy : cst u (jstar u m) < x / 2 ^ (m + 1) := by
      by_contra hy
      have hy := not_lt.1 hy
      have := Nat.mul_le_mul_left (2 ^ (m + 1)) hy
      omega
    refine ⟨by omega, ?_⟩
    rw [hxe, lexRel_class]
    have hlt := lin_lt _ _ (cst u (jstar (Collatz.Buchi.T u) m + 1)) _ _ hs hy
    rintro (h | ⟨h, _⟩) <;> omega
  · -- $S_{K+1} \le S_J$
    have hs : slp m u (jstar (Collatz.Buchi.T u) m + 1) ≤ slp m u (jstar u m) := by
      refine not_lt.1 fun h => hL ((lamRes_iff_slope m u).2 ?_)
      exact (slp_lt m u _ _ (by omega) (by omega)).1 h
    rcases hs.lt_or_eq with hs | hs
    · -- Strictly smaller: all large points descend
      refine (Set.finite_Iic (u + 2 ^ (m + 1) * cst u (jstar (Collatz.Buchi.T u) m + 1))).subset ?_
      rintro x ⟨hx, hE⟩
      simp only [Set.mem_Iic]
      by_contra hbig
      have hbig := not_le.1 hbig
      apply hE.2
      have hxe := class_rep m u x hx
      have hy : cst u (jstar (Collatz.Buchi.T u) m + 1) < x / 2 ^ (m + 1) := by
        by_contra hy
        have hy := not_lt.1 hy
        have := Nat.mul_le_mul_left (2 ^ (m + 1)) hy
        omega
      rw [hxe, lexRel_class]
      exact Or.inl (lin_lt _ _ _ _ _ hs hy)
    · -- Equal: the indices are equal (`S_inj`), and every point descends
      have hw := slp_eq m u _ _ (by omega) (by omega) hs
      have hidx : jstar (Collatz.Buchi.T u) m + 1 = jstar u m := S_inj u _ _ ((w_eq u _ _).2 hw)
      refine Set.finite_empty.subset ?_
      rintro x ⟨hx, hE⟩
      apply hE.2
      rw [class_rep m u x hx, lexRel_class, hidx]
      exact Or.inr ⟨rfl, by omega⟩

theorem lexmax_fail : lexmax_fail_stmt := by
  intro m hm
  have hM : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  -- The exceptions of each class are finite
  have hBfin : ∀ u, u < 2 ^ (m + 1) → (excSet m u).Finite := by
    intro u hu
    obtain ⟨h1, h2⟩ := lexmax_E_class m hm u hu
    by_cases hL : LamRes (m + 1) u
    · refine (h1 hL).subset ?_
      rintro x ⟨hx, (⟨_, hE⟩ | ⟨hn, _⟩)⟩
      · exact ⟨hx, hE⟩
      · exact absurd hL hn
    · refine (h2 hL).subset ?_
      rintro x ⟨hx, (⟨hl, _⟩ | ⟨_, hE⟩)⟩
      · exact absurd hl hL
      · exact ⟨hx, hE⟩
  -- The symmetric difference lies in the union of the exceptions of the classes
  have hsd : (symmDiff (EPrec (lexRel m)) (Lam (m + 1))).Finite := by
    have hU : (⋃ u ∈ ((Finset.range (2 ^ (m + 1)) : Finset ℕ) : Set ℕ), excSet m u).Finite :=
      (Finset.range (2 ^ (m + 1))).finite_toSet.biUnion
        (fun u hu => hBfin u (Finset.mem_range.1 (Finset.mem_coe.1 hu)))
    refine hU.subset ?_
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range]
    refine ⟨x % 2 ^ (m + 1), Nat.mod_lt _ (by positivity), rfl, ?_⟩
    rcases Set.mem_symmDiff.1 hx with ⟨hE, hnL⟩ | ⟨hL, hnE⟩
    · refine Or.inr ⟨fun hR => hnL ((Lam_iff _ _).2 ⟨?_, hR⟩), hE⟩
      have := hE.1
      omega
    · exact Or.inl ⟨((Lam_iff _ _).1 hL).2, hnE⟩
  refine ⟨hsd, ?_⟩
  -- Density: a union of classes modulo $2^{m+1}$ (`hasDens_periodic`) and Terras (`card_res_ladder`)
  have hF := card_res_ladder (m + 1)
  set F := (Finset.range (2 ^ (m + 1))).filter
    (fun r => ∀ i, i < m + 1 → 3 ^ oddCnt r i * 2 ^ (m + 1) < 3 ^ oddCnt r (m + 1) * 2 ^ i) with hFdef
  have hmemF : ∀ r, r ∈ F ↔ r < 2 ^ (m + 1) ∧ LamRes (m + 1) r := by
    intro r
    rw [hFdef]
    exact Finset.mem_filter.trans (and_congr Finset.mem_range Iff.rfl)
  have hFlt : ∀ r ∈ F, r < 2 ^ (m + 1) := fun r hr => ((hmemF r).1 hr).1
  have h0 : symmDiff (Lam (m + 1)) {x | x % 2 ^ (m + 1) ∈ F} ⊆ {0} := by
    intro x hx
    rcases Set.mem_symmDiff.1 hx with ⟨hL, hn⟩ | ⟨hF', hn⟩
    · exfalso
      apply hn
      exact (hmemF _).2 ⟨Nat.mod_lt _ (by positivity), ((Lam_iff _ _).1 hL).2⟩
    · by_contra hx0
      apply hn
      exact (Lam_iff _ _).2 ⟨Nat.one_le_iff_ne_zero.2 hx0, ((hmemF _).1 hF').2⟩
  have hsd2 : (symmDiff (EPrec (lexRel m)) {x | x % 2 ^ (m + 1) ∈ F}).Finite :=
    (hsd.union (Set.finite_singleton 0)).subset
      (Set.Subset.trans (symmDiff_triangle _ (Lam (m + 1)) _) (Set.union_subset_union_right _ h0))
  have hD := hasDens_periodic (2 ^ (m + 1)) hM F hFlt _ hsd2
  rw [hF] at hD
  push_cast at hD
  exact hD

end Collatz.Buchi.R3.LexMax
