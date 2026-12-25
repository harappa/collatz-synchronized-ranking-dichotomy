/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_T280B`.
Written proof: the descent and the height for the map $g_{280}$.

* `t280_order`: the properties of the band order $\prec_{280}$. Automaticity is `BandData.rel_rec` of the module `U_BAUT`; transitivity, irreflexivity,
  well-foundedness and the upper bound on the height are `BandData.rel_trans`, `rel_irrefl`, `rel_wf` of the module `U_BORD` ($e = 2$). The descent ($n > 49$) and its
  failure at $n = 49$ are shown here by a case split on the class $n \bmod 8$ (the clauses for the type-E classes 3 and 5 use `nu2A_step`; the O3 clause from
  class 7 to class 5 uses $\nu_2(z) < \mathrm{len}(m) + 2$).
* `t280_holds`: the map and the facts about components from `t280_graph` of the module `U_T280A`, `t280_order` above, and the lower bound from
  `thmL_eStar_holds` of the module `U_MAINL` ($e^* = 2$).
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_GRAPH
import CollatzProof.Buchi.R3.LevL.U_MAINL
import CollatzProof.Buchi.R3.LevL.U_BORD
import CollatzProof.Buchi.R3.LevL.U_BAUT
import CollatzProof.Buchi.R3.LevL.U_T280A

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UT280B

/-- The map with branches `br280` (the rest of the structure consists of proofs, so the branches determine the map: `eq_g280`). -/
def g280 : FMap (2 ^ 3) where
  br := fun s => some (br280 s)
  two_le := by norm_num
  F1 := by
    intro s β h
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> decide
  F2 := by
    intro s β h
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> decide
  F3 := by
    intro s β h
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> decide
  F4 := by
    intro s β h x hx hxs
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> simp [br280, A280, b280] at hxs ⊢ <;> omega

/-- A map with branches `br280` equals `g280`. -/
lemma eq_g280 (g : FMap (2 ^ 3)) (hg : ∀ s, g.br s = some (br280 s)) : g = g280 := by
  have hbr : g.br = g280.br := funext hg
  cases g
  simp only at hbr
  subst hbr
  rfl

/-- The constants of the linear formula: $2g(x) + c_1 = A x + c_2$ ($b = c_2 - c_1$). -/
def c1 (s : ℕ) : ℕ := [4, 0, 0, 3, 0, 0, 0, 3].getD s 0
/-- The constants of the linear formula (the partner of `c1`). -/
def c2 (s : ℕ) : ℕ := [0, 7, 2, 0, 0, 3, 2, 0].getD s 0

/-- For $x > 49$, $2g_{280}(x) + c_1 = A x + c_2$ (class $x \bmod 8$). -/
lemma step_spec (x : ℕ) (hx : 49 < x) :
    2 * g280.step x + c1 (x % 8) = A280 (x % 8) * x + c2 (x % 8) := by
  have h8 : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  simp only [FMap.step, g280, FMap.cls, br280]
  interval_cases hs : x % 8 <;> simp [A280, b280, c1, c2] <;> omega

/-- The fuel of a point that is not a periodic point is $\nu_2(y - n)$. -/
lemma tau_val (y : ℕ) (n : ℤ) (hy : (y : ℤ) ≠ n) :
    nu2A 1 n y = ((padicValInt 2 ((y : ℤ) - n) : ℕ) : ℕ∞) := by
  simp [nu2A, hy]

/-- If $0 < z \le 2m$, then $\nu_2(z) < \mathrm{len}(m) + 2$. -/
lemma nu2_lt_len (z : ℤ) (m : ℕ) (hz : 0 < z) (hzm : z ≤ 2 * (m : ℤ)) :
    padicValInt 2 z < R3.H2.bitLen m + 2 := by
  have hd := padicValInt_dvd (p := 2) z
  have hle : ((2 : ℕ) : ℤ) ^ padicValInt 2 z ≤ z := Int.le_of_dvd hz hd
  have hlt : m < 2 ^ R3.H2.bitLen m := Nat.lt_base_pow_length_digits (by norm_num)
  have h2 : (2 : ℕ) ^ padicValInt 2 z < 2 ^ (R3.H2.bitLen m + 2) := by
    have : ((2 : ℕ) ^ padicValInt 2 z : ℤ) ≤ 2 * (m : ℤ) := by push_cast at hle ⊢; linarith
    have : (2 : ℕ) ^ padicValInt 2 z ≤ 2 * m := by exact_mod_cast this
    rw [pow_add]; nlinarith
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2

/-- As in the descent part of the proof of proposition `LevL.band_stmt` ($B = 49$): $g_{280}(n) \prec_{280} n$ for all $n > 49$. Case split on the class $n \bmod 8$
(the table of weights of $\Gamma_N$ in the written proof; for the type-E classes 3 and 5 the fuel drops by 1; from class 7 to class 5 by O3). -/
theorem desc (n : ℕ) (hn : 49 < n) : band280.rel (g280.step n) n := by
  have hs := step_spec n hn
  generalize g280.step n = y at hs ⊢
  have h8 : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  unfold BandData.rel BandData.W BandData.tau
  simp only [band280]
  interval_cases hx : n % 8
  all_goals simp [A280, c1, c2] at hs
  · have hy : y % 8 = 2 ∨ y % 8 = 6 := by omega
    rcases hy with hy | hy <;> simp [hy] <;> omega
  · have hy : y % 8 = 0 ∨ y % 8 = 4 := by omega
    rcases hy with hy | hy <;> simp [hy] <;> omega
  · have hy : y % 8 = 2 ∨ y % 8 = 6 := by omega
    rcases hy with hy | hy <;> simp [hy] <;> omega
  · have hy : y % 8 = 3 ∨ y % 8 = 7 := by omega
    rcases hy with hy | hy
    · simp [hy]
      have hn3 : ((1 : ℕ) : ℤ) * (n : ℤ) ≠ 3 := by push_cast; omega
      refine ⟨nu2A_step 1 3 3 3 n y (by norm_num) (by push_cast; omega) hn3, ?_⟩
      simp [nu2A]; omega
    · simp [hy]
  · have hy : y % 8 = 2 ∨ y % 8 = 6 := by omega
    rcases hy with hy | hy <;> simp [hy] <;> omega
  · have hy : y % 8 = 1 ∨ y % 8 = 5 := by omega
    rcases hy with hy | hy
    · simp [hy]
    · simp [hy]
      have hn3 : ((1 : ℕ) : ℤ) * (n : ℤ) ≠ -3 := by push_cast; omega
      refine ⟨nu2A_step 1 3 (-3) (-3) n y (by norm_num) (by push_cast; omega) hn3, ?_⟩
      simp [nu2A]
  · have hy : y % 8 = 0 ∨ y % 8 = 4 := by omega
    rcases hy with hy | hy <;> simp [hy] <;> omega
  · have hy : y % 8 = 1 ∨ y % 8 = 5 := by omega
    rcases hy with hy | hy
    · simp [hy]
    · simp [hy]
      have hy3 : ((1 : ℕ) : ℤ) * (y : ℤ) ≠ -3 := by push_cast; omega
      rw [tau_val y (-3) (by push_cast at hy3 ⊢; omega)]
      have h := nu2_lt_len ((y : ℤ) - -3) n (by omega) (by omega)
      exact_mod_cast (by omega : padicValInt 2 ((y : ℤ) - -3) < R3.H2.bitLen n + 4)

/-- As in the written proof: it fails at $n = 49$ ($g(49) = 28$, $W(28) = W(49) = 196$). -/
theorem not_desc49 : ¬ band280.rel (g280.step 49) 49 := by
  have h : g280.step 49 = 28 := by simp [FMap.step, g280, FMap.cls, br280, A280, b280]
  rw [h]; unfold BandData.rel BandData.W; simp [band280]

/-- The bands are at most 2 (as in the written proof: band 0 $= \{0,1,2,4,6\}$, band 1 $= \{5,7\}$, band 2 $= \{3\}$). -/
lemma bd_le (x : ℕ) : band280.bd (x % band280.M) ≤ 2 := by
  have h8 : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  show [0, 0, 0, 2, 0, 1, 0, 1].getD (x % 8) 0 ≤ 2
  interval_cases x % 8 <;> simp

end UT280B

/-- For a map with branches `br280`, the properties of $\prec_{280}$ ($B = 49$ exactly). -/
theorem t280_order (g : FMap (2 ^ 3)) (hg : ∀ s, g.br s = some (br280 s)) :
    DescOrd g band280.rel ∧ (∀ x, ¬ band280.rel x x) ∧ (∀ n, 49 < n → band280.rel (g.step n) n) ∧
      ¬ band280.rel (g.step 49) 49 ∧
      ∃ hwf : WellFounded band280.rel, ht band280.rel hwf ≤ Ordinal.omega0 * 3 := by
  obtain rfl := UT280B.eq_g280 g hg
  refine ⟨⟨BandData.rel_rec band280 (show 1 ≤ 8 by norm_num), BandData.rel_trans band280,
    49, UT280B.desc⟩, BandData.rel_irrefl band280, UT280B.desc, UT280B.not_desc49, ?_⟩
  obtain ⟨hwf, h⟩ := BandData.rel_wf band280 2 UT280B.bd_le
  refine ⟨hwf, le_of_le_of_eq h ?_⟩
  norm_num

/-- Proposition `LevL.t280_stmt`. -/
theorem t280_holds : t280_stmt := by
  obtain ⟨g, hg, hd, hinf, he⟩ := t280_graph
  obtain ⟨hD, hirr, hdesc, h49, hwf, hht⟩ := t280_order g hg
  have hlow : ∀ R : ℕ → ℕ → Prop, DescOrd g R → ∀ hwf' : WellFounded R,
      Ordinal.omega0 * 3 ≤ ht R hwf' :=
    fun R hR hwf' => thmL_eStar_holds 3 g hd (by omega) R hR hwf'
  have heq : ht band280.rel hwf = Ordinal.omega0 * 3 := le_antisymm hht (hlow _ hD hwf)
  exact ⟨g, hg, hd, hinf, he, hD, hirr, hdesc, h49, hwf, heq,
    ⟨⟨band280.rel, hD, hwf, heq⟩, hlow⟩⟩

end Collatz.Buchi.R3.LevL
