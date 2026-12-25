/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_BDESC`.
`exists_bandData`. Written proof: the constants and the descent in the part on proposition `LevL.band_stmt`.

Data: the band `bd` is `eAt` ($\mathrm{bd}(s) = e(\mathrm{comp}(s))$ in the written proof), the type `isE` is `IsEXP1`, the denominator and numerators of the fuel come from
`exists_exp_fuel` (the common denominator need not be odd), and the type-N weights from `exists_weightN` (module `U_BEDGE`).

Differences from the written proof (none is a weakening; only the choice of constants):
* Instead of the written proof's $K = \lceil\log_2 D_n\rceil + \lambda$, $K := D_n(\sum_s A_s + \sum_s\lvert b_s\rvert) + \sum_s\lvert\mathrm{Num}_s\rvert$
  ((O3) follows from $K \le 2^K$ and $\lvert D_n y - \mathrm{Num}_v\rvert \le K x$).
* Instead of $\Xi^+$, $\Xi^{\mathrm{pre}}$ in the written proof's $B$ (the periodic points and their preimages), $B := (\sum_s p_s)(\sum_s\lvert b_s\rvert)
  + 2\sum_s\lvert\mathrm{Num}_s\rvert + \sum_s\lvert b_s\rvert$. For $x > B$, both $x$ and $g(x)$ exceed $\max_s\lvert\mathrm{Num}_s\rvert$
  ($D_n \ge 1$), so neither is a periodic point.
* "If $\tau = m$, the orbit leaves the component" of T4 in the written proof is not used: edges inside the component give (O2) by the relation of `exists_exp_fuel` and
  `nu2A_step`, and EXP1 edges leaving the component give (O1) by `eAt_lt_of_exit`.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_CONG
import CollatzProof.Buchi.R3.LevL.U_BEDGE
import CollatzProof.Buchi.R3.Q5UB.U_AFF

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UBDESC

/-- The valuation of a nonzero integer: $2^{\nu_2(z)} \le \lvert z\rvert$. -/
lemma two_pow_padicValInt_le (z : ℤ) (hz : z ≠ 0) : 2 ^ padicValInt 2 z ≤ z.natAbs := by
  have h : ((2 : ℕ) : ℤ) ^ padicValInt 2 z ∣ z := padicValInt_dvd z
  have h' : (2 ^ padicValInt 2 z : ℕ) ∣ z.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_pow] using this
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h'

/-- A single term is at most the sum of the absolute values. -/
lemma natAbs_le_sum {M : ℕ} (f : Fin M → ℤ) (s : Fin M) : (f s).natAbs ≤ ∑ t, (f t).natAbs :=
  Finset.single_le_sum (f := fun t => (f t).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

/-- A single term is at most the sum. -/
lemma le_sum {M : ℕ} (f : Fin M → ℕ) (s : Fin M) : f s ≤ ∑ t, f t :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

/-- An upper bound on the valuation (the type-E case of the descent in the written proof): if $z \ne 0$ has size at most $K w$, then $\nu_2(z) < \mathrm{len}(w) + K$. -/
lemma padicValInt_lt_bitLen (z : ℤ) (hz : z ≠ 0) (K w : ℕ) (hzw : z.natAbs ≤ K * w) :
    padicValInt 2 z < R3.H2.bitLen w + K := by
  have h1 := two_pow_padicValInt_le z hz
  have h2 : K * w ≤ 2 ^ K * w := Nat.mul_le_mul_right w (Nat.lt_two_pow_self).le
  have h3 : 2 ^ K * w < 2 ^ K * 2 ^ R3.H2.bitLen w :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_base_pow_length_digits (by norm_num)) (by positivity)
  have h4 : 2 ^ padicValInt 2 z < 2 ^ (R3.H2.bitLen w + K) := by
    rw [pow_add, mul_comm (2 ^ R3.H2.bitLen w)]
    omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h4

/-- Bounds from the absolute value ($\lvert b\rvert \le S$). -/
lemma int_bounds_of_natAbs (b : ℤ) (S : ℕ) (h : b.natAbs ≤ S) : -(S : ℤ) ≤ b ∧ b ≤ (S : ℤ) := by
  have h1 : (b.natAbs : ℤ) ≤ S := by exact_mod_cast h
  rw [Int.natCast_natAbs] at h1
  exact ⟨by linarith [neg_abs_le b], by linarith [le_abs_self b]⟩

/-- Not a periodic point: if $z > S \ge \lvert n\rvert$ and $d \ge 1$, then $d z \ne n$. -/
lemma mul_ne_of_gt (d z S : ℕ) (n : ℤ) (hd : 1 ≤ d) (hn : n.natAbs ≤ S) (hz : S < z) :
    (d : ℤ) * z ≠ n := by
  intro hc
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have h1 : (z : ℤ) ≤ (d : ℤ) * z := le_mul_of_one_le_left (Int.natCast_nonneg z) hd'
  have h2 := (int_bounds_of_natAbs n S hn).2
  have h3 : (S : ℤ) < z := by exact_mod_cast hz
  linarith

/-- The image is large (in place of "$y \ne \xi_v$" in the type-E case of the descent in the written proof): if $2y = Ax + b$, $A \ge 1$,
$\lvert b\rvert \le S_B$ and $x > 2S_N + S_B$, then $y > S_N$. -/
lemma step_gt (A x y SN SB : ℕ) (b : ℤ) (hA1 : 1 ≤ A) (hb : b.natAbs ≤ SB)
    (hsx : (2 : ℤ) * y = (A : ℤ) * x + b) (hx : 2 * SN + SB < x) : SN < y := by
  have hA1' : (1 : ℤ) ≤ A := by exact_mod_cast hA1
  have h1 : (x : ℤ) ≤ (A : ℤ) * x := le_mul_of_one_le_left (Int.natCast_nonneg x) hA1'
  have h2 := (int_bounds_of_natAbs b SB hb).1
  have h3 : ((2 * SN + SB : ℕ) : ℤ) < x := by exact_mod_cast hx
  push_cast at h3
  have : (SN : ℤ) < y := by linarith
  exact_mod_cast this

/-- The size of the fuel (the type-E case of the descent in the written proof): if $2y = Ax + b$ and $x \ge 1$, then
$\lvert d y - n\rvert \le (d(S_A + S_B) + S_N)x$. -/
lemma fuel_natAbs_le (A x y d SA SB SN : ℕ) (b n : ℤ) (hx1 : 1 ≤ x) (hA : A ≤ SA)
    (hb : b.natAbs ≤ SB) (hn : n.natAbs ≤ SN) (hsx : (2 : ℤ) * y = (A : ℤ) * x + b) :
    ((d : ℤ) * y - n).natAbs ≤ (d * (SA + SB) + SN) * x := by
  have hx1' : (1 : ℤ) ≤ x := by exact_mod_cast hx1
  have hx0 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
  have hy0 : (0 : ℤ) ≤ y := Int.natCast_nonneg y
  have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  have hA' : (A : ℤ) ≤ SA := by exact_mod_cast hA
  have hAx : (A : ℤ) * x ≤ (SA : ℤ) * x := mul_le_mul_of_nonneg_right hA' hx0
  have hSB0 : (0 : ℤ) ≤ SB := Int.natCast_nonneg SB
  have hSN0 : (0 : ℤ) ≤ SN := Int.natCast_nonneg SN
  have hSBx : (SB : ℤ) ≤ (SB : ℤ) * x := le_mul_of_one_le_right hSB0 hx1'
  have hSNx : (SN : ℤ) ≤ (SN : ℤ) * x := le_mul_of_one_le_right hSN0 hx1'
  have hb' := (int_bounds_of_natAbs b SB hb).2
  have hn' := int_bounds_of_natAbs n SN hn
  have hy : (y : ℤ) ≤ ((SA : ℤ) + SB) * x := by linarith
  have hdy : (d : ℤ) * y ≤ (d : ℤ) * (((SA : ℤ) + SB) * x) := mul_le_mul_of_nonneg_left hy hd0
  have hdy0 : (0 : ℤ) ≤ (d : ℤ) * y := mul_nonneg hd0 hy0
  have habs : |(d : ℤ) * y - n| ≤ ((d : ℤ) * ((SA : ℤ) + SB) + SN) * x := by
    rw [abs_le]
    constructor <;> nlinarith
  have h5 : (((d : ℤ) * y - n).natAbs : ℤ) ≤ ((d * (SA + SB) + SN) * x : ℕ) := by
    rw [Int.natCast_natAbs]; push_cast; exact habs
  exact_mod_cast h5

/-- Descent of the weight (the type-N case of the descent in the written proof, and the contracting case): if $A p_v < 2p_u$, $2y = Ax + b$ and $p_v\lvert b\rvert < x$, then
$p_v y < p_u x$. -/
lemma weight_lt (A pv pu x y : ℕ) (b : ℤ) (hp : A * pv < 2 * pu)
    (hsx : (2 : ℤ) * y = (A : ℤ) * x + b) (hB : pv * b.natAbs < x) : pv * y < pu * x := by
  have hp' : ((A * pv : ℕ) : ℤ) + 1 ≤ ((2 * pu : ℕ) : ℤ) := by exact_mod_cast hp
  have hB' : ((pv * b.natAbs : ℕ) : ℤ) < (x : ℤ) := by exact_mod_cast hB
  push_cast at hp' hB'
  have hpv0 : (0 : ℤ) ≤ pv := Int.natCast_nonneg _
  have hx0 : (0 : ℤ) ≤ x := Int.natCast_nonneg _
  have h5 : (pv : ℤ) * b < x := by
    have : (pv : ℤ) * b ≤ (pv : ℤ) * |b| := mul_le_mul_of_nonneg_left (le_abs_self _) hpv0
    linarith
  have h6 : (A : ℤ) * pv * x + x ≤ 2 * pu * x := by
    have := mul_le_mul_of_nonneg_right hp' hx0
    linarith
  have key : (2 : ℤ) * ((pv : ℤ) * y) < 2 * ((pu : ℤ) * x) := by
    have e : (2 : ℤ) * ((pv : ℤ) * y) = (pv : ℤ) * ((A : ℤ) * x + b) := by rw [← hsx]; ring
    rw [e]; linarith
  have key' : (pv : ℤ) * y < (pu : ℤ) * x := by linarith
  exact_mod_cast key'

end UBDESC

/-- A map without INF has data with bands at most $e^*$ and $g(x) \prec x$ for all $x > B$. The fuel comes from
`exists_exp_fuel` (the common denominator need not be odd), descent inside a component from `nu2A_step`, and edges leaving a component lower the band. -/
theorem exists_bandData {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (hI : ¬ HasINF g) :
    ∃ D : BandData, D.M = 2 ^ m ∧ (∀ x, D.bd (x % D.M) ≤ eStar g) ∧
      ∃ B : ℕ, ∀ x, B < x → D.rel (g.step x) x := by
  classical
  obtain ⟨a, ha1, ha⟩ := exists_weightN g hd hI
  obtain ⟨den, num, hden, hnum⟩ := exists_exp_fuel g hd hI
  have hMpos : 0 < 2 ^ m := by have := g.two_le; omega
  set fc : ℕ → Fin (2 ^ m) := fun r => ⟨r % 2 ^ m, Nat.mod_lt _ hMpos⟩ with hfc
  have hfc_cls : ∀ x, fc (x % 2 ^ m) = g.cls x := fun x => Fin.ext (Nat.mod_mod _ _)
  set SA : ℕ := ∑ s, g.coefA s with hSA
  set SB : ℕ := ∑ s, (g.coefB s).natAbs with hSB
  set SN : ℕ := ∑ s, (num s).natAbs with hSN
  set SW : ℕ := ∑ s, a s with hSW
  set K : ℕ := den * (SA + SB) + SN with hK
  set D : BandData := ⟨2 ^ m, fun r => eAt g (fc r), fun r => decide (IsEXP1 g (fc r)), den,
    fun r => num (fc r), fun r => a (fc r), K⟩ with hD
  refine ⟨D, rfl, fun x => eAt_le_eStar g _, ?_⟩
  refine ⟨SW * SB + 2 * SN + SB, fun x hxB => ?_⟩
  have hx1 : 1 ≤ x := by omega
  -- Reading the data
  have hbd : ∀ y, D.bd (y % D.M) = eAt g (g.cls y) := fun y => by
    show eAt g (fc (y % 2 ^ m)) = _; rw [hfc_cls]
  have hisE : ∀ y, D.isE (y % D.M) = decide (IsEXP1 g (g.cls y)) := fun y => by
    show decide (IsEXP1 g (fc (y % 2 ^ m))) = _; rw [hfc_cls]
  have htau : ∀ y, D.tau y = nu2A den (num (g.cls y)) y := fun y => by
    show nu2A den (num (fc (y % 2 ^ m))) y = _; rw [hfc_cls]
  have hW : ∀ y, D.W y = a (g.cls y) * y := fun y => by
    show a (fc (y % 2 ^ m)) * y = _; rw [hfc_cls]
  have hKD : D.K = K := rfl
  unfold BandData.rel
  simp only [hbd, hisE, htau, hW, hKD, decide_eq_true_eq, decide_eq_false_iff_not]
  -- The form of one step
  obtain ⟨β, hβ, hβd⟩ := hd (g.cls x)
  obtain ⟨hsx, -⟩ := g.step_spec x hx1 hβ
  rw [hβd] at hsx
  have hsx' : (2 : ℤ) * (g.step x : ℤ) = (β.A : ℤ) * x + β.b := by exact_mod_cast hsx
  have hact : ∀ u : Fin (2 ^ m), g.ActiveClass u := by
    intro u; obtain ⟨γ, hγ, -⟩ := hd u; simp [FMap.ActiveClass, hγ]
  have he : g.Edge (g.cls x) (g.cls (g.step x)) := g.edge_of_step x ⟨hx1, hact _⟩ (hact _)
  have hA : β.A % 2 = 1 := by rw [← g.coefA_of hβ]; exact coefA_odd g hd _
  have hA1 : 1 ≤ β.A := (g.F1 _ β hβ).1
  have hbs : β.b.natAbs ≤ SB := by
    have := UBDESC.natAbs_le_sum g.coefB (g.cls x); rwa [g.coefB_of hβ] at this
  have hAs : β.A ≤ SA := by
    have := UBDESC.le_sum g.coefA (g.cls x); rwa [g.coefA_of hβ] at this
  have hnx : (den : ℤ) * x ≠ num (g.cls x) :=
    UBDESC.mul_ne_of_gt den x SN _ hden (UBDESC.natAbs_le_sum num _) (by omega)
  by_cases hE : IsEXP1 g (g.cls x)
  · by_cases hst : SameComp g (g.cls x) (g.cls (g.step x))
    · -- EXP1 edges inside the component: (O2)
      have hEt : IsEXP1 g (g.cls (g.step x)) := (isEXP1_congr g hst).mp hE
      right
      refine ⟨(eAt_congr g hst).symm, Or.inl ⟨hEt, hE, ?_, ?_⟩⟩
      · have hrel := hnum _ _ β hβ he hst hE.1
        rw [hβd] at hrel
        apply nu2A_step den β.A _ _ x (g.step x) hA _ hnx
        push_cast at hrel
        linear_combination (den : ℤ) * hsx' - hrel
      · simp [nu2A, hnx]
    · -- EXP1 edges leaving the component: (O1)
      left
      exact eAt_lt_of_exit g hE he hst
  · rcases lt_or_eq_of_le (eAt_le_of_edge g he) with hlt | heq
    · left; exact hlt
    · right
      refine ⟨heq, ?_⟩
      by_cases hEt : IsEXP1 g (g.cls (g.step x))
      · -- From type N to type E, same band: (O3)
        right; left
        refine ⟨hEt, hE, ?_⟩
        have hyN : SN < g.step x := UBDESC.step_gt β.A x _ SN SB β.b hA1 hbs hsx' (by omega)
        have hny : (den : ℤ) * (g.step x : ℤ) ≠ num (g.cls (g.step x)) :=
          UBDESC.mul_ne_of_gt den _ SN _ hden (UBDESC.natAbs_le_sum num _) hyN
        have hz0 : (den : ℤ) * (g.step x : ℤ) - num (g.cls (g.step x)) ≠ 0 := sub_ne_zero.mpr hny
        have hval : nu2A den (num (g.cls (g.step x))) (g.step x) =
            ((padicValInt 2 ((den : ℤ) * (g.step x : ℤ) - num (g.cls (g.step x))) : ℕ) : ℕ∞) := by
          simp only [nu2A, hny, ↓reduceIte]
        rw [hval]
        have hzK := UBDESC.fuel_natAbs_le β.A x (g.step x) den SA SB SN β.b (num (g.cls (g.step x))) hx1
          hAs hbs (UBDESC.natAbs_le_sum num _) hsx'
        have h7 : (den * (SA + SB) + SN) * x ≤ K * (a (g.cls x) * x) :=
          Nat.mul_le_mul_left K (Nat.le_mul_of_pos_left x (by have := ha1 (g.cls x); omega))
        exact_mod_cast UBDESC.padicValInt_lt_bitLen _ hz0 K (a (g.cls x) * x) (hzK.trans h7)
      · -- From type N to type N, same band: (O4)
        right; right
        refine ⟨hEt, hE, ?_⟩
        have hp := ha _ _ he hE hEt
        rw [g.coefA_of hβ] at hp
        have hat : a (g.cls (g.step x)) ≤ SW := UBDESC.le_sum a _
        have hB' : a (g.cls (g.step x)) * β.b.natAbs < x := by
          have := Nat.mul_le_mul hat hbs
          omega
        exact UBDESC.weight_lt β.A _ _ x (g.step x) β.b hp hsx' hB'

end Collatz.Buchi.R3.LevL
