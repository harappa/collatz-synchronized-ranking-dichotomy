/-
The module `U_ABS1` of `R3/R5E`.
For a $\star$ state, taking the abstract step to be the union over
$h \in [k+1, k+1+K]$ and all lifts suffices.
Route: height $\le k$ is `trans_sound` of `U_ST.lean`. If the height is $h > k$ and $h \le k + 1 + K$, use that $h$ and the lift $y$ itself.
If $h > k + 1 + K$, use $h_0 := k + 1 + K$ and the lift $z \bmod p^{K+h_0}M'$ ($z = x_l$): by `UABS1.succ_general`, which extends the soundness of
the one-step rule to arbitrary heights, $(h_0', g(z) \bmod p^{K+h_0'}M')$ is among its successors, and the heights of both destinations exceed $k$
($\iota \ge -K$), so both abstractions are $(\star, g(z) \bmod p^{K+k+1}M')$.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_ST

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UABS1

/-- The class does not change when taking the remainder modulo a multiple of the modulus $M = p^KM'$. -/
lemma cls_mod_of_dvd {p K M' : ℕ} (G : P2Map p K M') (y N : ℕ) (hN : p ^ K * M' ∣ N) :
    G.cls (y % N) = G.cls y := by
  ext
  simp only [P2Map.cls]
  exact Nat.mod_mod_of_dvd y hN

/-- The modulus $p^{K+h}M'$ divides $p^{K+h_1}M'$ if $h \le h_1$. -/
lemma mod_dvd_of_le {p K M' : ℕ} (h h1 : ℕ) (hh : h ≤ h1) : p ^ (K + h) * M' ∣ p ^ (K + h1) * M' :=
  Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) M'

/-- The modulus is positive. -/
lemma mod_pos {p K M' : ℕ} (G : P2Map p K M') (h : ℕ) : 0 < p ^ (K + h) * M' :=
  Nat.mul_pos (pow_pos G.prime.pos _) (by have := G.two_le_M'; omega)

/-- The general form of the soundness of the one-step rule (a copy of the proof of `trans_sound`, extended to an arbitrary height $h$): for a positive integer
$z$ and any $h$, the successors of the state $(h, z \bmod p^{K+h}M')$ include $(h', g(z) \bmod p^{K+h'}M')$ ($h' = (h + \iota(s))^+$, $s = z \bmod M$).
$h$ need not be the actual height of $z$ (the center is determined by $z \bmod p^{K+h}M'$ alone). -/
lemma succ_general {p K M' : ℕ} (G : P2Map p K M') (z h : ℕ) (hz : 1 ≤ z) :
    (stH' G (h, z % (p ^ (K + h) * M')),
      G.step z % (p ^ (K + stH' G (h, z % (p ^ (K + h) * M'))) * M')) ∈
      succ G (h, z % (p ^ (K + h) * M')) := by
  set N := p ^ (K + h) * M' with hNdef
  set s := G.cls z with hsdef
  have hcls : stCls G (h, z % N) = s := by
    simp only [stCls]
    exact cls_mod_of_dvd G z N (by simpa using mod_dvd_of_le (p := p) (K := K) (M' := M') 0 h (Nat.zero_le h))
  set h' := stH' G (h, z % N) with hh'def
  set w := G.step z with hwdef
  unfold succ
  rw [Finset.mem_image]
  refine ⟨w % (p ^ (K + h') * M'), ?_, rfl⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt _ (mod_pos G h'), ?_⟩
  -- The center and the modulus
  have hcen : stCenter G (h, z % N) =
      (((G.br s).A : ℤ) * ((z % N : ℕ) : ℤ) + (G.br s).b) / ((G.br s).d : ℤ) := by
    simp only [stCenter, hcls]
  have hQ : stQ G (h, z % N) = p ^ ((K : ℤ) + h + G.iota s).toNat * (M' / G.dq s) := by
    simp only [stQ, hcls]
  rw [hcen, hQ]
  -- Quantities
  set A := (G.br s).A with hA
  set b := (G.br s).b with hb
  set d := (G.br s).d with hd
  have hd1 : 1 ≤ d := (G.F2 s).1
  set e := padicValNat p A with he
  set v := padicValNat p d with hv
  have hAe : A = p ^ e * G.Ap s := by
    simp only [P2Map.Ap, ← hA, ← he]; exact (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hdv : d = p ^ v * G.dq s := by
    simp only [P2Map.dq, ← hd, ← hv]; exact (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hiota : G.iota s = (e : ℤ) - v := rfl
  have hge : -(K : ℤ) ≤ G.iota s := G.iota_ge s
  set a := ((K : ℤ) + h + G.iota s).toNat with hadef
  have ha : (a : ℤ) = K + h + e - v := by
    rw [hadef, Int.toNat_of_nonneg (by linarith [Int.natCast_nonneg h]), hiota]; ring
  have hav : a + v = K + h + e := by omega
  set Q := p ^ a * (M' / G.dq s) with hQdef
  -- $A N = d Q A'$
  have hAN : A * N = d * Q * G.Ap s := by
    have hdq : G.dq s * (M' / G.dq s) = M' := Nat.mul_div_cancel' (G.dq_dvd s)
    rw [hAe, hdv, hNdef, hQdef]
    calc p ^ e * G.Ap s * (p ^ (K + h) * M') = p ^ (K + h + e) * M' * G.Ap s := by
          rw [pow_add p (K + h) e]; ring
      _ = p ^ (v + a) * (G.dq s * (M' / G.dq s)) * G.Ap s := by
          rw [hdq, show v + a = K + h + e by omega]
      _ = p ^ v * G.dq s * (p ^ a * (M' / G.dq s)) * G.Ap s := by rw [pow_add]; ring
  -- $d w = A z + b$, $z = y + N t$
  have hspec := (G.step_spec z hz).1
  rw [← hsdef, ← hA, ← hb, ← hd, ← hwdef] at hspec
  have hzsplit : (z : ℤ) = ((z % N : ℕ) : ℤ) + (N : ℤ) * ((z / N : ℕ) : ℤ) := by
    have := Nat.mod_add_div z N; exact_mod_cast this.symm
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hnum : (A : ℤ) * ((z % N : ℕ) : ℤ) + b =
      (d : ℤ) * ((w : ℤ) - (Q : ℤ) * ((G.Ap s : ℤ) * ((z / N : ℕ) : ℤ))) := by
    have hAN' : (A : ℤ) * (N : ℤ) = (d : ℤ) * (Q : ℤ) * (G.Ap s : ℤ) := by exact_mod_cast hAN
    have : (A : ℤ) * (z : ℤ) + b = (d : ℤ) * (w : ℤ) := hspec.symm
    rw [hzsplit] at this
    linear_combination this - ((z / N : ℕ) : ℤ) * hAN'
  rw [hnum, Int.mul_ediv_cancel_left _ hd0]
  -- $w \bmod N' \equiv w \equiv$ the center $\pmod Q$
  have hQN' : (Q : ℤ) ∣ ((p ^ (K + h') * M' : ℕ) : ℤ) := by
    rw [hQdef]
    have h1 : p ^ a ∣ p ^ (K + h') := by
      apply Nat.pow_dvd_pow
      have hh' : h' = ((h : ℤ) + G.iota s).toNat := by
        rw [hh'def]; simp only [stH', hcls]
      rw [hh']
      omega
    exact_mod_cast Nat.mul_dvd_mul h1 (Nat.div_dvd_of_dvd (G.dq_dvd s))
  have h1 : (((w % (p ^ (K + h') * M') : ℕ) : ℤ)) ≡ (w : ℤ) [ZMOD (Q : ℤ)] := by
    push_cast
    exact (Int.mod_modEq _ _).of_dvd hQN'
  refine h1.trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-((G.Ap s : ℤ) * ((z / N : ℕ) : ℤ)), by ring⟩

/-- The abstraction of a state $(h, w \bmod p^{K+h}M')$ of height above $k$ is $(\star, w \bmod p^{K+k+1}M')$. -/
lemma absOf_high {p K M' : ℕ} (k h w : ℕ) (hh : k < h) :
    absOf (p := p) (K := K) (M' := M') k (h, w % (p ^ (K + h) * M')) =
      Sum.inr (w % (p ^ (K + k + 1) * M')) := by
  simp only [absOf, show ¬ h ≤ k by omega, ↓reduceIte]
  rw [Nat.mod_mod_of_dvd]
  exact mod_dvd_of_le (k + 1) h (by omega)

end UABS1

/-- Soundness of the abstract step: the actual step is among the destinations of the abstract step. -/
theorem absSucc_sound {p K M' : ℕ} (G : P2Map p K M') (k x l : ℕ) (hx : 1 ≤ x) :
    absOf (p := p) (K := K) (M' := M') k (stOf G x (l + 1)) ∈
      absSucc G k (absOf (p := p) (K := K) (M' := M') k (stOf G x l)) := by
  have hts := trans_sound G x l hx
  by_cases hk : (stOf G x l).1 ≤ k
  · -- Height $\le k$: the abstraction is the state itself; the actual step
    have habs : absOf (p := p) (K := K) (M' := M') k (stOf G x l) = Sum.inl (stOf G x l) := by
      simp only [absOf, hk, ↓reduceIte]
    rw [habs]
    exact Finset.mem_image_of_mem _ hts
  · replace hk : k < (stOf G x l).1 := not_le.mp hk
    set z := G.step^[l] x with hzdef
    have hz : 1 ≤ z := G.iterate_pos x hx l
    set h := (stOf G x l).1 with hhdef
    have hy : (stOf G x l).2 = z % (p ^ (K + h) * M') := rfl
    have hξ : stOf G x l = (h, z % (p ^ (K + h) * M')) := rfl
    have habs : absOf (p := p) (K := K) (M' := M') k (stOf G x l) =
        Sum.inr (z % (p ^ (K + k + 1) * M')) := by
      rw [hξ]; exact UABS1.absOf_high k h z hk
    rw [habs]
    simp only [absSucc]
    rw [Finset.mem_biUnion]
    by_cases hh : h ≤ k + 1 + K
    · -- $k < h \le k + 1 + K$: that $h$ and the lift $y$ itself
      refine ⟨h, Finset.mem_Icc.2 ⟨hk, hh⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨(stOf G x l).2, Finset.mem_filter.2 ⟨Finset.mem_range.2 (stOf_lt G x l), ?_⟩, ?_⟩
      · rw [hy, Nat.mod_mod_of_dvd]
        exact UABS1.mod_dvd_of_le (k + 1) h (by omega)
      · have : ((h, (stOf G x l).2) : ℕ × ℕ) = stOf G x l := rfl
        rw [this]
        exact Finset.mem_image_of_mem _ hts
    · -- $h > k + 1 + K$: $h_0 = k + 1 + K$ and the lift $z \bmod p^{K+h_0}M'$ (the same abstract destination)
      replace hh : k + 1 + K < h := not_le.mp hh
      set h0 := k + 1 + K with hh0def
      refine ⟨h0, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨z % (p ^ (K + h0) * M'),
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (UABS1.mod_pos G h0)), ?_⟩, ?_⟩
      · rw [Nat.mod_mod_of_dvd]
        exact UABS1.mod_dvd_of_le (k + 1) h0 (by omega)
      · rw [Finset.mem_image]
        refine ⟨_, UABS1.succ_general G z h0 hz, ?_⟩
        -- Both sides are $(\star, g(z) \bmod p^{K+k+1}M')$
        have hge : -(K : ℤ) ≤ G.iota (G.cls z) := G.iota_ge _
        have hcls0 : stCls G (h0, z % (p ^ (K + h0) * M')) = G.cls z := by
          simp only [stCls]
          exact UABS1.cls_mod_of_dvd G z _ (by simpa using UABS1.mod_dvd_of_le (p := p) (K := K) (M' := M') 0 h0 (Nat.zero_le h0))
        have hh0' : k < stH' G (h0, z % (p ^ (K + h0) * M')) := by
          simp only [stH', hcls0]
          omega
        rw [UABS1.absOf_high k _ (G.step z) hh0']
        -- The actual next state
        have hht : ht G x (l + 1) = ((h : ℤ) + G.iota (G.cls z)).toNat := by
          rw [ht_succ]; rfl
        have hk1 : k < ht G x (l + 1) := by rw [hht]; omega
        have hstep : G.step^[l + 1] x = G.step z := Function.iterate_succ_apply' _ _ _
        have hξ1 : stOf G x (l + 1) =
            (ht G x (l + 1), G.step z % (p ^ (K + ht G x (l + 1)) * M')) := by
          simp only [stOf, hstep]
        rw [hξ1, UABS1.absOf_high k _ (G.step z) hk1]

end Collatz.Buchi.R3.R5E
