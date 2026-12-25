/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_L12`.
Proves `desc_iter`, `L1`, `L1_omega`, `L2`, `iter_large`, `bitLen_step_le`.
Written proof: the lemmas `L1` and `L2` and the first step of the assembly of theorem `LevL.thmL_stmt`.
`rk_chain` and `add_omega_le_rk` of the upstream module `U_RANK` are used.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_CONG
import CollatzProof.Buchi.AutoWF2e
import CollatzProof.Buchi.R3.Q5UB.U_AFF

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UL12

/-- With the constant $C = \max_s \lvert b_s\rvert$, $2g(y) \ge y - C$ ($y \ge 1$). -/
theorem step_lower {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) :
    ∃ C : ℕ, ∀ y : ℕ, 1 ≤ y → (y : ℤ) ≤ 2 * (g.step y : ℤ) + C := by
  refine ⟨∑ s : Fin (2 ^ m), (g.coefB s).natAbs, fun y hy => ?_⟩
  have hq := Q5UB.UAFF.step_q m g hd y hy
  have hq' : 2 * (g.step y : ℤ) = (g.coefA (g.cls y) : ℤ) * y + g.coefB (g.cls y) := by exact_mod_cast hq
  have hA : 1 ≤ g.coefA (g.cls y) := by
    rcases h : g.br (g.cls y) with _ | β
    · simp [FMap.coefA, h]
    · rw [g.coefA_of h]; exact (g.F1 _ β h).1
  have hb : (g.coefB (g.cls y)).natAbs ≤ ∑ s : Fin (2 ^ m), (g.coefB s).natAbs :=
    Finset.single_le_sum (f := fun s => (g.coefB s).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hb' : -(g.coefB (g.cls y)) ≤ ((∑ s : Fin (2 ^ m), (g.coefB s).natAbs : ℕ) : ℤ) := by
    have : -(g.coefB (g.cls y)) ≤ ((g.coefB (g.cls y)).natAbs : ℤ) := by
      rw [← Int.abs_eq_natAbs]; exact neg_le_abs _
    omega
  have hAy : (y : ℤ) ≤ (g.coefA (g.cls y) : ℤ) * y := by
    have : (1 : ℤ) ≤ g.coefA (g.cls y) := by exact_mod_cast hA
    nlinarith
  omega

/-- An upper bound for one step: $2g(y) \le (A_{\max} + 1)y$ ($y \ge C$). -/
theorem step_upper {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) :
    ∃ A C : ℕ, ∀ y : ℕ, C ≤ y → 1 ≤ y → g.step y ≤ A * y := by
  refine ⟨∑ s : Fin (2 ^ m), g.coefA s + 1, ∑ s : Fin (2 ^ m), (g.coefB s).natAbs, fun y hC hy => ?_⟩
  have hq := Q5UB.UAFF.step_q m g hd y hy
  have hq' : 2 * (g.step y : ℤ) = (g.coefA (g.cls y) : ℤ) * y + g.coefB (g.cls y) := by exact_mod_cast hq
  have hA : g.coefA (g.cls y) ≤ ∑ s : Fin (2 ^ m), g.coefA s :=
    Finset.single_le_sum (f := fun s => g.coefA s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hb : (g.coefB (g.cls y)).natAbs ≤ ∑ s : Fin (2 ^ m), (g.coefB s).natAbs :=
    Finset.single_le_sum (f := fun s => (g.coefB s).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hb' : g.coefB (g.cls y) ≤ (y : ℤ) := by
    have := Int.le_natAbs (a := g.coefB (g.cls y)); omega
  have hA' : ((g.coefA (g.cls y) : ℕ) : ℤ) * y ≤ ((∑ s : Fin (2 ^ m), g.coefA s : ℕ) : ℤ) * y := by
    have : ((g.coefA (g.cls y) : ℕ) : ℤ) ≤ ((∑ s : Fin (2 ^ m), g.coefA s : ℕ) : ℤ) := by exact_mod_cast hA
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have : (g.step y : ℤ) ≤ ((∑ s : Fin (2 ^ m), g.coefA s + 1 : ℕ) : ℤ) * y := by
    push_cast; nlinarith
  exact_mod_cast this

end UL12

open UL12

theorem desc_iter {m : ℕ} (g : FMap (2 ^ m)) (R : ℕ → ℕ → Prop) (hR : DescOrd g R) :
    ∃ B : ℕ, ∀ x k : ℕ, 1 ≤ k → (∀ i, i < k → B < g.step^[i] x) → R (g.step^[k] x) x := by
  obtain ⟨-, htr, B, hB⟩ := hR
  refine ⟨B, fun x k hk h => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => simpa using hB x (by simpa using h 0 (by omega))
  | succ k hk ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := hB (g.step^[k] x) (h k (by omega))
    rw [← Function.iterate_succ_apply' g.step k x] at h2
    exact htr _ _ _ h2 h1

theorem iter_large {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (d T : ℕ) :
    ∃ X₀ : ℕ, ∀ x, X₀ ≤ x → ∀ i, i ≤ d → T ≤ g.step^[i] x := by
  obtain ⟨C, hC⟩ := step_lower g hd
  refine ⟨2 ^ d * (T + C) + 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by omega
  have key : ∀ i, i ≤ d → 2 ^ (d - i) * (T + C) ≤ g.step^[i] x + C := by
    intro i
    induction i with
    | zero => intro _; simp; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hpos := Q5UB.UAFF.iter_pos m g hd x hx1 i
      have h2 := hC _ hpos
      rw [Function.iterate_succ_apply']
      have h3 : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
        rw [← pow_succ']; congr 1; omega
      rw [h3] at h1
      have h4 : (2 * 2 ^ (d - (i + 1)) * (T + C) : ℤ) ≤ (g.step^[i] x : ℤ) + C := by exact_mod_cast h1
      have h5 : (2 ^ (d - (i + 1)) * (T + C) : ℤ) ≤ (g.step (g.step^[i] x) : ℤ) + C := by nlinarith
      exact_mod_cast h5
  intro i hi
  have := key i hi
  have h1 : T + C ≤ 2 ^ (d - i) * (T + C) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem bitLen_step_le {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) :
    ∃ lam c₀ : ℕ, ∀ y, c₀ ≤ y → R3.H2.bitLen (g.step y) ≤ R3.H2.bitLen y + lam := by
  obtain ⟨A, C, hAC⟩ := step_upper g hd
  refine ⟨A, C + 1, fun y hy => ?_⟩
  have hs := hAC y (by omega) (by omega)
  unfold R3.H2.bitLen
  rw [Nat.digits_length_le_iff (by norm_num)]
  have hy' : y < 2 ^ (Nat.digits 2 y).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hA : A < 2 ^ A := Nat.lt_two_pow_self
  calc g.step y ≤ A * y := hs
    _ ≤ 2 ^ A * y := Nat.mul_le_mul_right _ hA.le
    _ < 2 ^ A * 2 ^ (Nat.digits 2 y).length := by
        apply Nat.mul_lt_mul_of_pos_left hy' (by positivity)
    _ = 2 ^ ((Nat.digits 2 y).length + A) := by rw [← pow_add, Nat.add_comm]

theorem L1 {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (R : ℕ → ℕ → Prop) (hR : DescOrd g R)
    (hwf : WellFounded R) : ∀ k : ℕ, ∃ V : ℕ, ∀ v, V ≤ v → (k : Ordinal.{0}) ≤ rk R hwf v := by
  intro k
  obtain ⟨B, hB⟩ := hR.2.2
  obtain ⟨X₀, hX⟩ := iter_large g hd k (B + 1)
  refine ⟨X₀, fun v hv => ?_⟩
  have hc := rk_chain R hwf (fun i => g.step^[i] v) k (fun i hi => by
    have := hB (g.step^[i] v) (by have := hX v hv i hi.le; omega)
    simpa [Function.iterate_succ_apply'] using this)
  calc (k : Ordinal.{0}) ≤ rk R hwf (g.step^[k] v) + (k : Ordinal.{0}) := le_add_self
    _ ≤ rk R hwf v := by simpa using hc

theorem L1_omega {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (R : ℕ → ℕ → Prop) (hR : DescOrd g R)
    (hwf : WellFounded R) (x : ℕ) (h : ∀ V : ℕ, ∃ y, R y x ∧ V ≤ y) : Ordinal.omega0 ≤ rk R hwf x := by
  have := add_omega_le_rk R hwf x 0 (fun k => by
    obtain ⟨V, hV⟩ := L1 g hd R hR hwf k
    obtain ⟨y, hy, hVy⟩ := h V
    exact ⟨y, hy, by simpa using hV y hVy⟩)
  simpa using this

theorem L2 {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (R : ℕ → ℕ → Prop) (hR : DescOrd g R)
    (hwf : WellFounded R) :
    ∃ N : ℕ, ∀ x y : ℕ, R y x → R3.H2.bitLen x + N + 1 ≤ R3.H2.bitLen y → Ordinal.omega0 ≤ rk R hwf x := by
  obtain ⟨σ, hσ, A, hA⟩ := hR.1
  refine ⟨Fintype.card σ, fun x y hyx hlen => ?_⟩
  apply L1_omega g hd R hR hwf x
  intro V
  obtain ⟨f, l, p, P, Bv, Cv, hp, -, -, -, hacc, -, -, hbig⟩ :=
    AutoWF2e.pump_top_val (k := 2) (by norm_num) A ((hA y x).2 hyx) hlen
  refine ⟨f V, (hA _ _).1 (hacc V), ?_⟩
  have h1 : V < 2 ^ V := Nat.lt_two_pow_self
  have h2 : 2 ^ V ≤ 2 ^ (l + p * V) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  exact le_trans (le_of_lt h1) (h2.trans (hbig V))


end Collatz.Buchi.R3.LevL
