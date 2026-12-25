import CollatzProof.Buchi.R3.PM2aX1.Statements
import CollatzProof.Buchi.R3.H4.U_U6
import CollatzProof.Buchi.R3.F34.Order

/-!
# Module `U_ORB` of `R3/PM2aX1`

`PM2aX1.x14*` (a), `PM2aX1.x15*` (a)(b)(d), `PM2aX1.x16` (arithmetic of orbits, and `F34.orderRecLow`, `orderRecTop`, `orderWF`).
No `sorry`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.PM2aX1

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

namespace UORB

/-- `{0, 1, 2}` is closed under `T`. -/
lemma T_le_two {n : ℕ} (h : n ≤ 2) : T n ≤ 2 := by
  interval_cases n <;> decide

lemma iterate_le_two {n : ℕ} (h : n ≤ 2) : ∀ j, T^[j] n ≤ 2 := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih => rw [Function.iterate_succ_apply']; exact T_le_two ih

/-- Even steps do not increase: if all intermediate values are even, `T^[m] x ≤ x`. -/
lemma iterate_le_of_even {x : ℕ} : ∀ m, (∀ i, i < m → T^[i] x % 2 = 0) → T^[m] x ≤ x := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [Function.iterate_succ_apply']
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    have : T (T^[m] x) = T^[m] x / 2 := by simp [T, h2]
    rw [this]; omega

/-- Periodic points: if `T^[d] y = y` then `T^[d * t] y = y`. -/
lemma iterate_mul_fixed {y d : ℕ} (h : T^[d] y = y) : ∀ t, T^[d * t] y = y := by
  intro t
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]

end UORB

open UORB in
/-- **`PM2aX1.x14*` (a)**: `H4.UU6.chain_off` (the chain from transitivity and (D$_E$)). -/
theorem x14a : x14a_stmt := by
  intro R E htrans hD y M hM hgt _
  exact H4.UU6.chain_off htrans hD y M hgt M hM le_rfl

open UORB in
/-- **`PM2aX1.x15*` (a)**: the representations `m' > m` are handled by periodic points and the closedness of `{0,1,2}`; the odd step, by the fact that even steps alone do not increase. -/
theorem x15a : x15a_stmt := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨m, hm, hgt, _, hy⟩
    exact ⟨m, hm, fun i hi => hgt i hi, hy⟩
  · rintro ⟨x, y⟩ ⟨m, hm, hgt, hasc, hy⟩ m' hm' hy'
    simp only at hgt hasc hy hy' ⊢
    refine ⟨?_, ?_⟩
    · intro i hi
      by_cases him : i < m
      · exact hgt i him
      · -- `m ≤ i < m'`: `y` is a periodic point, and once the orbit falls into `{0,1,2}` it does not come back
        push Not at him
        have hx2 : 2 < x := by simpa using hgt 0 hm
        have hper : T^[m' - m] y = y := by
          have : T^[m'] x = T^[m' - m] (T^[m] x) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
          rw [hy, ← this, ← hy', hy]
        by_contra hc
        push Not at hc
        have hi' : T^[i] x = T^[i - m] y := by
          rw [hy, ← Function.iterate_add_apply, Nat.sub_add_cancel him]
        have hsmall : T^[i - m] y ≤ 2 := by omega
        have hall := iterate_le_two hsmall
        have hfix := iterate_mul_fixed hper (i - m + 1)
        have hge : i - m ≤ (m' - m) * (i - m + 1) := by
          have : 1 ≤ m' - m := by omega
          nlinarith
        have : T^[(m' - m) * (i - m + 1)] y = T^[(m' - m) * (i - m + 1) - (i - m)] (T^[i - m] y) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
        have h2 := hall ((m' - m) * (i - m + 1) - (i - m))
        rw [← this, hfix] at h2
        omega
    · by_contra hno
      push Not at hno
      have hle := iterate_le_of_even (x := x) m' (fun i hi => by
        have := hno i hi; omega)
      omega

/-- **`PM2aX1.x15*` (b)** (in the form with the reading `M1read`). -/
theorem x15b : x15b_stmt := by
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨m, hm, hgt, hasc, hy⟩ := hp
    obtain ⟨h3, hodd⟩ := x15a.2 p ⟨m, hm, hgt, hasc, hy⟩ m hm hy
    exact ⟨m, hm, h3, hy, hodd⟩
  · rintro p ⟨m, hm, h3, hy, -⟩
    exact ⟨m, hm, h3, hy⟩

/-- **`PM2aX1.x15*` (d)** (in the form with the reading `M0read`): since `T^[4] 3 = 2 < 3`, the representations have `m ≤ 4`, and by exhaustion `m = 1`. -/
theorem x15d : x15d_stmt := by
  have hin : ((3, 5) : ℕ × ℕ) ∈ MUp :=
    ⟨1, le_rfl, fun i hi => by interval_cases i; decide, by decide, by decide⟩
  have hnot : ((3, 5) : ℕ × ℕ) ∉ M0read := by
    rintro ⟨m, hm, h3, hy, i, hi, hev⟩
    simp only at h3 hy hev
    have hm4 : m ≤ 4 := by
      by_contra hc
      have := h3 4 (by omega)
      revert this; decide
    interval_cases m
    · interval_cases i; revert hev; decide
    all_goals revert hy; decide
  exact ⟨hin, hnot, fun h => hnot (h hin)⟩

/-- **`PM2aX1.x16`**: `F34.orderRecLow`, `orderRecTop`, `orderWF`; the state type is lifted by `ULift` and `DFA.reindex`; `Subrelation.wf` from (D). -/
theorem x16 : x16_stmt.{u} := by
  intro k hk
  have hRTD : ∀ n, 2 < n → F34.RT (T n) n := fun n hn => ⟨hn, rfl⟩
  have hwf_of : ∀ R : ℕ → ℕ → Prop, WellFounded R → (∀ n, 2 < n → R (T n) n) →
      WellFounded F34.RT := by
    intro R hwf hD
    exact Subrelation.wf (fun {y x} h => by obtain ⟨hx, rfl⟩ := h; exact hD x hx) hwf
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hno hconj
    obtain ⟨σ, hσ, N, hN⟩ := F34.orderRecLow k hk
    apply hno
    refine ⟨ULift.{u} σ, inferInstance, DFA.reindex Equiv.ulift.symm N, F34.RT, ?_,
      F34.orderWF.mpr hconj, hRTD⟩
    intro y x
    rw [DFA.accepts_reindex]
    exact hN y x
  · rintro hnc ⟨σ, hσ, N, R, hN, hwf, hD⟩
    exact hnc (F34.orderWF.mp (hwf_of R hwf hD))
  · intro hno hconj
    obtain ⟨σ, hσ, A, hA⟩ := F34.orderRecTop k hk
    apply hno
    refine ⟨ULift.{u} σ, inferInstance, DFA.reindex Equiv.ulift.symm A, F34.RT, ?_,
      F34.orderWF.mpr hconj, hRTD⟩
    intro y x
    rw [DFA.accepts_reindex]
    exact hA y x
  · rintro hnc ⟨σ, hσ, A, R, hA, hwf, hD⟩
    exact hnc (F34.orderWF.mp (hwf_of R hwf hD))

end Collatz.Buchi.R3.PM2aX1
