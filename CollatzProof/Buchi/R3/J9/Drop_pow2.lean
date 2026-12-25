import CollatzProof.Buchi.R3.Paper2
import CollatzProof.Buchi.AutoWFWindow

/-!
# `J9` (c): dropping `IsPow2Mult` from `sharp_answer` and `y5_2_J`

The tool is the Collatz map `T` itself: `T` is a `PMap 2 1` (branch `(1, 0, 2)` on class 0, branch `(3, 1, 2)` on class 1), and
it does not satisfy `IsPow2Mult` (on the odd class the branch has denominator 2 and multiplier 3).

* The form of `y5_2_J` with the hypothesis dropped is **false** (a counterexample not assuming the conjecture): for `T`, $\iota = -1$ on every class, so
  `AllSigmaFin` holds, $E_\omega = 0$, and the proportional rank modulo $2^{1 + 0} = 2$ fails at the points `4m+3`.
* The form of `sharp_answer` with the hypothesis dropped is false if the conjecture is true (`ReachFinite` for `T` follows from the conjecture,
  contradicting `autoWF_X0_all` of theorem A). No counterexample without assuming the conjecture was obtained.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.J9

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3 Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

/-- The Collatz map `T` as a `PMap 2 1`. -/
def gTP : PMap 2 1 where
  br s := if (s : ℕ) = 0 then ⟨1, 0, 2⟩ else ⟨3, 1, 2⟩
  prime := Nat.prime_two
  one_le_K := le_rfl
  G1 s := by fin_cases s <;> simp <;> decide
  F2 s := by fin_cases s <;> simp
  F3 s := by fin_cases s <;> simp
  F4 s x hx hxs := by
    fin_cases s <;> simp at hxs ⊢ <;> omega

lemma gTP_step (x : ℕ) : gTP.step x = T x := by
  unfold PMap.step brApp T
  simp only [gTP, PMap.cls, PMap.clsJ, pow_one]
  by_cases h : x % 2 = 0
  · simp only [h, ↓reduceIte]; push_cast; omega
  · simp only [h, ↓reduceIte]; push_cast; omega

lemma gTP_iter (i x : ℕ) : gTP.step^[i] x = T^[i] x := by
  have : gTP.step = T := funext gTP_step
  rw [this]

lemma gTP_not_pow2 : ¬ IsPow2Mult gTP := by
  intro h
  have := ((h ⟨1, by norm_num⟩).2 (by norm_num)).1
  simp [gTP] at this

/-- The level of the branches of `T` is `-1` on every class. -/
lemma gTP_iota (s : Fin (2 ^ 1)) : gTP.iota s = -1 := by
  unfold PMap.iota
  fin_cases s <;> simp [gTP, padicValNat.eq_zero_of_not_dvd]

lemma gTP_lev (u i : ℕ) : gTP.lev u i = -(i : ℤ) := by
  unfold PMap.lev
  simp [gTP_iota]

lemma gTP_allSigmaFin : gTP.AllSigmaFin := by
  intro c
  exact ⟨1, le_rfl, by rw [gTP_lev]; norm_num⟩

lemma gTP_Eomega : Eomega gTP = 0 := by
  unfold Eomega
  apply le_antisymm _ (Nat.zero_le _)
  apply Finset.sup_le
  intro c _
  apply Finset.sup_le
  intro i _
  rw [gTP_lev]
  simp

/-! ## The form of `y5_2_J` without `IsPow2Mult` is false -/

/-- The form of `H1.y5_2_J_stmt` with only `IsPow2Mult G` dropped. -/
def y5_2_J_noPow2_stmt : Prop :=
  ∀ (K : ℕ) (G : PMap 2 K), G.AllSigmaFin → CondPropAt G (K + 2 * Eomega G)

/-- `T` has no rank proportional class by class modulo 2 (`Φ` does not descend at the points `4m+3`). -/
lemma gTP_not_condProp1 : ¬ CondPropAt gTP 1 := by
  rintro ⟨a, -, F, hF⟩
  set m := F.sup id + 1
  have hn : 4 * m + 3 ∉ F := by
    intro hmem
    have := Finset.le_sup (f := id) hmem
    simp only [id] at this
    omega
  have h := hF (4 * m + 3) (by omega) hn
  rw [gTP_step] at h
  have hT : T (4 * m + 3) = 6 * m + 5 := by simp only [T]; split_ifs <;> omega
  rw [hT] at h
  have c1 : gTP.clsJ 1 (6 * m + 5) = gTP.clsJ 1 (4 * m + 3) := by
    unfold PMap.clsJ; ext; simp; omega
  rw [c1] at h
  have : a (gTP.clsJ 1 (4 * m + 3)) * (4 * m + 3) ≤ a (gTP.clsJ 1 (4 * m + 3)) * (6 * m + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem not_y5_2_J_noPow2 : ¬ y5_2_J_noPow2_stmt := by
  intro h
  have := h 1 gTP gTP_allSigmaFin
  rw [gTP_Eomega] at this
  exact gTP_not_condProp1 this

/-! ## The form of `sharp_answer` without `IsPow2Mult` is false under the conjecture -/

/-- The form of `H1.sharp_answer_stmt` with only `IsPow2Mult G` dropped. -/
def sharp_answer_noPow2_stmt : Prop :=
  ∀ (K : ℕ) (G : PMap 2 K), ReachFinite G → ∀ k, 2 ≤ k →
    ∃ R : ℕ → ℕ → Prop, (∃ (τ : Type) (_ : Fintype τ) (N : DFA (ℕ × ℕ) τ), RelRecognizedBy k R N) ∧
      (∀ x y z, R x y → R y z → R x z) ∧ WellFounded R ∧
      ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → R (G.step n) n

lemma gTP_reach (hc : F34.CollatzConj) : ReachFinite gTP := by
  refine ⟨{1}, fun n hn => ?_⟩
  obtain ⟨j, hj⟩ := hc n hn
  exact ⟨j, by rw [gTP_iter, hj]; simp⟩

theorem sharp_answer_noPow2_not_conj : sharp_answer_noPow2_stmt → ¬ F34.CollatzConj := by
  intro h hc
  obtain ⟨R, ⟨τ, hτ, N, hN⟩, htrans, hwf, F, hF⟩ := h 1 gTP (gTP_reach hc) 2 le_rfl
  apply AutoWFWindow.autoWF_X0_all (k := 2) le_rfl hN htrans hwf (F.sup id + 1)
  intro n hn
  have hnF : n ∉ F := by
    intro hmem
    have := Finset.le_sup (f := id) hmem
    simp only [id] at this
    omega
  have := hF n (by omega) hnF
  rwa [gTP_step] at this

end Collatz.Buchi.R3.J9

#print axioms Collatz.Buchi.R3.J9.not_y5_2_J_noPow2
#print axioms Collatz.Buchi.R3.J9.sharp_answer_noPow2_not_conj
#print axioms Collatz.Buchi.R3.J9.gTP_not_pow2
