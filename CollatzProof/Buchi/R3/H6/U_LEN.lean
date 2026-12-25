import CollatzProof.Buchi.R3.H6.Defs
import CollatzProof.Buchi.R3.H6.U_ZW
import CollatzProof.Buchi.R3.H6.U_ENC
import CollatzProof.Buchi.R3.H6.U_PUMP

/-!
# `R3/H6`, implementation `U_LEN`: bounds on length and value at points whose lower set is finite

Modeled on `Collatz.Buchi.AutoWF.len_le_of_rel_fin`. Instead of `not_finite_of_len`, infinitude follows because
the pumped words have distinct lengths and `zd` recovers them from their values, so the values are distinct too.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi

namespace ULEN

/-- The length of a pumped word. -/
theorem length_pw (P B C : List ℕ) (t : ℕ) :
    (pw P B C t).length = P.length + t * B.length + C.length := by
  simp [pw, List.length_flatten, List.map_replicate, List.sum_replicate]
  ring

/-- The value of a pumped word is injective in `t`. -/
theorem zv_pw_injective {P B C : List ℕ} (hB : B ≠ []) (hC : ∃ C', C = C' ++ [1])
    (hv : ∀ t, Valid (pw P B C t)) : Function.Injective (fun t => zv (pw P B C t)) := by
  obtain ⟨C', rfl⟩ := hC
  have hlast : ∀ t, ∃ U, pw P B (C' ++ [1]) t = U ++ [1] := by
    intro t
    exact ⟨P ++ (List.flatten (List.replicate t B) ++ C'), by simp [pw]⟩
  intro s t hst
  have hs := zd_zv_of_last (hv s) (hlast s)
  have ht := zd_zv_of_last (hv t) (hlast t)
  simp only at hst
  have heq : pw P B (C' ++ [1]) s = pw P B (C' ++ [1]) t := by rw [← hs, ← ht, hst]
  have hl := congrArg List.length heq
  rw [length_pw, length_pw] at hl
  have hBpos : 0 < B.length := List.length_pos_iff.mpr hB
  have : s * B.length = t * B.length := by omega
  exact Nat.eq_of_mul_eq_mul_right hBpos this

end ULEN

open ULEN

/-- The bound on the length. -/
theorem zlen_le_of_rel_fin {τ : Type*} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedByZ R N) {x : ℕ} (hfin : {y | R y x}.Finite) {y : ℕ} (hyx : R y x) :
    zlen y ≤ zlen x + Fintype.card τ * 3 := by
  by_contra hcon
  replace hcon := Nat.lt_of_not_le hcon
  obtain ⟨P, B, C, hB, hC, hall⟩ := pumpZ N ((hN y x).mpr hyx) hcon
  have hinj := zv_pw_injective hB hC (fun t => (hall t).1)
  apply Set.infinite_range_of_injective hinj
  apply hfin.subset
  rintro _ ⟨t, rfl⟩
  exact (hN _ x).mp (hall t).2

/-- The bound on the value: $y < C_Z(x+1)$, $C_Z = 2^{3N+1}$. -/
theorem lt_of_rel_fin {τ : Type*} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedByZ R N) {x : ℕ} (hfin : {y | R y x}.Finite) {y : ℕ} (hyx : R y x) :
    y < 2 ^ (Fintype.card τ * 3 + 1) * (x + 1) :=
  lt_of_zlen_le (zlen_le_of_rel_fin hN hfin hyx)

end Collatz.Buchi.R3.H6
