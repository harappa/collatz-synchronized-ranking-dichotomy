import CollatzProof.Buchi.R3.F56.UE

/-!
# Assembly of `thm1_stmt`

Assembles `thm1_assembly` from the lemmas proved in `UA.lean`–`UE.lean`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi

/-- Assembles `thm1_stmt` from `restrict_recognized`, `lemmaR`, `lemmaQ`, and the covering step. -/
theorem thm1_assembly {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hko : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c d0 : ℕ} (hc : 1 ≤ c) (hd0 : d0 < 2 ^ c) (hD : ContainsClass D c d0) :
    ¬ HD D R := by
  intro hH
  classical
  set D' : Set ℕ := {n | n % 2 ^ c = d0} with hD'
  have hper : ∀ n, n ∈ D' ↔ n % 2 ^ c ∈ D' := fun n => by simp [hD']
  have hsub : D' ⊆ D := by
    intro n hn
    have hn' : n % 2 ^ c = d0 := hn
    have := hD (n / 2 ^ c)
    rwa [← hn', Nat.mod_add_div] at this
  have hH' : HD D' R := fun z s hz hs hsD h2 => hH z s (hsub hz) hs (hsub hsD) h2
  set R' : ℕ → ℕ → Prop := fun y x => R y x ∧ y ∈ D' ∧ x ∈ D' with hR'
  have hN' := AutoWFAccAux.restrict_recognized hN hper
  have hwf' : WellFounded R' := Subrelation.wf (fun h => h.1) hwf
  have hH'' : HD D' R' := fun z s hz hs hsD h2 => ⟨hH' z s hz hs hsD h2, hsD, hz⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, 2 ^ (c + 1) * k ^ (Fintype.card (τ × _) + 1) * 2 ^ κ < 3 ^ κ := by
    obtain ⟨J, -, hJ⟩ := TopShort.exists_J (2 ^ (c + 1) * k ^ (Fintype.card
      (τ × Fin (2 ^ c) × Fin (2 ^ c) × Fin (2 ^ c)) + 1))
    exact ⟨J, hJ⟩
  obtain ⟨r, hr, -, hrP⟩ := lemmaR c d0 κ hd0
  have hcls : ∀ n, n % 2 ^ c = d0 → n ∈ D' := fun n h => h
  by_cases hG : ∀ x, {y | R' y x}.Finite
  · -- `G = ∅`: `lemmaQ` at the point `r + 2^{2c+κ}` of the class `r`
    have h1 : 1 ≤ r + 2 ^ (2 * c + κ) := by
      have := Nat.one_le_two_pow (n := 2 * c + κ); omega
    exact lemmaQ (by omega) hN' (fun y x h => ⟨h.2.1, h.2.2⟩) hH'' hκ hcls r hrP
      (Q := r + 2 ^ (2 * c + κ)) (by simp [Nat.mod_eq_of_lt hr]) h1 (hG _)
  · push Not at hG
    obtain ⟨x0, hx0G, hmin⟩ := hwf'.has_min {x | ¬ {y | R' y x}.Finite} hG
    have htrans' : ∀ x y z, R' x y → R' y z → R' x z := fun x y z h1 h2 =>
      ⟨htrans x y z h1.1 h2.1, h1.2.1, h2.2.2⟩
    obtain ⟨P, hPx, hPr, hP1⟩ := thm1_cover hk3 hko hN' htrans' (fun y x h => ⟨h.2.1, h.2.2⟩) hH''
      hx0G (2 * c + κ) r hr (fun Q hQ => (hrP Q hQ).1)
    have hfin : {y | R' y P}.Finite := by
      by_contra h
      exact hmin P h hPx
    exact lemmaQ (by omega) hN' (fun y x h => ⟨h.2.1, h.2.2⟩) hH'' hκ hcls r hrP
      hPr hP1 hfin

end Collatz.Buchi.R3.F56
