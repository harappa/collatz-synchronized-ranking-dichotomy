import CollatzProof.Buchi.R3.H8.EvenHD

/-!
# The wide form of `evenGuard_stmt`: the representative `d0` of the class is not restricted to values below `2^c`

Change of statement: the form of `H8.evenGuard_stmt` without the hypothesis
`d0 < 2^c` is made the main form, and the original form becomes its corollary.

`ContainsClass D c d0` is `d0 + 2^c ℕ ⊆ D` (`F56.ContainsClass`). When `d0 ≥ 2^c`, `D` contains only the part `≥ d0` of the class
`d0 mod 2^c`, so `evenGuard` cannot be applied as it is. Proof: raise the cut-off to
`B' = max B d0` and move to the class `D0 = {x | x ≡ d0 (mod 2^c)}` (representative `d0 % 2^c < 2^c`). Above the cut-off `B'`,
the points of `D0` are `≥ d0` and hence in `D`, so the form of (H$_D$) with cut-off `B` gives the form for `D0` with cut-off `B'`.
No mathematics beyond this is added.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H8

open Collatz.Buchi
open Collatz.Buchi.R3.F56 (ContainsClass)

universe u

/-- **The wide form of `evenGuard_stmt`**: an even base `k`, `≺` automatic in base `k` with least-significant-digit alignment and well-founded
(**transitivity not assumed**), `D ⊇ d0 + 2^c ℕ` (`d0` any natural number, `c ≥ 0`, `D` need not be automatic). Then for every cut-off `B`,
(H$_D$) with cut-off `B` fails. The earlier form (`evenGuard_stmt`) assumed `d0 < 2^c`. -/
def evenGuardWide_stmt.{v} : Prop :=
  ∀ {τ : Type v} [Fintype τ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, ContainsClass D c d0 → ∀ B, ¬ HDB D R B

/-- The points `≥ d0` of the class `d0 mod 2^c` are in `D`. -/
lemma mem_of_containsClass {D : Set ℕ} {c d0 : ℕ} (hD : ContainsClass D c d0) {x : ℕ}
    (hx : x % 2 ^ c = d0 % 2 ^ c) (hle : d0 ≤ x) : x ∈ D := by
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).1 hx.symm
  have hxm : x = d0 + 2 ^ c * m := by omega
  rw [hxm]
  exact hD m

theorem evenGuardWide_of (hE : evenGuard_stmt.{u}) : evenGuardWide_stmt.{u} := by
  intro τ _ k hk hev R N hN hwf D c d0 hD B hH
  let D0 : Set ℕ := {x | x % 2 ^ c = d0 % 2 ^ c}
  have hD0 : ContainsClass D0 c (d0 % 2 ^ c) := by
    intro m
    show (d0 % 2 ^ c + 2 ^ c * m) % 2 ^ c = d0 % 2 ^ c
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hlt : d0 % 2 ^ c < 2 ^ c := Nat.mod_lt _ (by positivity)
  refine hE hk hev hN hwf hlt hD0 (max B d0) ?_
  intro z s hz hs hzs hcut
  have h0 : max B d0 < z := by simpa using hcut 0 (Nat.zero_le _)
  have hs' : max B d0 < T^[s] z := hcut s le_rfl
  refine hH z s ?_ hs ?_ (fun i hi => lt_of_le_of_lt (le_max_left _ _) (hcut i hi))
  · exact mem_of_containsClass hD hz (le_of_lt (lt_of_le_of_lt (le_max_right _ _) h0))
  · exact mem_of_containsClass hD hzs (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs'))

/-- **The wide form of `evenGuard_stmt`** (the main form). -/
theorem evenGuardWide : evenGuardWide_stmt.{u} := evenGuardWide_of evenGuard

/-- The original form (with `d0 < 2^c`) is a corollary of the wide form. -/
theorem evenGuard_of_wide (h : evenGuardWide_stmt.{u}) : evenGuard_stmt.{u} := by
  intro τ _ k hk hev R N hN hwf D c d0 _ hD B
  exact h hk hev hN hwf hD B

end Collatz.Buchi.R3.H8
