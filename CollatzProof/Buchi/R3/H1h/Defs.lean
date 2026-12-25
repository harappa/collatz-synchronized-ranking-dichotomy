/-
Shared definitions for H1h (the main theorem with halting classes): the shrinking completions `compBr` and `comp` (no `sorry`).
-/
import CollatzProof.Buchi.R3.H1h.Statements
import CollatzProof.Buchi.R3.H1.Main

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

/-- Branch of the completion: for the class $s' \bmod p^{K'}$, the branch of $s' \bmod p^K$ if that class is active, and $(1, p^{K'} - s', p^{K'})$ if it is halt. -/
def compBr (K' : ℕ) (s' : Fin (p ^ K')) : Branch :=
  match G.br (G.full.cls (s' : ℕ)) with
  | some β => β
  | none => ⟨1, ((p ^ K' : ℕ) : ℤ) - ((s' : ℕ) : ℤ), p ^ K'⟩

/-- **Shrinking completion** (modulus $p^{K'}$, $K' \ge K$). -/
def comp (K' : ℕ) (hK : K ≤ K') : PMap p K' where
  br := G.compBr K'
  prime := G.prime
  one_le_K := le_trans G.one_le_K hK
  G1 s' := by
    unfold compBr
    rcases h : G.br (G.full.cls (s' : ℕ)) with _ | β
    · simp
    · exact G.G1 _ β h
  F2 s' := by
    unfold compBr
    rcases h : G.br (G.full.cls (s' : ℕ)) with _ | β
    · exact ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ G.prime.ne_zero), dvd_rfl⟩
    · obtain ⟨h1, h2⟩ := G.F2 _ β h
      exact ⟨h1, h2.trans (pow_dvd_pow p hK)⟩
  F3 s' := by
    unfold compBr
    rcases h : G.br (G.full.cls (s' : ℕ)) with _ | β
    · simp
    · have h3 := G.F3 _ β h
      have hd : (β.d : ℤ) ∣ ((p ^ K : ℕ) : ℤ) := by exact_mod_cast (G.F2 _ β h).2
      have hdec : ((s' : ℕ) : ℤ) = (((s' : ℕ) % p ^ K : ℕ) : ℤ) + ((p ^ K : ℕ) : ℤ) * (((s' : ℕ) / p ^ K : ℕ) : ℤ) := by
        have := Nat.mod_add_div (s' : ℕ) (p ^ K)
        exact_mod_cast this.symm
      have hcls : ((G.full.cls (s' : ℕ) : Fin (p ^ K)) : ℕ) = (s' : ℕ) % p ^ K := rfl
      rw [hcls] at h3
      rw [hdec]
      have e : (β.A : ℤ) * ((((s' : ℕ) % p ^ K : ℕ) : ℤ) + ((p ^ K : ℕ) : ℤ) * (((s' : ℕ) / p ^ K : ℕ) : ℤ)) + β.b =
          ((β.A : ℤ) * (((s' : ℕ) % p ^ K : ℕ) : ℤ) + β.b) +
            ((p ^ K : ℕ) : ℤ) * ((β.A : ℤ) * (((s' : ℕ) / p ^ K : ℕ) : ℤ)) := by ring
      rw [e]
      exact dvd_add h3 (dvd_mul_of_dvd_left hd _)
  F4 s' x hx hxs := by
    unfold compBr
    rcases h : G.br (G.full.cls (s' : ℕ)) with _ | β
    · have hle : (s' : ℕ) ≤ x := by
        rw [← hxs]; exact Nat.mod_le x _
      simp only
      push_cast
      have : ((s' : ℕ) : ℤ) ≤ (x : ℤ) := by exact_mod_cast hle
      linarith
    · have hmod : x % p ^ K = ((G.full.cls (s' : ℕ) : Fin (p ^ K)) : ℕ) := by
        show x % p ^ K = (s' : ℕ) % p ^ K
        rw [← hxs, Nat.mod_mod_of_dvd x (pow_dvd_pow p hK)]
      exact G.F4 _ β h x hx hmod

end PMapH

end Collatz.Buchi.R3.H1h
