import CollatzProof.Buchi.R3.F7.Defs

/-!
# Module `F7.U0` of `R3/F7`

Proofs of the lemmas of module `F7.U0`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

namespace NDMap

variable (G : NDMap M)

/-- [`F7.U0`] The shape of one step (the branch-wise version of `FMap.step_spec`). -/
lemma brApp_spec {s : Fin M} {β : Branch} (hβ : β ∈ G.br s) (x : ℕ) (hx : 1 ≤ x)
    (hxs : G.cls x = s) :
    (β.d : ℤ) * (brApp β x : ℤ) = β.A * x + β.b ∧ 1 ≤ brApp β x := by
  subst hxs
  obtain ⟨hd1, hdM⟩ := G.F2 _ _ hβ
  have hF3 := G.F3 _ _ hβ
  have hF4 := G.F4 _ _ hβ x hx rfl
  have hdvd : (β.d : ℤ) ∣ (β.A : ℤ) * x + β.b := by
    have hx' : (x : ℤ) = ((x % M : ℕ) : ℤ) + (M : ℤ) * ((x / M : ℕ) : ℤ) := by
      have := Nat.mod_add_div x M
      exact_mod_cast this.symm
    have e : (β.A : ℤ) * x + β.b =
        ((β.A : ℤ) * (((G.cls x : Fin M) : ℕ) : ℤ) + β.b) +
          (M : ℤ) * ((β.A : ℤ) * ((x / M : ℕ) : ℤ)) := by
      rw [hx']; simp only [cls]; ring
    rw [e]
    exact dvd_add hF3 (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hdM) _)
  obtain ⟨e, he⟩ := hdvd
  have hd0 : (β.d : ℤ) ≠ 0 := by exact_mod_cast (show β.d ≠ 0 by omega)
  have hstep : brApp β x = e.toNat := by
    simp only [brApp, he, Int.mul_ediv_cancel_left _ hd0]
  have he1 : 1 ≤ e := by
    rw [he] at hF4
    have : (β.d : ℤ) * 1 ≤ (β.d : ℤ) * e := by simpa using hF4
    exact le_of_mul_le_mul_left this (by exact_mod_cast (show 0 < β.d by omega))
  have hcast : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg (by omega)
  refine ⟨?_, ?_⟩
  · rw [hstep, hcast, he]
  · rw [hstep]; omega

/-- [`F7.U0`] One step follows a labelled edge (the version of `FMap.edge_of_step`). -/
lemma edge_of_next {x : ℕ} {β : Branch} (hx : G.Active x) (hβ : β ∈ G.br (G.cls x))
    (ht : G.ActiveClass (G.cls (brApp β x))) : G.Edge (G.cls x) β (G.cls (brApp β x)) := by
  obtain ⟨hx1, -⟩ := hx
  refine ⟨hβ, ht, ?_⟩
  obtain ⟨hsx, -⟩ := G.brApp_spec hβ x hx1 rfl
  obtain ⟨hd1, hdM⟩ := G.F2 _ _ hβ
  obtain ⟨c, hc⟩ := G.F3 _ _ hβ
  obtain ⟨m, hm⟩ := hdM
  have hd0 : (β.d : ℤ) ≠ 0 := by exact_mod_cast (show β.d ≠ 0 by omega)
  have hMd : M / β.d = m := by rw [hm]; exact Nat.mul_div_cancel_left m (by omega)
  rw [hc, Int.mul_ediv_cancel_left _ hd0, hMd]
  have hxdec : (x : ℤ) = (((G.cls x : Fin M) : ℕ) : ℤ) + (M : ℤ) * ((x / M : ℕ) : ℤ) := by
    have := Nat.mod_add_div x M
    simp only [cls]
    exact_mod_cast this.symm
  have hm' : (M : ℤ) = β.d * m := by exact_mod_cast hm
  have hgx : (brApp β x : ℤ) = c + (β.A : ℤ) * m * ((x / M : ℕ) : ℤ) := by
    apply Int.eq_of_mul_eq_mul_left hd0
    rw [hsx, hxdec]
    linear_combination hc + (β.A : ℤ) * ((x / M : ℕ) : ℤ) * hm'
  have h1 : ((((G.cls (brApp β x)) : Fin M) : ℕ) : ℤ) ≡ (brApp β x : ℤ) [ZMOD (m : ℤ)] := by
    have h2 : ((((G.cls (brApp β x)) : Fin M) : ℕ) : ℤ) ≡ (brApp β x : ℤ) [ZMOD (M : ℤ)] := by
      simp only [cls]; rw [Int.natCast_mod]; exact Int.mod_modEq _ _
    rw [hm'] at h2
    exact Int.ModEq.of_mul_left _ h2
  refine h1.trans ?_
  rw [hgx]
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-((β.A : ℤ) * ((x / M : ℕ) : ℤ)), by ring⟩

end NDMap

end Collatz.Buchi.R3.F7
