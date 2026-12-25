import CollatzProof.Buchi.R3.F7.U5

/-!
# Module `F7.U6` of `R3/F7`

Proofs of the lemmas of module `F7.U6`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

namespace NDMap

variable (G : NDMap M)

/-! ## `F7.U6` (c) ⇒ (a″), `F7.U7` synchronous ranks -/

/-- [`F7.U6`] The core of `F7.ca_gen` (without the gcd): with neither expanding nor neutral cycles, (a″). -/
lemma condC_to_condA'' (hn : G.NoNeutral) : G.CondC → G.CondA'' := by
  classical
  intro hc
  obtain ⟨a, ha, hpot⟩ := G.potential hc hn
  have hmem : ∀ s, ∀ β ∈ G.br s, β ∈ G.allBr := fun s β h => by
    unfold allBr
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, h⟩
  set R : ℕ := ∑ β ∈ G.allBr, (β.A + β.b.natAbs) + 1 with hR
  set Bnd : ℕ := (∑ t, a t) * (∑ β ∈ G.allBr, β.b.natAbs) with hBnd
  set aa : Fin M → ℕ := fun s => if G.ActiveClass s then R * a s else 1 with haa
  set cc : Fin M → ℕ := fun s => if G.ActiveClass s then R else 0 with hcc
  have hR1 : 1 ≤ R := by omega
  have haa1 : ∀ s, 1 ≤ aa s := by
    intro s; simp only [haa]; split_ifs
    · have := ha s; nlinarith
    · exact le_rfl
  have hRs : ∀ s, ∀ β ∈ G.br s, β.A + β.b.natAbs ≤ R := by
    intro s β hβ
    have := Finset.single_le_sum (f := fun β : Branch => β.A + β.b.natAbs)
      (fun _ _ => Nat.zero_le _) (hmem s β hβ)
    omega
  have hBs : ∀ s t, ∀ β ∈ G.br s, a t * β.b.natAbs ≤ Bnd := by
    intro s t β hβ
    have h1 : a t ≤ ∑ t, a t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have h2 : β.b.natAbs ≤ ∑ β ∈ G.allBr, β.b.natAbs :=
      Finset.single_le_sum (f := fun β : Branch => β.b.natAbs)
        (fun _ _ => Nat.zero_le _) (hmem s β hβ)
    exact Nat.mul_le_mul h1 h2
  refine ⟨aa, cc, ?_, Finset.range (Bnd + 1), ?_⟩
  · intro v
    apply (Set.finite_le_nat v).subset
    intro n hn
    simp only [Set.mem_preimage, Set.mem_singleton_iff, classAffine] at hn
    show n ≤ v
    have := haa1 (G.cls n)
    rw [← hn]
    nlinarith
  · intro n y hnF hnext
    have hnB : Bnd < n := by
      simp only [Finset.mem_range, not_lt] at hnF; omega
    obtain ⟨⟨hn1, hna⟩, β, hβ, rfl⟩ := hnext
    obtain ⟨hsx, -⟩ := G.brApp_spec hβ n hn1 rfl
    have hd1 := (G.F2 _ _ hβ).1
    have hdpos : (0 : ℤ) < β.d := by exact_mod_cast (show 0 < β.d by omega)
    have hRn := hRs _ _ hβ
    have haas : aa (G.cls n) = R * a (G.cls n) := by simp only [haa]; rw [ite_eq_left hna]
    have hccs : cc (G.cls n) = R := by simp only [hcc]; rw [ite_eq_left hna]
    simp only [classAffine]
    rw [haas, hccs]
    by_cases ht : G.ActiveClass (G.cls (brApp β n))
    · -- the image is in an active class
      have he := G.edge_of_next ⟨hn1, hna⟩ hβ ht
      have hp := hpot _ β _ he
      set t := G.cls (brApp β n)
      have haat : aa t = R * a t := by simp only [haa]; rw [ite_eq_left ht]
      have hcct : cc t = R := by simp only [hcc]; rw [ite_eq_left ht]
      rw [haat, hcct]
      have hB := hBs (G.cls n) t β hβ
      have key : a t * brApp β n < a (G.cls n) * n := by
        have hp' : ((β.A * a t : ℕ) : ℤ) + 1 ≤ ((β.d * a (G.cls n) : ℕ) : ℤ) := by
          exact_mod_cast hp
        have hB' : ((a t * β.b.natAbs : ℕ) : ℤ) < (n : ℤ) := by
          exact_mod_cast (lt_of_le_of_lt hB hnB)
        push_cast at hp' hB'
        have : (β.d : ℤ) * ((a t : ℤ) * (brApp β n : ℤ)) < (β.d : ℤ) * ((a (G.cls n) : ℤ) * n) := by
          have e : (β.d : ℤ) * ((a t : ℤ) * (brApp β n : ℤ)) = (a t : ℤ) * ((β.A : ℤ) * n + β.b) := by
            rw [← hsx]; ring
          rw [e]
          have hat : (0 : ℤ) ≤ a t := Int.natCast_nonneg _
          have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg _
          have h5 : (a t : ℤ) * (β.b : ℤ) < n := by
            have : (a t : ℤ) * (β.b : ℤ) ≤ (a t : ℤ) * |β.b| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hat
            linarith
          nlinarith
        have := lt_of_mul_lt_mul_left this hdpos.le
        exact_mod_cast this
      have : R * a t * brApp β n < R * a (G.cls n) * n := by
        rw [mul_assoc, mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left key (by omega)
      omega
    · -- the image is in a halting class
      have haat : aa (G.cls (brApp β n)) = 1 := by simp only [haa]; rw [ite_eq_right ht]
      have hcct : cc (G.cls (brApp β n)) = 0 := by simp only [hcc]; rw [ite_eq_right ht]
      rw [haat, hcct]
      have h1 : (brApp β n : ℤ) ≤ ((β.A + β.b.natAbs : ℕ) : ℤ) * n := by
        push_cast
        have hb : (β.b : ℤ) ≤ |β.b| := le_abs_self _
        have : (brApp β n : ℤ) ≤ (β.d : ℤ) * (brApp β n : ℤ) := by
          have : (1 : ℤ) ≤ β.d := by exact_mod_cast hd1
          nlinarith
        have hn1' : (1 : ℤ) ≤ n := by exact_mod_cast hn1
        nlinarith [mul_nonneg (abs_nonneg β.b) (sub_nonneg.mpr hn1')]
      have h2 : brApp β n ≤ (β.A + β.b.natAbs) * n := by exact_mod_cast h1
      have h3 : (β.A + β.b.natAbs) * n ≤ R * a (G.cls n) * n := by
        apply Nat.mul_le_mul_right
        have := ha (G.cls n)
        nlinarith
      omega


end NDMap

end Collatz.Buchi.R3.F7
