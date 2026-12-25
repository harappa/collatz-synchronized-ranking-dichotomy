import CollatzProof.Buchi.R3.F7.U0

/-!
# Module `F7.U1` of `R3/F7`

Proofs of the lemmas of module `F7.U1`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

namespace NDMap

variable (G : NDMap M)

/-! ## `F7.U1` From a rank function to bounded excursions (the core, independent of the shape of the map) -/

/-- [`F7.U1`] On a path along a general one-step relation `R`, if `Φ` strictly decreases outside `F` and the values of one step from `F` are at most `BF`, then
`Φ (x j) ≤ Φ (x 0) + BF`. The common core of `F7.ab_gen_stmt` (`R n y := n ∈ D ∧ y = g n`) and the (a) ⇒ (b) part of the written proof (`R := G.Next`). -/
lemma rank_path_bound (R : ℕ → ℕ → Prop) (Φ : ℕ → ℕ) (F : Finset ℕ) (BF : ℕ)
    (hF : ∀ f ∈ F, ∀ y, R f y → Φ y ≤ BF) (hdesc : ∀ n y, n ∉ F → R n y → Φ y < Φ n)
    (x : ℕ → ℕ) (j : ℕ) (hx : ∀ i < j, R (x i) (x (i + 1))) : Φ (x j) ≤ Φ (x 0) + BF := by
  have key : ∀ i, i ≤ j → Φ (x i) ≤ Φ (x 0) + BF := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have hR := hx i (by omega)
      by_cases hFi : x i ∈ F
      · have := hF _ hFi _ hR
        omega
      · have := hdesc _ _ hFi hR
        have := ih (by omega)
        omega
  exact key j le_rfl

/-- [`F7.U1`] (a) ⇒ (b) for every `NDMap` (no hypothesis on neutral cycles or the gcd). -/
lemma condA_to_condB : G.CondA → G.CondB := by
  rintro ⟨k, hk, Φ, ⟨σ, hσ, A, hA⟩, hfib, F, hdesc⟩
  set Bv : ℕ := F.sup (fun f => (G.br (G.cls f)).sup (fun β => Φ (brApp β f))) with hBv
  have hF : ∀ f ∈ F, ∀ y, G.Next f y → Φ y ≤ Bv := by
    rintro f hf y ⟨-, β, hβ, rfl⟩
    have h1 : Φ (brApp β f) ≤ (G.br (G.cls f)).sup (fun β => Φ (brApp β f)) :=
      Finset.le_sup (f := fun β => Φ (brApp β f)) hβ
    have h2 : (G.br (G.cls f)).sup (fun β => Φ (brApp β f)) ≤ Bv :=
      Finset.le_sup (f := fun f => (G.br (G.cls f)).sup (fun β => Φ (brApp β f))) hf
    omega
  refine ⟨k ^ Fintype.card σ * k * k ^ Fintype.card σ * k +
    (k ^ Fintype.card σ * k * k ^ Fintype.card σ +
      k ^ Fintype.card σ * k * Bv + k ^ Fintype.card σ), ?_⟩
  rintro n j x hn ⟨hx0, hpath⟩
  have h3 : Φ (x j) ≤ Φ n + Bv := by
    have := rank_path_bound G.Next Φ F Bv hF hdesc x j hpath
    rw [hx0] at this
    exact this
  have h1 := lt_phi hk hA hfib (x j)
  have h2 := phi_lt hk hA n
  clear_value Bv
  generalize k ^ Fintype.card σ = S at h1 h2 ⊢
  generalize Φ (x j) = P at h1 h3
  generalize x j = y at h1 ⊢
  have h4 : P ≤ S * (k * n + 1) + Bv := by omega
  have h5 : y < S * (k * (S * (k * n + 1) + Bv) + 1) :=
    lt_of_lt_of_le h1 (Nat.mul_le_mul_left S (Nat.add_le_add_right (Nat.mul_le_mul_left k h4) 1))
  have e : S * (k * (S * (k * n + 1) + Bv) + 1) =
      S * k * S * k * n + (S * k * S + S * k * Bv + S) := by
    ring
  rw [e] at h5
  have h6 : S * k * S * k * n ≤ (S * k * S * k + (S * k * S + S * k * Bv + S)) * n :=
    Nat.mul_le_mul_right n (Nat.le_add_right _ _)
  have h7 : S * k * S + S * k * Bv + S ≤ S * k * S * k + (S * k * S + S * k * Bv + S) :=
    Nat.le_add_left _ _
  omega

end NDMap

end Collatz.Buchi.R3.F7
