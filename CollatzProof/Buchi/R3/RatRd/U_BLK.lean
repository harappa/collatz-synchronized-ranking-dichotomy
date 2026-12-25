/-
# The module `U_BLK` of the theorem on rational readers

The proofs of the blocks and of case A of the core lemma.

-/
import CollatzProof.Buchi.R3.RatRd.Statements
import CollatzProof.Buchi.R3.RatRd.U_RUN
import CollatzProof.Buchi.R3.RatRd.U_CYC

set_option autoImplicit false

namespace Collatz.Buchi.R3.RatRd

open Collatz.Buchi (T)

universe u v

-- ===== Blk =====

theorem RatReader.exists_free_block {σ : Type v} {Q : Type u} {D : RatReader σ Q} {d : σ}
    {s f : Q} {r N B : ℕ} (h : D.DRun d s r N f) (hN : (r + 1) * B ≤ N) :
    ∃ (k0 r1 : ℕ) (x y : Q), k0 ≤ r1 ∧ r1 ≤ r ∧ D.DRun d s r1 (k0 * B) x ∧ D.DRun d x 0 B y ∧
      D.DRun d y (r - r1) (N - (k0 + 1) * B) f := by
  induction r using Nat.strong_induction_on generalizing s N with
  | _ r ih =>
  have hBN : B ≤ N := le_trans (Nat.le_mul_of_pos_left B (Nat.succ_pos r)) hN
  rw [show N = B + (N - B) by omega] at h
  obtain ⟨x₁, t, hx₁, h1, h2⟩ := RatReader.drun_cut2 h
  rcases Nat.eq_zero_or_pos x₁ with h0 | h0
  · subst h0
    refine ⟨0, 0, s, t, le_rfl, Nat.zero_le _, ?_, h1, ?_⟩
    · unfold RatReader.DRun; simpa using RatReader.Run.refl (D := D) s
    · simpa using h2
  · have hN' : (r - x₁ + 1) * B ≤ N - B := by
      have : (r - x₁ + 1 + 1) * B ≤ (r + 1) * B := Nat.mul_le_mul_right B (by omega)
      have e : (r - x₁ + 1 + 1) * B = (r - x₁ + 1) * B + B := by ring
      omega
    obtain ⟨k0, r1, x, y, hk, hr, hpre, hblk, hpost⟩ := ih (r - x₁) (by omega) h2 hN'
    refine ⟨k0 + 1, x₁ + r1, x, y, by omega, by omega, ?_, hblk, ?_⟩
    · have := RatReader.drun_append h1 hpre
      rwa [show B + k0 * B = (k0 + 1) * B by ring] at this
    · have e : (k0 + 1 + 1) * B = B + (k0 + 1) * B := by ring
      rw [show r - (x₁ + r1) = r - x₁ - r1 by omega, e, Nat.sub_add_eq]
      exact hpost

theorem RatReader.free_blocks {σ : Type v} {Q : Type u} [Fintype Q] {D : RatReader σ Q} {d : σ}
    {y f : Q} {r N m : ℕ} (h : D.DRun d y r N f) (hN : (r + m) * Fintype.card Q ≤ N) :
    ∃ ℓ : ℕ → ℕ, (∀ j < m, 1 ≤ ℓ j ∧ ℓ j ≤ Fintype.card Q) ∧
      ∀ c : ℕ → Bool, (∑ j ∈ Finset.range m, if c j then ℓ j else 0) ≤ N ∧
        D.DRun d y r (N - ∑ j ∈ Finset.range m, if c j then ℓ j else 0) f := by
  set q := Fintype.card Q with hq
  induction m generalizing y r N with
  | zero => exact ⟨fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero _), fun c => by simpa using h⟩
  | succ m ih =>
    have h1 : (r + 1) * q ≤ N := le_trans (Nat.mul_le_mul_right q (by omega)) hN
    obtain ⟨k0, r1, x, y', hk, hr, hpre, hblk, hpost⟩ := RatReader.exists_free_block h h1
    obtain ⟨ℓ₀, hℓ1, hℓq, -, hrem, -⟩ := RatReader.cycle_out hblk le_rfl
    have hN' : (r - r1 + m) * q ≤ N - (k0 + 1) * q := by
      have : (r - r1 + m + (k0 + 1)) * q ≤ (r + (m + 1)) * q := Nat.mul_le_mul_right q (by omega)
      have e : (r - r1 + m + (k0 + 1)) * q = (r - r1 + m) * q + (k0 + 1) * q := by ring
      omega
    obtain ⟨ℓ', hℓ', hrun⟩ := ih hpost hN'
    refine ⟨fun j => if j = 0 then ℓ₀ else ℓ' (j - 1), ?_, ?_⟩
    · intro j hj
      rcases j with _ | j
      · simpa using ⟨hℓ1, hℓq⟩
      · simpa using hℓ' j (by omega)
    · intro c
      have hsum : (∑ j ∈ Finset.range (m + 1), if c j then (if j = 0 then ℓ₀ else ℓ' (j - 1)) else 0)
          = (∑ j ∈ Finset.range m, if c (j + 1) then ℓ' j else 0) + (if c 0 then ℓ₀ else 0) := by
        rw [Finset.sum_range_succ']
        simp
      rw [hsum]
      obtain ⟨hS, hR⟩ := hrun (fun j => c (j + 1))
      set S' := ∑ j ∈ Finset.range m, if c (j + 1) then ℓ' j else 0 with hS'
      have hblk' : D.DRun d x 0 (q - (if c 0 then ℓ₀ else 0)) y' := by
        by_cases hc : c 0 = true
        · simpa [hc] using hrem
        · simpa [hc] using hblk
      have hb : (if c 0 then ℓ₀ else 0) ≤ q := by split_ifs <;> omega
      have e : (k0 + 1) * q = k0 * q + q := by ring
      have hkq : (k0 + 1) * q ≤ N := le_trans (Nat.mul_le_mul_right q (by omega : k0 + 1 ≤ r + 1)) h1
      have hrun' := RatReader.drun_append (RatReader.drun_append hpre hblk') hR
      refine ⟨by omega, ?_⟩
      rwa [show r1 + 0 + (r - r1) = r by omega,
        show k0 * q + (q - (if c 0 then ℓ₀ else 0)) + (N - (k0 + 1) * q - S') =
          N - (S' + if c 0 then ℓ₀ else 0) by omega] at hrun'

theorem RatReader.reduce_step {σ : Type v} {Q : Type u} [Fintype Q] {D : RatReader σ Q} {d : σ}
    {y f : Q} {r N d0 : ℕ} (h : D.DRun d y r N f) (hd0 : 1 ≤ d0) (hd0q : d0 ≤ Fintype.card Q)
    (hN : (r + d0) * Fintype.card Q ≤ N) :
    ∃ Δ : ℕ, 1 ≤ Δ ∧ Δ ≤ Fintype.card Q * d0 ∧ d0 ∣ Δ ∧ Δ ≤ N ∧ D.DRun d y r (N - Δ) f := by
  set q := Fintype.card Q with hq
  obtain ⟨ℓ, hℓ, hrun⟩ := RatReader.free_blocks h hN
  set Λ : ℕ → ℕ := fun i => ∑ j ∈ Finset.range i, ℓ j with hΛ
  have hcard : Fintype.card (Fin d0) < Fintype.card (Fin (d0 + 1)) := by simp
  obtain ⟨i, i', hii', heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (d0 + 1) => (⟨Λ k % d0, Nat.mod_lt _ (by omega)⟩ : Fin d0)) hcard
  have heq' : Λ i % d0 = Λ i' % d0 := by simpa using congrArg Fin.val heq
  -- Let a be the smaller and b the larger
  have key : ∀ a b : ℕ, a < b → b ≤ d0 → Λ a % d0 = Λ b % d0 →
      ∃ Δ : ℕ, 1 ≤ Δ ∧ Δ ≤ q * d0 ∧ d0 ∣ Δ ∧ Δ ≤ N ∧ D.DRun d y r (N - Δ) f := by
    intro a b hab hb hab'
    let c : ℕ → Bool := fun j => decide (a ≤ j ∧ j < b)
    obtain ⟨hle, hR⟩ := hrun c
    have hsumc : (∑ j ∈ Finset.range d0, if c j then ℓ j else 0) = ∑ j ∈ Finset.Ico a b, ℓ j := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, c, decide_eq_true_eq]
      omega
    have hsplit : Λ a + ∑ j ∈ Finset.Ico a b, ℓ j = Λ b := Finset.sum_range_add_sum_Ico ℓ hab.le
    have hlow : b - a ≤ ∑ j ∈ Finset.Ico a b, ℓ j := by
      have : ∑ j ∈ Finset.Ico a b, (1 : ℕ) ≤ ∑ j ∈ Finset.Ico a b, ℓ j :=
        Finset.sum_le_sum fun j hj => (hℓ j (by simp at hj; omega)).1
      simpa using this
    have hup : ∑ j ∈ Finset.Ico a b, ℓ j ≤ (b - a) * q := by
      have : ∑ j ∈ Finset.Ico a b, ℓ j ≤ ∑ j ∈ Finset.Ico a b, q :=
        Finset.sum_le_sum fun j hj => (hℓ j (by simp at hj; omega)).2
      simpa using this
    refine ⟨∑ j ∈ Finset.Ico a b, ℓ j, by omega, ?_, ?_, by rw [← hsumc]; exact hle, by rw [← hsumc]; exact hR⟩
    · have : (b - a) * q ≤ d0 * q := Nat.mul_le_mul_right q (by omega)
      rw [Nat.mul_comm q d0]; omega
    · have := Nat.sub_mod_eq_zero_of_mod_eq hab'.symm
      rw [← hsplit, Nat.add_sub_cancel_left] at this
      exact Nat.dvd_of_mod_eq_zero this
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hii') with hlt | hlt
  · exact key i i' hlt (by omega) heq'
  · exact key i' i hlt (by omega) heq'.symm

-- ===== CaseA =====

theorem UCASEA.dvd_lcmUpTo {q i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ q) : i ∣ lcmUpTo q := by
  unfold lcmUpTo
  exact Finset.dvd_lcm (s := Finset.Icc 1 q) (f := id) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

theorem RatReader.caseA {σ : Type v} {Q : Type u} [Fintype Q] {D : RatReader σ Q} {d : σ}
    {s f : Q} {r a e : ℕ} (h : D.DRun d s r (a + e) f) (hr : r < Fintype.card Q)
    (ha : 2 * Fintype.card Q ^ 2 ≤ a + 1) (hL : lcmUpTo (Fintype.card Q) ∣ e) :
    D.DRun d s r a f := by
  set q := Fintype.card Q with hq
  have hq1 : 1 ≤ q := by omega
  have hqq : q ^ 2 = q * q := sq q
  have hq2 : 1 ≤ q * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hqa : q * q ≤ a := by omega
  have hrq : (r + 1) * q ≤ a + e := by
    have : (r + 1) * q ≤ q * q := Nat.mul_le_mul_right q (by omega : r + 1 ≤ q)
    omega
  obtain ⟨k0, r1, x, y, hk, hr1, hpre, hblk, hpost⟩ := RatReader.exists_free_block (B := q) h hrq
  obtain ⟨d0, hd01, hd0q, -, -, hpump⟩ := RatReader.cycle_out hblk le_rfl
  obtain ⟨E, hE⟩ : d0 ∣ e := (UCASEA.dvd_lcmUpTo hd01 hd0q).trans hL
  have hkq : (k0 + 1) * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
  set A := a - (k0 + 1) * q with hA
  -- Shrink the second tape of the latter part to at most `A`, preserving the residue modulo `d0`
  have hred : ∀ N₂ : ℕ, N₂ % d0 = A % d0 → D.DRun d y (r - r1) N₂ f →
      ∃ N₂' : ℕ, N₂' ≤ A ∧ N₂' % d0 = A % d0 ∧ D.DRun d y (r - r1) N₂' f := by
    intro N₂
    induction N₂ using Nat.strong_induction_on with
    | _ N₂ ih =>
    intro hmod hrun
    by_cases hle : N₂ ≤ A
    · exact ⟨N₂, hle, hmod, hrun⟩
    · have hcond : (r - r1 + d0) * q ≤ N₂ := by
        have h1 : (r - r1 + d0) * q ≤ (2 * q - 1 - k0) * q := Nat.mul_le_mul_right q (by omega)
        have h2 : (2 * q - 1 - k0) * q + (k0 + 1) * q = 2 * (q * q) := by
          rw [← Nat.add_mul, show 2 * q - 1 - k0 + (k0 + 1) = 2 * q by omega]; ring
        omega
      obtain ⟨Δ, hΔ1, -, ⟨t, ht⟩, hΔN, hrun'⟩ := RatReader.reduce_step hrun hd01 hd0q hcond
      refine ih (N₂ - Δ) (by omega) ?_ hrun'
      have hm : (N₂ - Δ) % d0 = N₂ % d0 := by
        conv_rhs => rw [show N₂ = (N₂ - Δ) + d0 * t by omega]
        rw [Nat.add_mul_mod_self_left]
      rw [hm]; exact hmod
  have hstart : (a + e - (k0 + 1) * q) % d0 = A % d0 := by
    rw [show a + e - (k0 + 1) * q = A + d0 * E by omega, Nat.add_mul_mod_self_left]
  obtain ⟨N₂', hle, hmod, hrun⟩ := hred _ hstart hpost
  have hdvd : d0 ∣ A - N₂' := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
  obtain ⟨j, hj⟩ := hdvd
  have hmid := hpump j
  have hall := RatReader.drun_append (RatReader.drun_append hpre hmid) hrun
  have ex : r1 + 0 + (r - r1) = r := by omega
  have ey : k0 * q + (q + j * d0) + N₂' = a := by
    have e1 : (k0 + 1) * q = k0 * q + q := by ring
    have e2 : j * d0 = d0 * j := Nat.mul_comm j d0
    omega
  rwa [ex, ey] at hall

end Collatz.Buchi.R3.RatRd
