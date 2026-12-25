/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_BORD`. Proves
three lemmas: irreflexivity, transitivity and well-foundedness of the band order, and the upper bound on the height
(without `sorry`). Written proof: the corresponding part of the proof of proposition `LevL.band_stmt` (independent of the data).
The rank lemmas use only the declarations of the module `U_RANK`. The auxiliary lemmas are in the namespace `UBORD`.
The rank function is $\rho = \omega\cdot\mathrm{bd} + h$.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UBORD

theorem bitLen_mono {a b : ℕ} (h : a ≤ b) : R3.H2.bitLen a ≤ R3.H2.bitLen b :=
  Nat.le_length_digits_le 2 a b h

theorem toNat_lt_of_lt {a b : ℕ∞} (h : a < b) (hb : b ≠ ⊤) : a.toNat < b.toNat := by
  lift b to ℕ using hb
  lift a to ℕ using (ne_top_of_lt h)
  simpa using h

theorem toNat_lt_of_lt_coe {a : ℕ∞} {n : ℕ} (h : a < (n : ℕ∞)) : a.toNat < n := by
  lift a to ℕ using (ne_top_of_lt h)
  simpa using h

/-- The height $h$ within a band. -/
noncomputable def hgt (D : BandData) (x : ℕ) : ℕ :=
  if D.isE (x % D.M) = true then (D.tau x).toNat else D.W x + R3.H2.bitLen (D.W x) + D.K

theorem hgt_lt (D : BandData) {y x : ℕ} (_hb : D.bd (y % D.M) = D.bd (x % D.M))
    (h : (D.isE (y % D.M) = true ∧ D.isE (x % D.M) = true ∧ D.tau y < D.tau x ∧ D.tau x ≠ ⊤) ∨
        (D.isE (y % D.M) = true ∧ D.isE (x % D.M) = false ∧
          D.tau y < ((R3.H2.bitLen (D.W x) + D.K : ℕ) : ℕ∞)) ∨
        (D.isE (y % D.M) = false ∧ D.isE (x % D.M) = false ∧ D.W y < D.W x)) :
    hgt D y < hgt D x := by
  rcases h with ⟨hy, hx, hlt, htop⟩ | ⟨hy, hx, hlt⟩ | ⟨hy, hx, hlt⟩
  · simp only [hgt, hy, hx, ite_true]
    exact toNat_lt_of_lt hlt htop
  · simp only [hgt, hy, hx, ite_true]
    have := toNat_lt_of_lt_coe hlt
    simp only [Bool.false_eq_true, ite_false]
    omega
  · simp only [hgt, hy, hx, Bool.false_eq_true, ite_false]
    have := bitLen_mono hlt.le
    omega

theorem omega_mul_add_nat_lt {a b : ℕ} (n : ℕ) (h : a < b) :
    Ordinal.omega0 * (a : Ordinal.{0}) + (n : Ordinal.{0}) < Ordinal.omega0 * (b : Ordinal.{0}) := by
  calc Ordinal.omega0 * (a : Ordinal.{0}) + (n : Ordinal.{0})
      < Ordinal.omega0 * (a : Ordinal.{0}) + Ordinal.omega0 :=
        (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 n)
    _ = Ordinal.omega0 * ((a + 1 : ℕ) : Ordinal.{0}) := by push_cast; rw [mul_add, mul_one]
    _ ≤ Ordinal.omega0 * (b : Ordinal.{0}) := by
        gcongr
        exact_mod_cast h

/-- The rank function $\rho = \omega\cdot\mathrm{bd} + h$. -/
noncomputable def rho (D : BandData) (x : ℕ) : Ordinal.{0} :=
  Ordinal.omega0 * (D.bd (x % D.M) : Ordinal.{0}) + (hgt D x : Ordinal.{0})

theorem rho_lt (D : BandData) {y x : ℕ} (h : D.rel y x) : rho D y < rho D x := by
  rcases h with hb | ⟨hb, h⟩
  · exact lt_of_lt_of_le (omega_mul_add_nat_lt _ hb) le_self_add
  · unfold rho
    rw [hb]
    exact (add_lt_add_iff_left _).2 (by exact_mod_cast hgt_lt D hb h)

end UBORD

open UBORD

theorem BandData.rel_irrefl (D : BandData) (x : ℕ) : ¬ D.rel x x := by
  intro h
  exact lt_irrefl _ (rho_lt D h)

theorem BandData.rel_trans (D : BandData) (x y z : ℕ) (h₁ : D.rel x y) (h₂ : D.rel y z) : D.rel x z := by
  unfold BandData.rel at h₁ h₂ ⊢
  rcases h₁ with h₁ | ⟨hb₁, h₁⟩
  · left
    rcases h₂ with h₂ | ⟨hb₂, _⟩ <;> omega
  rcases h₂ with h₂ | ⟨hb₂, h₂⟩
  · left; omega
  right
  refine ⟨hb₁.trans hb₂, ?_⟩
  rcases h₁ with ⟨hx, hy, l₁, t₁⟩ | ⟨hx, hy, l₁⟩ | ⟨hx, hy, l₁⟩ <;>
    rcases h₂ with ⟨hy', hz, l₂, t₂⟩ | ⟨hy', hz, l₂⟩ | ⟨hy', hz, l₂⟩ <;>
    simp_all
  · exact l₁.trans l₂
  · exact l₁.trans l₂
  · exact lt_of_lt_of_le l₁ (by exact_mod_cast Nat.add_le_add_right (bitLen_mono l₂.le) _)
  · exact l₁.trans l₂

theorem BandData.rel_wf (D : BandData) (e : ℕ) (hbd : ∀ x, D.bd (x % D.M) ≤ e) :
    ∃ hwf : WellFounded D.rel, ht D.rel hwf ≤ Ordinal.omega0 * ((1 + e : ℕ) : Ordinal.{0}) := by
  have hwf : WellFounded D.rel := wf_of_strictMono D.rel (rho D) (fun _ _ h => rho_lt D h)
  refine ⟨hwf, ht_le_of_rk_lt D.rel hwf _ fun x => ?_⟩
  refine lt_of_le_of_lt (rk_le_of_strictMono D.rel hwf (rho D) (fun _ _ h => rho_lt D h) x) ?_
  exact omega_mul_add_nat_lt _ (by have := hbd x; omega)

end Collatz.Buchi.R3.LevL
