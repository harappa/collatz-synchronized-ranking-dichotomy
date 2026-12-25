/-
# The module `U_CYC` of the theorem on rational readers

The proofs on cycles of readers.

-/
import CollatzProof.Buchi.R3.RatRd.Statements
import CollatzProof.Buchi.R3.RatRd.U_RUN

set_option autoImplicit false

namespace Collatz.Buchi.R3.RatRd

open Collatz.Buchi (T)

universe u v

-- ===== Cyc =====

namespace UCYC

theorem drun_refl {σ : Type v} {Q : Type u} {D : RatReader σ Q} {d : σ} (s : Q) :
    D.DRun d s 0 0 s := RatReader.Run.refl s

/-- Turns a path reading only the second tape into a sequence of states, one letter at a time. -/
theorem chain_out {σ : Type v} {Q : Type u} {D : RatReader σ Q} {d : σ} :
    ∀ (g : ℕ) {x y : Q}, D.DRun d x 0 g y →
      ∃ z : ℕ → Q, z 0 = x ∧ (∀ i < g, D.DRun d (z i) 0 1 (z (i + 1))) ∧ D.DRun d (z g) 0 0 y := by
  intro g
  induction g with
  | zero => intro x y h; exact ⟨fun _ => x, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), h⟩
  | succ g ih =>
    intro x y h
    rw [show g + 1 = 1 + g by omega] at h
    obtain ⟨x₁, t, hx₁, h1, h2⟩ := RatReader.drun_cut2 h
    have hx0 : x₁ = 0 := by omega
    subst hx0
    obtain ⟨z, hz0, hzs, hzg⟩ := ih h2
    refine ⟨fun i => if i = 0 then x else z (i - 1), by simp, ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · simpa [hz0] using h1
      · simpa using hzs i (by omega)
    · simpa using hzg

/-- The path of an interval of the sequence. -/
theorem chain_seg {σ : Type v} {Q : Type u} {D : RatReader σ Q} {d : σ} {g : ℕ} {z : ℕ → Q}
    (hz : ∀ i < g, D.DRun d (z i) 0 1 (z (i + 1))) :
    ∀ i j : ℕ, i ≤ j → j ≤ g → D.DRun d (z i) 0 (j - i) (z j) := by
  intro i j hij hjg
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact drun_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [← h, Nat.sub_self]; exact drun_refl _
    · have h1 := ih (by omega) (by omega)
      have h2 := hz j (by omega)
      have := RatReader.drun_append h1 h2
      rwa [show j - i + 1 = j + 1 - i by omega] at this

/-- A cycle traversed `k` times. -/
theorem loop_pow {σ : Type v} {Q : Type u} {D : RatReader σ Q} {d : σ} {s : Q} {ℓ : ℕ}
    (h : D.DRun d s 0 ℓ s) : ∀ k : ℕ, D.DRun d s 0 (k * ℓ) s := by
  intro k
  induction k with
  | zero => simpa using drun_refl (D := D) (d := d) s
  | succ k ih =>
    have := RatReader.drun_append ih h
    rwa [show k * ℓ + ℓ = (k + 1) * ℓ by ring] at this

end UCYC

theorem RatReader.cycle_out {σ : Type v} {Q : Type u} [Fintype Q] {D : RatReader σ Q} {d : σ}
    {x y : Q} {g : ℕ} (h : D.DRun d x 0 g y) (hg : Fintype.card Q ≤ g) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ Fintype.card Q ∧ ℓ ≤ g ∧ D.DRun d x 0 (g - ℓ) y ∧
      ∀ k : ℕ, D.DRun d x 0 (g + k * ℓ) y := by
  obtain ⟨z, hz0, hzs, hzg⟩ := UCYC.chain_out g h
  set q := Fintype.card Q with hq
  have hcard : Fintype.card Q < Fintype.card (Fin (q + 1)) := by simp [hq]
  obtain ⟨i, j, hij, hzij⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (q + 1) => z k) hcard
  -- Let a be the smaller and b the larger
  have key : ∀ a b : ℕ, a < b → b ≤ q → z a = z b →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ q ∧ ℓ ≤ g ∧ D.DRun d x 0 (g - ℓ) y ∧
        ∀ k : ℕ, D.DRun d x 0 (g + k * ℓ) y := by
    intro a b hab hbq hzab
    have hpre : D.DRun d x 0 a (z a) := by
      have := UCYC.chain_seg hzs 0 a (by omega) (by omega)
      simpa [hz0] using this
    have hloop : D.DRun d (z a) 0 (b - a) (z a) := by
      have := UCYC.chain_seg hzs a b (by omega) (by omega)
      rwa [← hzab] at this
    have hpost : D.DRun d (z a) 0 (g - b) y := by
      have h1 := UCYC.chain_seg hzs b g (by omega) le_rfl
      have := RatReader.drun_append h1 hzg
      rw [← hzab] at this
      simpa using this
    refine ⟨b - a, by omega, by omega, by omega, ?_, ?_⟩
    · have := RatReader.drun_append hpre hpost
      rwa [show a + (g - b) = g - (b - a) by omega] at this
    · intro k
      have h1 := RatReader.drun_append hpre (UCYC.loop_pow hloop (k + 1))
      have h2 := RatReader.drun_append h1 hpost
      rwa [show a + (k + 1) * (b - a) + (g - b) = g + k * (b - a) by
        have : (k + 1) * (b - a) = k * (b - a) + (b - a) := by ring
        omega] at h2
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact key i j hlt (by omega) hzij
  · exact key j i hlt (by omega) hzij.symm

namespace UCYC

/-- Turns the first tape into a sequence of states, one letter at a time (also keeping the number `c` of letters read on the second tape). -/
theorem chain_in {σ : Type v} {Q : Type u} {D : RatReader σ Q} {d : σ} :
    ∀ (r : ℕ) {s f : Q} {N : ℕ}, D.DRun d s r N f →
      ∃ (z : ℕ → Q) (c : ℕ → ℕ), z 0 = s ∧ c 0 = 0 ∧
        (∀ i < r, c i ≤ c (i + 1) ∧ D.DRun d (z i) 1 (c (i + 1) - c i) (z (i + 1))) ∧
        c r ≤ N ∧ D.DRun d (z r) 0 (N - c r) f := by
  intro r
  induction r with
  | zero =>
    intro s f N h
    exact ⟨fun _ => s, fun _ => 0, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      Nat.zero_le _, by simpa using h⟩
  | succ r ih =>
    intro s f N h
    rw [show r + 1 = 1 + r by omega] at h
    obtain ⟨y₁, t, hy₁, h1, h2⟩ := RatReader.drun_cut1 h
    obtain ⟨z, c, hz0, hc0, hzs, hcr, hzr⟩ := ih h2
    refine ⟨fun i => if i = 0 then s else z (i - 1), fun i => if i = 0 then 0 else y₁ + c (i - 1),
      by simp, by simp, ?_, ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · simp only [show (0 + 1 = 0) = False by simp, ite_false]
        simp only [Nat.add_sub_cancel, hc0, add_zero, hz0, Nat.sub_zero]
        refine ⟨Nat.zero_le _, ?_⟩
        simpa using h1
      · simp only [show (i + 1 = 0) = False by simp, show (i + 1 + 1 = 0) = False by simp, ite_false,
          Nat.add_sub_cancel]
        obtain ⟨h3, h4⟩ := hzs i (by omega)
        refine ⟨by omega, ?_⟩
        rw [show y₁ + c (i + 1) - (y₁ + c i) = c (i + 1) - c i by omega]
        exact h4
    · simp only [show (r + 1 = 0) = False by simp, ite_false, Nat.add_sub_cancel]
      omega
    · simp only [show (r + 1 = 0) = False by simp, ite_false, Nat.add_sub_cancel]
      rw [show N - (y₁ + c r) = N - y₁ - c r by omega]
      exact hzr

theorem chain_in_seg {σ : Type v} {Q : Type u} {D : RatReader σ Q} {d : σ} {r : ℕ} {z : ℕ → Q}
    {c : ℕ → ℕ} (hz : ∀ i < r, c i ≤ c (i + 1) ∧ D.DRun d (z i) 1 (c (i + 1) - c i) (z (i + 1))) :
    ∀ i j : ℕ, i ≤ j → j ≤ r → c i ≤ c j ∧ D.DRun d (z i) (j - i) (c j - c i) (z j) := by
  intro i j hij hjr
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact ⟨le_rfl, by simpa using drun_refl (D := D) (d := d) (z 0)⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [← h, Nat.sub_self, Nat.sub_self]; exact ⟨le_rfl, drun_refl _⟩
    · obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
      obtain ⟨h3, h4⟩ := hz j (by omega)
      have := RatReader.drun_append h2 h4
      refine ⟨by omega, ?_⟩
      rwa [show j - i + 1 = j + 1 - i by omega, show c j - c i + (c (j + 1) - c j) = c (j + 1) - c i by omega]
        at this

theorem loop_pow2 {σ : Type v} {Q : Type u} {D : RatReader σ Q} {d : σ} {s : Q} {x y : ℕ}
    (h : D.DRun d s x y s) : ∀ k : ℕ, D.DRun d s (k * x) (k * y) s := by
  intro k
  induction k with
  | zero => simpa using drun_refl (D := D) (d := d) s
  | succ k ih =>
    have := RatReader.drun_append ih h
    rwa [show k * x + x = (k + 1) * x by ring, show k * y + y = (k + 1) * y by ring] at this

end UCYC

theorem RatReader.cycle_in {σ : Type v} {Q : Type u} [Fintype Q] {D : RatReader σ Q} {d : σ}
    {s f : Q} {r N : ℕ} (h : D.DRun d s r N f) (hr : Fintype.card Q ≤ r) :
    ∃ cu cv : ℕ, 1 ≤ cu ∧ cu ≤ Fintype.card Q ∧
      ∀ k : ℕ, D.DRun d s (r + cu * k) (N + cv * k) f := by
  obtain ⟨z, c, hz0, hc0, hzs, hcr, hzr⟩ := UCYC.chain_in r h
  set q := Fintype.card Q with hq
  have hcard : Fintype.card Q < Fintype.card (Fin (q + 1)) := by simp [hq]
  obtain ⟨i, j, hij, hzij⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (q + 1) => z k) hcard
  have key : ∀ a b : ℕ, a < b → b ≤ q → z a = z b →
      ∃ cu cv : ℕ, 1 ≤ cu ∧ cu ≤ q ∧ ∀ k : ℕ, D.DRun d s (r + cu * k) (N + cv * k) f := by
    intro a b hab hbq hzab
    obtain ⟨hca, hpre⟩ := UCYC.chain_in_seg hzs 0 a (by omega) (by omega)
    obtain ⟨hcb, hloop⟩ := UCYC.chain_in_seg hzs a b (by omega) (by omega)
    obtain ⟨hcr', hpost⟩ := UCYC.chain_in_seg hzs b r (by omega) le_rfl
    rw [hz0, hc0, Nat.sub_zero, Nat.sub_zero] at hpre
    rw [← hzab] at hloop hpost
    have hpost' := RatReader.drun_append hpost hzr
    refine ⟨b - a, c b - c a, by omega, by omega, fun k => ?_⟩
    have h1 := RatReader.drun_append hpre (UCYC.loop_pow2 hloop (k + 1))
    have h2 := RatReader.drun_append h1 hpost'
    have ex : a + (k + 1) * (b - a) + (r - b + 0) = r + (b - a) * k := by
      have : (k + 1) * (b - a) = k * (b - a) + (b - a) := by ring
      rw [this, Nat.mul_comm (b - a) k]; omega
    have ey : c a + (k + 1) * (c b - c a) + (c r - c b + (N - c r)) = N + (c b - c a) * k := by
      have : (k + 1) * (c b - c a) = k * (c b - c a) + (c b - c a) := by ring
      rw [this, Nat.mul_comm (c b - c a) k]; omega
    rwa [ex, ey] at h2
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact key i j hlt (by omega) hzij
  · exact key j i hlt (by omega) hzij.symm

theorem RatReader.cycle_gap {σ : Type v} {Q : Type u} [Fintype Q] {D : RatReader σ Q} {d : σ}
    {s f : Q} {U : List σ} {β : ℕ} (h : D.Run s U (List.replicate β d) f)
    (hβ : Fintype.card Q * (U.length + 1) ≤ β) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ Fintype.card Q ∧ ∀ k : ℕ, D.Run s U (List.replicate (β + k * ℓ) d) f := by
  set q := Fintype.card Q with hq
  suffices H : ∀ n : ℕ, ∀ (U : List σ) (s : Q) (β : ℕ), U.length = n →
      D.Run s U (List.replicate β d) f → q * (U.length + 1) ≤ β →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ q ∧ ∀ k : ℕ, D.Run s U (List.replicate (β + k * ℓ) d) f from
    H _ U s β rfl h hβ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U s β hn h hβ
  have hqβ : q ≤ β := le_trans (Nat.le_mul_of_pos_right q (Nat.succ_pos _)) hβ
  rw [show β = q + (β - q) by omega, List.replicate_add] at h
  obtain ⟨U₁, U₂, t, hU, h1, h2⟩ := RatReader.Run.cut2 h
  rcases U₁.eq_nil_or_concat with hU₁ | ⟨L, b, hU₁⟩
  · subst hU₁
    simp only [List.nil_append] at hU
    subst hU
    have h1' : D.DRun d s 0 q t := by simpa [RatReader.DRun] using h1
    obtain ⟨ℓ, hℓ1, hℓq, -, -, hℓ⟩ := RatReader.cycle_out h1' le_rfl
    refine ⟨ℓ, hℓ1, hℓq, fun k => ?_⟩
    have := RatReader.Run.append (hℓ k) h2
    rw [List.replicate_zero, List.nil_append, ← List.replicate_add] at this
    rwa [show q + k * ℓ + (β - q) = β + k * ℓ by omega] at this
  · have hlen : U₂.length < U.length := by
      rw [hU, List.length_append, hU₁]; simp
    have hβ' : q * (U₂.length + 1) ≤ β - q := by
      have : U₂.length + 1 + 1 ≤ U.length + 1 := by omega
      have := Nat.mul_le_mul_left q this
      rw [Nat.mul_add q (U₂.length + 1) 1] at this
      omega
    obtain ⟨ℓ, hℓ1, hℓq, hℓ⟩ := ih U₂.length (by omega) U₂ t (β - q) rfl h2 hβ'
    refine ⟨ℓ, hℓ1, hℓq, fun k => ?_⟩
    have := RatReader.Run.append h1 (hℓ k)
    rw [← hU, ← List.replicate_add] at this
    rwa [show q + (β - q + k * ℓ) = β + k * ℓ by omega] at this

end Collatz.Buchi.R3.RatRd
