/-
Implementation of the module `U_PROB` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).
Source: the probability computations in the written proof (standard facts).

Route: `prθ` is a ratio of `Finset.card`, so for each event a finite set of its elements is formed (`UPROB.prθ_eq_card`),
and the claims become inequalities between numbers of elements of finite sets. The product over coordinates (`prθ_coords`) uses `Fintype.piFinset`, and the independence
of two sets of coordinates (`prθ_indep`) is the counting $\lvert P\rvert\,\lvert Q\rvert = \lvert P \wedge Q\rvert\,\lvert\Omega\rvert$ by the bijection (an involution)
of gluing $(\theta, \theta') \mapsto (\theta|_S \cup \theta'|_{S^c}, \theta'|_S \cup \theta|_{S^c})$.
-/
import CollatzProof.Buchi.R3.Z41.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UPROB

/-- The size of the sample space is positive. -/
theorem card_om_pos (d : ℕ) : (0 : ℝ) < (Fintype.card (Om d) : ℝ) := by
  exact_mod_cast Fintype.card_pos

/-- The probability of an event, written with the number of elements of a finite set of its elements (in a form that does not depend on the instance argument). -/
theorem prθ_eq_card (d : ℕ) (P : Om d → Prop) (t : Finset (Om d)) (h : ∀ θ, P θ ↔ θ ∈ t) :
    prθ d P = (t.card : ℝ) / (Fintype.card (Om d) : ℝ) := by
  have ht : Finset.univ.filter P = t := by
    ext θ
    simp [h]
  unfold prθ
  rw [ht]

/-- Gluing: $\theta$ on $S$, $\theta'$ outside. -/
def glue (d : ℕ) (S : Finset (Fin (2 ^ (d + 2)))) (θ θ' : Om d) : Om d :=
  fun s => if s ∈ S then θ s else θ' s

theorem glue_glue_left (d : ℕ) (S : Finset (Fin (2 ^ (d + 2)))) (θ θ' : Om d) :
    glue d S (glue d S θ θ') (glue d S θ' θ) = θ := by
  funext s
  unfold glue
  split_ifs <;> rfl

/-- The counting for independence: $\lvert P\rvert\,\lvert Q\rvert = \lvert P \wedge Q\rvert\,\lvert\Omega\rvert$. -/
theorem indep_count (d : ℕ) (S : Finset (Fin (2 ^ (d + 2)))) (P Q : Om d → Prop)
    (hP : ∀ θ θ' : Om d, (∀ s ∈ S, θ s = θ' s) → (P θ ↔ P θ'))
    (hQ : ∀ θ θ' : Om d, (∀ s, s ∉ S → θ s = θ' s) → (Q θ ↔ Q θ')) :
    (Finset.univ.filter P).card * (Finset.univ.filter Q).card =
      (Finset.univ.filter fun θ => P θ ∧ Q θ).card * Fintype.card (Om d) := by
  rw [← Finset.card_product, ← Finset.card_univ, ← Finset.card_product]
  -- The left glue agrees with the first component on $S$ and with the second component outside.
  have hl : ∀ θ θ' : Om d, ∀ s ∈ S, glue d S θ θ' s = θ s := by
    intro θ θ' s hs
    simp [glue, hs]
  have hr : ∀ θ θ' : Om d, ∀ s, s ∉ S → glue d S θ θ' s = θ' s := by
    intro θ θ' s hs
    simp [glue, hs]
  refine Finset.card_nbij' (fun x => (glue d S x.1 x.2, glue d S x.2 x.1))
    (fun y => (glue d S y.1 y.2, glue d S y.2 y.1)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hx ⊢
    exact ⟨(hP _ _ (hl x.1 x.2)).2 hx.1, (hQ _ _ (hr x.1 x.2)).2 hx.2⟩
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hy ⊢
    exact ⟨(hP _ _ (hl y.1 y.2)).2 hy.1, (hQ _ _ (hr y.2 y.1)).2 hy.2⟩
  · intro x _
    simp only [glue_glue_left, Prod.mk.eta]
  · intro y _
    simp only [glue_glue_left, Prod.mk.eta]

end UPROB

/-- A probability is at least 0. -/
theorem prθ_nonneg (d : ℕ) (P : Om d → Prop) : 0 ≤ prθ d P := by
  unfold prθ
  positivity

/-- A probability is at most 1. -/
theorem prθ_le_one (d : ℕ) (P : Om d → Prop) : prθ d P ≤ 1 := by
  unfold prθ
  rw [div_le_one (UPROB.card_om_pos d)]
  exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)

/-- Monotonicity. -/
theorem prθ_mono (d : ℕ) (P Q : Om d → Prop) (h : ∀ θ, P θ → Q θ) : prθ d P ≤ prθ d Q := by
  unfold prθ
  apply div_le_div_of_nonneg_right _ (UPROB.card_om_pos d).le
  exact_mod_cast Finset.card_le_card fun θ hθ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ ⊢
    exact h θ hθ

/-- The union bound (two events). -/
theorem prθ_or_le (d : ℕ) (P Q : Om d → Prop) :
    prθ d (fun θ => P θ ∨ Q θ) ≤ prθ d P + prθ d Q := by
  rw [UPROB.prθ_eq_card d (fun θ => P θ ∨ Q θ) (Finset.univ.filter P ∪ Finset.univ.filter Q)
    (by intro θ; simp)]
  unfold prθ
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (UPROB.card_om_pos d).le
  exact_mod_cast Finset.card_union_le _ _

/-- The union bound (finitely many events). -/
theorem prθ_exists_le (d : ℕ) {ι : Type} (S : Finset ι) (P : ι → Om d → Prop) :
    prθ d (fun θ => ∃ i ∈ S, P i θ) ≤ ∑ i ∈ S, prθ d (P i) := by
  rw [UPROB.prθ_eq_card d (fun θ => ∃ i ∈ S, P i θ)
    (S.biUnion fun i => Finset.univ.filter (P i)) (by intro θ; simp)]
  unfold prθ
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (UPROB.card_om_pos d).le)
  exact_mod_cast Finset.card_biUnion_le

/-- The complementary event. -/
theorem prθ_not (d : ℕ) (P : Om d → Prop) : prθ d (fun θ => ¬ P θ) = 1 - prθ d P := by
  rw [UPROB.prθ_eq_card d (fun θ => ¬ P θ) (Finset.univ.filter P)ᶜ (by intro θ; simp)]
  unfold prθ
  have hc := UPROB.card_om_pos d
  have hadd := Finset.card_add_card_compl (Finset.univ.filter P)
  have hadd' : ((Finset.univ.filter P)ᶜ.card : ℝ) =
      (Fintype.card (Om d) : ℝ) - ((Finset.univ.filter P).card : ℝ) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast hadd
  rw [hadd', sub_div, div_self hc.ne']

/-- Independence of coordinates (the product formula): the probability that $\theta_s \in A_s$ on the distinct coordinates $S$ is $\prod_{s \in S}\lvert A_s\rvert/N$. -/
theorem prθ_coords (d : ℕ) (S : Finset (Fin (2 ^ (d + 2)))) (A : Fin (2 ^ (d + 2)) → Finset (Fin (2 ^ (d + 1)))) :
    prθ d (fun θ => ∀ s ∈ S, θ s ∈ A s) = ∏ s ∈ S, ((A s).card : ℝ) / (2 : ℝ) ^ (d + 1) := by
  rw [UPROB.prθ_eq_card d (fun θ => ∀ s ∈ S, θ s ∈ A s)
    (Fintype.piFinset fun s => if s ∈ S then A s else Finset.univ) (by
      intro θ
      simp only [Fintype.mem_piFinset]
      constructor
      · intro h s
        split_ifs with hs
        · exact h s hs
        · exact Finset.mem_univ _
      · intro h s hs
        simpa [hs] using h s)]
  rw [Fintype.card_piFinset]
  have hN : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  have hcard : (Fintype.card (Om d) : ℝ) = ∏ _s : Fin (2 ^ (d + 2)), (2 : ℝ) ^ (d + 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [Om, Fintype.card_fin]
  rw [hcard, Nat.cast_prod, ← Finset.prod_div_distrib, ← Fintype.prod_ite_mem S]
  refine Finset.prod_congr rfl fun s _ => ?_
  split_ifs with hs
  · rfl
  · simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self hN.ne'

/-- Independence: if $P$ depends only on the coordinates $S$ and $Q$ only on those outside $S$, the probability is a product. -/
theorem prθ_indep (d : ℕ) (S : Finset (Fin (2 ^ (d + 2)))) (P Q : Om d → Prop)
    (hP : ∀ θ θ' : Om d, (∀ s ∈ S, θ s = θ' s) → (P θ ↔ P θ'))
    (hQ : ∀ θ θ' : Om d, (∀ s, s ∉ S → θ s = θ' s) → (Q θ ↔ Q θ')) :
    prθ d (fun θ => P θ ∧ Q θ) = prθ d P * prθ d Q := by
  have hkey := UPROB.indep_count d S P Q hP hQ
  rw [UPROB.prθ_eq_card d (fun θ => P θ ∧ Q θ) (Finset.univ.filter fun θ => P θ ∧ Q θ)
    (by intro θ; simp)]
  unfold prθ
  have hc := UPROB.card_om_pos d
  rw [div_mul_div_comm, eq_div_iff (mul_pos hc hc).ne']
  have hkey' : ((Finset.univ.filter P).card : ℝ) * ((Finset.univ.filter Q).card : ℝ) =
      ((Finset.univ.filter fun θ => P θ ∧ Q θ).card : ℝ) * (Fintype.card (Om d) : ℝ) := by
    exact_mod_cast hkey
  rw [hkey']
  field_simp

/-- The expectation in the model. -/
noncomputable def Eθ (d : ℕ) (f : Om d → ℝ) : ℝ := (∑ θ, f θ) / (Fintype.card (Om d) : ℝ)

/-- Markov's inequality. -/
theorem prθ_markov (d : ℕ) (f : Om d → ℝ) (hf : ∀ θ, 0 ≤ f θ) (a : ℝ) (ha : 0 < a) :
    prθ d (fun θ => a ≤ f θ) ≤ Eθ d f / a := by
  set t : Finset (Om d) := Finset.univ.filter fun θ => a ≤ f θ with ht
  rw [UPROB.prθ_eq_card d (fun θ => a ≤ f θ) t (by intro θ; simp [ht])]
  have hc := UPROB.card_om_pos d
  have key : (t.card : ℝ) * a ≤ ∑ θ, f θ := by
    have h1 : t.card • a ≤ ∑ θ ∈ t, f θ :=
      Finset.card_nsmul_le_sum t f a fun θ hθ => by
        simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and] at hθ
        exact hθ
    have h2 : ∑ θ ∈ t, f θ ≤ ∑ θ, f θ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t) fun θ _ _ => hf θ
    rw [nsmul_eq_mul] at h1
    linarith
  unfold Eθ
  rw [div_div, div_le_div_iff₀ hc (mul_pos hc ha)]
  calc (t.card : ℝ) * ((Fintype.card (Om d) : ℝ) * a)
      = ((t.card : ℝ) * a) * (Fintype.card (Om d) : ℝ) := by ring
    _ ≤ (∑ θ, f θ) * (Fintype.card (Om d) : ℝ) := mul_le_mul_of_nonneg_right key hc.le

/-- The form of Chebyshev's inequality that is used: $\Pr(f \le E/2) \le 4(E[f^2] - E^2)/E^2$ ($E = E[f] > 0$). -/
theorem prθ_cheb (d : ℕ) (f : Om d → ℝ) (hpos : 0 < Eθ d f) :
    prθ d (fun θ => f θ ≤ Eθ d f / 2) ≤
      4 * (Eθ d (fun θ => f θ ^ 2) - Eθ d f ^ 2) / Eθ d f ^ 2 := by
  set E := Eθ d f with hE
  set E2 := Eθ d (fun θ => f θ ^ 2) with hE2
  set c : ℝ := (Fintype.card (Om d) : ℝ) with hcdef
  have hc : 0 < c := UPROB.card_om_pos d
  set t : Finset (Om d) := Finset.univ.filter fun θ => f θ ≤ E / 2 with ht
  rw [UPROB.prθ_eq_card d (fun θ => f θ ≤ E / 2) t (by intro θ; simp [ht])]
  have hsum : ∑ θ, f θ = c * E := by
    rw [hE, hcdef]
    unfold Eθ
    field_simp
  have hsum2 : ∑ θ, f θ ^ 2 = c * E2 := by
    rw [hE2, hcdef]
    unfold Eθ
    field_simp
  have hvar : ∑ θ, (f θ - E) ^ 2 = c * (E2 - E ^ 2) := by
    have hexp : ∀ θ, (f θ - E) ^ 2 = f θ ^ 2 - 2 * E * f θ + E ^ 2 := fun θ => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hsum, hsum2]
    ring
  have key : (t.card : ℝ) * (E ^ 2 / 4) ≤ c * (E2 - E ^ 2) := by
    have h1 : t.card • (E ^ 2 / 4) ≤ ∑ θ ∈ t, (f θ - E) ^ 2 :=
      Finset.card_nsmul_le_sum t (fun θ => (f θ - E) ^ 2) (E ^ 2 / 4) fun θ hθ => by
        simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and] at hθ
        have ha : 0 ≤ E / 2 - f θ := by linarith
        have hb : 0 ≤ 3 * E / 2 - f θ := by linarith
        nlinarith [mul_nonneg ha hb]
    have h2 : ∑ θ ∈ t, (f θ - E) ^ 2 ≤ ∑ θ, (f θ - E) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t) fun θ _ _ => sq_nonneg _
    rw [nsmul_eq_mul] at h1
    linarith
  have hE2pos : 0 < E ^ 2 := by positivity
  rw [div_le_div_iff₀ hc hE2pos]
  nlinarith [key]

end Collatz.Buchi.R3.Z41
