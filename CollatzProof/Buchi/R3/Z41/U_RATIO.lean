/-
Implementation of the module `U_RATIO` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).
Source: "$\theta_s$ runs uniformly over $\mathbb Z/N$" in the written proof.

Route ($N = 2^{d+1}$, $M = 2^{d+2} = 2N$):
* `thetaOf d` is a bijection from `ResSpace (d+2)` to `URATIO.Nm d`, the set of the $\theta$ "whose coordinates at even classes are $\lfloor 3s/2\rfloor \bmod N$"
  (for odd $s$, odd $a < 2N \mapsto ((3s + a)/2) \bmod N$ is injective, with inverse $2t - 3s + 2Nk$ ($k \in \{0,1,2,3\}$);
  for even $s$, $r_s = 0$).
* For $Q$ depending only on the coordinates at odd classes, the gluing $(\theta, y) \mapsto (\theta|_{\mathrm{odd}} \cup y|_{\mathrm{even}},
  y|_{\mathrm{odd}} \cup \theta|_{\mathrm{even}})$ (an involution) gives $\lvert Q\rvert \cdot \lvert\mathrm{Nm}\rvert =
  \lvert \mathrm{Nm} \cap Q\rvert \cdot \lvert\Omega\rvert$.
-/
import CollatzProof.Buchi.R3.Z41.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

/-- From a residue tuple $r$ (an element of `ResSpace (d+2)`) to the $\theta$ of the model: $\theta_s := ((3s + r_s)/2) \bmod N$ ($N = 2^{d+1}$).
The values at even classes are unused (`gS` does not look at them). The written proof: "$\theta$ is independent and uniform $\Leftrightarrow$ $\beta_s \bmod M$ is uniform". -/
def thetaOf (d : ℕ) (r : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2))) : Om d :=
  fun s => ⟨((3 * (s : ℕ) + (r s : ℕ)) / 2) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩

/-- The property $Q$ depends only on the coordinates at odd classes. -/
def OddLocal (d : ℕ) (Q : Om d → Prop) : Prop :=
  ∀ θ θ' : Om d, (∀ s : Fin (2 ^ (d + 2)), (s : ℕ) % 2 = 1 → θ s = θ' s) → (Q θ ↔ Q θ')

/-- `ResSpace` is nonempty (for $m \ge 1$ there are odd residues; for $m = 0$ it is the constant tuple of $\mathrm{Fin}\ 1$). -/
theorem resSpace_card_pos (m : ℕ) : 0 < (ResSpace m).card := by
  apply Finset.card_pos.mpr
  refine ⟨fun s => ⟨(s : ℕ) % 2, lt_of_le_of_lt (Nat.mod_le _ _) s.isLt⟩, ?_⟩
  simp only [ResSpace, Finset.mem_filter, Finset.mem_univ, true_and]
  intro s
  constructor
  · intro h
    exact Nat.even_iff.mp h
  · intro h
    rw [Nat.odd_iff.mp h]
    exact odd_one

namespace URATIO

/-- The arithmetic of injectivity: for odd $a, b < 2N$, if $((3s+a)/2) \equiv ((3s+b)/2) \pmod N$, then $a = b$. -/
theorem inj_arith (N s a b : ℕ) (ha : a < 2 * N) (hb : b < 2 * N)
    (hsa : (3 * s + a) % 2 = 0) (hsb : (3 * s + b) % 2 = 0)
    (h : ((3 * s + a) / 2) % N = ((3 * s + b) / 2) % N) : a = b := by
  have h1 : (3 * s + a) / 2 ≡ (3 * s + b) / 2 [MOD N] := h
  have h2 := Nat.ModEq.mul_left' 2 h1
  have ea : 2 * ((3 * s + a) / 2) = 3 * s + a := by omega
  have eb : 2 * ((3 * s + b) / 2) = 3 * s + b := by omega
  rw [ea, eb] at h2
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' (3 * s) h2) ha hb

/-- The arithmetic formula of the inverse: the one among $2t - 3s + 2Nk$ ($k \in \{0, 1, 2, 3\}$) that lies in $[0, 2N)$. -/
def invRes (N s t : ℕ) : ℕ :=
  if 3 * s ≤ 2 * t then 2 * t - 3 * s
  else if 3 * s ≤ 2 * t + 2 * N then 2 * t + 2 * N - 3 * s
  else if 3 * s ≤ 2 * t + 4 * N then 2 * t + 4 * N - 3 * s
  else 2 * t + 6 * N - 3 * s

theorem invRes_lt (N s t : ℕ) (hs : s < 2 * N) (ht : t < N) : invRes N s t < 2 * N := by
  unfold invRes
  split_ifs <;> omega

theorem invRes_odd (N s t : ℕ) (hs : s < 2 * N) (hodd : s % 2 = 1) : invRes N s t % 2 = 1 := by
  unfold invRes
  split_ifs <;> omega

theorem invRes_spec (N s t : ℕ) (hs : s < 2 * N) (ht : t < N) :
    ((3 * s + invRes N s t) / 2) % N = t := by
  unfold invRes
  split_ifs with h0 h1 h2
  · have e : (3 * s + (2 * t - 3 * s)) / 2 = t := by omega
    rw [e, Nat.mod_eq_of_lt ht]
  · have e : (3 * s + (2 * t + 2 * N - 3 * s)) / 2 = t + N := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have e : (3 * s + (2 * t + 4 * N - 3 * s)) / 2 = t + N * 2 := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  · have e : (3 * s + (2 * t + 6 * N - 3 * s)) / 2 = t + N * 3 := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem two_pow_succ' (d : ℕ) : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by
  rw [pow_succ]
  ring

/-- The values taken by `thetaOf` at even classes (when $r_s = 0$). -/
def ev (d : ℕ) (s : Fin (2 ^ (d + 2))) : Fin (2 ^ (d + 1)) :=
  ⟨((3 * (s : ℕ)) / 2) % 2 ^ (d + 1), Nat.mod_lt _ (by positivity)⟩

/-- The set of $\theta$ whose coordinates at even classes agree with `ev` (the image of `thetaOf`). -/
def Nm (d : ℕ) : Finset (Om d) :=
  Finset.univ.filter fun θ => ∀ s : Fin (2 ^ (d + 2)), (s : ℕ) % 2 = 0 → θ s = ev d s

theorem mem_Nm (d : ℕ) (θ : Om d) : θ ∈ Nm d ↔ ∀ s : Fin (2 ^ (d + 2)), (s : ℕ) % 2 = 0 → θ s = ev d s := by
  simp [Nm]

theorem mem_res (d : ℕ) (r : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2))) :
    r ∈ ResSpace (d + 2) ↔
      ∀ s : Fin (2 ^ (d + 2)), (Even (s : ℕ) → (r s : ℕ) = 0) ∧ (Odd (s : ℕ) → Odd (r s : ℕ)) := by
  simp [ResSpace]

theorem thetaOf_mem_Nm (d : ℕ) (r : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2))) (hr : r ∈ ResSpace (d + 2)) :
    thetaOf d r ∈ Nm d := by
  rw [mem_Nm]
  intro s hs
  have h0 := ((mem_res d r).1 hr s).1 (Nat.even_iff.mpr hs)
  apply Fin.ext
  simp [thetaOf, ev, h0]

theorem thetaOf_injOn (d : ℕ) (r₁ r₂ : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2)))
    (h₁ : r₁ ∈ ResSpace (d + 2)) (h₂ : r₂ ∈ ResSpace (d + 2)) (h : thetaOf d r₁ = thetaOf d r₂) :
    r₁ = r₂ := by
  funext s
  apply Fin.ext
  have hR₁ := (mem_res d r₁).1 h₁ s
  have hR₂ := (mem_res d r₂).1 h₂ s
  rcases Nat.even_or_odd (s : ℕ) with he | ho
  · rw [hR₁.1 he, hR₂.1 he]
  · have o₁ := Nat.odd_iff.mp (hR₁.2 ho)
    have o₂ := Nat.odd_iff.mp (hR₂.2 ho)
    have os := Nat.odd_iff.mp ho
    have hv : ((thetaOf d r₁ s : Fin (2 ^ (d + 1))) : ℕ) = ((thetaOf d r₂ s : Fin (2 ^ (d + 1))) : ℕ) := by
      rw [h]
    simp only [thetaOf] at hv
    have l₁ := (r₁ s).isLt.trans_eq (two_pow_succ' d)
    have l₂ := (r₂ s).isLt.trans_eq (two_pow_succ' d)
    exact inj_arith (2 ^ (d + 1)) s _ _ l₁ l₂ (by omega) (by omega) hv

/-- The inverse of `thetaOf`: `invRes` at odd classes, 0 at even classes. -/
def resOfTheta (d : ℕ) (θ : Om d) : Fin (2 ^ (d + 2)) → Fin (2 ^ (d + 2)) :=
  fun s => if (s : ℕ) % 2 = 1 then
      ⟨invRes (2 ^ (d + 1)) s (θ s),
        (invRes_lt _ _ _ (s.isLt.trans_eq (two_pow_succ' d)) (θ s).isLt).trans_eq (two_pow_succ' d).symm⟩
    else ⟨0, by positivity⟩

theorem resOfTheta_mem (d : ℕ) (θ : Om d) : resOfTheta d θ ∈ ResSpace (d + 2) := by
  rw [mem_res]
  intro s
  have hs : (s : ℕ) < 2 * 2 ^ (d + 1) := s.isLt.trans_eq (two_pow_succ' d)
  constructor
  · intro he
    have : ¬ (s : ℕ) % 2 = 1 := by
      have := Nat.even_iff.mp he
      omega
    simp [resOfTheta, this]
  · intro ho
    have h1 := Nat.odd_iff.mp ho
    simp only [resOfTheta, h1, ite_true]
    exact Nat.odd_iff.mpr (invRes_odd _ _ _ hs h1)

theorem thetaOf_resOfTheta (d : ℕ) (θ : Om d) (hθ : θ ∈ Nm d) : thetaOf d (resOfTheta d θ) = θ := by
  funext s
  apply Fin.ext
  have hs : (s : ℕ) < 2 * 2 ^ (d + 1) := s.isLt.trans_eq (two_pow_succ' d)
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with h0 | h1
  · have hne : ¬ (s : ℕ) % 2 = 1 := by omega
    have hev := (mem_Nm d θ).1 hθ s h0
    rw [hev]
    simp [thetaOf, resOfTheta, hne, ev]
  · simp only [thetaOf, resOfTheta, h1, ite_true]
    exact invRes_spec _ _ _ hs (θ s).isLt

/-- Equality of numbers of elements by the bijection (for any $Q$). -/
theorem card_filter_res (d : ℕ) (Q : Om d → Prop) :
    ((ResSpace (d + 2)).filter fun r => Q (thetaOf d r)).card = ((Nm d).filter Q).card := by
  refine Finset.card_nbij (thetaOf d) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter] at hr ⊢
    exact ⟨thetaOf_mem_Nm d r hr.1, hr.2⟩
  · intro r₁ h₁ r₂ h₂ h
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    exact thetaOf_injOn d r₁ r₂ h₁.1 h₂.1 h
  · intro θ hθ
    simp only [Finset.mem_coe, Finset.mem_filter] at hθ
    refine ⟨resOfTheta d θ, ?_, thetaOf_resOfTheta d θ hθ.1⟩
    simp only [Finset.mem_coe, Finset.mem_filter]
    refine ⟨resOfTheta_mem d θ, ?_⟩
    rw [thetaOf_resOfTheta d θ hθ.1]
    exact hθ.2

theorem card_res (d : ℕ) : (ResSpace (d + 2)).card = (Nm d).card := by
  have h := card_filter_res d (fun _ => True)
  simpa using h

/-- Gluing: $x$ at odd classes, $y$ at even classes. -/
def gl (d : ℕ) (x y : Om d) : Om d := fun s => if (s : ℕ) % 2 = 1 then x s else y s

theorem gl_gl (d : ℕ) (x y : Om d) : gl d (gl d x y) (gl d y x) = x := by
  funext s
  unfold gl
  split_ifs <;> rfl

theorem gl_mem_Nm (d : ℕ) (x y : Om d) (hy : y ∈ Nm d) : gl d x y ∈ Nm d := by
  rw [mem_Nm] at hy ⊢
  intro s hs
  have hne : ¬ (s : ℕ) % 2 = 1 := by omega
  simp only [gl, hne, ite_false]
  exact hy s hs

theorem gl_odd (d : ℕ) (x y : Om d) : ∀ s : Fin (2 ^ (d + 2)), (s : ℕ) % 2 = 1 → gl d x y s = x s := by
  intro s hs
  simp [gl, hs]

/-- Counting by the gluing involution: $\lvert Q\rvert \cdot \lvert\mathrm{Nm}\rvert = \lvert\mathrm{Nm} \cap Q\rvert \cdot \lvert\Omega\rvert$. -/
theorem double_count (d : ℕ) (Q : Om d → Prop) (hQ : OddLocal d Q) :
    (Finset.univ.filter Q).card * (Nm d).card = ((Nm d).filter Q).card * Fintype.card (Om d) := by
  rw [← Finset.card_product, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_nbij' (fun p => (gl d p.1 p.2, gl d p.2 p.1))
    (fun p => (gl d p.1 p.2, gl d p.2 p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hp ⊢
    exact ⟨gl_mem_Nm d _ _ hp.2, (hQ _ _ (gl_odd d p.1 p.2)).2 hp.1⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hp ⊢
    exact ⟨(hQ _ _ (gl_odd d p.1 p.2)).2 hp.2, gl_mem_Nm d _ _ hp.1⟩
  · intro p _
    simp only [gl_gl, Prod.mk.eta]
  · intro p _
    simp only [gl_gl, Prod.mk.eta]

end URATIO

/-- **Transfer of the counting** (of the written proof): for a property depending only on the coordinates at odd classes, its proportion on `ResSpace` equals its probability in the model.
For odd $s$, $r_s \mapsto ((3s + r_s)/2) \bmod N$ is a bijection from the odd residues $\bmod 2^{d+2}$ to $\mathbb Z/N$. -/
theorem ratio_eq_prθ (d : ℕ) (Q : Om d → Prop) (hQ : OddLocal d Q) :
    (((ResSpace (d + 2)).filter fun r => Q (thetaOf d r)).card : ℝ) / ((ResSpace (d + 2)).card : ℝ) =
      prθ d Q := by
  rw [URATIO.card_filter_res d Q, URATIO.card_res d]
  unfold prθ
  have hNm : 0 < (URATIO.Nm d).card := URATIO.card_res d ▸ resSpace_card_pos (d + 2)
  have hc : 0 < Fintype.card (Om d) := Fintype.card_pos
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast (URATIO.double_count d Q hQ).symm

/-- Monotonicity of proportions. -/
theorem ratio_mono (m : ℕ) (P P' : (Fin (2 ^ m) → Fin (2 ^ m)) → Prop)
    (h : ∀ r ∈ ResSpace m, P r → P' r) :
    (((ResSpace m).filter P).card : ℝ) / ((ResSpace m).card : ℝ) ≤
      (((ResSpace m).filter P').card : ℝ) / ((ResSpace m).card : ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun r hr => by
    simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, h r hr.1 hr.2⟩

end Collatz.Buchi.R3.Z41
