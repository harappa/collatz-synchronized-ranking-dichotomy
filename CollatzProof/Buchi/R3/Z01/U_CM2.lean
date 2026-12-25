/-
Implementation of the module `U_CM2` (no markers of gaps in the proofs).
The ergodic estimate (the estimate from ergodicity) of the written proof. The bounded oscillation, the concentration replacing $e_s(J) = Jg_S + O(1)$, and the
subadditivity of `avgMax` are also placed here as auxiliary lemmas. The written proof cites the ergodic theorem for finite irreducible Markov chains,
but in Lean an elementary route is written.

Route (auxiliary lemmas in the namespace `…Z01.UCM2`):
* The average `avgL`: the average over uniform words of length $J$, defined recursively by the first letter (it agrees with the sum forms of
  `avgMax` and `avgMin` by `sum_ofFn_eq_avgL`).
* Fekete (`fekete`, `tendsto_avgMax`): on a closed set, `avgMax` is subadditive, and
  $\mathrm{avgMax}(J)/J \to g_S = \inf_J \mathrm{avgMax}(J+1)/(J+1)$. Mathlib's `Subadditive` is not
  within the imports of this module, so it is written here.
* Bounded oscillation (`bottom_osc`): $\lvert e_s(J) - e_r(J)\rvert \le w_{\max}\,\mathbb E[\min(\tau_r, J)]$
  (`osc_hit`, induction on the first letter), and a uniform upper bound $m 2^m$ on the mean hitting time (`hitG_bound`: by strong connectivity there is a path of length
  at most $m$; on each block of length $\lvert w\rvert$ it hits with probability at least $2^{-\lvert w\rvert}$; a geometric tail).
* Variance (`var_bound`): $\mathbb E[(W_s - e_s(J))^2] \le J(w_{\max} + 2B)^2$ (decomposition split by the first letter).
* Concentration (`dev_subl`): by $\lvert y\rvert \le a + y^2/a$, $\mathbb E\lvert W_s - e_s(J)\rvert \le \delta J + C_\delta$.
* The ergodic estimate (b) (`lemmaE_bottom`): $\mathrm{avgMax} - \mathrm{avgMin} \le 2B + 2\sum_{p\in S}
  \mathbb E\lvert W_p - e_p(J)\rvert$ is sublinear (`maxmin_tendsto`).
* The ergodic estimate (a) (`lemmaE_all`): on the union $U$ of the bottom classes, $\Phi_U(J) \le J(g_{\max} + \varepsilon/2) + C$
  (`phiU_bound`: the concentration of each $W_p$ and Fekete). Split at the time when the chain of images of the set of reachable states enters $U$
  (`phi_absorb`), and bound the mean of that time by `hitG_bound` (on sets of states). All reachable states can be sent
  into $U$ simultaneously by one word (`exists_word_all`), and there is a reachable bottom class (`exists_bottom_reach`:
  the reachable set of a point whose reachable set has minimal size). $S$ is the bottom class with the largest $g_S$, independent of $J$.
-/
import CollatzProof.Buchi.R3.Z01.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UCM2

open Filter Topology

/-! ## Averages over uniform words (recursion on the first letter) -/

/-- The average over uniform words of length `J`. -/
noncomputable def avgL : ℕ → (List Bool → ℝ) → ℝ
  | 0, F => F []
  | J + 1, F => (avgL J (fun l => F (false :: l)) + avgL J (fun l => F (true :: l))) / 2

theorem avgL_zero (F : List Bool → ℝ) : avgL 0 F = F [] := rfl

theorem avgL_succ (J : ℕ) (F : List Bool → ℝ) :
    avgL (J + 1) F = (avgL J (fun l => F (false :: l)) + avgL J (fun l => F (true :: l))) / 2 :=
  rfl

theorem avgL_mono : ∀ (J : ℕ) {F G : List Bool → ℝ}, (∀ l, l.length = J → F l ≤ G l) →
    avgL J F ≤ avgL J G
  | 0, F, G, h => h [] rfl
  | J + 1, F, G, h => by
    rw [avgL_succ, avgL_succ]
    have h0 := avgL_mono J (F := fun l => F (false :: l)) (G := fun l => G (false :: l))
      (fun l hl => h _ (by simp [hl]))
    have h1 := avgL_mono J (F := fun l => F (true :: l)) (G := fun l => G (true :: l))
      (fun l hl => h _ (by simp [hl]))
    linarith

theorem avgL_congr (J : ℕ) {F G : List Bool → ℝ} (h : ∀ l, l.length = J → F l = G l) :
    avgL J F = avgL J G :=
  le_antisymm (avgL_mono J fun l hl => (h l hl).le) (avgL_mono J fun l hl => (h l hl).ge)

theorem avgL_add : ∀ (J : ℕ) (F G : List Bool → ℝ),
    avgL J (fun l => F l + G l) = avgL J F + avgL J G
  | 0, _, _ => rfl
  | J + 1, F, G => by
    rw [avgL_succ, avgL_succ, avgL_succ, avgL_add J, avgL_add J]; ring

theorem avgL_const : ∀ (J : ℕ) (c : ℝ), avgL J (fun _ => c) = c
  | 0, _ => rfl
  | J + 1, c => by rw [avgL_succ, avgL_const J]; ring

theorem avgL_mul : ∀ (J : ℕ) (c : ℝ) (F : List Bool → ℝ),
    avgL J (fun l => c * F l) = c * avgL J F
  | 0, _, _ => rfl
  | J + 1, c, F => by rw [avgL_succ, avgL_succ, avgL_mul J, avgL_mul J]; ring

theorem avgL_sub : ∀ (J : ℕ) (F G : List Bool → ℝ),
    avgL J (fun l => F l - G l) = avgL J F - avgL J G
  | 0, _, _ => rfl
  | J + 1, F, G => by
    rw [avgL_succ, avgL_succ, avgL_succ, avgL_sub J, avgL_sub J]; ring

theorem avgL_nonneg (J : ℕ) {F : List Bool → ℝ} (h : ∀ l, l.length = J → 0 ≤ F l) :
    0 ≤ avgL J F := by
  have := avgL_mono J (F := fun _ => (0 : ℝ)) (G := F) h
  rwa [avgL_const] at this

theorem avgL_le_const (J : ℕ) {F : List Bool → ℝ} {c : ℝ} (h : ∀ l, l.length = J → F l ≤ c) :
    avgL J F ≤ c := by
  have := avgL_mono J (F := F) (G := fun _ => c) h
  rwa [avgL_const] at this

theorem avgL_sum {ι : Type*} (s : Finset ι) (J : ℕ) (F : ι → List Bool → ℝ) :
    avgL J (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, avgL J (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avgL_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [avgL_add, ih]

theorem avgL_append : ∀ (J1 J2 : ℕ) (F : List Bool → ℝ),
    avgL (J1 + J2) F = avgL J1 (fun w => avgL J2 (fun x => F (w ++ x)))
  | 0, J2, F => by rw [Nat.zero_add]; rfl
  | J1 + 1, J2, F => by
    rw [show J1 + 1 + J2 = (J1 + J2) + 1 by omega, avgL_succ, avgL_succ,
      avgL_append J1 J2, avgL_append J1 J2]
    rfl

theorem avgL_one (G : List Bool → ℝ) : avgL 1 G = (G [false] + G [true]) / 2 := rfl

/-- The average of an indicator function. -/
theorem avgL_ind : ∀ (w : List Bool),
    avgL w.length (fun x => if x = w then (1 : ℝ) else 0) = (1 / 2) ^ w.length
  | [] => by simp [avgL_zero]
  | b :: w => by
    have ih := avgL_ind w
    have hs : ∀ c : Bool, avgL w.length (fun l => if c :: l = b :: w then (1 : ℝ) else 0) =
        if c = b then (1 / 2) ^ w.length else 0 := by
      intro c
      by_cases hc : c = b
      · subst hc
        simp only [ite_true]
        rw [← ih]
        apply avgL_congr
        intro l _
        simp
      · simp only [hc, ite_false]
        calc avgL w.length (fun l => if c :: l = b :: w then (1 : ℝ) else 0)
            = avgL w.length (fun _ => (0 : ℝ)) := by
              apply avgL_congr
              intro l _
              simp [hc]
          _ = 0 := avgL_const _ _
    rw [List.length_cons, avgL_succ, hs false, hs true]
    cases b <;> simp <;> ring

/-- The bridge between the average in sum form (the form of `WAut.avgMax`) and `avgL`. -/
theorem sum_ofFn_eq_avgL : ∀ (J : ℕ) (F : List Bool → ℝ),
    (∑ v : Fin J → Bool, F (List.ofFn v)) / 2 ^ J = avgL J F
  | 0, F => by simp [avgL_zero]
  | J + 1, F => by
    rw [avgL_succ, ← sum_ofFn_eq_avgL J, ← sum_ofFn_eq_avgL J]
    rw [← (Fin.consEquiv (fun _ : Fin (J + 1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [Fin.consEquiv, List.ofFn_succ, pow_succ]
    ring

/-- The average of the form with an indicator function subtracted. -/
theorem avgL_affine_ind (w : List Bool) (c d : ℝ) :
    avgL w.length (fun x => c - d * (if x = w then 1 else 0)) = c - d * (1 / 2) ^ w.length := by
  rw [avgL_sub, avgL_const, avgL_mul, avgL_ind]

/-- The mean of the square after subtracting the mean (the shift formula). -/
theorem avgL_sq_shift (J : ℕ) (F : List Bool → ℝ) (μ c : ℝ) (hμ : avgL J F = μ) :
    avgL J (fun l => (F l - μ + c) ^ 2) = avgL J (fun l => (F l - μ) ^ 2) + c ^ 2 := by
  have e : ∀ l, (F l - μ + c) ^ 2 = (F l - μ) ^ 2 + (2 * c * (F l - μ) + c ^ 2) := by
    intro l; ring
  simp only [e]
  rw [avgL_add, avgL_add, avgL_mul, avgL_sub, avgL_const, avgL_const, hμ]
  ring

/-! ## General deterministic runs, and first entrance times -/

section Hit
variable {α : Type*} (f : α → Bool → α)

/-- A general run. -/
def runG : α → List Bool → α
  | a, [] => a
  | a, b :: l => runG (f a b) l

theorem runG_append : ∀ (a : α) (x y : List Bool), runG f a (x ++ y) = runG f (runG f a x) y
  | _, [], _ => rfl
  | a, b :: x, y => runG_append (f a b) x y

theorem runG_closed (Y : α → Prop) (hY : ∀ a b, Y a → Y (f a b)) :
    ∀ (a : α) (l : List Bool), Y a → Y (runG f a l)
  | _, [], h => h
  | a, b :: l, h => runG_closed Y hY (f a b) l (hY a b h)

variable (G : α → Prop) [DecidablePred G]

/-- The first time of entering `G` (truncated at the length of the word). -/
def hitG : α → List Bool → ℕ
  | _, [] => 0
  | a, b :: l => if G a then 0 else 1 + hitG (f a b) l

theorem hitG_le_length : ∀ (a : α) (l : List Bool), hitG f G a l ≤ l.length
  | _, [] => le_rfl
  | a, b :: l => by
    have := hitG_le_length (f a b) l
    simp only [hitG, List.length_cons]
    split_ifs <;> omega

theorem hitG_append_le : ∀ (a : α) (x y : List Bool),
    hitG f G a (x ++ y) ≤ x.length + hitG f G (runG f a x) y
  | a, [], y => by simp [runG]
  | a, b :: x, y => by
    have := hitG_append_le (f a b) x y
    simp only [List.cons_append, hitG, List.length_cons, runG]
    split_ifs <;> omega

theorem hitG_of_good : ∀ (a : α) (w x : List Bool), G (runG f a w) →
    hitG f G a (w ++ x) ≤ w.length
  | a, [], x, h => by
    simp only [runG] at h
    cases x with
    | nil => simp [hitG]
    | cons b x => simp [hitG, h]
  | a, b :: w, x, h => by
    have := hitG_of_good (f a b) w x h
    simp only [List.cons_append, hitG, List.length_cons]
    split_ifs <;> omega

theorem hitG_cons_avg (a : α) (ha : ¬ G a) (J : ℕ) :
    avgL (J + 1) (fun l => (hitG f G a l : ℝ)) =
      1 + (avgL J (fun l => (hitG f G (f a false) l : ℝ)) +
        avgL J (fun l => (hitG f G (f a true) l : ℝ))) / 2 := by
  rw [avgL_succ]
  simp only [hitG, ha, ite_false, Nat.cast_add, Nat.cast_one]
  rw [avgL_add, avgL_add, avgL_const]
  ring

/-- A uniform upper bound on the mean of the first entrance time (a geometric tail; the "absorption time" in the proof of the ergodic estimate of the written proof). -/
theorem hitG_bound (Y : α → Prop) (hY : ∀ a b, Y a → Y (f a b)) (m : ℕ)
    (hw : ∀ a, Y a → ∃ w : List Bool, w.length ≤ m ∧ G (runG f a w)) :
    ∀ (J : ℕ) (a : α), Y a → avgL J (fun l => (hitG f G a l : ℝ)) ≤ m * 2 ^ m := by
  intro J
  induction J using Nat.strong_induction_on with
  | _ J ih =>
  intro a ha
  obtain ⟨w, hwm, hwG⟩ := hw a ha
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set H : ℝ := (m : ℝ) * 2 ^ m with hH
  by_cases hJ : J < w.length
  · calc avgL J (fun l => (hitG f G a l : ℝ)) ≤ (J : ℝ) := by
          apply avgL_le_const
          intro l hl
          have := hitG_le_length f G a l
          rw [hl] at this
          exact_mod_cast this
      _ ≤ m := by exact_mod_cast (by omega : J ≤ m)
      _ ≤ H := by rw [hH]; nlinarith
  · obtain ⟨J', rfl⟩ : ∃ J', J = w.length + J' := ⟨J - w.length, by omega⟩
    rw [avgL_append]
    have key : ∀ x : List Bool, x.length = w.length →
        avgL J' (fun y => (hitG f G a (x ++ y) : ℝ)) ≤
          ((w.length : ℝ) + H) - H * (if x = w then 1 else 0) := by
      intro x hx
      by_cases hxw : x = w
      · subst hxw
        simp only [ite_true, mul_one, add_sub_cancel_right]
        apply avgL_le_const
        intro y _
        exact_mod_cast hitG_of_good f G a x y hwG
      · simp only [hxw, ite_false, mul_zero, sub_zero]
        have hk1 : 0 < w.length := by
          rcases Nat.eq_zero_or_pos w.length with h0 | h0
          · exfalso
            apply hxw
            rw [List.eq_nil_of_length_eq_zero (hx.trans h0), List.eq_nil_of_length_eq_zero h0]
          · exact h0
        have hrec := ih J' (by omega) (runG f a x) (runG_closed f Y hY a x ha)
        calc avgL J' (fun y => (hitG f G a (x ++ y) : ℝ))
            ≤ avgL J' (fun y => (w.length : ℝ) + (hitG f G (runG f a x) y : ℝ)) := by
              apply avgL_mono
              intro y _
              have := hitG_append_le f G a x y
              rw [hx] at this
              exact_mod_cast this
          _ = w.length + avgL J' (fun y => (hitG f G (runG f a x) y : ℝ)) := by
              rw [avgL_add, avgL_const]
          _ ≤ w.length + H := by linarith
    calc avgL w.length (fun x => avgL J' (fun y => (hitG f G a (x ++ y) : ℝ)))
        ≤ avgL w.length (fun x => ((w.length : ℝ) + H) - H * (if x = w then 1 else 0)) :=
          avgL_mono _ key
      _ = ((w.length : ℝ) + H) - H * (1 / 2) ^ w.length := avgL_affine_ind w _ _
      _ ≤ H := by
          have hkm : w.length ≤ m := hwm
          have e : (2 : ℝ) ^ m * (1 / 2) ^ w.length = 2 ^ (m - w.length) := by
            rw [← Nat.sub_add_cancel hkm, pow_add, Nat.add_sub_cancel, mul_assoc, ← mul_pow]
            norm_num
          have h2 : (1 : ℝ) ≤ 2 ^ (m - w.length) := one_le_pow₀ (by norm_num)
          have hk : (w.length : ℝ) ≤ H * (1 / 2) ^ w.length := by
            rw [hH, mul_assoc, e]
            have : (w.length : ℝ) ≤ m := by exact_mod_cast hkm
            nlinarith
          linarith

end Hit

/-- A uniform upper bound on word lengths over a finite type. -/
theorem exists_uniform_len {β : Type*} [Finite β] (Q : β → List Bool → Prop) (Y : β → Prop)
    (h : ∀ a, Y a → ∃ w, Q a w) : ∃ m, ∀ a, Y a → ∃ w : List Bool, w.length ≤ m ∧ Q a w := by
  classical
  have := Fintype.ofFinite β
  refine ⟨Finset.univ.sup
    (fun a => if h' : ∃ w, Q a w then (Classical.choose h').length else 0), ?_⟩
  intro a ha
  have h' := h a ha
  refine ⟨Classical.choose h', ?_, Classical.choose_spec h'⟩
  have := Finset.le_sup
    (f := fun a => if h' : ∃ w, Q a w then (Classical.choose h').length else 0)
    (Finset.mem_univ a)
  simpa [h'] using this

/-! ## Sublinear growth -/

/-- $x(J) \le \delta J + C$ (a $C$ for every $\delta > 0$). -/
def Subl (x : ℕ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ J : ℕ, x J ≤ δ * J + C

theorem Subl.add {x y : ℕ → ℝ} (hx : Subl x) (hy : Subl y) : Subl (fun J => x J + y J) := by
  intro δ hδ
  obtain ⟨C1, h1⟩ := hx (δ / 2) (by positivity)
  obtain ⟨C2, h2⟩ := hy (δ / 2) (by positivity)
  exact ⟨C1 + C2, fun J => by have := h1 J; have := h2 J; linarith⟩

theorem Subl.const (c : ℝ) : Subl (fun _ => c) := fun δ hδ =>
  ⟨c, fun J => by have : 0 ≤ δ * J := by positivity
                  linarith⟩

theorem Subl.mono {x y : ℕ → ℝ} (h : ∀ J, x J ≤ y J) (hy : Subl y) : Subl x := by
  intro δ hδ
  obtain ⟨C, hC⟩ := hy δ hδ
  exact ⟨C, fun J => (h J).trans (hC J)⟩

theorem Subl.sum {ι : Type*} (s : Finset ι) {x : ι → ℕ → ℝ} (h : ∀ i ∈ s, Subl (x i)) :
    Subl (fun J => ∑ i ∈ s, x i J) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Subl.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Subl.tendsto {x : ℕ → ℝ} (h0 : ∀ J, 0 ≤ x J) (hx : Subl x) :
    Tendsto (fun J : ℕ => x J / J) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := hx (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |C| / ε)
  refine ⟨N + 1, fun J hJ => ?_⟩
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJN : (N : ℝ) + 1 ≤ J := by exact_mod_cast hJ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (h0 J) hJpos.le), div_lt_iff₀ hJpos]
  have h1 := hC J
  have h2 : 2 * |C| < ε * J := by
    have := (div_lt_iff₀ hε).1 hN
    nlinarith
  have := le_abs_self C
  linarith

theorem subl_of_tendsto {x : ℕ → ℝ} {g : ℝ} (h : Tendsto (fun J : ℕ => x J / J) atTop (𝓝 g)) :
    Subl (fun J => |x J - g * J|) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h δ hδ
  refine ⟨∑ J ∈ Finset.range (N + 1), |x J - g * J|, fun J => ?_⟩
  have hS0 : 0 ≤ ∑ J ∈ Finset.range (N + 1), |x J - g * J| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hJ : J ≤ N
  · have := Finset.single_le_sum (f := fun J => |x J - g * J|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hJ))
    have : 0 ≤ δ * J := by positivity
    linarith
  · have hJN : N ≤ J := by omega
    have hd := hN J hJN
    rw [Real.dist_eq] at hd
    have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
    have e : x J - g * J = J * (x J / J - g) := by field_simp
    show |x J - g * J| ≤ δ * J + _
    rw [e, abs_mul, abs_of_pos hJpos]
    have : (J : ℝ) * |x J / J - g| ≤ J * δ := mul_le_mul_of_nonneg_left hd.le hJpos.le
    linarith

theorem abs_le_add_inv_mul_sq {y a : ℝ} (ha : 0 < a) : |y| ≤ a + a⁻¹ * y ^ 2 := by
  have h : a + a⁻¹ * y ^ 2 = (a * a + y ^ 2) / a := by field_simp
  rw [h, le_div_iff₀ ha]
  nlinarith [sq_nonneg (|y| - a), abs_nonneg y, sq_abs y]

/-- Fekete's lemma (nonnegative subadditive sequences; the limit is `⨅ J, u (J + 1) / (J + 1)`). Mathlib's `Subadditive` is
not within the imports of this module, so it is written here. -/
theorem fekete {u : ℕ → ℝ} (hsub : ∀ m n, u (m + n) ≤ u m + u n) (hnn : ∀ n, 0 ≤ u n) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 (⨅ J : ℕ, u (J + 1) / ((J : ℝ) + 1))) := by
  set g := ⨅ J : ℕ, u (J + 1) / ((J : ℝ) + 1) with hg
  have hbdd : BddBelow (Set.range fun J : ℕ => u (J + 1) / ((J : ℝ) + 1)) :=
    ⟨0, by rintro _ ⟨J, rfl⟩; exact div_nonneg (hnn _) (by positivity)⟩
  have hmul : ∀ k q r, u (q * k + r) ≤ q * u k + u r := by
    intro k q r
    induction q with
    | zero => simp
    | succ q ih =>
      have := hsub k (q * k + r)
      rw [show (q + 1) * k + r = k + (q * k + r) by ring]
      push_cast
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k0, hk0⟩ := exists_lt_of_ciInf_lt (show g < g + ε / 2 by linarith)
  have hk0' : u (k0 + 1) / ((k0 + 1 : ℕ) : ℝ) < g + ε / 2 := by push_cast; exact hk0
  have hkpos : (0 : ℝ) < ((k0 + 1 : ℕ) : ℝ) := by positivity
  set M := ∑ r ∈ Finset.range (k0 + 1), u r with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun r _ => hnn r)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnN : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨J, rfl⟩ : ∃ J, n = J + 1 := ⟨n - 1, by omega⟩
    have := ciInf_le hbdd J
    push_cast
    linarith
  · have hdm := Nat.div_add_mod n (k0 + 1)
    have hr : n % (k0 + 1) < k0 + 1 := Nat.mod_lt n (by omega)
    have h1 : u n ≤ (n / (k0 + 1) : ℕ) * u (k0 + 1) + u (n % (k0 + 1)) := by
      have := hmul (k0 + 1) (n / (k0 + 1)) (n % (k0 + 1))
      rwa [show n / (k0 + 1) * (k0 + 1) + n % (k0 + 1) = n by rw [mul_comm]; exact hdm] at this
    have hur : u (n % (k0 + 1)) ≤ M :=
      Finset.single_le_sum (f := u) (fun r _ => hnn r) (Finset.mem_range.2 hr)
    have hqk : ((n / (k0 + 1) : ℕ) : ℝ) * ((k0 + 1 : ℕ) : ℝ) ≤ n := by
      have : n / (k0 + 1) * (k0 + 1) ≤ n := Nat.div_mul_le_self n (k0 + 1)
      exact_mod_cast this
    have e1 : ((n / (k0 + 1) : ℕ) : ℝ) * u (k0 + 1) =
        (((n / (k0 + 1) : ℕ) : ℝ) * ((k0 + 1 : ℕ) : ℝ)) * (u (k0 + 1) / ((k0 + 1 : ℕ) : ℝ)) := by
      field_simp
    have e2 := mul_le_mul_of_nonneg_right hqk (div_nonneg (hnn (k0 + 1)) hkpos.le)
    have e3 := mul_le_mul_of_nonneg_left hk0'.le hnpos.le
    have e4 : 2 * M < ε * n := by
      have := (div_lt_iff₀ hε).1 hN
      nlinarith
    rw [show u n / n - g = u n / n - g from rfl, sub_lt_iff_lt_add', div_lt_iff₀ hnpos]
    nlinarith

/-! ## Averages of weighted automata -/

section Aut
variable {P : Type u} (A : WAut P)

theorem runFrom_eq_runG : ∀ (q : P) (l : List Bool), A.runFrom q l = runG A.step q l
  | _, [] => rfl
  | q, b :: l => runFrom_eq_runG (A.step q b) l

theorem runFrom_append (q : P) (x y : List Bool) :
    A.runFrom q (x ++ y) = A.runFrom (A.runFrom q x) y := by
  simp only [runFrom_eq_runG, runG_append]

theorem wsum_append : ∀ (q : P) (x y : List Bool),
    A.wsum q (x ++ y) = A.wsum q x + A.wsum (A.runFrom q x) y
  | _, [], _ => by simp [WAut.wsum, WAut.runFrom]
  | q, b :: x, y => by
    simp only [List.cons_append, WAut.wsum, WAut.runFrom, wsum_append (A.step q b) x y]
    ring

theorem runFrom_mem {S : Finset P} (hcl : ∀ s ∈ S, ∀ b, A.step s b ∈ S) :
    ∀ (q : P) (l : List Bool), q ∈ S → A.runFrom q l ∈ S
  | _, [], h => h
  | q, b :: l, h => runFrom_mem hcl (A.step q b) l (hcl q h b)

/-- The average weight $e_s(J)$ of reading a uniform word from the state `s`. -/
noncomputable def ev (s : P) (J : ℕ) : ℝ := avgL J (fun l => (A.wsum s l : ℝ))

theorem ev_zero (s : P) : ev A s 0 = 0 := by simp [ev, avgL_zero, WAut.wsum]

theorem ev_succ (s : P) (J : ℕ) :
    ev A s (J + 1) = (((A.wt s false : ℝ) + ev A (A.step s false) J) +
      ((A.wt s true : ℝ) + ev A (A.step s true) J)) / 2 := by
  simp only [ev, avgL_succ, WAut.wsum, Nat.cast_add]
  rw [avgL_add, avgL_add, avgL_const, avgL_const]

theorem ev_last (s : P) (J : ℕ) : ev A s (J + 1) = ev A s J +
    avgL J (fun l => ((A.wt (A.runFrom s l) false : ℝ) + A.wt (A.runFrom s l) true) / 2) := by
  unfold ev
  rw [avgL_append J 1, ← avgL_add]
  apply avgL_congr
  intro l _
  rw [avgL_one]
  simp only [wsum_append, WAut.wsum, Nat.cast_add, Nat.cast_zero]
  ring

/-! ### `avgMax`, `avgMin` and subadditivity (Fekete) -/

theorem avgMax_eq (S : Finset P) (J : ℕ) :
    A.avgMax S J = avgL J (fun l => ((S.sup fun s => A.wsum s l : ℕ) : ℝ)) :=
  sum_ofFn_eq_avgL J (fun l => ((S.sup fun s => A.wsum s l : ℕ) : ℝ))

theorem avgMin_eq {S : Finset P} (hne : S.Nonempty) (J : ℕ) :
    A.avgMin S J = avgL J (fun l => ((S.inf' hne fun s => A.wsum s l : ℕ) : ℝ)) := by
  have h1 : A.avgMin S J = avgL J (fun l =>
      ((if h : S.Nonempty then S.inf' h (fun s => A.wsum s l) else 0 : ℕ) : ℝ)) :=
    sum_ofFn_eq_avgL J (fun l =>
      ((if h : S.Nonempty then S.inf' h (fun s => A.wsum s l) else 0 : ℕ) : ℝ))
  rw [h1]
  apply avgL_congr
  intro l _
  simp [hne]

theorem avgMax_nonneg (S : Finset P) (J : ℕ) : 0 ≤ A.avgMax S J := by
  rw [avgMax_eq]
  apply avgL_nonneg
  intro l _
  positivity

theorem sup_append_le {S : Finset P} (hcl : ∀ s ∈ S, ∀ b, A.step s b ∈ S) (x y : List Bool) :
    (S.sup fun s => A.wsum s (x ++ y)) ≤ (S.sup fun s => A.wsum s x) + (S.sup fun s => A.wsum s y) := by
  apply Finset.sup_le
  intro s hs
  rw [wsum_append]
  exact add_le_add (Finset.le_sup (f := fun s => A.wsum s x) hs)
    (Finset.le_sup (f := fun s => A.wsum s y) (runFrom_mem A hcl s x hs))

/-- `avgMax` is subadditive (on a closed set). -/
theorem avgMax_subadd {S : Finset P} (hcl : ∀ s ∈ S, ∀ b, A.step s b ∈ S) (m n : ℕ) :
    A.avgMax S (m + n) ≤ A.avgMax S m + A.avgMax S n := by
  simp only [avgMax_eq]
  rw [avgL_append]
  calc avgL m (fun x => avgL n (fun y => ((S.sup fun s => A.wsum s (x ++ y) : ℕ) : ℝ)))
      ≤ avgL m (fun x => ((S.sup fun s => A.wsum s x : ℕ) : ℝ) +
          avgL n (fun y => ((S.sup fun s => A.wsum s y : ℕ) : ℝ))) := by
        apply avgL_mono
        intro x _
        calc avgL n (fun y => ((S.sup fun s => A.wsum s (x ++ y) : ℕ) : ℝ))
            ≤ avgL n (fun y => ((S.sup fun s => A.wsum s x : ℕ) : ℝ) +
                ((S.sup fun s => A.wsum s y : ℕ) : ℝ)) := by
              apply avgL_mono
              intro y _
              exact_mod_cast sup_append_le A hcl x y
          _ = _ := by rw [avgL_add, avgL_const]
    _ = _ := by rw [avgL_add, avgL_const]

theorem gB_le_div (S : Finset P) (J : ℕ) : A.gB S ≤ A.avgMax S (J + 1) / (J + 1) := by
  unfold WAut.gB
  refine ciInf_le ⟨0, ?_⟩ J
  rintro _ ⟨i, rfl⟩
  exact div_nonneg (avgMax_nonneg A S _) (by positivity)

theorem gB_nonneg (S : Finset P) : 0 ≤ A.gB S := by
  unfold WAut.gB
  apply le_ciInf
  intro J
  exact div_nonneg (avgMax_nonneg A S _) (by positivity)

/-- Fekete: on a closed set, $\mathrm{avgMax}(J)/J \to g_S$. -/
theorem tendsto_avgMax {S : Finset P} (hcl : ∀ s ∈ S, ∀ b, A.step s b ∈ S) :
    Tendsto (fun J : ℕ => A.avgMax S J / J) atTop (𝓝 (A.gB S)) :=
  fekete (u := fun J => A.avgMax S J) (avgMax_subadd A hcl) (avgMax_nonneg A S)

variable [Fintype P]

/-- The maximum weight $w_{\max}$. -/
def wmax : ℕ := Finset.univ.sup (fun x : P × Bool => A.wt x.1 x.2)

theorem wt_le (q : P) (b : Bool) : A.wt q b ≤ wmax A :=
  Finset.le_sup (f := fun x : P × Bool => A.wt x.1 x.2) (Finset.mem_univ (q, b))

theorem wt_le_real (q : P) (b : Bool) : (A.wt q b : ℝ) ≤ wmax A := by
  exact_mod_cast wt_le A q b

/-- Core of the bound on oscillation: $\lvert e_s(J) - e_t(J)\rvert \le w_{\max}\,\mathbb E[\min(\tau_t, J)]$. -/
theorem osc_hit [DecidableEq P] (t : P) : ∀ (J : ℕ) (s : P),
    |ev A s J - ev A t J| ≤ wmax A * avgL J (fun l => (hitG A.step (· = t) s l : ℝ)) := by
  intro J
  induction J with
  | zero => intro s; simp [ev_zero, avgL_zero, hitG]
  | succ J ih =>
    intro s
    by_cases hs : s = t
    · subst hs
      simp only [sub_self, abs_zero]
      apply mul_nonneg (Nat.cast_nonneg _)
      apply avgL_nonneg
      intro l _
      positivity
    · rw [hitG_cons_avg A.step (· = t) s hs J, ev_succ A s J, ev_last A t J]
      have i0 := abs_le.1 (ih (A.step s false))
      have i1 := abs_le.1 (ih (A.step s true))
      have w0 := wt_le_real A s false
      have w1 := wt_le_real A s true
      have y0 : 0 ≤ avgL J (fun l => ((A.wt (A.runFrom t l) false : ℝ) +
          A.wt (A.runFrom t l) true) / 2) := by
        apply avgL_nonneg; intro l _; positivity
      have y1 : avgL J (fun l => ((A.wt (A.runFrom t l) false : ℝ) +
          A.wt (A.runFrom t l) true) / 2) ≤ wmax A := by
        apply avgL_le_const; intro l _
        have := wt_le_real A (A.runFrom t l) false
        have := wt_le_real A (A.runFrom t l) true
        linarith
      have z0 : (0 : ℝ) ≤ A.wt s false := Nat.cast_nonneg _
      have z1 : (0 : ℝ) ≤ A.wt s true := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> nlinarith

/-- Within a bottom class, the oscillation of $e_s(J)$ is bounded (independently of $J$). -/
theorem bottom_osc {S : Finset P} (hS : A.Bottom S) {r : P} (hr : r ∈ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ J, ∀ s ∈ S, |ev A s J - ev A r J| ≤ B := by
  classical
  obtain ⟨m, hm⟩ := exists_uniform_len (fun (a : P) w => runG A.step a w = r) (· ∈ S)
    (fun a ha => by
      obtain ⟨w, hw⟩ := hS.2.2.2 a ha r hr
      exact ⟨w, by rwa [← runFrom_eq_runG]⟩)
  refine ⟨wmax A * (m * 2 ^ m), by positivity, fun J s hs => ?_⟩
  refine (osc_hit A r J s).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact hitG_bound A.step (· = r) (· ∈ S) (fun a b ha => hS.2.2.1 a ha b) m hm J s hs

/-- Upper bound on the variance: $\mathbb E[(W_s - e_s(J))^2] \le J(w_{\max} + 2B)^2$ (recursion on the first letter). -/
theorem var_bound {S : Finset P} (hcl : ∀ s ∈ S, ∀ b, A.step s b ∈ S) {r : P} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ J, ∀ s ∈ S, |ev A s J - ev A r J| ≤ B) :
    ∀ J, ∀ s ∈ S, avgL J (fun l => ((A.wsum s l : ℝ) - ev A s J) ^ 2) ≤
      J * ((wmax A : ℝ) + 2 * B) ^ 2 := by
  intro J
  induction J with
  | zero => intro s _; simp [avgL_zero, ev_zero, WAut.wsum]
  | succ J ih =>
    intro s hs
    have hcons : ∀ b : Bool,
        avgL J (fun l => ((A.wsum s (b :: l) : ℝ) - ev A s (J + 1)) ^ 2) =
          avgL J (fun l => ((A.wsum (A.step s b) l : ℝ) - ev A (A.step s b) J) ^ 2) +
            ((A.wt s b : ℝ) + ev A (A.step s b) J - ev A s (J + 1)) ^ 2 := by
      intro b
      rw [← avgL_sq_shift J (fun l => (A.wsum (A.step s b) l : ℝ)) (ev A (A.step s b) J)
        ((A.wt s b : ℝ) + ev A (A.step s b) J - ev A s (J + 1)) rfl]
      apply avgL_congr
      intro l _
      simp only [WAut.wsum, Nat.cast_add]
      ring
    rw [avgL_succ, hcons false, hcons true]
    have v0 := ih (A.step s false) (hcl s hs false)
    have v1 := ih (A.step s true) (hcl s hs true)
    have e0 := abs_le.1 (hB J (A.step s false) (hcl s hs false))
    have e1 := abs_le.1 (hB J (A.step s true) (hcl s hs true))
    have w0 := wt_le_real A s false
    have w1 := wt_le_real A s true
    have z0 : (0 : ℝ) ≤ A.wt s false := Nat.cast_nonneg _
    have z1 : (0 : ℝ) ≤ A.wt s true := Nat.cast_nonneg _
    have hE := ev_succ A s J
    have hW : (0 : ℝ) ≤ wmax A := Nat.cast_nonneg _
    have c0 : ((A.wt s false : ℝ) + ev A (A.step s false) J - ev A s (J + 1)) ^ 2 ≤
        ((wmax A : ℝ) + 2 * B) ^ 2 := by
      apply sq_le_sq' <;> linarith
    have c1 : ((A.wt s true : ℝ) + ev A (A.step s true) J - ev A s (J + 1)) ^ 2 ≤
        ((wmax A : ℝ) + 2 * B) ^ 2 := by
      apply sq_le_sq' <;> linarith
    push_cast
    linarith

/-- The mean deviation of the weight of each state from its mean is sublinear. -/
theorem dev_subl {S : Finset P} (hcl : ∀ s ∈ S, ∀ b, A.step s b ∈ S) {r : P} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ J, ∀ s ∈ S, |ev A s J - ev A r J| ≤ B) {s : P} (hs : s ∈ S) :
    Subl (fun J => avgL J (fun l => |(A.wsum s l : ℝ) - ev A s J|)) := by
  intro δ hδ
  set K : ℝ := ((wmax A : ℝ) + 2 * B) ^ 2 with hK
  have hK0 : 0 ≤ K := sq_nonneg _
  refine ⟨δ + K / δ, fun J => ?_⟩
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have ha : 0 < δ * ((J : ℝ) + 1) := by positivity
  have hV := var_bound A hcl hB0 hB J s hs
  have hinv : 0 ≤ (δ * ((J : ℝ) + 1))⁻¹ := inv_nonneg.2 ha.le
  have h1 : avgL J (fun l => |(A.wsum s l : ℝ) - ev A s J|) ≤
      δ * ((J : ℝ) + 1) + (δ * ((J : ℝ) + 1))⁻¹ *
        avgL J (fun l => ((A.wsum s l : ℝ) - ev A s J) ^ 2) := by
    calc avgL J (fun l => |(A.wsum s l : ℝ) - ev A s J|)
        ≤ avgL J (fun l => δ * ((J : ℝ) + 1) +
            (δ * ((J : ℝ) + 1))⁻¹ * ((A.wsum s l : ℝ) - ev A s J) ^ 2) := by
          apply avgL_mono
          intro l _
          exact abs_le_add_inv_mul_sq ha
      _ = _ := by rw [avgL_add, avgL_const, avgL_mul]
  have h2 : (δ * ((J : ℝ) + 1))⁻¹ * (J * K) ≤ K / δ := by
    rw [← div_eq_inv_mul, div_le_div_iff₀ ha hδ]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left hV hinv
  rw [← hK] at h3
  nlinarith

/-- On a bottom class, $\mathrm{avgMax} - \mathrm{avgMin}$ is sublinear. -/
theorem maxmin_tendsto {S : Finset P} (hS : A.Bottom S) :
    Tendsto (fun J : ℕ => (A.avgMax S J - A.avgMin S J) / J) atTop (𝓝 0) := by
  classical
  obtain ⟨r, hr⟩ := hS.1
  obtain ⟨B, hB0, hB⟩ := bottom_osc A hS hr
  have hcl := hS.2.2.1
  apply Subl.tendsto
  · intro J
    rw [avgMax_eq, avgMin_eq A hS.1, ← avgL_sub]
    apply avgL_nonneg
    intro l _
    have : S.inf' hS.1 (fun s => A.wsum s l) ≤ S.sup (fun s => A.wsum s l) :=
      (Finset.inf'_le _ hr).trans (Finset.le_sup (f := fun s => A.wsum s l) hr)
    have : ((S.inf' hS.1 fun s => A.wsum s l : ℕ) : ℝ) ≤ ((S.sup fun s => A.wsum s l : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  · refine Subl.mono (y := fun J => 2 * B +
      (∑ p ∈ S, avgL J (fun l => |(A.wsum p l : ℝ) - ev A p J|) +
        ∑ p ∈ S, avgL J (fun l => |(A.wsum p l : ℝ) - ev A p J|))) ?_ ?_
    · intro J
      have e : 2 * B + (∑ p ∈ S, avgL J (fun l => |(A.wsum p l : ℝ) - ev A p J|) +
          ∑ p ∈ S, avgL J (fun l => |(A.wsum p l : ℝ) - ev A p J|)) =
          avgL J (fun l => 2 * B + (∑ p ∈ S, |(A.wsum p l : ℝ) - ev A p J| +
            ∑ p ∈ S, |(A.wsum p l : ℝ) - ev A p J|)) := by
        rw [avgL_add, avgL_const, avgL_add, avgL_sum]
      rw [e, avgMax_eq, avgMin_eq A hS.1, ← avgL_sub]
      apply avgL_mono
      intro l _
      obtain ⟨p1, hp1, h1⟩ := Finset.exists_mem_eq_sup S hS.1 (fun s => A.wsum s l)
      obtain ⟨p2, hp2, h2⟩ := Finset.exists_mem_eq_inf' hS.1 (fun s => A.wsum s l)
      rw [h1, h2]
      have b1 := abs_le.1 (hB J p1 hp1)
      have b2 := abs_le.1 (hB J p2 hp2)
      have d1 := Finset.single_le_sum (f := fun p => |(A.wsum p l : ℝ) - ev A p J|)
        (fun _ _ => abs_nonneg _) hp1
      have d2 := Finset.single_le_sum (f := fun p => |(A.wsum p l : ℝ) - ev A p J|)
        (fun _ _ => abs_nonneg _) hp2
      have a1 := le_abs_self ((A.wsum p1 l : ℝ) - ev A p1 J)
      have a2 := neg_abs_le ((A.wsum p2 l : ℝ) - ev A p2 J)
      linarith
    · exact (Subl.const _).add ((Subl.sum S fun p hp => dev_subl A hcl hB0 hB hp).add
        (Subl.sum S fun p hp => dev_subl A hcl hB0 hB hp))

/-! ### Absorption (the ergodic estimate (a)) -/

/-- From a reachable state one can enter a reachable bottom class (the reachable set of a point whose reachable set has minimal size). -/
theorem exists_bottom_reach {p : P} (hp : A.Reachable p) :
    ∃ S, A.Bottom S ∧ ∃ w, A.runFrom p w ∈ S := by
  classical
  let Rch : P → Finset P := fun q => Finset.univ.filter (fun t => ∃ w, A.runFrom q w = t)
  have mem_Rch : ∀ q t, t ∈ Rch q ↔ ∃ w, A.runFrom q w = t := by
    intro q t; simp [Rch]
  have self_mem : ∀ q, q ∈ Rch q := fun q => (mem_Rch q q).2 ⟨[], rfl⟩
  have trans_mem : ∀ q t, t ∈ Rch q → Rch t ⊆ Rch q := by
    intro q t ht x hx
    obtain ⟨w1, rfl⟩ := (mem_Rch q t).1 ht
    obtain ⟨w2, rfl⟩ := (mem_Rch _ x).1 hx
    exact (mem_Rch q _).2 ⟨w1 ++ w2, runFrom_append A q w1 w2⟩
  obtain ⟨q, hq, hmin⟩ :=
    Finset.exists_min_image (Rch p) (fun q => (Rch q).card) ⟨p, self_mem p⟩
  obtain ⟨w0, hw0⟩ := (mem_Rch p q).1 hq
  refine ⟨Rch q, ⟨⟨q, self_mem q⟩, ?_, ?_, ?_⟩, ⟨w0, by rw [hw0]; exact self_mem q⟩⟩
  · obtain ⟨u, hu⟩ := hp
    exact ⟨u ++ w0, by rw [runFrom_append, hu, hw0]; exact self_mem q⟩
  · intro s hs b
    obtain ⟨w, rfl⟩ := (mem_Rch q s).1 hs
    exact (mem_Rch q _).2 ⟨w ++ [b], by rw [runFrom_append]; rfl⟩
  · intro s hs t ht
    have hsub : Rch s ⊆ Rch q := trans_mem q s hs
    have hs' : s ∈ Rch p := trans_mem p q hq hs
    have heq : Rch s = Rch q := Finset.eq_of_subset_of_card_le hsub (hmin s hs')
    have ht' : t ∈ Rch s := by rw [heq]; exact ht
    exact (mem_Rch s t).1 ht'

/-- The transition taking the image of a set of states. -/
def imgStep [DecidableEq P] (X : Finset P) (b : Bool) : Finset P := X.image (A.step · b)

omit [Fintype P] in
theorem runG_imgStep [DecidableEq P] : ∀ (X : Finset P) (w : List Bool),
    runG (imgStep A) X w = X.image (fun s => A.runFrom s w)
  | X, [] => by simp [runG, WAut.runFrom]
  | X, b :: w => by
    show runG (imgStep A) (imgStep A X b) w = _
    rw [runG_imgStep (imgStep A X b) w, imgStep, Finset.image_image]
    rfl

/-- One step of the maximal weight over a set: $\max_{s\in X}W_s(b\,l) \le w_{\max} + \max_{s \in Xb}W_s(l)$. -/
theorem phi_succ_le [DecidableEq P] (X : Finset P) (J : ℕ) :
    avgL (J + 1) (fun l => ((X.sup fun s => A.wsum s l : ℕ) : ℝ)) ≤
      wmax A + (avgL J (fun l => (((imgStep A X false).sup fun s => A.wsum s l : ℕ) : ℝ)) +
        avgL J (fun l => (((imgStep A X true).sup fun s => A.wsum s l : ℕ) : ℝ))) / 2 := by
  rw [avgL_succ]
  have hb : ∀ b : Bool, avgL J (fun l => ((X.sup fun s => A.wsum s (b :: l) : ℕ) : ℝ)) ≤
      wmax A + avgL J (fun l => (((imgStep A X b).sup fun s => A.wsum s l : ℕ) : ℝ)) := by
    intro b
    calc avgL J (fun l => ((X.sup fun s => A.wsum s (b :: l) : ℕ) : ℝ))
        ≤ avgL J (fun l => (wmax A : ℝ) +
            (((imgStep A X b).sup fun s => A.wsum s l : ℕ) : ℝ)) := by
          apply avgL_mono
          intro l _
          have : (X.sup fun s => A.wsum s (b :: l)) ≤
              wmax A + (imgStep A X b).sup fun s => A.wsum s l := by
            apply Finset.sup_le
            intro s hs
            simp only [WAut.wsum]
            exact add_le_add (wt_le A s b)
              (Finset.le_sup (f := fun s => A.wsum s l) (Finset.mem_image_of_mem _ hs))
          exact_mod_cast this
      _ = _ := by rw [avgL_add, avgL_const]
  have h0 := hb false
  have h1 := hb true
  linarith

/-- Recursion for absorption: if $\Phi_U(J) \le J\gamma + C$ on $U$, then for every $X$,
$\Phi_X(J) \le J\gamma + C + w_{\max}\,\mathbb E[\text{the time at which the image of $X$ enters $U$}]$. -/
theorem phi_absorb [DecidableEq P] (U : Finset P) (G : Finset P → Prop) [DecidablePred G]
    (hG : ∀ X, G X → X ⊆ U) {γ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hU : ∀ J : ℕ, avgL J (fun l => ((U.sup fun s => A.wsum s l : ℕ) : ℝ)) ≤ J * γ + C) :
    ∀ (J : ℕ) (X : Finset P), avgL J (fun l => ((X.sup fun s => A.wsum s l : ℕ) : ℝ)) ≤
      J * γ + C + wmax A * avgL J (fun l => (hitG (imgStep A) G X l : ℝ)) := by
  intro J
  induction J with
  | zero =>
    intro X
    have h0 : (X.sup fun s => A.wsum s []) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ => by simp [WAut.wsum])
    simp [avgL_zero, h0, hitG, hC]
  | succ J ih =>
    intro X
    have hW : (0 : ℝ) ≤ wmax A := Nat.cast_nonneg _
    by_cases hX : G X
    · have h1 : avgL (J + 1) (fun l => ((X.sup fun s => A.wsum s l : ℕ) : ℝ)) ≤
          avgL (J + 1) (fun l => ((U.sup fun s => A.wsum s l : ℕ) : ℝ)) := by
        apply avgL_mono
        intro l _
        exact_mod_cast Finset.sup_mono (hG X hX)
      have h2 := hU (J + 1)
      have h3 : 0 ≤ avgL (J + 1) (fun l => (hitG (imgStep A) G X l : ℝ)) := by
        apply avgL_nonneg; intro l _; positivity
      have h4 := mul_nonneg hW h3
      linarith
    · rw [hitG_cons_avg (imgStep A) G X hX J]
      have h1 := phi_succ_le A X J
      have i0 := ih (imgStep A X false)
      have i1 := ih (imgStep A X true)
      push_cast
      linarith

omit [Fintype P] in
/-- All reachable states can be sent into $U$ simultaneously by one word. -/
theorem exists_word_all [DecidableEq P] (U : Finset P) (hUcl : ∀ s ∈ U, ∀ b, A.step s b ∈ U)
    (R : Finset P) (hRcl : ∀ s ∈ R, ∀ b, A.step s b ∈ R) (hR : ∀ s ∈ R, ∃ w, A.runFrom s w ∈ U) :
    ∀ X : Finset P, X ⊆ R → ∃ w, ∀ s ∈ X, A.runFrom s w ∈ U := by
  intro X
  induction X using Finset.induction_on with
  | empty => intro _; exact ⟨[], by simp⟩
  | insert a X ha ih =>
    intro hX
    obtain ⟨w, hw⟩ := ih ((Finset.subset_insert a X).trans hX)
    have haR : A.runFrom a w ∈ R := runFrom_mem A hRcl a w (hX (Finset.mem_insert_self a X))
    obtain ⟨w', hw'⟩ := hR _ haR
    refine ⟨w ++ w', fun s hs => ?_⟩
    rw [runFrom_append]
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hw'
    · exact runFrom_mem A hUcl _ w' (hw s hs)

theorem dev_subl_bottom {S : Finset P} (hS : A.Bottom S) {p : P} (hp : p ∈ S) :
    Subl (fun J => avgL J (fun l => |(A.wsum p l : ℝ) - ev A p J|)) := by
  obtain ⟨B, hB0, hB⟩ := bottom_osc A hS hp
  exact dev_subl A hS.2.2.1 hB0 hB hp

/-- On the union $U$ of the bottom classes, $\Phi_U(J) \le J(g_{\max} + \varepsilon) + C$ (the concentration of each $W_p$ and Fekete). -/
theorem phiU_bound [DecidableEq P] (Bots : Finset (Finset P)) (hBots : ∀ S ∈ Bots, A.Bottom S)
    {g : ℝ} (hmax : ∀ S ∈ Bots, A.gB S ≤ g) (hne : (Bots.biUnion id).Nonempty) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ J : ℕ,
      avgL J (fun l => (((Bots.biUnion id).sup fun s => A.wsum s l : ℕ) : ℝ)) ≤
        J * (g + ε) + C := by
  have hXs : Subl (fun J => ∑ S ∈ Bots, |A.avgMax S J - A.gB S * J| +
      ∑ S ∈ Bots, ∑ p ∈ S, avgL J (fun l => |(A.wsum p l : ℝ) - ev A p J|)) :=
    (Subl.sum Bots fun S hS => subl_of_tendsto (tendsto_avgMax A (hBots S hS).2.2.1)).add
      (Subl.sum Bots fun S hS => Subl.sum S fun p hp => dev_subl_bottom A (hBots S hS) hp)
  obtain ⟨C, hC⟩ := hXs ε hε
  refine ⟨max C 0, le_max_right _ _, fun J => ?_⟩
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have e : (J : ℝ) * g + (∑ S ∈ Bots, |A.avgMax S J - A.gB S * J| +
      ∑ S ∈ Bots, ∑ p ∈ S, avgL J (fun l => |(A.wsum p l : ℝ) - ev A p J|)) =
      avgL J (fun l => ((J : ℝ) * g + ∑ S ∈ Bots, |A.avgMax S J - A.gB S * J|) +
        ∑ S ∈ Bots, ∑ p ∈ S, |(A.wsum p l : ℝ) - ev A p J|) := by
    rw [avgL_add, avgL_const, avgL_sum]
    simp only [avgL_sum]
    ring
  have key : avgL J (fun l => (((Bots.biUnion id).sup fun s => A.wsum s l : ℕ) : ℝ)) ≤
      (J : ℝ) * g + (∑ S ∈ Bots, |A.avgMax S J - A.gB S * J| +
        ∑ S ∈ Bots, ∑ p ∈ S, avgL J (fun l => |(A.wsum p l : ℝ) - ev A p J|)) := by
    rw [e]
    apply avgL_mono
    intro l _
    obtain ⟨p, hpU, hp⟩ := Finset.exists_mem_eq_sup _ hne (fun s => A.wsum s l)
    have hp' : ((Bots.biUnion id).sup fun s => A.wsum s l) = A.wsum p l := hp
    rw [hp']
    obtain ⟨S, hSB, hpS⟩ := Finset.mem_biUnion.1 hpU
    have hpS' : p ∈ S := hpS
    have hev : ev A p J ≤ A.avgMax S J := by
      rw [avgMax_eq]
      apply avgL_mono
      intro l' _
      exact_mod_cast Finset.le_sup (f := fun s => A.wsum s l') hpS'
    have hS1 := le_abs_self (A.avgMax S J - A.gB S * J)
    have hS2 : |A.avgMax S J - A.gB S * J| ≤ ∑ S ∈ Bots, |A.avgMax S J - A.gB S * J| :=
      Finset.single_le_sum (f := fun S => |A.avgMax S J - A.gB S * J|)
        (fun _ _ => abs_nonneg _) hSB
    have hg : A.gB S * J ≤ g * J := mul_le_mul_of_nonneg_right (hmax S hSB) hJ0
    have hd1 : |(A.wsum p l : ℝ) - ev A p J| ≤ ∑ q ∈ S, |(A.wsum q l : ℝ) - ev A q J| :=
      Finset.single_le_sum (f := fun q => |(A.wsum q l : ℝ) - ev A q J|)
        (fun _ _ => abs_nonneg _) hpS'
    have hd2 : ∑ q ∈ S, |(A.wsum q l : ℝ) - ev A q J| ≤
        ∑ S' ∈ Bots, ∑ q ∈ S', |(A.wsum q l : ℝ) - ev A q J| :=
      Finset.single_le_sum (f := fun S' => ∑ q ∈ S', |(A.wsum q l : ℝ) - ev A q J|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hSB
    have hw := le_abs_self ((A.wsum p l : ℝ) - ev A p J)
    linarith
  have h1 := hC J
  have h2 : C ≤ max C 0 := le_max_left _ _
  linarith

end Aut

end UCM2

open UCM2

namespace WAut
variable {P : Type u} [Fintype P] (A : WAut P)

/-- Module `U_CM2`: the ergodic estimate (b) of the written proof. -/
theorem lemmaE_bottom {S : Finset P} (hS : A.Bottom S) :
    Filter.Tendsto (fun J : ℕ => A.avgMax S J / J) Filter.atTop (nhds (A.gB S)) ∧
      Filter.Tendsto (fun J : ℕ => A.avgMin S J / J) Filter.atTop (nhds (A.gB S)) := by
  have h1 := tendsto_avgMax A hS.2.2.1
  refine ⟨h1, ?_⟩
  have h2 := h1.sub (maxmin_tendsto A hS)
  rw [sub_zero] at h2
  refine Filter.Tendsto.congr (fun J => ?_) h2
  ring

/-- Module `U_CM2`: the ergodic estimate (a) of the written proof (all reachable states). -/
theorem lemmaE_all (ε : ℝ) (hε : 0 < ε) :
    ∃ J0, ∀ J, J0 ≤ J → ∀ R : Finset P, (∀ s, s ∈ R ↔ A.Reachable s) → ∃ S, A.Bottom S ∧
      A.avgMax R J ≤ J * (A.gB S + ε) := by
  classical
  let Bots : Finset (Finset P) := Finset.univ.filter (fun S => A.Bottom S)
  have hBots : ∀ S ∈ Bots, A.Bottom S := fun S hS => (Finset.mem_filter.1 hS).2
  have hstart : A.Reachable A.start := ⟨[], rfl⟩
  obtain ⟨S0, hS0, -⟩ := exists_bottom_reach A hstart
  have hS0B : S0 ∈ Bots := Finset.mem_filter.2 ⟨Finset.mem_univ _, hS0⟩
  obtain ⟨Sst, hSst, hmax⟩ := Finset.exists_max_image Bots (fun S => A.gB S) ⟨S0, hS0B⟩
  let U : Finset P := Bots.biUnion id
  have memU : ∀ p, p ∈ U ↔ ∃ S ∈ Bots, p ∈ S := fun p => by simp [U]
  have hUcl : ∀ s ∈ U, ∀ b, A.step s b ∈ U := by
    intro s hs b
    obtain ⟨S, hSB, hsS⟩ := (memU s).1 hs
    exact (memU _).2 ⟨S, hSB, (hBots S hSB).2.2.1 s hsS b⟩
  have hUne : U.Nonempty := by
    obtain ⟨p, hp⟩ := hS0.1
    exact ⟨p, (memU p).2 ⟨S0, hS0B, hp⟩⟩
  obtain ⟨C1, hC1, hΦU⟩ :=
    phiU_bound A Bots hBots (g := A.gB Sst) hmax hUne (ε := ε / 2) (by positivity)
  let R0 : Finset P := Finset.univ.filter (fun s => A.Reachable s)
  have memR0 : ∀ s, s ∈ R0 ↔ A.Reachable s := fun s => by simp [R0]
  have hR0cl : ∀ s ∈ R0, ∀ b, A.step s b ∈ R0 := by
    intro s hs b
    obtain ⟨u, hu⟩ := (memR0 s).1 hs
    exact (memR0 _).2 ⟨u ++ [b], by rw [runFrom_append, hu]; rfl⟩
  have hR0U : ∀ s ∈ R0, ∃ w, A.runFrom s w ∈ U := by
    intro s hs
    obtain ⟨S, hS, w, hw⟩ := exists_bottom_reach A ((memR0 s).1 hs)
    exact ⟨w, (memU _).2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩, hw⟩⟩
  have hwords : ∀ X : Finset P, X ⊆ R0 → ∃ w, runG (imgStep A) X w ⊆ U := by
    intro X hX
    obtain ⟨w, hw⟩ := exists_word_all A U hUcl R0 hR0cl hR0U X hX
    refine ⟨w, ?_⟩
    rw [runG_imgStep]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact hw x hx
  obtain ⟨m, hm⟩ :=
    exists_uniform_len (fun (X : Finset P) w => runG (imgStep A) X w ⊆ U) (· ⊆ R0) hwords
  have hYcl : ∀ (X : Finset P) (b : Bool), X ⊆ R0 → imgStep A X b ⊆ R0 := by
    intro X b hX y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact hR0cl x (hX hx) b
  have hγ : 0 ≤ A.gB Sst + ε / 2 := by have := gB_nonneg A Sst; linarith
  have hΦ := phi_absorb A U (fun X => X ⊆ U) (fun X h => h) hγ hC1 hΦU
  have hHit := hitG_bound (imgStep A) (fun X => X ⊆ U) (· ⊆ R0) hYcl m hm
  obtain ⟨J0, hJ0⟩ := exists_nat_ge ((C1 + wmax A * (m * 2 ^ m)) / (ε / 2))
  refine ⟨J0, fun J hJ R hR => ⟨Sst, hBots Sst hSst, ?_⟩⟩
  have hReq : R = R0 := Finset.ext fun s => by rw [hR, memR0]
  subst hReq
  rw [avgMax_eq]
  have h1 := hΦ J R0
  have h2 := hHit J R0 (Finset.Subset.refl _)
  have hW : (0 : ℝ) ≤ wmax A := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_left h2 hW
  have hJJ : (J0 : ℝ) ≤ J := by exact_mod_cast hJ
  have h4 : C1 + wmax A * (m * 2 ^ m) ≤ J * (ε / 2) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 2)).1 hJ0
    nlinarith
  linarith

end WAut

end Collatz.Buchi.R3.Z01
