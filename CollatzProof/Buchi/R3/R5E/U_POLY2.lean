/-
The module `U_POLY2` of `R3/R5E`.
Proves `freqSet_eq_hull` without any unproved placeholder.

Route (the second half of `e2_1_stmt` in the written proof; a route without lifting measures):
* (⊇): the periodic label sequence of a closed walk is a point of $\Sigma_g$ (`closedWalk_mem`), and the frequencies of
  the uniform measure on it are those of the word (`invOn_periodic`). The set of frequencies is convex (`freqSet_convex`).
* (⊆): the label count of a walk of length $L$ splits into a sum of label counts of closed walks of length $\le V$ and a remainder of length $< V$ (strong
  induction removing closed walks one at a time by pigeonhole, `UPOLY2.decomp`). Hence the frequencies of the head of length $L \ge V$ of a point $\omega$ of
  $\Sigma_g$ are within $V/L$ of the convex hull (in the sup norm) (`UPOLY2.near_hull`). By invariance $\varphi(\nu) = \int \mathrm{wordFreq}(\omega, L)\,d\nu$
  (`UPOLY2.integral_wordFreq_vec`), so $\varphi(\nu)$ lies in the closed $V/L$-thickening of the convex hull (the Jensen form `Convex.integral_mem`).
  By $L \to \infty$ and the closedness of the convex hull of a finite set, $\varphi(\nu)$ is in the convex hull.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_POLY1
import CollatzProof.Buchi.R3.R5E.U_GR1
import CollatzProof.Buchi.R3.R5E.U_ST
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UPOLY2

/-! ## Count vectors -/

/-- The number of letters $s$ in the head of length $L$ (a real vector). -/
noncomputable def cnt {n : ℕ} (w : ℕ → Fin n) (L : ℕ) : Fin n → ℝ :=
  fun s => ∑ i ∈ Finset.range L, if w i = s then (1 : ℝ) else 0

lemma cnt_eq_card {n : ℕ} (w : ℕ → Fin n) (L : ℕ) (s : Fin n) :
    cnt w L s = (((Finset.range L).filter (fun i => w i = s)).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  rfl

lemma wordFreq_eq {n : ℕ} (w : ℕ → Fin n) (L : ℕ) (s : Fin n) :
    wordFreq w L s = cnt w L s / L := by
  rw [cnt_eq_card]; rfl

lemma cnt_nonneg_le {n : ℕ} (w : ℕ → Fin n) (L : ℕ) (s : Fin n) :
    0 ≤ cnt w L s ∧ cnt w L s ≤ L := by
  rw [cnt_eq_card]
  refine ⟨by positivity, ?_⟩
  have := Finset.card_filter_le (Finset.range L) (fun i => w i = s)
  rw [Finset.card_range] at this
  exact_mod_cast this

lemma cnt_add {n : ℕ} (w : ℕ → Fin n) (a b : ℕ) :
    cnt w (a + b) = cnt w a + cnt (fun i => w (a + i)) b := by
  funext s
  simp only [cnt, Pi.add_apply]
  rw [Finset.sum_range_add]

lemma cnt_congr {n : ℕ} (w w' : ℕ → Fin n) (L : ℕ) (h : ∀ i < L, w i = w' i) :
    cnt w L = cnt w' L := by
  funext s
  simp only [cnt]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

lemma wordFreq_nonneg_le {n : ℕ} (w : ℕ → Fin n) (L : ℕ) (s : Fin n) :
    0 ≤ wordFreq w L s ∧ wordFreq w L s ≤ 1 := by
  rw [wordFreq_eq]
  obtain ⟨h0, h1⟩ := cnt_nonneg_le w L s
  refine ⟨div_nonneg h0 (Nat.cast_nonneg L), ?_⟩
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp
  · exact div_le_one_of_le₀ h1 (Nat.cast_nonneg L)

/-! ## The set of frequencies of closed walks -/

/-- The cube $[0, 1]^n$. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ s, 0 ≤ x s ∧ x s ≤ 1}

lemma cube_convex (n : ℕ) : Convex ℝ (cube n) := by
  intro x hx y hy a b ha hb hab s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨hx0, hx1⟩ := hx s
  obtain ⟨hy0, hy1⟩ := hy s
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]

/-- The set of frequencies of the words of closed walks of length $\le V$. -/
def cycFreq {n V : ℕ} (E : Fin V → Fin n → Fin V → Prop) : Set (Fin n → ℝ) :=
  {φ | ∃ L v w, L ≤ V ∧ IsClosedWalk E L v w ∧ φ = wordFreq w L}

lemma cycFreq_sub_cube {n V : ℕ} (E : Fin V → Fin n → Fin V → Prop) : cycFreq E ⊆ cube n := by
  rintro φ ⟨L, v, w, -, -, rfl⟩ s
  exact wordFreq_nonneg_le w L s

/-- A finite set: the coordinates have the form $a/b$ ($a, b \le V$). -/
lemma cycFreq_finite {n V : ℕ} (E : Fin V → Fin n → Fin V → Prop) : (cycFreq E).Finite := by
  let T : Finset ℝ :=
    (Finset.range (V + 1) ×ˢ Finset.range (V + 1)).image (fun ab : ℕ × ℕ => (ab.1 : ℝ) / ab.2)
  refine (Set.Finite.pi (t := fun _ : Fin n => (T : Set ℝ)) (fun _ => T.finite_toSet)).subset ?_
  rintro φ ⟨L, v, w, hLV, -, rfl⟩
  rw [Set.mem_univ_pi]
  intro s
  have hc := Finset.card_filter_le (Finset.range L) (fun i => w i = s)
  rw [Finset.card_range] at hc
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨(((Finset.range L).filter (fun i => w i = s)).card, L),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩

/-! ## Decomposition of walks (strong induction removing closed walks by pigeonhole) -/

/-- The label count of a walk of length $L$ is $t\,h + r$: $h$ is a point of the convex hull of the frequencies of closed walks (when $t > 0$),
$0 \le r \le L - t$, $L - t < V$. -/
lemma decomp {n V : ℕ} (E : Fin V → Fin n → Fin V → Prop) :
    ∀ (L : ℕ) (v : ℕ → Fin V) (w : ℕ → Fin n), (∀ m < L, E (v m) (w m) (v (m + 1))) →
      ∃ (t : ℕ) (h r : Fin n → ℝ), t ≤ L ∧ L < t + V ∧ (0 < t → h ∈ convexHull ℝ (cycFreq E)) ∧
        (∀ s, 0 ≤ r s ∧ r s ≤ (L : ℝ) - t) ∧ cnt w L = (t : ℝ) • h + r := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro v w hw
  by_cases hLV : L < V
  · refine ⟨0, 0, cnt w L, Nat.zero_le _, by omega, fun h => absurd h (lt_irrefl 0), fun s => ?_, by simp⟩
    simpa using cnt_nonneg_le w L s
  push Not at hLV
  -- Pigeonhole: two of the vertices $v_0, \dots, v_V$ coincide
  obtain ⟨i, j, hij, hjV, hv⟩ : ∃ i j : ℕ, i < j ∧ j ≤ V ∧ v i = v j := by
    obtain ⟨a, b, hab, he⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun a : Fin (V + 1) => v a) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hab) with h | h
    · exact ⟨a, b, h, Nat.lt_succ_iff.mp b.2, he⟩
    · exact ⟨b, a, h, Nat.lt_succ_iff.mp a.2, he.symm⟩
  obtain ⟨l, rfl⟩ : ∃ l, j = i + l := ⟨j - i, by omega⟩
  obtain ⟨R, rfl⟩ : ∃ R, L = i + l + R := ⟨L - (i + l), by omega⟩
  have hl : 1 ≤ l := by omega
  -- The walk with the closed walk $[i, i + l)$ removed
  obtain ⟨v', hv'⟩ : ∃ v' : ℕ → Fin V, ∀ m, v' m = if m < i then v m else v (m + l) := ⟨_, fun _ => rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → Fin n, ∀ m, w' m = if m < i then w m else w (m + l) := ⟨_, fun _ => rfl⟩
  have hwalk' : ∀ m < i + R, E (v' m) (w' m) (v' (m + 1)) := by
    intro m hm
    by_cases hmi : m < i
    · have h1 := hw m (by omega)
      rw [hv' m, hv' (m + 1), hw' m, ite_eq_left hmi, ite_eq_left hmi]
      by_cases hm1 : m + 1 < i
      · rw [ite_eq_left hm1]; exact h1
      · rw [ite_eq_right hm1, show m + 1 + l = i + l by omega, ← hv, show i = m + 1 by omega]
        exact h1
    · rw [hv' m, hv' (m + 1), hw' m, ite_eq_right hmi, ite_eq_right hmi, ite_eq_right (by omega),
        show m + 1 + l = m + l + 1 by omega]
      exact hw (m + l) (by omega)
  have hcnt : cnt w (i + l + R) = cnt w' (i + R) + cnt (fun m => w (i + m)) l := by
    rw [cnt_add w (i + l) R, cnt_add w i l, cnt_add w' i R,
      cnt_congr w' w i (fun m hm => by rw [hw', ite_eq_left hm]),
      cnt_congr (fun m => w' (i + m)) (fun m => w (i + l + m)) R (fun m _ => by
        show w' (i + m) = w (i + l + m)
        rw [hw', ite_eq_right (by omega), show i + m + l = i + l + m by omega])]
    abel
  have hcyc : IsClosedWalk E l (fun m => v (i + m)) (fun m => w (i + m)) := by
    refine ⟨hl, by simpa using hv.symm, fun m hm => ?_⟩
    have := hw (i + m) (by omega)
    show E (v (i + m)) (w (i + m)) (v (i + (m + 1)))
    rw [← Nat.add_assoc]
    exact this
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = wordFreq (fun m => w (i + m)) l := ⟨_, rfl⟩
  have hφS : φ ∈ cycFreq E := ⟨l, _, _, by omega, hcyc, hφdef⟩
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  have hφcnt : cnt (fun m => w (i + m)) l = (l : ℝ) • φ := by
    funext s
    rw [Pi.smul_apply, smul_eq_mul, hφdef, wordFreq_eq]
    field_simp
  obtain ⟨t', h', r', ht'L, hLt', hh', hr', heq'⟩ := ih (i + R) (by omega) v' w' hwalk'
  refine ⟨t' + l, if t' = 0 then φ else ((t' : ℝ) / (t' + l)) • h' + ((l : ℝ) / (t' + l)) • φ, r',
    by omega, by omega, ?_, ?_, ?_⟩
  · intro _
    split_ifs with h0
    · exact subset_convexHull ℝ _ hφS
    · have ht'pos : (0 : ℝ) < t' := by exact_mod_cast Nat.pos_of_ne_zero h0
      refine (convex_convexHull ℝ _) (hh' (Nat.pos_of_ne_zero h0)) (subset_convexHull ℝ _ hφS)
        (by positivity) (by positivity) ?_
      field_simp
  · intro s
    obtain ⟨h1, h2⟩ := hr' s
    refine ⟨h1, ?_⟩
    push_cast at h2 ⊢
    linarith
  · rw [hcnt, heq', hφcnt]
    split_ifs with h0
    · subst h0; simp; abel
    · have ht'pos : (0 : ℝ) < t' := by exact_mod_cast Nat.pos_of_ne_zero h0
      funext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring

/-- For a path label of the presenting graph, the frequencies of its head of length $L \ge V$ are within $V/L$ of the convex hull of the closed-walk frequencies. -/
lemma near_hull {n V : ℕ} (E : Fin V → Fin n → Fin V → Prop) (ω : ℕ → Fin n) (hω : ω ∈ PathLabels V E)
    (L : ℕ) (hL : V ≤ L) (hL1 : 1 ≤ L) :
    wordFreq ω L ∈ Metric.cthickening ((V : ℝ) / L) (convexHull ℝ (cycFreq E)) := by
  obtain ⟨v, hv⟩ := hω
  obtain ⟨t, h, r, htL, hLt, hh, hr, heq⟩ := decomp E L v ω (fun m _ => hv m)
  have ht : 0 < t := by omega
  have hhull := hh ht
  have hcube : h ∈ cube n := convexHull_min (cycFreq_sub_cube E) (cube_convex n) hhull
  refine Metric.mem_cthickening_of_dist_le _ h _ _ hhull ?_
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  refine (dist_pi_le_iff (by positivity)).mpr fun s => ?_
  rw [Real.dist_eq, wordFreq_eq, heq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨h0, h1⟩ := hcube s
  obtain ⟨r0, r1⟩ := hr s
  have htL' : (t : ℝ) ≤ L := by exact_mod_cast htL
  have hLt' : (L : ℝ) < t + V := by exact_mod_cast hLt
  have key : (t * h s + r s) / L - h s = ((t - L) * h s + r s) / L := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos hLpos]
  refine div_le_div_of_nonneg_right ?_ hLpos.le
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr htL') (sub_nonneg.mpr h1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr htL') h0]

/-! ## The frequencies of an invariant measure are the integral of the frequencies of heads -/

lemma iterate_shift {α : Type*} (ω : ℕ → α) (i m : ℕ) : (shiftSeq^[i] ω) m = ω (m + i) := by
  induction i generalizing ω with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

lemma measurableSet_coord {n : ℕ} (i : ℕ) (s : Fin n) : MeasurableSet {ω : ℕ → Fin n | ω i = s} :=
  (measurableSet_singleton s).preimage (measurable_pi_apply (X := fun _ : ℕ => Fin n) i)

lemma wordFreq_fun {n : ℕ} (L : ℕ) (s : Fin n) :
    (fun ω : ℕ → Fin n => wordFreq ω L s) =
      fun ω => (∑ i ∈ Finset.range L, {ω' : ℕ → Fin n | ω' i = s}.indicator (1 : (ℕ → Fin n) → ℝ) ω) / L := by
  funext ω
  rw [wordFreq_eq]
  simp only [cnt, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

lemma integrable_ind {n : ℕ} (ν : Measure (ℕ → Fin n)) [IsFiniteMeasure ν] (i : ℕ) (s : Fin n) :
    Integrable ({ω' : ℕ → Fin n | ω' i = s}.indicator (1 : (ℕ → Fin n) → ℝ)) ν :=
  Integrable.indicator (integrable_const (1 : ℝ) : Integrable (1 : (ℕ → Fin n) → ℝ) ν) (measurableSet_coord i s)

lemma integrable_wordFreq_coord {n : ℕ} (ν : Measure (ℕ → Fin n)) [IsFiniteMeasure ν] (L : ℕ) (s : Fin n) :
    Integrable (fun ω : ℕ → Fin n => wordFreq ω L s) ν := by
  rw [wordFreq_fun]
  exact (integrable_finsetSum _ fun i _ => integrable_ind ν i s).div_const _

lemma integral_wordFreq {n : ℕ} (ν : Measure (ℕ → Fin n)) [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving shiftSeq ν ν) (L : ℕ) (hL : 1 ≤ L) (s : Fin n) :
    ∫ ω, wordFreq ω L s ∂ν = freq ν s := by
  have hi : ∀ i, ∫ ω, {ω' : ℕ → Fin n | ω' i = s}.indicator (1 : (ℕ → Fin n) → ℝ) ω ∂ν = freq ν s := by
    intro i
    rw [integral_indicator_one (measurableSet_coord i s)]
    have hpre : {ω' : ℕ → Fin n | ω' i = s} = shiftSeq^[i] ⁻¹' {ω' | ω' 0 = s} := by
      ext ω
      simp [iterate_shift]
    rw [hpre, measureReal_def, (hmp.iterate i).measure_preimage (measurableSet_coord 0 s).nullMeasurableSet]
    rfl
  rw [wordFreq_fun, integral_div,
    integral_finsetSum _ (fun i _ => integrable_ind ν i s)]
  simp only [hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  field_simp

lemma integral_wordFreq_vec {n : ℕ} (ν : Measure (ℕ → Fin n)) [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving shiftSeq ν ν) (L : ℕ) (hL : 1 ≤ L) :
    ∫ ω, wordFreq ω L ∂ν = freq ν := by
  funext s
  rw [eval_integral (fun s => integrable_wordFreq_coord ν L s) s, integral_wordFreq ν hmp L hL s]

end UPOLY2

/-- With a presenting graph, the set of frequencies is the convex hull of the frequencies of the words of closed walks (of length $\le V$) (the frequencies
of an invariant measure are, by the decomposition into cylinders of length $L$, within $O(V/L)$ of the convex hull, and the convex hull is closed). -/
theorem freqSet_eq_hull {p K M' : ℕ} (G : P2Map p K M') (V : ℕ)
    (E : Fin V → Fin (p ^ K * M') → Fin V → Prop) (hE : SigmaSet G = PathLabels V E) :
    ∃ F : Finset (Fin (p ^ K * M') → ℝ),
      (∀ φ ∈ F, ∃ L v w, L ≤ V ∧ IsClosedWalk E L v w ∧ φ = wordFreq w L) ∧
      FreqSet G = convexHull ℝ (F : Set (Fin (p ^ K * M') → ℝ)) := by
  have hfin := UPOLY2.cycFreq_finite E
  refine ⟨hfin.toFinset, fun φ hφ => hfin.mem_toFinset.mp hφ, ?_⟩
  rw [hfin.coe_toFinset]
  apply Set.Subset.antisymm
  · rintro φ ⟨ν, ⟨hprob, hmp, hnull⟩, rfl⟩
    have := hprob
    have hclosed : IsClosed (convexHull ℝ (UPOLY2.cycFreq E)) := hfin.isClosed_convexHull ℝ
    rw [← hclosed.closure_eq, Metric.closure_eq_iInter_cthickening]
    simp only [Set.mem_iInter]
    intro δ hδ
    obtain ⟨L, hVL, hL1, hLδ⟩ : ∃ L : ℕ, V ≤ L ∧ 1 ≤ L ∧ (V : ℝ) / L ≤ δ := by
      refine ⟨V + ⌈(V : ℝ) / δ⌉₊ + 1, by omega, by omega, ?_⟩
      have hc := Nat.le_ceil ((V : ℝ) / δ)
      have hLpos : (0 : ℝ) < ((V + ⌈(V : ℝ) / δ⌉₊ + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hLpos]
      have h2 : (V : ℝ) / δ ≤ ((V + ⌈(V : ℝ) / δ⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [(Nat.cast_nonneg V : (0 : ℝ) ≤ V)]
      rw [div_le_iff₀ hδ] at h2
      linarith
    refine Metric.cthickening_mono hLδ _ ?_
    rw [← UPOLY2.integral_wordFreq_vec ν hmp L hL1]
    refine Convex.integral_mem ((convex_convexHull ℝ _).cthickening _) Metric.isClosed_cthickening ?_
      (Integrable.of_eval fun s => UPOLY2.integrable_wordFreq_coord ν L s)
    have hae : ∀ᵐ ω ∂ν, ω ∈ SigmaSet G := mem_ae_iff.mpr hnull
    filter_upwards [hae] with ω hω
    rw [hE] at hω
    exact UPOLY2.near_hull E ω hω L hVL hL1
  · refine convexHull_min ?_ (freqSet_convex G)
    rintro φ ⟨L, v, w, -, hcw, rfl⟩
    have hmem := closedWalk_mem E L v w hcw
    rw [← hE] at hmem
    obtain ⟨ν, hν, hfreq⟩ := invOn_periodic G (fun n => w (n % L)) L hcw.1
      (fun n => by show w ((n + L) % L) = w (n % L); rw [Nat.add_mod_right]) hmem
    refine ⟨ν, hν, ?_⟩
    rw [hfreq]
    funext s
    rw [UPOLY2.wordFreq_eq, UPOLY2.wordFreq_eq,
      UPOLY2.cnt_congr (fun n => w (n % L)) w L (fun i hi => by show w (i % L) = w i; rw [Nat.mod_eq_of_lt hi])]

end Collatz.Buchi.R3.R5E
