/-
Implementation of module `U_HN` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (groups (iii)–(v)).
The source in the written proof is `R5N.r5H1*`;
the Lean route is the combinatorial route for the case $\delta < 0$.

Route (`dot_iota_ge_zero`): assume $\iota\cdot x < 0$ and let $\delta := -\iota\cdot x > 0$. With $T := \lceil 4KM/\delta\rceil$
take the gap $\eta$ of `truncWord_gap`, and with $\varepsilon := \eta\delta/(16KM)$ take the periodic word $W$ of `near_max_neg`
($f\cdot\varphi(W) \ge -\varepsilon$, $\iota\cdot\varphi(W) \le -\delta/2$, $t := \lvert W\rvert$). On a positive integer $u$ following
$W^4$ (`perWord_iff`), the level $I(n) := \sum_{l<n}\iota(W^\infty_l)$ decreases by $D := I(t) \le -\delta t/2$ per period $t$, and the decrease is
at most $K$ at every step (`iota_ge`). From a record time $k \in [t, 2t)$ (`exists_record`), there are at least $-D/K$ record times in one period
(`record_count`), and by pigeonhole the most frequent class $c$ has $r \ge \delta t/(2KM)$ of them. Adding $k'_r := k'_0 + t$ (`record_add_period`)
to the record times $k'_0 < \dots < k'_{r-1}$ of class $c$, each stretch between consecutive ones is a truncated word (its right end is a
record time, so the level on the window is at least the level at the end, the level at the end is negative, and both ends have the same class),
with $\log\lambda \le -\eta' < 0$ (`truncWord_gap` used with the length itself). For $F(n) := \sum_{l<n}f(W^\infty_l)$ ($\log\lambda_n(u)$
for $n \le 4t$), `exists_short_block` gives a block of length $\le 2t/r \le 4KM/\delta \le T$ with $\log\lambda \ge -4\varepsilon t/r$.
From $-\eta \ge \log\lambda \ge -4\varepsilon t/r$, $\eta\delta t \le 8KM\varepsilon t = \eta\delta t/2$, a contradiction.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_PERW
import CollatzProof.Buchi.R3.R5N.U_JM
import CollatzProof.Buchi.R3.R5N.U_NF
import CollatzProof.Buchi.R3.R5N.U_DRIFT2
import CollatzProof.Buchi.R3.R5N.U_BLOCK
import CollatzProof.Buchi.R3.R5N.U_GAP
import CollatzProof.Buchi.R3.R5N.U_NEAR

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UHN

/-- $W^\infty$ has period $\lvert W\rvert$. -/
theorem perSeq_add_length {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) (n : ℕ) :
    perSeq W hW (n + W.length) = perSeq W hW n := by
  simp only [perSeq, Nat.add_mod_right]

/-- The cumulative sum along a periodic sequence increases by the sum over one period at each period. -/
theorem sum_perSeq_add {m : ℕ} {A : Type*} [AddCommMonoid A] (g : Fin m → A) (W : List (Fin m))
    (hW : W ≠ []) (n : ℕ) :
    ∑ l ∈ Finset.range (n + W.length), g (perSeq W hW l) =
      ∑ l ∈ Finset.range n, g (perSeq W hW l) + ∑ l ∈ Finset.range W.length, g (perSeq W hW l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + W.length = (n + W.length) + 1 by omega, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, perSeq_add_length]
    abel

/-- The class of a positive integer following $W^n$ at time $i < n\lvert W\rvert$ is $W^\infty_i$. -/
theorem cls_iterate_eq {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ [])
    (u n : ℕ) (hu : pathWord G u (n * W.length) = wpow W n) (i : ℕ) (hi : i < n * W.length) :
    G.cls (G.step^[i] u) = perSeq W hW i := by
  have h1 : i < (pathWord G u (n * W.length)).length := by rw [pathWord_length]; exact hi
  have h2 : i < (wpow W n).length := by rw [length_wpow]; exact hi
  rw [← pathWord_getElem G u _ i h1, perSeq_eq_wpow W hW n i h2]
  exact List.getElem_of_eq hu h1

theorem slope_pos {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : 0 < G.slope s := by
  have hA := (G.G1 s).1
  have hd := (G.F2 s).1
  unfold P2Map.slope
  exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))

/-- Where the classes agree with $W^\infty$, the level is the cumulative sum along $W^\infty$. -/
theorem lev_eq_sum_perSeq {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ [])
    (u N : ℕ) (hcls : ∀ i < N, G.cls (G.step^[i] u) = perSeq W hW i) (n : ℕ) (hn : n ≤ N) :
    G.lev u n = ∑ l ∈ Finset.range n, G.iota (perSeq W hW l) := by
  unfold P2Map.lev
  apply Finset.sum_congr rfl
  intro l hl
  rw [hcls l (by simp only [Finset.mem_range] at hl; omega)]

/-- Where the classes agree with $W^\infty$, $\log\lambda$ is the cumulative sum of $f$ along $W^\infty$. -/
theorem log_lam_eq_sum_perSeq {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M')))
    (hW : W ≠ []) (u N : ℕ) (hcls : ∀ i < N, G.cls (G.step^[i] u) = perSeq W hW i) (n : ℕ)
    (hn : n ≤ N) :
    Real.log ((G.lam u n : ℚ) : ℝ) = ∑ l ∈ Finset.range n, fvec G (perSeq W hW l) := by
  induction n with
  | zero => simp [P2Map.lam]
  | succ n ih =>
    have hlam : G.lam u (n + 1) = G.lam u n * G.slope (G.cls (G.step^[n] u)) := by
      simp only [P2Map.lam, Finset.prod_range_succ]
    rw [Finset.sum_range_succ, ← ih (by omega), hlam, Rat.cast_mul,
      Real.log_mul (ne_of_gt (Rat.cast_pos.mpr (G.lam_pos u n)))
        (ne_of_gt (Rat.cast_pos.mpr (slope_pos G _))), hcls n (by omega)]
    rfl

end UHN

open UHN in
/-- In $\mathcal O$, the average of the level at a maximal frequency is at least 0. -/
theorem dot_iota_ge_zero {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (x : Fin (p ^ K * M') → ℝ)
    (hx : IsMaxFreqC G x) : 0 ≤ dotR (iotaVec G) x := by
  classical
  by_contra hneg0
  have hneg : dotR (iotaVec G) x < 0 := not_le.mp hneg0
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = -dotR (iotaVec G) x := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hxδ : dotR (iotaVec G) x ≤ -δ := by rw [hδdef]; linarith
  obtain ⟨Mn, hMn⟩ : ∃ Mn : ℕ, p ^ K * M' = Mn := ⟨_, rfl⟩
  have hMpos : 0 < Mn := hMn ▸ G.M_pos
  have hK : 1 ≤ K := G.one_le_K
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hMr : (0 : ℝ) < Mn := by exact_mod_cast hMpos
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈4 * (K : ℝ) * (Mn : ℝ) / δ⌉₊ := ⟨_, rfl⟩
  obtain ⟨η, hη, hgap⟩ := truncWord_gap G hO T
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η * δ / (16 * (K : ℝ) * (Mn : ℝ)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hε' : 16 * (K : ℝ) * (Mn : ℝ) * ε = η * δ := by rw [hεdef]; field_simp
  obtain ⟨W, hPW, hfW, hiW⟩ := near_max_neg G hO x hx δ hδ hxδ ε hε
  obtain ⟨hW, -⟩ := id hPW
  obtain ⟨u, hu1, hu⟩ := (perWord_iff G W hW).1 hPW 4
  rw [length_wpow] at hu
  obtain ⟨t, ht⟩ : ∃ t : ℕ, W.length = t := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by rw [← ht]; exact List.length_pos_of_ne_nil hW
  have htr : (0 : ℝ) < t := by exact_mod_cast ht1
  -- $u$ follows $W^\infty$ up to time $4t$
  have hcls : ∀ i < 4 * t, G.cls (G.step^[i] u) = perSeq W hW i := by
    intro i hi
    exact cls_iterate_eq G W hW u 4 hu i (by rw [ht]; exact hi)
  -- The periodic forms of the level and of $\log\lambda$
  obtain ⟨I, hI⟩ : ∃ I : ℕ → ℤ, ∀ n, I n = ∑ l ∈ Finset.range n, G.iota (perSeq W hW l) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Fw, hFw⟩ : ∃ Fw : ℕ → ℝ, ∀ n, Fw n = ∑ l ∈ Finset.range n, fvec G (perSeq W hW l) :=
    ⟨_, fun _ => rfl⟩
  have hper : ∀ n, I (n + t) = I n + I t := by
    intro n
    rw [hI, hI, hI, ← ht]
    exact sum_perSeq_add _ W hW n
  have hFper : ∀ n, Fw (n + t) = Fw n + Fw t := by
    intro n
    rw [hFw, hFw, hFw, ← ht]
    exact sum_perSeq_add _ W hW n
  have hlevI : ∀ n, n ≤ 4 * t → G.lev u n = I n := by
    intro n hn
    rw [hI]
    exact lev_eq_sum_perSeq G W hW u (4 * t) hcls n hn
  have hlamF : ∀ n, n ≤ 4 * t → Real.log ((G.lam u n : ℚ) : ℝ) = Fw n := by
    intro n hn
    rw [hFw]
    exact log_lam_eq_sum_perSeq G W hW u (4 * t) hcls n hn
  have hdec : ∀ n, I n - (K : ℤ) ≤ I (n + 1) := by
    intro n
    rw [hI, hI, Finset.sum_range_succ]
    have := G.iota_ge (perSeq W hW n)
    linarith
  -- The word of one period is $W$
  have hpw : pathWord G u t = W := by
    have h4 : pathWord G u (t + 3 * t) = W ++ wpow W 3 := by
      rw [show t + 3 * t = 4 * t by ring, ← ht]
      exact hu.trans (wpow_succ W 3)
    rw [pathWord_add] at h4
    exact (List.append_inj h4 (by rw [pathWord_length, ht])).1
  -- The increment over one period
  have hDreal : ((I t : ℤ) : ℝ) = (t : ℝ) * dotR (iotaVec G) (wfreq W) := by
    rw [← hlevI t (by omega), lev_eq_sum G u t, hpw, ← length_mul_dotR_wfreq, ht]
  have hFt : Fw t = (t : ℝ) * dotR (fvec G) (wfreq W) := by
    rw [← hlamF t (by omega), ← wt_pathWord G u t, hpw, log_wt, ← length_mul_dotR_wfreq, ht]
  have hDle : ((I t : ℤ) : ℝ) ≤ -(δ / 2) * t := by
    rw [hDreal]
    have := mul_le_mul_of_nonneg_left hiW htr.le
    linarith
  have hFle : -ε * t ≤ Fw t := by
    rw [hFt]
    have := mul_le_mul_of_nonneg_left hfW htr.le
    linarith
  have hD : I t < 0 := by
    have hpos := mul_pos hδ htr
    have : ((I t : ℤ) : ℝ) < 0 := by linarith
    exact_mod_cast this
  -- Record times and counting
  obtain ⟨k, hkt, hk2, hkrec⟩ := exists_record I t ht1 (I t) hD hper
  have hcount := record_count I t ht1 (I t) hD hper K hdec k hkt hkrec
  set Rf : Finset ℕ := (Finset.Ico k (k + t)).filter (fun j => IsRecord I j) with hRf
  have hset : ({j | k ≤ j ∧ j < k + t ∧ IsRecord I j} : Set ℕ) = ↑Rf := by
    ext j
    simp only [Set.mem_ofPred_eq, hRf, Finset.coe_filter, Finset.mem_Ico, and_assoc]
  rw [hset, Set.ncard_coe_finset] at hcount
  -- Pigeonhole: the most frequent class
  have hne : (Finset.univ : Finset (Fin (p ^ K * M'))).Nonempty :=
    ⟨⟨0, G.M_pos⟩, Finset.mem_univ _⟩
  obtain ⟨c, -, hcmax⟩ := Finset.exists_max_image Finset.univ
    (fun c => (Rf.filter (fun j => perSeq W hW j = c)).card) hne
  set Rc : Finset ℕ := Rf.filter (fun j => perSeq W hW j = c) with hRc
  have hpig : Rf.card ≤ Mn * Rc.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun j => perSeq W hW j) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    calc ∑ b ∈ Finset.univ, (Rf.filter (fun j => perSeq W hW j = b)).card
        ≤ ∑ _b ∈ (Finset.univ : Finset (Fin (p ^ K * M'))), Rc.card :=
          Finset.sum_le_sum (fun b hb => hcmax b hb)
      _ = Mn * Rc.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hMn]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, Rc.card = r := ⟨_, rfl⟩
  rw [hr] at hpig
  -- $\delta t \le 2KMr$
  have hδr : δ * t ≤ 2 * (K : ℝ) * (Mn : ℝ) * (r : ℝ) := by
    have h1 : -((I t : ℤ) : ℝ) ≤ (K : ℝ) * (Rf.card : ℝ) := by exact_mod_cast hcount
    have h2 : (Rf.card : ℝ) ≤ (Mn : ℝ) * (r : ℝ) := by exact_mod_cast hpig
    have h3 : (K : ℝ) * (Rf.card : ℝ) ≤ (K : ℝ) * ((Mn : ℝ) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 hKr.le
    linarith
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0] at hδr
      have : 0 < δ * t := mul_pos hδ htr
      simp at hδr
      linarith
    · exact h0
  -- The sequence of record times of class $c$
  have hemem : ∀ i, Rc.orderEmbOfFin hr i ∈ Rc := fun i => Finset.orderEmbOfFin_mem Rc hr i
  have hmemRc : ∀ j, j ∈ Rc → (k ≤ j ∧ j < k + t) ∧ IsRecord I j ∧ perSeq W hW j = c := by
    intro j hj
    simp only [hRc, hRf, Finset.mem_filter, Finset.mem_Ico] at hj
    exact ⟨hj.1.1, hj.1.2, hj.2⟩
  obtain ⟨e0, he0⟩ : ∃ e0, Rc.orderEmbOfFin hr ⟨0, hr1⟩ = e0 := ⟨_, rfl⟩
  have he0m := hmemRc e0 (he0 ▸ hemem ⟨0, hr1⟩)
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ → ℕ, ∀ j, k' j =
      if h : j < r then Rc.orderEmbOfFin hr ⟨j, h⟩ else e0 + t + (j - r) := ⟨_, fun _ => rfl⟩
  have hk'mono : StrictMono k' := by
    refine strictMono_nat_of_lt_succ (fun j => ?_)
    by_cases h1 : j + 1 < r
    · have h0 : j < r := by omega
      rw [hk' j, hk' (j + 1), dite_eq_left h0, dite_eq_left h1]
      exact (Rc.orderEmbOfFin hr).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    · by_cases h0 : j < r
      · rw [hk' j, hk' (j + 1), dite_eq_left h0, dite_eq_right h1]
        have := (hmemRc _ (hemem ⟨j, h0⟩)).1
        omega
      · rw [hk' j, hk' (j + 1), dite_eq_right h0, dite_eq_right h1]
        omega
  have hk'0 : k' 0 = e0 := by rw [hk' 0, dite_eq_left (show 0 < r by omega), he0]
  have hk'r : k' r = e0 + t := by rw [hk' r, dite_eq_right (lt_irrefl r), Nat.sub_self, add_zero]
  have hprop : ∀ j, j ≤ r → IsRecord I (k' j) ∧ perSeq W hW (k' j) = c ∧ k' j < 4 * t := by
    intro j hj
    by_cases h0 : j < r
    · rw [hk' j, dite_eq_left h0]
      have := hmemRc _ (hemem ⟨j, h0⟩)
      exact ⟨this.2.1, this.2.2, by omega⟩
    · have hjr : j = r := by omega
      rw [hjr, hk'r]
      refine ⟨(record_add_period I t (I t) hD hper e0 (by omega)).2 he0m.2.1, ?_, by omega⟩
      rw [← ht, perSeq_add_length]
      exact he0m.2.2
  -- The blocks are truncated words
  have hblk : ∀ a b, a < b → b < 4 * t → IsRecord I b → perSeq W hW a = perSeq W hW b →
      ∀ (T' : ℕ) (η' : ℝ), (∀ z t', 1 ≤ z → 1 ≤ t' → t' ≤ T' → G.cls (G.step^[t'] z) = G.cls z →
        G.lev z t' < 0 → (∀ l, l ≤ t' → G.lev z t' ≤ G.lev z l) →
          Real.log ((G.lam z t' : ℚ) : ℝ) ≤ -η') → b - a ≤ T' → Fw b - Fw a ≤ -η' := by
    intro a b hab hb4 hrec hcl T' η' hg hT'
    have hlev : ∀ l, a + l ≤ 4 * t → G.lev (G.step^[a] u) l = I (a + l) - I a := by
      intro l hl
      have := G.lev_add u a l
      rw [hlevI (a + l) hl, hlevI a (by omega)] at this
      linarith
    have hlog : Real.log ((G.lam (G.step^[a] u) (b - a) : ℚ) : ℝ) = Fw b - Fw a := by
      have h1 := G.lam_add u a (b - a)
      rw [show a + (b - a) = b by omega] at h1
      have h2 : Real.log ((G.lam u b : ℚ) : ℝ) = Real.log ((G.lam u a : ℚ) : ℝ) +
          Real.log ((G.lam (G.step^[a] u) (b - a) : ℚ) : ℝ) := by
        rw [h1, Rat.cast_mul, Real.log_mul (ne_of_gt (Rat.cast_pos.mpr (G.lam_pos _ _)))
          (ne_of_gt (Rat.cast_pos.mpr (G.lam_pos _ _)))]
      rw [hlamF b (by omega), hlamF a (by omega)] at h2
      linarith
    rw [← hlog]
    apply hg (G.step^[a] u) (b - a) (G.iterate_pos u hu1 a) (by omega) hT'
    · rw [← Function.iterate_add_apply, show b - a + a = b by omega, hcls b hb4,
        hcls a (by omega)]
      exact hcl.symm
    · rw [hlev (b - a) (by omega), show a + (b - a) = b by omega]
      have := hrec a hab
      linarith
    · intro l hl
      rw [hlev (b - a) (by omega), hlev l (by omega), show a + (b - a) = b by omega]
      rcases Nat.lt_or_ge (a + l) b with h | h
      · have := hrec (a + l) h
        linarith
      · have : a + l = b := by omega
        rw [this]
  have hnegb : ∀ j < r, Fw (k' (j + 1)) - Fw (k' j) ≤ 0 := by
    intro j hj
    have hp1 := hprop j (by omega)
    have hp2 := hprop (j + 1) (by omega)
    have hlt := hk'mono (Nat.lt_succ_self j)
    obtain ⟨η', hη', hg'⟩ := truncWord_gap G hO (k' (j + 1) - k' j)
    have := hblk (k' j) (k' (j + 1)) hlt hp2.2.2 hp2.1 (hp1.2.1.trans hp2.2.1.symm) _ η' hg' le_rfl
    linarith
  obtain ⟨j, hj, hlen, hF⟩ := exists_short_block r hr1 k' hk'mono Fw hnegb
  rw [hk'r, hk'0, show e0 + t - e0 = t by omega] at hlen
  rw [hk'r, hk'0, hFper e0] at hF
  -- The length of the short block is at most $T$
  have hp1 := hprop j (by omega)
  have hp2 := hprop (j + 1) (by omega)
  have hlt := hk'mono (Nat.lt_succ_self j)
  obtain ⟨len, hlen'⟩ : ∃ len : ℕ, k' (j + 1) - k' j = len := ⟨_, rfl⟩
  rw [hlen'] at hlen
  have hlenR : (len : ℝ) ≤ 4 * (K : ℝ) * (Mn : ℝ) / δ := by
    rw [le_div_iff₀ hδ]
    have hl0 : (0 : ℝ) ≤ len := Nat.cast_nonneg _
    have s1 : (len : ℝ) * (δ * t) ≤ (len : ℝ) * (2 * (K : ℝ) * (Mn : ℝ) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hδr hl0
    have s2 : 2 * (K : ℝ) * (Mn : ℝ) * ((len : ℝ) * (r : ℝ)) ≤ 2 * (K : ℝ) * (Mn : ℝ) * (2 * t) :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    have s3 : ((len : ℝ) * δ - 4 * (K : ℝ) * (Mn : ℝ)) * t ≤ 0 := by linarith
    by_contra hc0
    have hc : 4 * (K : ℝ) * (Mn : ℝ) < (len : ℝ) * δ := not_le.mp hc0
    have : 0 < ((len : ℝ) * δ - 4 * (K : ℝ) * (Mn : ℝ)) * t := mul_pos (by linarith) htr
    linarith
  have hlenT : len ≤ T := by
    have : (len : ℝ) ≤ (T : ℝ) := by rw [hT]; exact hlenR.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hX := hblk (k' j) (k' (j + 1)) hlt hp2.2.2 hp2.1 (hp1.2.1.trans hp2.2.1.symm) T η hgap
    (hlen' ▸ hlenT)
  -- Contradiction: $\eta\delta t \le \eta\delta t/2$
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have s1 : (Fw (k' (j + 1)) - Fw (k' j)) * r ≤ -η * r := mul_le_mul_of_nonneg_right hX hr0
  have s2 : η * r ≤ 4 * ε * t := by linarith
  have s3 : η * (δ * t) ≤ η * (2 * (K : ℝ) * (Mn : ℝ) * (r : ℝ)) :=
    mul_le_mul_of_nonneg_left hδr hη.le
  have s4 : 2 * (K : ℝ) * (Mn : ℝ) * (η * r) ≤ 2 * (K : ℝ) * (Mn : ℝ) * (4 * ε * t) :=
    mul_le_mul_of_nonneg_left s2 (by positivity)
  have s5 : 2 * (K : ℝ) * (Mn : ℝ) * (4 * ε * t) = (16 * (K : ℝ) * (Mn : ℝ) * ε) * t / 2 := by ring
  rw [hε'] at s5
  have s6 : 0 < η * δ * t := by positivity
  linarith

end Collatz.Buchi.R3.R5N
