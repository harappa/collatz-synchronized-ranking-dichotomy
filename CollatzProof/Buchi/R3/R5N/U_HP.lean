/-
Implementation of module `U_HP` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (groups (iii)–(v)).
Proves the declarations `dot_iota_le_zero` without holes. Auxiliary lemmas are in
`Collatz.Buchi.R3.R5N.UHP`.

The source in the written proof is part 1 of Proposition `R5N.r5H1*`, case $\delta > 0$ (the written proof uses the natural extension,
Birkhoff and Kac's lemma). The Lean route is the combinatorial route without measure theory:

* Assume $\delta := \iota\cdot x > 0$. An upper bound $E' \ge 1$ for the increments of the
  level ($\iota(s) \le E'$; `E` in Lean), and $M = p^KM'$ (`Mr` in Lean is its real value).
* With the length bound $T := \lceil 4E'M/\delta\rceil$, the gap $\eta$ of short nonnegative loops (`nonnegLoop_gap`), and
  with $\varepsilon := \eta\delta/(16E'M)$, a periodic word $W$ near the maximal point (`near_max_pos`): $f\cdot\varphi(W) \ge -\varepsilon$,
  $\iota\cdot\varphi(W) \ge \delta/2$. $t := \lvert W\rvert$.
* The cumulative level $I(n) := \sum_{l<n}\iota(W^\infty_l)$ and cumulative weight $F(n) := \sum_{l<n}f(W^\infty_l)$ along the periodic sequence $W^\infty$
  increase per period $t$ by $I(t) = D \ge t\delta/2 > 0$ and $F(t) = \log\lambda(W) \ge -\varepsilon t$.
* The classes of a positive integer $y$ following $W^3$ (`perWord_iff`) at times $< 3t$ are the letters of $W^\infty$.
* A ladder time $k < t$ (`exists_ladder_lt`); the number $N$ of ladder times in one period $[k, k+t)$ satisfies $D \le E'N$ (`ladder_count`);
  by pigeonhole some class $c$ has $r \ge N/M$ ladder times. List them as $k'_0 < \cdots < k'_{r-1}$ and set $k'_r := k'_0 + t$ (a ladder time of class $c$).
* The block $[k'_j, k'_{j+1}]$ is a nonnegative loop on the path of $y$ ($u := g^{k'_j}(y)$); in $\mathcal O$ its slope is less than 1, so the increment
  of $F$ is negative. `exists_short_block` gives a block of length $\le 2t/r \le 4E'M/\delta \le T$ with increment $\ge 4F(t)/r \ge -4\varepsilon t/r$.
  By the gap the increment is $\le -\eta$. From $\eta r \le 4\varepsilon t$ and $\delta t \le 2E'Mr$, $\eta\delta t \le \eta\delta t/2$, a contradiction.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_WORD
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_PERW
import CollatzProof.Buchi.R3.R5N.U_JM
import CollatzProof.Buchi.R3.R5N.U_NF
import CollatzProof.Buchi.R3.R5N.U_DRIFT1
import CollatzProof.Buchi.R3.R5N.U_BLOCK
import CollatzProof.Buchi.R3.R5N.U_GAP
import CollatzProof.Buchi.R3.R5N.U_NEAR

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UHP

/-- A periodic sequence has period $\lvert W\rvert$. -/
theorem perSeq_add_length {m : ℕ} (W : List (Fin m)) (hW : W ≠ []) (n : ℕ) :
    perSeq W hW (n + W.length) = perSeq W hW n := by
  simp only [perSeq, Nat.add_mod_right]

/-- The cumulative letter values along a periodic sequence increase by the same amount at each period. -/
theorem sum_range_perSeq_add {m : ℕ} {β : Type*} [AddCommMonoid β] (W : List (Fin m)) (hW : W ≠ [])
    (g : Fin m → β) (n : ℕ) :
    ∑ l ∈ Finset.range (n + W.length), g (perSeq W hW l) =
      ∑ l ∈ Finset.range n, g (perSeq W hW l) + ∑ l ∈ Finset.range W.length, g (perSeq W hW l) := by
  rw [add_comm n, Finset.sum_range_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_comm W.length l, perSeq_add_length]

/-- The cumulative value over one period is the sum of the letter values of the word. -/
theorem sum_range_perSeq_length {m : ℕ} {β : Type*} [AddCommMonoid β] (W : List (Fin m)) (hW : W ≠ [])
    (g : Fin m → β) :
    ∑ l ∈ Finset.range W.length, g (perSeq W hW l) = (W.map g).sum := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => g (perSeq W hW l)), ← Fin.sum_univ_fun_getElem W g]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [perSeq, Nat.mod_eq_of_lt i.isLt]

/-- The cumulative level along the periodic sequence, $I(n) = \sum_{l<n}\iota(W^\infty_l)$. -/
noncomputable def Iq {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ []) (n : ℕ) : ℤ :=
  ∑ l ∈ Finset.range n, G.iota (perSeq W hW l)

/-- The cumulative weight along the periodic sequence, $F(n) = \sum_{l<n}f(W^\infty_l)$. -/
noncomputable def Fq {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ []) (n : ℕ) : ℝ :=
  ∑ l ∈ Finset.range n, fvec G (perSeq W hW l)

theorem Iq_succ {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ []) (n : ℕ) :
    Iq G W hW (n + 1) = Iq G W hW n + G.iota (perSeq W hW n) := by
  simp only [Iq, Finset.sum_range_succ]

theorem Iq_add_length {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ []) (n : ℕ) :
    Iq G W hW (n + W.length) = Iq G W hW n + Iq G W hW W.length :=
  sum_range_perSeq_add W hW G.iota n

theorem Fq_add_length {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ []) (n : ℕ) :
    Fq G W hW (n + W.length) = Fq G W hW n + Fq G W hW W.length :=
  sum_range_perSeq_add W hW (fvec G) n

theorem Iq_length_cast {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ []) :
    ((Iq G W hW W.length : ℤ) : ℝ) = (W.length : ℝ) * dotR (iotaVec G) (wfreq W) := by
  rw [length_mul_dotR_wfreq, Iq, Int.cast_sum]
  exact sum_range_perSeq_length W hW (iotaVec G)

theorem Fq_length {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ []) :
    Fq G W hW W.length = (W.length : ℝ) * dotR (fvec G) (wfreq W) := by
  rw [length_mul_dotR_wfreq]
  exact sum_range_perSeq_length W hW (fvec G)

theorem slope_pos {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : 0 < G.slope s := by
  have hA : (0 : ℚ) < ((G.br s).A : ℚ) := Nat.cast_pos.2 (G.G1 s).1
  have hd : (0 : ℚ) < ((G.br s).d : ℚ) := Nat.cast_pos.2 (G.F2 s).1
  exact div_pos hA hd

/-- The classes at times $< n\lvert W\rvert$ of a positive integer following $W^n$ are the letters of $W^\infty$. -/
theorem cls_eq_perSeq {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ []) (n y : ℕ)
    (hy : pathWord G y (wpow W n).length = wpow W n) (l : ℕ) (hl : l < n * W.length) :
    G.cls (G.step^[l] y) = perSeq W hW l := by
  have hlen : (wpow W n).length = n * W.length := length_wpow W n
  have hl' : l < (pathWord G y (wpow W n).length).length := by rw [pathWord_length, hlen]; exact hl
  rw [← pathWord_getElem G y _ l hl', perSeq_eq_wpow W hW n l (by rw [hlen]; exact hl)]
  exact List.getElem_of_eq hy hl'

/-- The level measured from the middle of the path is a difference of cumulative levels of the periodic sequence. -/
theorem lev_shift {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ []) (y N : ℕ)
    (hcls : ∀ l < N, G.cls (G.step^[l] y) = perSeq W hW l) (m l : ℕ) (hml : m + l ≤ N) :
    G.lev (G.step^[m] y) l = Iq G W hW (m + l) - Iq G W hW m := by
  rw [Iq, Iq, Finset.sum_range_add, add_sub_cancel_left]
  unfold P2Map.lev
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [← Function.iterate_add_apply, add_comm i m, hcls (m + i) (by omega)]

/-- The logarithm of the slope measured from the middle of the path is a difference of cumulative weights of the periodic sequence. -/
theorem log_lam_shift {p K M' : ℕ} (G : P2Map p K M') (W : List (Fin (p ^ K * M'))) (hW : W ≠ []) (y N : ℕ)
    (hcls : ∀ l < N, G.cls (G.step^[l] y) = perSeq W hW l) (m l : ℕ) (hml : m + l ≤ N) :
    Real.log ((G.lam (G.step^[m] y) l : ℚ) : ℝ) = Fq G W hW (m + l) - Fq G W hW m := by
  rw [Fq, Fq, Finset.sum_range_add, add_sub_cancel_left]
  unfold P2Map.lam
  rw [Rat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [← Function.iterate_add_apply, add_comm i m, hcls (m + i) (by omega)]
    rfl
  · intro i _
    exact_mod_cast (slope_pos G _).ne'

/-- In $\mathcal O$ the slopes of nonnegative loops are less than 1 (there are no neutral or expanding loops). -/
theorem lam_lt_one {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (u t : ℕ) (hu : 1 ≤ u)
    (h : G.NonnegLoopAt u t) : G.lam u t < 1 := by
  rcases lt_trichotomy (G.lam u t) 1 with hlt | heq | hgt
  · exact hlt
  · exact absurd ⟨u, t, hu, h, heq⟩ hO.2.2.1
  · exact absurd ⟨u, t, hu, h, hgt⟩ hO.2.2.2.1

/-- An upper bound for the length of a block (real arithmetic). -/
theorem len_bound (L δ t E Mr r : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ) (ht : 1 ≤ t) (hE : 0 ≤ E) (hMr : 0 ≤ Mr)
    (hkey : δ * t ≤ 2 * E * Mr * r) (hlen : L * r ≤ 2 * t) : L ≤ 4 * E * Mr / δ := by
  have h1 : L * (δ * t) ≤ L * (2 * E * Mr * r) := mul_le_mul_of_nonneg_left hkey hL
  have h2 : (2 * E * Mr) * (L * r) ≤ (2 * E * Mr) * (2 * t) :=
    mul_le_mul_of_nonneg_left hlen (by positivity)
  have h3 : (L * δ) * t ≤ (4 * E * Mr) * t := by linarith
  have h4 : L * δ ≤ 4 * E * Mr := le_of_mul_le_mul_right h3 (by linarith)
  rw [le_div_iff₀ hδ]
  exact h4

/-- The final contradiction (real arithmetic): $\eta r \le 4\varepsilon t$, $\delta t \le 2E'Mr$, $16E'M\varepsilon = \eta\delta$. -/
theorem final_contra (η δ t E Mr r ε F Finc : ℝ) (hη : 0 < η) (hδ : 0 < δ) (ht : 1 ≤ t) (hE : 0 ≤ E)
    (hMr : 0 ≤ Mr) (hr : 0 ≤ r) (hε16 : 16 * E * Mr * ε = η * δ) (hkey : δ * t ≤ 2 * E * Mr * r)
    (hF : 4 * F ≤ Finc * r) (hFlb : -(ε * t) ≤ F) (hgap : Finc ≤ -η) : False := by
  have h1 : Finc * r ≤ -η * r := mul_le_mul_of_nonneg_right hgap hr
  have hηr : η * r ≤ 4 * ε * t := by linarith
  have h5 : η * (δ * t) ≤ η * (2 * E * Mr * r) := mul_le_mul_of_nonneg_left hkey hη.le
  have h6 : (2 * E * Mr) * (η * r) ≤ (2 * E * Mr) * (4 * ε * t) :=
    mul_le_mul_of_nonneg_left hηr (by positivity)
  have h7 : (2 * E * Mr) * (4 * ε * t) = η * δ * t / 2 := by linear_combination (t / 2) * hε16
  have ht0 : 0 < t := by linarith
  have h8 : 0 < η * δ * t := by positivity
  linarith

end UHP

open UHP

/-- In $\mathcal O$, the average of the level at a maximal frequency is at most 0 (if $\delta > 0$, loops between ladder times of the
same class of a nearby periodic word give a short nonnegative loop with weight close to 1, contradicting the gap `nonnegLoop_gap`). -/
theorem dot_iota_le_zero {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (x : Fin (p ^ K * M') → ℝ)
    (hx : IsMaxFreqC G x) : dotR (iotaVec G) x ≤ 0 := by
  classical
  by_contra hcon
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = dotR (iotaVec G) x := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_of_not_ge hcon
  have hMpos : 0 < p ^ K * M' := G.M_pos
  obtain ⟨Mr, hMr_def⟩ : ∃ Mr : ℝ, Mr = ((p ^ K * M' : ℕ) : ℝ) := ⟨_, rfl⟩
  have hMr : 0 < Mr := by rw [hMr_def]; exact_mod_cast hMpos
  -- An upper bound for the increments of the level
  obtain ⟨E, hE1, hE⟩ : ∃ E : ℕ, 1 ≤ E ∧ ∀ s, G.iota s ≤ (E : ℤ) := by
    refine ⟨(Finset.univ.sup fun s => (G.iota s).toNat) + 1, by omega, fun s => ?_⟩
    have h1 : (G.iota s).toNat ≤ Finset.univ.sup fun s => (G.iota s).toNat :=
      Finset.le_sup (f := fun s => (G.iota s).toNat) (Finset.mem_univ s)
    have h2 := Int.self_le_toNat (G.iota s)
    push_cast
    omega
  have hEr : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE1
  -- The length bound for short loops, the gap, and a nearby periodic word
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈4 * (E : ℝ) * Mr / δ⌉₊ := ⟨_, rfl⟩
  obtain ⟨η, hη, hgap⟩ := nonnegLoop_gap G hO T
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η * δ / (16 * (E : ℝ) * Mr) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hε16 : 16 * (E : ℝ) * Mr * ε = η * δ := by
    rw [hεdef]; field_simp
  obtain ⟨W, hW, hWf, hWi⟩ := near_max_pos G hO x hx δ hδ hδdef.le ε hε
  obtain ⟨hWne, hWsig⟩ := hW
  have ht : 1 ≤ W.length := List.length_pos_of_ne_nil hWne
  have htr : (1 : ℝ) ≤ (W.length : ℝ) := by exact_mod_cast ht
  -- The cumulative values of the periodic sequence
  have hIt := Iq_length_cast G W hWne
  have hFt := Fq_length G W hWne
  have hIlb : (W.length : ℝ) * δ / 2 ≤ ((Iq G W hWne W.length : ℤ) : ℝ) := by
    rw [hIt]
    have := mul_le_mul_of_nonneg_left hWi (by linarith : (0 : ℝ) ≤ (W.length : ℝ))
    linarith
  have hD : 0 < Iq G W hWne W.length := by
    have h0 : 0 < (W.length : ℝ) * δ := by positivity
    have h1 : (0 : ℝ) < ((Iq G W hWne W.length : ℤ) : ℝ) := by linarith
    exact_mod_cast h1
  have hIper : ∀ n, Iq G W hWne (n + W.length) = Iq G W hWne n + Iq G W hWne W.length :=
    Iq_add_length G W hWne
  have hinc : ∀ n, Iq G W hWne (n + 1) ≤ Iq G W hWne n + (E : ℤ) := by
    intro n; rw [Iq_succ]; linarith [hE (perSeq W hWne n)]
  -- A positive integer following $W^3$
  obtain ⟨y, hy1, hy⟩ := (perWord_iff G W hWne).1 ⟨hWne, hWsig⟩ 3
  have hcls : ∀ l < 3 * W.length, G.cls (G.step^[l] y) = perSeq W hWne l :=
    cls_eq_perSeq G W hWne 3 y hy
  -- Ladder times and counting
  obtain ⟨k, hkt, hkL⟩ := exists_ladder_lt (Iq G W hWne) W.length ht _ hD hIper
  have hcount := ladder_count (Iq G W hWne) W.length ht _ hD hIper E hinc k hkL
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ,
      S = (Finset.Ico k (k + W.length)).filter (fun j => IsLadder (Iq G W hWne) j) := ⟨_, rfl⟩
  have hset : ({j | k ≤ j ∧ j < k + W.length ∧ IsLadder (Iq G W hWne) j} : Set ℕ) = ↑S := by
    ext j; simp [hS, Finset.mem_Ico, and_assoc]
  rw [hset, Set.ncard_coe_finset] at hcount
  -- Pigeonhole: the most frequent class $c$
  have hne : (Finset.univ : Finset (Fin (p ^ K * M'))).Nonempty := ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
  have hmaps : Set.MapsTo (perSeq W hWne) ↑S ↑(Finset.univ : Finset (Fin (p ^ K * M'))) :=
    fun j _ => Finset.mem_coe.2 (Finset.mem_univ _)
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le (f := fun _ => S.card)
    (g := fun c => (S.filter fun j => perSeq W hWne j = c).card * (p ^ K * M')) hne (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← Finset.sum_mul, ← hfib, mul_comm])
  obtain ⟨Sc, hSc⟩ : ∃ Sc : Finset ℕ, Sc = S.filter fun j => perSeq W hWne j = c := ⟨_, rfl⟩
  rw [← hSc] at hc
  obtain ⟨r, hr_eq⟩ : ∃ r, Sc.card = r := ⟨_, rfl⟩
  rw [hr_eq] at hc
  -- Counting estimate: $\delta t \le 2E'Mr$ ($t = \lvert W\rvert$)
  have hD_le : ((Iq G W hWne W.length : ℤ) : ℝ) ≤ (E : ℝ) * ((r : ℝ) * Mr) := by
    have h1 : (S.card : ℤ) ≤ ((r * (p ^ K * M') : ℕ) : ℤ) := by exact_mod_cast hc
    have h2 : Iq G W hWne W.length ≤ (E : ℤ) * ((r * (p ^ K * M') : ℕ) : ℤ) :=
      hcount.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h3 : ((Iq G W hWne W.length : ℤ) : ℝ) ≤ ((E : ℤ) : ℝ) * (((r * (p ^ K * M') : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast h2
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, ← hMr_def] at h3
    exact h3
  have hkey : δ * (W.length : ℝ) ≤ 2 * (E : ℝ) * Mr * (r : ℝ) := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    by_contra h
    have h0 : (r : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg r)
    rw [h0] at hkey
    have : 0 < δ * (W.length : ℝ) := by positivity
    linarith
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hrpos)
  have hr0 : 0 < r := hr
  -- List the ladder times of class $c$
  have hmemSc : ∀ n ∈ Sc, k ≤ n ∧ n < k + W.length ∧ IsLadder (Iq G W hWne) n ∧ perSeq W hWne n = c := by
    intro n hn
    rw [hSc, hS] at hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    exact ⟨hn.1.1.1, hn.1.1.2, hn.1.2, hn.2⟩
  have hmem : ∀ i : Fin r, k ≤ Sc.orderEmbOfFin hr_eq i ∧ Sc.orderEmbOfFin hr_eq i < k + W.length ∧
      IsLadder (Iq G W hWne) (Sc.orderEmbOfFin hr_eq i) ∧ perSeq W hWne (Sc.orderEmbOfFin hr_eq i) = c :=
    fun i => hmemSc _ (Finset.orderEmbOfFin_mem Sc hr_eq i)
  obtain ⟨kk, hkk⟩ : ∃ kk : ℕ → ℕ, kk = fun j => if h : j < r then Sc.orderEmbOfFin hr_eq ⟨j, h⟩ else
      Sc.orderEmbOfFin hr_eq ⟨0, hr0⟩ + W.length + (j - r) := ⟨_, rfl⟩
  have hkk_lt : ∀ j (h : j < r), kk j = Sc.orderEmbOfFin hr_eq ⟨j, h⟩ := fun j h => by
    rw [hkk]; simp only [h, dite_true]
  have hkk_ge : ∀ j, r ≤ j → kk j = Sc.orderEmbOfFin hr_eq ⟨0, hr0⟩ + W.length + (j - r) := fun j h => by
    rw [hkk]; simp only [not_lt.2 h, dite_false]
  have hkk0 : kk 0 = Sc.orderEmbOfFin hr_eq ⟨0, hr0⟩ := hkk_lt 0 hr0
  have hkkr : kk r = kk 0 + W.length := by rw [hkk_ge r le_rfl, hkk0]; simp
  have hmono : StrictMono kk := by
    apply strictMono_nat_of_lt_succ
    intro n
    rcases lt_or_ge (n + 1) r with h1 | h1
    · rw [hkk_lt n (by omega), hkk_lt (n + 1) h1]
      exact (Sc.orderEmbOfFin hr_eq).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self n))
    · rcases lt_or_ge n r with h2 | h2
      · rw [hkk_lt n h2, hkk_ge (n + 1) h1]
        have := (hmem ⟨n, h2⟩).2.1
        have := (hmem ⟨0, hr0⟩).1
        omega
      · rw [hkk_ge n h2, hkk_ge (n + 1) h1]
        omega
  have hbound : kk r < 3 * W.length := by
    rw [hkkr, hkk0]; have := (hmem ⟨0, hr0⟩).2.1; omega
  have hkk_ok : ∀ j, j ≤ r → IsLadder (Iq G W hWne) (kk j) ∧ perSeq W hWne (kk j) = c ∧
      kk j < 3 * W.length := by
    intro j hj
    have hle : kk j ≤ kk r := hmono.monotone hj
    rcases lt_or_eq_of_le hj with hj' | hj'
    · rw [hkk_lt j hj']
      exact ⟨(hmem _).2.2.1, (hmem _).2.2.2, by rw [← hkk_lt j hj']; omega⟩
    · subst hj'
      refine ⟨?_, ?_, hbound⟩
      · rw [hkkr]
        exact (ladder_add_period _ _ _ hD hIper _).2 (by rw [hkk0]; exact (hmem _).2.2.1)
      · rw [hkkr, perSeq_add_length, hkk0]; exact (hmem _).2.2.2
  -- The blocks are nonnegative loops
  have hloop : ∀ j < r, 1 ≤ G.step^[kk j] y ∧ G.NonnegLoopAt (G.step^[kk j] y) (kk (j + 1) - kk j) ∧
      Real.log ((G.lam (G.step^[kk j] y) (kk (j + 1) - kk j) : ℚ) : ℝ) =
        Fq G W hWne (kk (j + 1)) - Fq G W hWne (kk j) := by
    intro j hj
    obtain ⟨hLj, hcj, hbj⟩ := hkk_ok j hj.le
    obtain ⟨-, hcj1, hbj1⟩ := hkk_ok (j + 1) hj
    have hlt : kk j < kk (j + 1) := hmono (Nat.lt_succ_self j)
    have hsum : kk j + (kk (j + 1) - kk j) = kk (j + 1) := by omega
    refine ⟨G.iterate_pos y hy1 _, ⟨by omega, ?_, ?_⟩, ?_⟩
    · intro l hl1 hl2
      rw [lev_shift G W hWne y _ hcls (kk j) l (by omega)]
      have := hLj (kk j + l) (by omega)
      omega
    · rw [← Function.iterate_add_apply, show kk (j + 1) - kk j + kk j = kk (j + 1) by omega,
        hcls _ hbj1, hcls _ hbj, hcj1, hcj]
    · rw [log_lam_shift G W hWne y _ hcls (kk j) _ (by omega), hsum]
  have hneg : ∀ j < r, Fq G W hWne (kk (j + 1)) - Fq G W hWne (kk j) ≤ 0 := by
    intro j hj
    obtain ⟨hu, hL, hlog⟩ := hloop j hj
    rw [← hlog]
    have h1 := lam_lt_one G hO _ _ hu hL
    have h0 := G.lam_pos (G.step^[kk j] y) (kk (j + 1) - kk j)
    exact (Real.log_neg (by exact_mod_cast h0) (by exact_mod_cast h1)).le
  -- A short block with a small decrease of weight
  obtain ⟨j, hj, hlen, hF⟩ := exists_short_block r hr kk hmono (Fq G W hWne) hneg
  rw [hkkr, Nat.add_sub_cancel_left] at hlen
  rw [hkkr, Fq_add_length, add_sub_cancel_left] at hF
  obtain ⟨hu, hL, hlog⟩ := hloop j hj
  have hlenT : kk (j + 1) - kk j ≤ T := by
    have h3 := len_bound _ δ _ (E : ℝ) Mr (r : ℝ) (Nat.cast_nonneg _) hδ htr (by positivity) hMr.le hkey hlen
    have h4 : ((kk (j + 1) - kk j : ℕ) : ℝ) ≤ (T : ℝ) := by rw [hT]; exact h3.trans (Nat.le_ceil _)
    exact_mod_cast h4
  have hgapj := hgap _ _ hu hL hlenT
  rw [hlog] at hgapj
  -- The final contradiction
  have hFlb : -(ε * (W.length : ℝ)) ≤ Fq G W hWne W.length := by
    rw [hFt]
    have := mul_le_mul_of_nonneg_left hWf (by linarith : (0 : ℝ) ≤ (W.length : ℝ))
    linarith
  exact final_contra η δ _ (E : ℝ) Mr (r : ℝ) ε _ _ hη hδ htr (by positivity) hMr.le hrpos.le hε16 hkey hF
    hFlb hgapj

end Collatz.Buchi.R3.R5N
