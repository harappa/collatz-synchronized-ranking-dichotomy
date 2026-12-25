/-
The module `U_F2` of `R3/R5E`.

The counterpart in the written proof: parts 2 and 4 of the upstream result whose part 1 is `r5F_1_stmt` (in corrected form).
* `witness_of_periodic` (part 2): a point $w$ of $\Sigma_g$ of period $t$ with $\prod_{n<t}A/d \ge 1$. Take a positive integer $x$ following $w^3$
  (`InSigma`) and look at $u := g^a(x)$ starting at the time $a < t$ of the minimum level within the period. The level on the window $[a, a+t]$ is
  at least $\iota_a + \min(0, \iota_w)$ (by minimality if $a + l < t$; if $a + l = r + t$, then $\iota_{r+t} = \iota_r + \iota_w$). If $\iota_w \ge 0$, $u$
  follows a nonnegative loop whose real slope equals $\mu_w$ by rotation: `NeutralLoop` if $= 1$, `ExpLoop` if $> 1$. If $\iota_w < 0$, the end of the window is
  the minimum and $\iota_t(u) = \iota_w < 0$; `UU11.trunc_of_word` of `R5A` (a word whose end is the minimum, with $\mu \ge 1$) gives `ExpTrunc`. The informal
  "sequence of record times, the decomposition of case 2 of an earlier lemma, and $> 1$ since neutral does not occur" is not used ($\mu \ge 1$ suffices).
* `notO_of_sofic` (the end of part 4): $\gamma = 1$ by `r5I_O`; apply `witness_of_periodic` to the periodic label sequence
  (`closedWalk_mem` of `U_GR1.lean`) of a heavy closed walk of the presenting graph (`heavy_cycle` of `U_GR2.lean`). The assembly
  is `UF2.notO_of_sofic_aux` (the form with the lemmas of `U_GR1.lean` and `U_GR2.lean` as hypotheses, for checking the axioms).
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_GR2
import CollatzProof.Buchi.R3.R5E.U_ST
import CollatzProof.Buchi.R3.R5A.U_U13

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UF2

variable {p K M' : ℕ}

/-- One rotation step: if $g(t) = g(0)$, then $\prod_{n<t}g(n+1) = \prod_{n<t}g(n)$. -/
lemma prod_rot1 {α : Type*} [CommMonoid α] (g : ℕ → α) (t : ℕ) (h : g t = g 0) :
    ∏ n ∈ Finset.range t, g (n + 1) = ∏ n ∈ Finset.range t, g n := by
  cases t with
  | zero => simp
  | succ n =>
    rw [Finset.prod_range_succ (fun i => g (i + 1)) n, Finset.prod_range_succ' g n, h]

/-- Rotation: the product of $t$ terms of a sequence of period $t$ does not depend on the starting point. -/
lemma prod_rot {α : Type*} [CommMonoid α] (f : ℕ → α) (t : ℕ) (hf : ∀ n, f (n + t) = f n) (a : ℕ) :
    ∏ n ∈ Finset.range t, f (a + n) = ∏ n ∈ Finset.range t, f n := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := prod_rot1 (fun n => f (a + n)) t (by simpa using hf a)
    rw [← ih, ← h1]
    refine Finset.prod_congr rfl (fun n _ => ?_)
    rw [show a + 1 + n = a + (n + 1) by omega]

/-- One rotation step (sums). -/
lemma sum_rot1 (g : ℕ → ℤ) (t : ℕ) (h : g t = g 0) :
    ∑ n ∈ Finset.range t, g (n + 1) = ∑ n ∈ Finset.range t, g n := by
  cases t with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ (fun i => g (i + 1)) n, Finset.sum_range_succ' g n, h]

/-- Rotation (sums). -/
lemma sum_rot (f : ℕ → ℤ) (t : ℕ) (hf : ∀ n, f (n + t) = f n) (a : ℕ) :
    ∑ n ∈ Finset.range t, f (a + n) = ∑ n ∈ Finset.range t, f n := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := sum_rot1 (fun n => f (a + n)) t (by simpa using hf a)
    rw [← ih, ← h1]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [show a + 1 + n = a + (n + 1) by omega]

/-- The level of a sequence of period $t$: $\iota_{m+t} = \iota_m + \iota_w$. -/
lemma levSeq_add_period (G : P2Map p K M') (w : ℕ → Fin (p ^ K * M')) (t : ℕ)
    (hper : ∀ n, w (n + t) = w n) (m : ℕ) : levSeq G w (m + t) = levSeq G w m + levSeq G w t := by
  unfold levSeq
  rw [Finset.sum_range_add, sum_rot (fun j => G.iota (w j)) t (fun n => by simp only [hper]) m]

/-- Shifting the symbols of a path (from the definitions). -/
lemma cls_iter (G : P2Map p K M') (x a l : ℕ) : G.cls (G.step^[l] (G.step^[a] x)) = orb G x (l + a) := by
  unfold orb
  rw [← Function.iterate_add_apply]

/-- The level of a point is the level of the word it follows. -/
lemma lev_eq_levSeq (G : P2Map p K M') (x : ℕ) (w : ℕ → Fin (p ^ K * M')) (n : ℕ)
    (hx : ∀ l < n, orb G x l = w l) (m : ℕ) (hm : m ≤ n) : G.lev x m = levSeq G w m := by
  unfold P2Map.lev levSeq
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [← hx j (by simp only [Finset.mem_range] at hj; omega)]
  rfl

/-- The level seen from an intermediate time $a$: $\iota_l(g^a(x)) = \iota_{a+l}(w) - \iota_a(w)$. -/
lemma lev_from (G : P2Map p K M') (x : ℕ) (w : ℕ → Fin (p ^ K * M')) (n : ℕ)
    (hx : ∀ l < n, orb G x l = w l) (a l : ℕ) (h : a + l ≤ n) :
    G.lev (G.step^[a] x) l = levSeq G w (a + l) - levSeq G w a := by
  have h1 := G.lev_add x a l
  rw [lev_eq_levSeq G x w n hx (a + l) h, lev_eq_levSeq G x w n hx a (by omega)] at h1
  linarith

/-- The real slope seen from an intermediate time $a$. -/
lemma lam_from (G : P2Map p K M') (x : ℕ) (w : ℕ → Fin (p ^ K * M')) (n : ℕ)
    (hx : ∀ l < n, orb G x l = w l) (a t : ℕ) (h : a + t ≤ n) :
    G.lam (G.step^[a] x) t = ∏ j ∈ Finset.range t, G.slope (w (a + j)) := by
  unfold P2Map.lam
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hj' : j < t := Finset.mem_range.1 hj
  rw [cls_iter, hx (j + a) (by omega), Nat.add_comm j a]

/-- Assembly of `notO_of_sofic` (the form with the types of `closedWalk_mem` of `U_GR1.lean` and `heavy_cycle` of `U_GR2.lean` as hypotheses). -/
lemma notO_of_sofic_aux (G : P2Map p K M')
    (hwit : ∀ (w : ℕ → Fin (p ^ K * M')) (t : ℕ), 1 ≤ t → (∀ n, w (n + t) = w n) → InSigma G w →
      1 ≤ ∏ n ∈ Finset.range t, G.slope (w n) → G.NeutralLoop ∨ G.ExpLoop ∨ G.ExpTrunc)
    (hheavy : ∀ (V : ℕ) (E : Fin V → Fin (p ^ K * M') → Fin V → Prop), SigmaSet G = PathLabels V E →
      1 ≤ G.gam → ∃ L v w, L ≤ V ∧ IsClosedWalk E L v w ∧ 1 ≤ ∏ n ∈ Finset.range L, G.slope (w n))
    (hcw : ∀ (V : ℕ) (E : Fin V → Fin (p ^ K * M') → Fin V → Prop) (L : ℕ) (v : ℕ → Fin V)
      (w : ℕ → Fin (p ^ K * M')), IsClosedWalk E L v w → (fun n => w (n % L)) ∈ PathLabels V E)
    (h : IsSofic (SigmaSet G)) : ¬ G.InO := by
  intro hO
  obtain ⟨V, E, hE⟩ := h
  have hg : G.gam = 1 := r5I_O p K M' G hO
  obtain ⟨L, v, w, -, hc, hμ⟩ := hheavy V E hE hg.ge
  have hL : 1 ≤ L := hc.1
  have hmem := hcw V E L v w hc
  rw [← hE] at hmem
  have hper : ∀ n, (fun n => w (n % L)) (n + L) = (fun n => w (n % L)) n := by
    intro n
    simp only [Nat.add_mod_right]
  have hμ' : 1 ≤ ∏ n ∈ Finset.range L, G.slope ((fun n => w (n % L)) n) := by
    have he : ∏ n ∈ Finset.range L, G.slope ((fun n => w (n % L)) n) = ∏ n ∈ Finset.range L, G.slope (w n) :=
      Finset.prod_congr rfl (fun n hn => by simp only [Nat.mod_eq_of_lt (Finset.mem_range.1 hn)])
    rw [he]
    exact hμ
  rcases hwit _ L hL hper hmem hμ' with h1 | h1 | h1
  · exact hO.2.2.1 h1
  · exact hO.2.2.2.1 h1
  · exact hO.2.2.2.2 h1

end UF2

/-- Part 2 of the upstream result: a $t$-periodic point of $\Sigma_g$ of weight $\prod_{n<t}A/d \ge 1$ yields a neutral loop, an expanding loop, or an expanding cycle of $R_{\le S_0}$. -/
theorem witness_of_periodic {p K M' : ℕ} (G : P2Map p K M') (w : ℕ → Fin (p ^ K * M')) (t : ℕ) (ht : 1 ≤ t)
    (hper : ∀ n, w (n + t) = w n) (hw : InSigma G w) (hμ : 1 ≤ ∏ n ∈ Finset.range t, G.slope (w n)) :
    G.NeutralLoop ∨ G.ExpLoop ∨ G.ExpTrunc := by
  -- A positive integer following $w^3$
  obtain ⟨x, hx1, hx⟩ := hw (3 * t)
  -- The time $a$ of the minimum level within the period
  obtain ⟨a, ha, hamin⟩ :=
    Finset.exists_min_image (Finset.range t) (levSeq G w) ⟨0, Finset.mem_range.2 (by omega)⟩
  have hat : a < t := Finset.mem_range.1 ha
  have hmin : ∀ j < t, levSeq G w a ≤ levSeq G w j := fun j hj => hamin j (Finset.mem_range.2 hj)
  have hP := UF2.levSeq_add_period G w t hper
  have hu1 : 1 ≤ G.step^[a] x := G.iterate_pos x hx1 a
  have hlev : ∀ l ≤ t, G.lev (G.step^[a] x) l = levSeq G w (a + l) - levSeq G w a :=
    fun l hl => UF2.lev_from G x w (3 * t) hx a l (by omega)
  have hcls : G.cls (G.step^[t] (G.step^[a] x)) = G.cls (G.step^[a] x) := by
    rw [UF2.cls_iter]
    show orb G x (t + a) = orb G x a
    rw [hx (t + a) (by omega), hx a (by omega), Nat.add_comm t a, hper]
  have hlam : G.lam (G.step^[a] x) t = ∏ n ∈ Finset.range t, G.slope (w n) := by
    rw [UF2.lam_from G x w (3 * t) hx a t (by omega)]
    exact UF2.prod_rot (fun n => G.slope (w n)) t (fun n => by simp only [hper]) a
  have hμu : 1 ≤ G.lam (G.step^[a] x) t := by rw [hlam]; exact hμ
  -- The level on the window $[a, a+t]$ is at least $\iota_a + \min(0, \iota_w)$
  have key : ∀ l, l ≤ t → levSeq G w a + min 0 (levSeq G w t) ≤ levSeq G w (a + l) := by
    intro l hl
    by_cases h : a + l < t
    · have h1 := hmin (a + l) h
      have h2 : min 0 (levSeq G w t) ≤ 0 := min_le_left _ _
      linarith
    · obtain ⟨r, hr⟩ : ∃ r, a + l = r + t := ⟨a + l - t, by omega⟩
      have hrt : r < t := by omega
      rw [hr, hP r]
      have h1 := hmin r hrt
      have h2 : min 0 (levSeq G w t) ≤ levSeq G w t := min_le_right _ _
      linarith
  by_cases hι : 0 ≤ levSeq G w t
  · -- $\iota_w \ge 0$: a nonnegative loop
    have hnn : G.NonnegLoopAt (G.step^[a] x) t := by
      refine ⟨ht, fun l _ hl => ?_, hcls⟩
      rw [hlev l hl]
      have h1 := key l hl
      rw [min_eq_left hι] at h1
      linarith
    rcases eq_or_lt_of_le hμu with h1 | h1
    · exact Or.inl ⟨G.step^[a] x, t, hu1, hnn, h1.symm⟩
    · exact Or.inr (Or.inl ⟨G.step^[a] x, t, hu1, hnn, h1⟩)
  · -- $\iota_w < 0$: a word whose end is the minimum, `trunc_of_word`
    replace hι : levSeq G w t < 0 := lt_of_not_ge hι
    refine Or.inr (Or.inr (UU11.trunc_of_word G (G.step^[a] x) t hu1 ht hcls ?_ ?_ hμu))
    · rw [hlev t le_rfl, hP a]
      linarith
    · intro l hl
      rw [hlev t le_rfl, hlev l hl, hP a]
      have h1 := key l hl
      rw [min_eq_right hι.le] at h1
      linarith

/-- The end of part 4 of the upstream result: if $\Sigma_g$ is sofic, then $g \notin \mathcal O$. -/
theorem notO_of_sofic {p K M' : ℕ} (G : P2Map p K M') (h : IsSofic (SigmaSet G)) : ¬ G.InO :=
  UF2.notO_of_sofic_aux G (fun w t ht hper hw hμ => witness_of_periodic G w t ht hper hw hμ)
    (fun V E hE hg => heavy_cycle G V E hE hg) (fun _ E L v w hc => closedWalk_mem E L v w hc) h

end Collatz.Buchi.R3.R5E
