import CollatzProof.Buchi.R3.H1.U_U1

/-!
# `R3/H1`, module `U_U2`

Part 1 of the theorem (`y5_1_1_stmt`).
Upstream: `U_U1.lean` (the first lemma `lemma1`, independence of the representative `rep_indep`) and `U_U0.lean` (basic lemmas).

Outline of proof:
* `loop_not_sigmaFin`: the loop property transfers to positive points of the same class (the third part of `rep_indep`). The point $g^{mt}(u^*)$
  reached after $m$ rounds of the loop is in the class $c$, and the level is $\iota_{mt + i} = \iota_{mt} + \iota_i(g^{mt}u^*) \ge 0$.
* `loop_of_not_sigmaFin`: all levels are $\ge 0$. For each $n$, a time at which the minimum of the level on $[n, \infty)$ is attained is
  a ladder time (the two cases of the written proof are not needed: a minimum of natural-number values is always attained). The set of ladder times is
  infinite, and pigeonhole on the map to classes gives two times $i < i'$ in the same class. Transfer the loop property to the representative (`rep_indep`).
* `grow_of_not_sigmaFin`: the first lemma ($N = 0$) and $\lambda_i \ge 1$.
* `not_condR_of_not_sigmaFin`: taking $t$ larger than the maximum of $F$, the orbit does not enter $F$, and $\Phi$ decreases forever.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace PMap

variable {p K : ℕ} (G : PMap p K)

namespace UU2

/-- The loop property at a general point $v$ (not the representative): the level is $\ge 0$ for $1 \le l \le t$, and the class returns after $t$ steps. -/
def LoopAt (v t : ℕ) : Prop :=
  (∀ l, 1 ≤ l → l ≤ t → 0 ≤ G.lev v l) ∧ G.cls (G.step^[t] v) = G.cls v

/-- The loop property transfers to positive points of the same class. -/
lemma loopAt_transfer (v v' t : ℕ) (hv : 1 ≤ v) (hv' : 1 ≤ v') (hc : G.cls v = G.cls v') (ht : 1 ≤ t)
    (h : LoopAt G v t) : LoopAt G v' t :=
  ((rep_indep p K G v v' hv hv' hc).2.2 t ht h.1 h.2)

/-- From a loop at the class $c$, the level is $\ge 0$ at all times. -/
lemma lev_nonneg_of_loop (c : Fin (p ^ K)) (t : ℕ) (h : G.NonnegLoop c t) (s : ℕ) :
    0 ≤ G.lev (G.rep c) s := by
  obtain ⟨ht, hlev, hcls⟩ := h
  have hrep : LoopAt G (G.rep c) t := ⟨hlev, by rw [hcls, G.cls_rep]⟩
  -- The starting point of each round is in the class c and positive
  have hstart : ∀ m, G.cls (G.step^[m * t] (G.rep c)) = c ∧ 0 ≤ G.lev (G.rep c) (m * t) := by
    intro m
    induction m with
    | zero => simp [G.cls_rep, G.lev_zero]
    | succ m ih =>
      obtain ⟨ihc, ihl⟩ := ih
      have hpos : 1 ≤ G.step^[m * t] (G.rep c) := G.iterate_pos _ _ (G.rep_pos c)
      have hL : LoopAt G (G.step^[m * t] (G.rep c)) t :=
        loopAt_transfer G (G.rep c) _ t (G.rep_pos c) hpos (by rw [ihc, G.cls_rep]) ht hrep
      have he : (m + 1) * t = m * t + t := by ring
      refine ⟨?_, ?_⟩
      · rw [he, add_comm (m * t) t, Function.iterate_add_apply, hL.2, ihc]
      · rw [he, G.lev_add]
        have := hL.1 t ht le_rfl
        linarith
  -- A general time
  have hdiv : s = (s / t) * t + s % t := by
    have := Nat.div_add_mod s t
    rw [mul_comm] at this
    exact this.symm
  obtain ⟨hc', hl'⟩ := hstart (s / t)
  have hpos : 1 ≤ G.step^[(s / t) * t] (G.rep c) := G.iterate_pos _ _ (G.rep_pos c)
  have hL : LoopAt G (G.step^[(s / t) * t] (G.rep c)) t :=
    loopAt_transfer G (G.rep c) _ t (G.rep_pos c) hpos (by rw [hc', G.cls_rep]) ht hrep
  rw [hdiv, G.lev_add]
  rcases Nat.eq_zero_or_pos (s % t) with h0 | h0
  · rw [h0, G.lev_zero]; linarith
  · have := hL.1 (s % t) h0 (Nat.mod_lt s (by omega)).le
    linarith

/-- If $\sigma(c) = \infty$, all levels of the representative are $\ge 0$. -/
lemma lev_nonneg_of_not_sigmaFin (c : Fin (p ^ K)) (h : ¬ G.SigmaFin c) (s : ℕ) :
    0 ≤ G.lev (G.rep c) s := by
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · rw [h0, G.lev_zero]
  · by_contra hneg
    exact h ⟨s, h0, lt_of_not_ge hneg⟩

/-- A ladder time: $\iota_l \ge \iota_i$ for all $l \ge i$. -/
def Ladder (u i : ℕ) : Prop := ∀ l, i ≤ l → G.lev u i ≤ G.lev u l

/-- If all levels are $\ge 0$, there is a ladder time beyond every $n$. -/
lemma exists_ladder (u : ℕ) (hnn : ∀ s, 0 ≤ G.lev u s) (n : ℕ) : ∃ i, n ≤ i ∧ Ladder G u i := by
  classical
  let F : ℕ → ℕ := fun l => (G.lev u (n + l)).toNat
  have hex : ∃ m, ∃ l, F l = m := ⟨F 0, 0, rfl⟩
  obtain ⟨l0, hl0⟩ := Nat.find_spec hex
  refine ⟨n + l0, Nat.le_add_right n l0, ?_⟩
  intro l hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hmin : Nat.find hex ≤ F (l0 + k) := Nat.find_min' hex ⟨l0 + k, rfl⟩
  rw [← hl0] at hmin
  have h1 := hnn (n + l0)
  have h2 := hnn (n + (l0 + k))
  have e1 : ((F l0 : ℕ) : ℤ) = G.lev u (n + l0) := Int.toNat_of_nonneg h1
  have e2 : ((F (l0 + k) : ℕ) : ℤ) = G.lev u (n + (l0 + k)) := Int.toNat_of_nonneg h2
  have : ((F l0 : ℕ) : ℤ) ≤ ((F (l0 + k) : ℕ) : ℤ) := by exact_mod_cast hmin
  rw [e1, e2, ← add_assoc] at this
  exact this

end UU2

open UU2 in
lemma loop_not_sigmaFin (c : Fin (p ^ K)) (t : ℕ) (h : G.NonnegLoop c t) : ¬ G.SigmaFin c := by
  rintro ⟨s, _, hs⟩
  have := lev_nonneg_of_loop G c t h s
  linarith

open UU2 in
/-- $\sigma(c) = \infty$ ⇒ some class has a nonnegative loop (ladder times and pigeonhole). -/
lemma loop_of_not_sigmaFin (c : Fin (p ^ K)) (h : ¬ G.SigmaFin c) : ∃ c' t, G.NonnegLoop c' t := by
  classical
  set u := G.rep c with hu
  have hnn : ∀ s, 0 ≤ G.lev u s := lev_nonneg_of_not_sigmaFin G c h
  have hinf : {i | Ladder G u i}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨i, hi, hl⟩ := exists_ladder G u hnn (B + 1)
    have := hB hl
    omega
  obtain ⟨i, hi, i', hi', hne, heq⟩ :=
    hinf.exists_ne_map_eq_of_mapsTo (f := fun i => G.cls (G.step^[i] u))
      (Set.mapsTo_univ _ _) Set.finite_univ
  -- Arrange the order as i < i'
  have key : ∀ a b, a < b → Ladder G u a → G.cls (G.step^[a] u) = G.cls (G.step^[b] u) →
      ∃ c' t, G.NonnegLoop c' t := by
    intro a b hab ha hcl
    set v := G.step^[a] u with hv
    have hvpos : 1 ≤ v := G.iterate_pos _ _ (G.rep_pos c)
    have hloop : LoopAt G v (b - a) := by
      refine ⟨?_, ?_⟩
      · intro l _ _
        have h1 := ha (a + l) (Nat.le_add_right a l)
        rw [G.lev_add] at h1
        linarith
      · rw [hv, ← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
        exact hcl.symm
    have hL' := loopAt_transfer G v (G.rep (G.cls v)) (b - a) hvpos (G.rep_pos _)
      (G.cls_rep _).symm (by omega) hloop
    refine ⟨G.cls v, b - a, by omega, hL'.1, ?_⟩
    rw [hL'.2, G.cls_rep]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key i i' hlt hi heq
  · exact key i' i hlt hi' heq.symm

/-- The growth estimate: if $\sigma(c) = \infty$, then $g^i(u^* + p^Kt) \ge 1 + p^Kt$. -/
lemma grow_of_not_sigmaFin (c : Fin (p ^ K)) (h : ¬ G.SigmaFin c) (t i : ℕ) :
    1 + p ^ K * t ≤ G.step^[i] (G.rep c + p ^ K * t) := by
  have hnn := UU2.lev_nonneg_of_not_sigmaFin G c h
  have hu := G.rep_pos c
  have hmod : G.rep c % p ^ (K + 0) = (G.rep c + p ^ K * t) % p ^ (K + 0) := by
    rw [add_zero, Nat.add_mul_mod_self_left]
  obtain ⟨_, h2, _⟩ := lemma1 p K G 0 i (G.rep c) (G.rep c + p ^ K * t) hu (by omega) hmod
    (fun l _ => by simpa using hnn l)
  have hd := h2 i le_rfl
  have hlam := G.one_le_lam (G.rep c) i (hnn i)
  have hpos : 1 ≤ G.step^[i] (G.rep c) := G.iterate_pos _ _ hu
  have hq : (1 : ℚ) + ((p ^ K * t : ℕ) : ℚ) ≤ ((G.step^[i] (G.rep c + p ^ K * t) : ℕ) : ℚ) := by
    have e : ((G.step^[i] (G.rep c + p ^ K * t) : ℕ) : ℚ) =
        ((G.step^[i] (G.rep c) : ℕ) : ℚ) + G.lam (G.rep c) i * ((p ^ K * t : ℕ) : ℚ) := by
      push_cast at hd ⊢
      linarith
    rw [e]
    have hpq : (1 : ℚ) ≤ ((G.step^[i] (G.rep c) : ℕ) : ℚ) := by exact_mod_cast hpos
    have hnn' : (0 : ℚ) ≤ ((p ^ K * t : ℕ) : ℚ) := by positivity
    nlinarith
  exact_mod_cast hq

lemma not_condR_of_not_sigmaFin (c : Fin (p ^ K)) (h : ¬ G.SigmaFin c) : ¬ G.CondR := by
  rintro ⟨Φ, F, hF⟩
  set t := F.sup id + 1 with ht
  have hpK : 1 ≤ p ^ K := G.pK_pos
  set x : ℕ → ℕ := fun i => G.step^[i] (G.rep c + p ^ K * t) with hx
  have hbig : ∀ i, F.sup id < x i := by
    intro i
    have := G.grow_of_not_sigmaFin c h t i
    have : t ≤ p ^ K * t := Nat.le_mul_of_pos_left t hpK
    simp only [hx]
    omega
  have hnotin : ∀ i, x i ∉ F := by
    intro i hi
    have := Finset.le_sup (f := id) hi
    have := hbig i
    simp at *
    omega
  have hpos : ∀ i, 1 ≤ x i := fun i => by have := hbig i; omega
  have hdesc : ∀ i, Φ (x (i + 1)) < Φ (x i) := by
    intro i
    have := hF (x i) (hpos i) (hnotin i)
    simpa [hx, Function.iterate_succ_apply'] using this
  have hle : ∀ i, Φ (x i) + i ≤ Φ (x 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => have := hdesc i; omega
  have := hle (Φ (x 0) + 1)
  omega

end PMap

/-- Part 1 of the theorem (`y5_1_1_stmt`). -/
theorem y5_1_1 : y5_1_1_stmt := by
  intro p K G
  refine ⟨⟨fun ⟨c, hc⟩ => G.loop_of_not_sigmaFin c hc, fun ⟨c, t, h⟩ => ⟨c, G.loop_not_sigmaFin c t h⟩⟩, ?_⟩
  rintro ⟨c, hc⟩
  exact G.not_condR_of_not_sigmaFin c hc

end Collatz.Buchi.R3.H1
