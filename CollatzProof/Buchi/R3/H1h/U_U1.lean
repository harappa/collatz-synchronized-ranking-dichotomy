/-
Module `U_U1` of H1h (the main theorem with halting classes).
Part 1 of the main theorem.

Outline of the proof:
* `forever_of_loop`: a point reached by following the loop $m$ times lies in the class $c$, and (iv) of `rep_indep` transfers the activity along the loop to that point
  (for the levels, H1's `UU2.lev_nonneg_of_loop` applied to `G.full`).
* `forever_of_not_rhoFin`, `not_rhoFin_of_forever`: induction on time (`HaltAt` if halted, `RetAt` if the level is negative).
* `loop_of_forever`: copies the proof of H1's `loop_of_not_sigmaFin` (ladder times and the pigeonhole principle) and adds that the start of the loop is a point on the orbit
  (hence active). The properties of the loop and the activity are transferred to the representative by (iv) of `rep_indep`.
* `not_condR_of_forever`: adds to the proof of H1's `not_condR_of_not_sigmaFin` that the orbit of $u^* + p^Kt$ is active
  (`lemma1` of `U_U0` with $N = 0$). The growth estimate applies H1's `grow_of_not_sigmaFin` to `G.full`
  ($\neg$`G.full.SigmaFin c` follows from all levels being $\ge 0$).
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.H1h.UU1`.
-/
import CollatzProof.Buchi.R3.H1h.Defs
import CollatzProof.Buchi.R3.H1h.U_U0

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

namespace UU1

variable {p K : ℕ} (G : PMapH p K)

/-- $m$ rounds of the loop: $u_0, \dots, u_{mt-1}$ of the representative are active, and $u_{mt}$ is in the class $c$. -/
lemma loop_rounds (c : Fin (p ^ K)) (t : ℕ) (h : G.NonnegLoop c t) (m : ℕ) :
    G.ActPre (G.full.rep c) (m * t) ∧ G.full.cls (G.full.step^[m * t] (G.full.rep c)) = c := by
  obtain ⟨⟨ht, hlev, hcls⟩, hact⟩ := h
  induction m with
  | zero => exact ⟨fun i hi => by simp at hi, by simp [G.full.cls_rep]⟩
  | succ m ih =>
    obtain ⟨iha, ihc⟩ := ih
    have hv : 1 ≤ G.full.step^[m * t] (G.full.rep c) := G.full.iterate_pos _ _ (G.full.rep_pos c)
    have hcv : G.full.cls (G.full.rep c) = G.full.cls (G.full.step^[m * t] (G.full.rep c)) := by
      rw [G.full.cls_rep, ihc]
    obtain ⟨-, -, -, h4⟩ := PMapH.rep_indep p K G (G.full.rep c) _ (G.full.rep_pos c) hv hcv
    obtain ⟨hav, -, hcv'⟩ := h4 t ht hact hlev (by rw [hcls, G.full.cls_rep])
    have he : (m + 1) * t = m * t + t := by ring
    refine ⟨?_, ?_⟩
    · rw [he]; exact (G.actPre_add _ _ _).mpr ⟨iha, hav⟩
    · rw [he, add_comm (m * t) t, Function.iterate_add_apply, hcv', ihc]

end UU1

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

/-! ## `U_U1` Part 1 of the main theorem -/

lemma forever_of_loop (c : Fin (p ^ K)) (t : ℕ) (h : G.NonnegLoop c t) (s : ℕ) :
    G.ActPre (G.full.rep c) s ∧ 0 ≤ G.full.lev (G.full.rep c) s := by
  refine ⟨?_, Collatz.Buchi.R3.H1.PMap.UU2.lev_nonneg_of_loop G.full c t h.1 s⟩
  have ht : 1 ≤ t := h.1.1
  have hs : s ≤ (s + 1) * t := by nlinarith
  exact G.actPre_mono hs (UU1.loop_rounds G c t h (s + 1)).1

lemma forever_of_not_rhoFin (c : Fin (p ^ K)) (h : ¬ G.RhoFin c) (s : ℕ) :
    G.ActPre (G.full.rep c) s ∧ 0 ≤ G.full.lev (G.full.rep c) s := by
  induction s with
  | zero => exact ⟨fun i hi => by simp at hi, by rw [G.full.lev_zero]⟩
  | succ s ih =>
    obtain ⟨iha, -⟩ := ih
    have hact : G.Active (G.full.step^[s] (G.full.rep c)) := by
      rcases G.active_or_halt _ (G.full.iterate_pos _ s (G.full.rep_pos c)) with ha | hh
      · exact ha
      · exact absurd ⟨s, Or.inr ⟨iha, hh⟩⟩ h
    have hact' : G.ActPre (G.full.rep c) (s + 1) := (G.actPre_succ _ _).mpr ⟨iha, hact⟩
    refine ⟨hact', ?_⟩
    by_contra hneg
    exact h ⟨s + 1, Or.inl ⟨by omega, hact', lt_of_not_ge hneg⟩⟩

lemma not_rhoFin_of_forever (c : Fin (p ^ K))
    (h : ∀ s, G.ActPre (G.full.rep c) s ∧ 0 ≤ G.full.lev (G.full.rep c) s) : ¬ G.RhoFin c := by
  rintro ⟨s, ⟨-, -, hs⟩ | ⟨-, hh⟩⟩
  · have := (h s).2
    omega
  · have ha : G.Active (G.full.step^[s] (G.full.rep c)) := (h (s + 1)).1 s (by omega)
    obtain ⟨-, hsome⟩ := ha
    unfold IsHalt at hh
    unfold ActiveCls at hsome
    rw [hh] at hsome
    exact absurd hsome (by simp)

/-- From an orbit that never stops and never reaches a negative level, a nonnegative loop at some class (ladder times and the pigeonhole principle; the class of the loop lies on the orbit, hence is active).
H1's `loop_of_not_sigmaFin` does not say at which class the loop is, so it cannot be used as is (it might pick up a self-loop at a halting class of the identity completion). -/
lemma loop_of_forever (u : ℕ) (hu : 1 ≤ u) (h : ∀ s, G.ActPre u s ∧ 0 ≤ G.full.lev u s) :
    ∃ c t, G.NonnegLoop c t := by
  classical
  have hnn : ∀ s, 0 ≤ G.full.lev u s := fun s => (h s).2
  have hinf : {i | Collatz.Buchi.R3.H1.PMap.UU2.Ladder G.full u i}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨i, hi, hl⟩ := Collatz.Buchi.R3.H1.PMap.UU2.exists_ladder G.full u hnn (B + 1)
    have := hB hl
    omega
  obtain ⟨i, hi, i', hi', hne, heq⟩ :=
    hinf.exists_ne_map_eq_of_mapsTo (f := fun i => G.full.cls (G.full.step^[i] u))
      (Set.mapsTo_univ _ _) Set.finite_univ
  -- if ladder times a < b are in the same class, the interval [a, b] is a loop at the class u_a mod p^K
  have key : ∀ a b, a < b → Collatz.Buchi.R3.H1.PMap.UU2.Ladder G.full u a →
      G.full.cls (G.full.step^[a] u) = G.full.cls (G.full.step^[b] u) → ∃ c t, G.NonnegLoop c t := by
    intro a b hab ha hcl
    set v := G.full.step^[a] u with hv
    have hvpos : 1 ≤ v := G.full.iterate_pos _ _ hu
    have hab' : a + (b - a) = b := Nat.add_sub_cancel' hab.le
    have hactv : G.ActPre v (b - a) := by
      have := (h b).1
      rw [← hab'] at this
      exact ((G.actPre_add u a (b - a)).mp this).2
    have hlevv : ∀ l, 1 ≤ l → l ≤ b - a → 0 ≤ G.full.lev v l := by
      intro l _ _
      have h1 := ha (a + l) (Nat.le_add_right a l)
      rw [G.full.lev_add] at h1
      linarith
    have hclv : G.full.cls (G.full.step^[b - a] v) = G.full.cls v := by
      rw [hv, ← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
      exact hcl.symm
    obtain ⟨-, -, -, h4⟩ := PMapH.rep_indep p K G v (G.full.rep (G.full.cls v)) hvpos
      (G.full.rep_pos _) (G.full.cls_rep _).symm
    obtain ⟨hact', hlev', hcls'⟩ := h4 (b - a) (by omega) hactv hlevv hclv
    refine ⟨G.full.cls v, b - a, ⟨by omega, hlev', ?_⟩, hact'⟩
    rw [hcls', G.full.cls_rep]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key i i' hlt hi heq
  · exact key i' i hlt hi' heq.symm

lemma not_condR_of_forever (c : Fin (p ^ K))
    (h : ∀ s, G.ActPre (G.full.rep c) s ∧ 0 ≤ G.full.lev (G.full.rep c) s) : ¬ G.CondR := by
  rintro ⟨Φ, F, hF⟩
  have hns : ¬ G.full.SigmaFin c := by
    rintro ⟨s, -, hs⟩
    have := (h s).2
    omega
  set t := F.sup id + 1 with ht
  have hpK : 1 ≤ p ^ K := G.full.pK_pos
  set x : ℕ → ℕ := fun i => G.full.step^[i] (G.full.rep c + p ^ K * t) with hx
  have hbig : ∀ i, F.sup id < x i := by
    intro i
    have := G.full.grow_of_not_sigmaFin c hns t i
    have : t ≤ p ^ K * t := Nat.le_mul_of_pos_left t hpK
    simp only [hx]
    omega
  have hnotin : ∀ i, x i ∉ F := by
    intro i hi
    have := Finset.le_sup (f := id) hi
    have := hbig i
    simp at *
    omega
  -- the orbit of u* + p^K t is active (Lemma 1 with N = 0)
  have hact : ∀ i, G.Active (x i) := by
    intro i
    have hmod : G.full.rep c % p ^ (K + 0) = (G.full.rep c + p ^ K * t) % p ^ (K + 0) := by
      rw [add_zero, Nat.add_mul_mod_self_left]
    obtain ⟨h0, -⟩ := PMapH.lemma1 p K G 0 (i + 1) (G.full.rep c) (G.full.rep c + p ^ K * t)
      (G.full.rep_pos c) (by have := G.full.rep_pos c; omega) hmod (h (i + 1)).1
      (fun l _ => by simpa using (h l).2)
    exact h0 i (by omega)
  have hdesc : ∀ i, Φ (x (i + 1)) < Φ (x i) := by
    intro i
    have := hF (x i) (hact i) (hnotin i)
    simpa [hx, Function.iterate_succ_apply'] using this
  have hle : ∀ i, Φ (x i) + i ≤ Φ (x 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => have := hdesc i; omega
  have := hle (Φ (x 0) + 1)
  omega

end PMapH

theorem y5_1_1 : y5_1_1_stmt := by
  intro p K G
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, hc⟩
    exact G.loop_of_forever (G.full.rep c) (G.full.rep_pos c) (G.forever_of_not_rhoFin c hc)
  · rintro ⟨c, t, hl⟩
    exact ⟨c, G.not_rhoFin_of_forever c (G.forever_of_loop c t hl)⟩
  · rintro ⟨c, hc⟩
    exact G.not_condR_of_forever c (G.forever_of_not_rhoFin c hc)

end Collatz.Buchi.R3.H1h
