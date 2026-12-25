/-
Module `U_U4` of H1h (the main theorem with halting classes).
Choose $K'$ such that the shrinking completion `G.comp K' hK` satisfies the hypothesis of part 2 of the main theorem of H1 (every $\sigma < \infty$) and
(b) (a Lean route not in the written proof).
* (b): split the orbit of the completion into "segments". Inside a segment it is an active orbit of $g$; at a halting point $z$, $z \mapsto \lfloor z/p^{K'}\rfloor + 1$ is the start of the next
  segment. If $p^{K'} \ge 2C + 2$, the starts of the segments stay at most $n + 3$, and the constant of (b) for the completion is $4C$.
* Every $\sigma < \infty$: classes with `RetCls` as they are; for the other classes the level at the halting time $s$ is at most $L_{\max}$, and
  the level of the completion at time $s + 1$ is $\le L_{\max} - K' < 0$.
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.H1h.UU4`.
-/
import CollatzProof.Buchi.R3.H1h.Defs
import CollatzProof.Buchi.R3.H1h.U_U0
import CollatzProof.Buchi.R3.H1h.U_U1
import CollatzProof.Buchi.R3.H1h.U_U2
import CollatzProof.Buchi.R3.H1h.U_U3

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

namespace UU4

variable {p K : ℕ} (G : PMapH p K)

/-- An active point is not a point of a halting class. -/
lemma not_halt_of_active (x : ℕ) (ha : G.Active x) (hh : G.IsHalt x) : False := by
  obtain ⟨-, hs⟩ := ha
  unfold PMapH.ActiveCls at hs
  unfold PMapH.IsHalt at hh
  rw [hh] at hs
  exact absurd hs (by simp)

/-- The halting time is unique. -/
lemma haltAt_unique (u s s' : ℕ) (h : G.HaltAt u s) (h' : G.HaltAt u s') : s = s' := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact (not_halt_of_active G _ (h'.1 s hlt) h.2).elim
  · exact heq
  · exact (not_halt_of_active G _ (h.1 s' hgt) h'.2).elim

open Classical in
/-- The level at the halting time of the representative of the class $c$ (rounded up to a natural number; 0 if it does not halt). -/
noncomputable def haltLev (c : Fin (p ^ K)) : ℕ :=
  if h : ∃ s, G.HaltAt (G.full.rep c) s then (G.full.lev (G.full.rep c) h.choose).toNat else 0

lemma lev_le_haltLev (c : Fin (p ^ K)) (s : ℕ) (hs : G.HaltAt (G.full.rep c) s) :
    G.full.lev (G.full.rep c) s ≤ (haltLev G c : ℤ) := by
  have h : ∃ s, G.HaltAt (G.full.rep c) s := ⟨s, hs⟩
  unfold haltLev
  rw [dite_eq_left h, haltAt_unique G _ _ _ h.choose_spec hs]
  exact Int.self_le_toNat _

variable (K' : ℕ) (hK : K ≤ K')

/-- Segment invariant: step $j$ of the completion is step $i$ of $g$ from the start $y$ of some segment ($1 \le y \le n + 3$), active in between. -/
lemma seg_inv (C : ℕ) (hC : ∀ n j, 1 ≤ n → G.ActPre n j → G.full.step^[j] n ≤ C * n + C)
    (hp : 2 * C + 2 ≤ p ^ K') (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    ∃ y i, 1 ≤ y ∧ y ≤ n + 3 ∧ G.ActPre y i ∧ (G.comp K' hK).step^[j] n = G.full.step^[i] y := by
  induction j with
  | zero => exact ⟨n, 0, hn, by omega, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
  | succ j ih =>
    obtain ⟨y, i, hy1, hy, hact, heq⟩ := ih
    have hz1 : 1 ≤ G.full.step^[i] y := G.full.iterate_pos y i hy1
    rw [Function.iterate_succ_apply', heq]
    rcases G.active_or_halt _ hz1 with ha | hh
    · refine ⟨y, i + 1, hy1, hy, (G.actPre_succ y i).2 ⟨hact, ha⟩, ?_⟩
      rw [G.comp_step_active K' hK _ ha, Function.iterate_succ_apply']
    · refine ⟨G.full.step^[i] y / p ^ K' + 1, 0, Nat.le_add_left 1 _, ?_,
        fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
      · have hzle := hC y i hy1 hact
        have hpos : 0 < 2 * C + 2 := by omega
        have h1 : G.full.step^[i] y / p ^ K' ≤ G.full.step^[i] y / (2 * C + 2) :=
          Nat.div_le_div_left hp hpos
        have h2 : G.full.step^[i] y ≤ (2 * C + 2) * (n + 2) := by
          have : C * y ≤ C * (n + 3) := Nat.mul_le_mul_left C hy
          nlinarith [Nat.zero_le (C * n)]
        have h3 : G.full.step^[i] y / (2 * C + 2) ≤ n + 2 := Nat.div_le_of_le_mul h2
        have h4 := h1.trans h3
        generalize G.full.step^[i] y / p ^ K' = a at h4 ⊢
        omega
      · rw [G.comp_step_halt K' hK _ hz1 hh]
        rfl

end UU4

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

variable (K' : ℕ) (hK : K ≤ K')

/-! ## `U_U4` (b) for the completion and "every $\sigma < \infty$" -/

/-- From (b) for $G$ (constant $C$), (b) for the completion with $p^{K'} \ge 2C + 2$ (a halting step is $\lfloor x/p^{K'}\rfloor + 1$, and the starts of the segments stay
at most $n + 3$). -/
lemma comp_condB_of (C : ℕ) (hC : ∀ n j, 1 ≤ n → G.ActPre n j → G.full.step^[j] n ≤ C * n + C)
    (hp : 2 * C + 2 ≤ p ^ K') : (G.comp K' hK).CondB := by
  refine ⟨4 * C, fun n j hn => ?_⟩
  obtain ⟨y, i, hy1, hy, hact, heq⟩ := UU4.seg_inv G K' hK C hC hp n hn j
  rw [heq]
  have h1 := hC y i hy1 hact
  have h2 : C * y ≤ C * (n + 3) := Nat.mul_le_mul_left C hy
  nlinarith [Nat.zero_le (C * n)]

/-- Upper bound $L_{\max}$ of levels: the maximum of the levels at the halting time of the representatives of the "classes with $H(c) < \sigma(c)$". -/
lemma exists_Lmax (hρ : G.AllRhoFin) : ∃ Lmax : ℕ, ∀ c : Fin (p ^ K), ¬ G.RetCls c →
    ∀ s, G.HaltAt (G.full.rep c) s → (∀ i, 1 ≤ i → i ≤ s → 0 ≤ G.full.lev (G.full.rep c) i) →
      G.full.lev (G.full.rep c) s ≤ Lmax := by
  refine ⟨Finset.univ.sup (UU4.haltLev G), fun c _ s hs _ => ?_⟩
  refine (UU4.lev_le_haltLev G c s hs).trans ?_
  exact_mod_cast Finset.le_sup (f := UU4.haltLev G) (Finset.mem_univ c)

/-- If $K' > L_{\max}$, then $\sigma < \infty$ for every class of the completion. -/
lemma comp_allSigmaFin_of (hρ : G.AllRhoFin) (Lmax : ℕ)
    (hL : ∀ c : Fin (p ^ K), ¬ G.RetCls c → ∀ s, G.HaltAt (G.full.rep c) s →
      (∀ i, 1 ≤ i → i ≤ s → 0 ≤ G.full.lev (G.full.rep c) i) → G.full.lev (G.full.rep c) s ≤ Lmax)
    (hK' : Lmax < K') : (G.comp K' hK).AllSigmaFin := by
  intro c'
  have hu : 1 ≤ (G.comp K' hK).rep c' := (G.comp K' hK).rep_pos c'
  show (G.comp K' hK).HasReturn ((G.comp K' hK).rep c')
  generalize (G.comp K' hK).rep c' = u at hu ⊢
  by_cases hret : G.RetCls (G.full.cls u)
  · -- first return before halting: active up to time $\sigma$, and the levels of the completion are the same
    obtain ⟨⟨hs1, hact, hneg⟩, -, -⟩ := G.retCls_point u hu hret
    exact ⟨_, hs1, by rw [G.comp_lev K' hK u _ hact _ le_rfl]; exact hneg⟩
  · -- halting first: halts at time $s$ with level $\le L_{\max}$, and the level of the next step of the completion is $-K'$
    obtain ⟨s, hhalt, hnn⟩ := G.haltCls_spec (G.full.cls u) (hρ _) hret
    have hcr : G.full.cls (G.full.rep (G.full.cls u)) = G.full.cls u := G.full.cls_rep _
    obtain ⟨hhalt', hagree⟩ :=
      (PMapH.rep_indep p K G (G.full.rep (G.full.cls u)) u (G.full.rep_pos _) hu hcr).2.1 s hhalt hnn
    have hlev : G.full.lev u s ≤ Lmax := by
      rw [(hagree s le_rfl).2]
      exact hL _ hret s hhalt hnn
    have hcl : (G.comp K' hK).lev u s = G.full.lev u s := G.comp_lev K' hK u s hhalt'.1 s le_rfl
    have hit : (G.comp K' hK).step^[s] u = G.full.step^[s] u := G.comp_iterate K' hK u s hhalt'.1 s le_rfl
    have hio : (G.comp K' hK).iota ((G.comp K' hK).cls ((G.comp K' hK).step^[s] u)) = -(K' : ℤ) := by
      rw [hit]
      exact G.comp_iota_halt K' hK _ hhalt'.2
    refine ⟨s + 1, by omega, ?_⟩
    rw [(G.comp K' hK).lev_add u s 1, (G.comp K' hK).lev_one, hio, hcl]
    have : (Lmax : ℤ) < K' := by exact_mod_cast hK'
    linarith

end PMapH

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

/-- Summary of `U_U4`: from every $\rho < \infty$ and (b), there is $K'$ such that the completion satisfies the hypothesis of part 2 of the main theorem of H1. -/
lemma exists_good_comp (hρ : G.AllRhoFin) (hB : G.CondB) :
    ∃ K' : ℕ, ∃ hK : K ≤ K', (G.comp K' hK).AllSigmaFin ∧ (G.comp K' hK).CondB := by
  obtain ⟨Lmax, hL⟩ := G.exists_Lmax hρ
  obtain ⟨C, hC⟩ := hB
  refine ⟨max K (max (Lmax + 1) (2 * C + 2)), le_max_left _ _, ?_, ?_⟩
  · exact G.comp_allSigmaFin_of _ _ hρ Lmax hL (by omega)
  · apply G.comp_condB_of _ _ C hC
    have h1 : 2 * C + 2 ≤ max K (max (Lmax + 1) (2 * C + 2)) := by omega
    exact h1.trans (Nat.lt_pow_self G.prime.one_lt).le

end PMapH

end Collatz.Buchi.R3.H1h
