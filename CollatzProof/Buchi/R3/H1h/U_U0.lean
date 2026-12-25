/-
Module `U_U0` of H1h (the main theorem with halting classes).
Basic lemmas, Lemma 1, independence of the representative, and times per class.

Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.H1h.UU0`.
-/
import CollatzProof.Buchi.R3.H1h.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

namespace UU0

variable {p K : ℕ} (G : PMapH p K)

/-- At a point of a halting class, the branch of the identity completion is the identity branch (in the form with the class of the point). -/
lemma full_br_none' (x : ℕ) (h : G.IsHalt x) : G.full.br (G.full.cls x) = idBr := by
  show (G.br (G.full.cls x)).getD idBr = idBr
  unfold PMapH.IsHalt at h
  rw [h]; rfl

/-- At a point of an active class, the branch of the identity completion is the original branch (in the form with the class of the point). -/
lemma full_br_some' {x : ℕ} {β : Branch} (h : G.br (G.full.cls x) = some β) :
    G.full.br (G.full.cls x) = β := by
  show (G.br (G.full.cls x)).getD idBr = β
  rw [h]; rfl

end UU0

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

/-! ## `U_U0` Basics and Lemma 1 -/

lemma full_br_some {s : Fin (p ^ K)} {β : Branch} (h : G.br s = some β) : G.full.br s = β := by
  simp [full, h]

lemma full_br_none {s : Fin (p ^ K)} (h : G.br s = none) : G.full.br s = idBr := by
  simp [full, h]

lemma step_of_isHalt (x : ℕ) (h : G.IsHalt x) : G.full.step x = x := by
  simp only [PMap.step, UU0.full_br_none' G x h, idBr, brApp]
  simp

lemma iota_of_isHalt (x : ℕ) (h : G.IsHalt x) : G.full.iota (G.full.cls x) = 0 := by
  simp [PMap.iota, UU0.full_br_none' G x h, idBr]

lemma active_or_halt (x : ℕ) (hx : 1 ≤ x) : G.Active x ∨ G.IsHalt x := by
  unfold Active ActiveCls IsHalt
  rcases h : G.br (G.full.cls x) with _ | β
  · right; rfl
  · left; exact ⟨hx, by simp⟩

lemma actPre_mono {u s s' : ℕ} (h : s ≤ s') : G.ActPre u s' → G.ActPre u s :=
  fun h' i hi => h' i (lt_of_lt_of_le hi h)

lemma actPre_succ (u s : ℕ) : G.ActPre u (s + 1) ↔ G.ActPre u s ∧ G.Active (G.full.step^[s] u) := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h s (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h1 i hi
    · exact h2

lemma actPre_add (u a b : ℕ) :
    G.ActPre u (a + b) ↔ G.ActPre u a ∧ G.ActPre (G.full.step^[a] u) b := by
  constructor
  · intro h
    refine ⟨fun i hi => h i (by omega), fun i hi => ?_⟩
    have := h (a + i) (by omega)
    rwa [add_comm, Function.iterate_add_apply] at this
  · rintro ⟨h1, h2⟩ i hi
    by_cases hia : i < a
    · exact h1 i hia
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hia)
      have := h2 k (by omega)
      rwa [← Function.iterate_add_apply, add_comm] at this

/-- After halting the orbit stops (the orbit of the identity completion does not move, and neither does the level). -/
lemma halted_frozen (u s : ℕ) (h : G.IsHalt (G.full.step^[s] u)) (i : ℕ) :
    G.full.step^[s + i] u = G.full.step^[s] u ∧ G.full.lev u (s + i) = G.full.lev u s := by
  have hfix : Function.IsFixedPt G.full.step (G.full.step^[s] u) := G.step_of_isHalt _ h
  have hit : ∀ l, G.full.step^[l] (G.full.step^[s] u) = G.full.step^[s] u := fun l => hfix.iterate l
  refine ⟨?_, ?_⟩
  · rw [add_comm, Function.iterate_add_apply, hit]
  · rw [G.full.lev_add]
    have : G.full.lev (G.full.step^[s] u) i = 0 := by
      unfold PMap.lev
      apply Finset.sum_eq_zero
      intro l _
      rw [hit l]
      exact G.iota_of_isHalt _ h
    rw [this, add_zero]

/-- Activity is determined by the class $\bmod p^K$ alone. -/
lemma active_of_cls {x x' : ℕ} (hx' : 1 ≤ x') (hc : G.full.cls x = G.full.cls x') :
    G.Active x → G.Active x' := by
  rintro ⟨-, h⟩
  exact ⟨hx', by rw [← hc]; exact h⟩

theorem lemma1 : lemma1_stmt := by
  intro p K G N s u u' hu hu' hmod hact hlev
  obtain ⟨h1, h2, h3⟩ := Collatz.Buchi.R3.H1.lemma1 p K G.full N s u u' hu hu' hmod hlev
  refine ⟨fun i hi => ?_, h1, h2, h3⟩
  exact G.active_of_cls (G.full.iterate_pos u' i hu') (h1 i hi).symm (hact i hi)

end PMapH

namespace UU0

variable {p K : ℕ} (G : PMapH p K)

/-- Active up to the time of the first negative level (since the level does not move after halting). -/
lemma actPre_of_first_neg (u : ℕ) (hu : 1 ≤ u) (s : ℕ) (hs : G.full.lev u s < 0)
    (hmin : ∀ i, 1 ≤ i → i < s → 0 ≤ G.full.lev u i) : G.ActPre u s := by
  intro i hi
  rcases G.active_or_halt _ (G.full.iterate_pos u i hu) with h | h
  · exact h
  · exfalso
    obtain ⟨-, hlev⟩ := G.halted_frozen u i h (s - i)
    rw [Nat.add_sub_cancel' hi.le] at hlev
    have h0 : 0 ≤ G.full.lev u i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · simp [PMap.lev]
      · exact hmin i hi1 hi
    omega

/-- From "level $\ge 0$ for $1 \le i < s$" to "level $\ge -0$ for $l < s$" (the form of the hypothesis of Lemma 1 with $N = 0$). -/
lemma nonneg_lt (u s : ℕ) (h : ∀ i, 1 ≤ i → i < s → 0 ≤ G.full.lev u i) :
    ∀ l < s, -((0 : ℕ) : ℤ) ≤ G.full.lev u l := by
  intro l hl
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · simp [G.full.lev_zero]
  · simpa using h l hl0 hl

/-- Positive points of the same class agree modulo $p^{K+0}$ (the form of the hypothesis of Lemma 1 with $N = 0$). -/
lemma mod_of_cls (u u' : ℕ) (hc : G.full.cls u = G.full.cls u') :
    u % p ^ (K + 0) = u' % p ^ (K + 0) := by
  have := congrArg Fin.val hc
  simpa [PMap.cls, PMap.clsJ] using this

/-- Lemma 1 with $N = 0$: for positive points $u, u'$ of the same class, if $u_0, \dots, u_{s-1}$ are active and the level is $\ge 0$ for $1 \le i < s$, then
$u'_0, \dots, u'_{s-1}$ are also active, and the products of slopes and the levels at times $\le s$ agree. -/
lemma same_upto (u u' s : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u') (hc : G.full.cls u = G.full.cls u')
    (hact : G.ActPre u s) (hmin : ∀ i, 1 ≤ i → i < s → 0 ≤ G.full.lev u i) :
    G.ActPre u' s ∧ (∀ l < s, G.full.cls (G.full.step^[l] u') = G.full.cls (G.full.step^[l] u)) ∧
      (∀ i ≤ s, G.full.lam u' i = G.full.lam u i ∧ G.full.lev u' i = G.full.lev u i) ∧
      (0 ≤ G.full.lev u s → G.full.cls (G.full.step^[s] u') = G.full.cls (G.full.step^[s] u)) := by
  obtain ⟨h0, h1, -, h3⟩ := PMapH.lemma1 p K G 0 s u u' hu hu' (mod_of_cls G u u' hc) hact
    (nonneg_lt G u s hmin)
  refine ⟨h0, h1, Collatz.Buchi.R3.H1.UU1.agree G.full u u' s h1, fun h => h3 (by simpa using h)⟩

/-- From evidence of `RetAt`, the least evidence (first return). -/
lemma first_retAt (u : ℕ) (hu : 1 ≤ u) (s : ℕ) (h : G.RetAt u s) :
    ∃ s0, G.RetAt u s0 ∧ ∀ i, 1 ≤ i → i < s0 → 0 ≤ G.full.lev u i := by
  obtain ⟨hs1, -, hs⟩ := h
  obtain ⟨s0, h01, h0, hmin⟩ := Collatz.Buchi.R3.H1.UU1.first_return G.full u ⟨s, hs1, hs⟩
  exact ⟨s0, ⟨h01, actPre_of_first_neg G u hu s0 h0 hmin, h0⟩, hmin⟩

end UU0

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

theorem rep_indep : rep_indep_stmt := by
  intro p K G u u' hu hu' hc
  -- (i) first return
  have hI : ∀ v v' : ℕ, 1 ≤ v → 1 ≤ v' → G.full.cls v = G.full.cls v' →
      ∀ s, G.RetAt v s → (∀ i, 1 ≤ i → i < s → 0 ≤ G.full.lev v i) →
        G.RetAt v' s ∧ ∀ i ≤ s, G.full.lam v' i = G.full.lam v i ∧ G.full.lev v' i = G.full.lev v i := by
    intro v v' hv hv' hcv s ⟨hs1, hact, hs⟩ hmin
    obtain ⟨h0, -, hag, -⟩ := UU0.same_upto G v v' s hv hv' hcv hact hmin
    exact ⟨⟨hs1, h0, by rw [(hag s le_rfl).2]; exact hs⟩, hag⟩
  refine ⟨hI u u' hu hu' hc, ?_, ?_, ?_⟩
  · -- (ii) halt
    intro s ⟨hact, hhalt⟩ hnn
    obtain ⟨h0, -, hag, h3⟩ := UU0.same_upto G u u' s hu hu' hc hact
      (fun i hi1 his => hnn i hi1 his.le)
    have hlevs : 0 ≤ G.full.lev u s := by
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simp [G.full.lev_zero]
      · exact hnn s hs0 le_rfl
    refine ⟨⟨h0, ?_⟩, hag⟩
    unfold IsHalt at hhalt ⊢
    rw [h3 hlevs]; exact hhalt
  · -- (iii) kind
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨s0, h0, hmin⟩ := UU0.first_retAt G u hu s hs
      exact ⟨s0, (hI u u' hu hu' hc s0 h0 hmin).1⟩
    · rintro ⟨s, hs⟩
      obtain ⟨s0, h0, hmin⟩ := UU0.first_retAt G u' hu' s hs
      exact ⟨s0, (hI u' u hu' hu hc.symm s0 h0 hmin).1⟩
  · -- (iv) nonnegative loop
    intro t ht hact hnn hct
    obtain ⟨h0, -, hag, h3⟩ := UU0.same_upto G u u' t hu hu' hc hact
      (fun i hi1 hit => hnn i hi1 hit.le)
    refine ⟨h0, fun l hl1 hlt => ?_, ?_⟩
    · rw [(hag l hlt).2]; exact hnn l hl1 hlt
    · rw [h3 (hnn t ht le_rfl), hct, hc]

/-- "A class with $\sigma(c) \le H(c)$" ⟺ the identity completion has a first return. -/
lemma retCls_iff_hasReturn (c : Fin (p ^ K)) : G.RetCls c ↔ G.full.HasReturn (G.full.rep c) := by
  constructor
  · rintro ⟨s, hs1, -, hs⟩
    exact ⟨s, hs1, hs⟩
  · intro h
    classical
    refine ⟨Nat.find h, (Nat.find_spec h).1, ?_, (Nat.find_spec h).2⟩
    apply UU0.actPre_of_first_neg G _ (G.full.rep_pos c) _ (Nat.find_spec h).2
    intro i hi1 hi
    have := Nat.find_min h hi
    push Not at this
    exact this hi1

/-- `G.full.sig c` is $\sigma(c)$ of the written proof (for a class with `RetCls`). -/
lemma sig_retAt (c : Fin (p ^ K)) (h : G.RetCls c) :
    G.RetAt (G.full.rep c) (G.full.sig c) ∧
      ∀ i, 1 ≤ i → i < G.full.sig c → 0 ≤ G.full.lev (G.full.rep c) i := by
  classical
  have hr : G.full.HasReturn (G.full.rep c) := (G.retCls_iff_hasReturn c).mp h
  have hsig : G.full.sig c = Nat.find hr := by
    unfold PMap.sig
    split_ifs
    rfl
  have hmin : ∀ i, 1 ≤ i → i < G.full.sig c → 0 ≤ G.full.lev (G.full.rep c) i := by
    intro i hi1 hi
    rw [hsig] at hi
    have := Nat.find_min hr hi
    push Not at this
    exact this hi1
  refine ⟨⟨?_, ?_, ?_⟩, hmin⟩
  · rw [hsig]; exact (Nat.find_spec hr).1
  · apply UU0.actPre_of_first_neg G _ (G.full.rep_pos c) _ _ hmin
    rw [hsig]; exact (Nat.find_spec hr).2
  · rw [hsig]; exact (Nat.find_spec hr).2

/-- $\iota_{\sigma(c)}(c) \in [-K, -1]$. -/
lemma lev_sig_bounds (c : Fin (p ^ K)) (h : G.RetCls c) :
    1 ≤ -(G.full.lev (G.full.rep c) (G.full.sig c)) ∧ -(G.full.lev (G.full.rep c) (G.full.sig c)) ≤ K := by
  obtain ⟨⟨hs1, -, hs⟩, hmin⟩ := G.sig_retAt c h
  refine ⟨by omega, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, G.full.sig c = m + 1 := ⟨G.full.sig c - 1, by omega⟩
  have hlev : G.full.lev (G.full.rep c) (G.full.sig c) =
      G.full.lev (G.full.rep c) m + G.full.iota (G.full.cls (G.full.step^[m] (G.full.rep c))) := by
    rw [hm, G.full.lev_add, G.full.lev_one]
  have h0 : 0 ≤ G.full.lev (G.full.rep c) m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [G.full.lev_zero]
    · exact hmin m hm0 (by omega)
  have := G.full.iota_ge (G.full.cls (G.full.step^[m] (G.full.rep c)))
  rw [hlev]
  linarith

/-- At any positive point of a class with `RetCls`: `RetAt` holds at the first return time `G.full.sig`, and the quantities at times $\le\sigma$ are the same as for the representative. -/
lemma retCls_point (u : ℕ) (hu : 1 ≤ u) (h : G.RetCls (G.full.cls u)) :
    G.RetAt u (G.full.sig (G.full.cls u)) ∧ (∀ i, 1 ≤ i → i < G.full.sig (G.full.cls u) → 0 ≤ G.full.lev u i) ∧
      ∀ i ≤ G.full.sig (G.full.cls u), G.full.lam u i = G.full.lam (G.full.rep (G.full.cls u)) i ∧
        G.full.lev u i = G.full.lev (G.full.rep (G.full.cls u)) i := by
  set c := G.full.cls u with hcdef
  obtain ⟨hret, hmin⟩ := G.sig_retAt c h
  have hc : G.full.cls (G.full.rep c) = G.full.cls u := G.full.cls_rep c
  obtain ⟨h1, -, -, -⟩ := rep_indep p K G (G.full.rep c) u (G.full.rep_pos c) hu hc
  obtain ⟨hR, hag⟩ := h1 (G.full.sig c) hret hmin
  refine ⟨hR, fun i hi1 his => ?_, hag⟩
  rw [(hag i his.le).2]; exact hmin i hi1 his

/-- "A class with $H(c) < \sigma(c)$": if $\rho$ is finite and the class is not `RetCls`, the representative halts at some time $s$, and the levels in between are $\ge 0$. -/
lemma haltCls_spec (c : Fin (p ^ K)) (hρ : G.RhoFin c) (h : ¬ G.RetCls c) :
    ∃ s, G.HaltAt (G.full.rep c) s ∧ ∀ i, 1 ≤ i → i ≤ s → 0 ≤ G.full.lev (G.full.rep c) i := by
  obtain ⟨s, hs | hs⟩ := hρ
  · exact absurd ⟨s, hs⟩ h
  · refine ⟨s, hs, fun i hi1 his => ?_⟩
    by_contra hneg
    exact h ⟨i, hi1, G.actPre_mono his hs.1, lt_of_not_ge hneg⟩

end PMapH

end Collatz.Buchi.R3.H1h
