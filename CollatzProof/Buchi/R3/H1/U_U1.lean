import CollatzProof.Buchi.R3.H1.U_U0

/-!
# `R3/H1`, module `U_U1`

The first lemma and independence of the representative.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU1

variable {p K : ℕ} (G : PMap p K)

/-- The one-step difference of two points of the same class: $g(x) - g(x') = (A/d)(x - x')$. -/
lemma diff_step (x x' : ℕ) (hx : 1 ≤ x) (hx' : 1 ≤ x') (hc : G.cls x' = G.cls x) :
    ((G.step x : ℕ) : ℚ) - ((G.step x' : ℕ) : ℚ) = G.slope (G.cls x) * ((x : ℚ) - (x' : ℚ)) := by
  obtain ⟨h1, -⟩ := G.step_spec x hx
  obtain ⟨h2, -⟩ := G.step_spec x' hx'
  rw [hc] at h2
  have hd : (1 : ℕ) ≤ (G.br (G.cls x)).d := (G.F2 _).1
  have hd0 : ((G.br (G.cls x)).d : ℚ) ≠ 0 := by
    have : (G.br (G.cls x)).d ≠ 0 := by omega
    exact_mod_cast this
  have h1q : ((G.br (G.cls x)).d : ℚ) * (G.step x : ℚ) =
      ((G.br (G.cls x)).A : ℚ) * x + ((G.br (G.cls x)).b : ℚ) := by exact_mod_cast h1
  have h2q : ((G.br (G.cls x)).d : ℚ) * (G.step x' : ℚ) =
      ((G.br (G.cls x)).A : ℚ) * x' + ((G.br (G.cls x)).b : ℚ) := by exact_mod_cast h2
  unfold PMap.slope
  field_simp
  linear_combination h1q - h2q

/-- From the difference formula and the lower bound on the level, the classes $\bmod p^K$ agree. -/
lemma mod_eq_of_diff (N : ℕ) (u u' x x' l : ℕ) (hdvd : ((p ^ (K + N) : ℕ) : ℤ) ∣ (u : ℤ) - (u' : ℤ))
    (hdiff : ((x : ℕ) : ℚ) - ((x' : ℕ) : ℚ) = G.lam u l * ((u : ℚ) - (u' : ℚ)))
    (hlev : -(N : ℤ) ≤ G.lev u l) : x % p ^ K = x' % p ^ K := by
  obtain ⟨A', -, -, hA⟩ := G.lam_eq u l
  obtain ⟨t, ht⟩ := hdvd
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ G.lev u l + N by omega)
  have hlev' : G.lev u l = (m : ℤ) - N := by omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  have htq : ((u : ℚ) - (u' : ℚ)) = (p : ℚ) ^ (K + N) * (t : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) ht
    push_cast at this
    exact this
  have hpow : (p : ℚ) ^ G.lev u l * (p : ℚ) ^ (K + N) = (p : ℚ) ^ (K + m) := by
    rw [hlev', ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp0]
    congr 1
    push_cast
    ring
  have hq : ((x : ℕ) : ℚ) - ((x' : ℕ) : ℚ) = (((p : ℤ) ^ K * ((p : ℤ) ^ m * A' * t) : ℤ) : ℚ) := by
    rw [hdiff, hA, htq]
    push_cast
    calc (p : ℚ) ^ G.lev u l * (A' : ℚ) * ((p : ℚ) ^ (K + N) * (t : ℚ))
        = ((p : ℚ) ^ G.lev u l * (p : ℚ) ^ (K + N)) * (A' : ℚ) * (t : ℚ) := by ring
      _ = (p : ℚ) ^ (K + m) * (A' : ℚ) * (t : ℚ) := by rw [hpow]
      _ = (p : ℚ) ^ K * ((p : ℚ) ^ m * (A' : ℚ) * (t : ℚ)) := by rw [pow_add]; ring
  have hz : (x : ℤ) - (x' : ℤ) = (p : ℤ) ^ K * ((p : ℤ) ^ m * A' * t) := by
    exact_mod_cast hq
  have : x' ≡ x [MOD p ^ K] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    exact ⟨_, hz⟩
  exact this.symm

/-- If the classes agree at times $< s$, the levels and products of slopes agree at times $\le s$. -/
lemma agree (u u' s : ℕ) (h : ∀ l < s, G.cls (G.step^[l] u') = G.cls (G.step^[l] u)) :
    ∀ i ≤ s, G.lam u' i = G.lam u i ∧ G.lev u' i = G.lev u i := by
  intro i hi
  constructor
  · unfold PMap.lam
    exact Finset.prod_congr rfl fun l hl => by rw [h l (by simp at hl; omega)]
  · unfold PMap.lev
    exact Finset.sum_congr rfl fun l hl => by rw [h l (by simp at hl; omega)]

/-- Existence of the first return. -/
lemma first_return (u : ℕ) (h : G.HasReturn u) :
    ∃ s, 1 ≤ s ∧ G.lev u s < 0 ∧ ∀ i, 1 ≤ i → i < s → 0 ≤ G.lev u i := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun i hi1 his => ?_⟩
  by_contra hneg
  exact Nat.find_min h his ⟨hi1, lt_of_not_ge hneg⟩

lemma nonneg_lt (u s : ℕ) (h : ∀ i, 1 ≤ i → i < s → 0 ≤ G.lev u i) : ∀ l < s, -((0 : ℕ) : ℤ) ≤ G.lev u l := by
  intro l hl
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · simp [G.lev_zero]
  · simpa using h l hl0 hl

end UU1

/-- The first lemma of the written proof. -/
theorem lemma1 : lemma1_stmt := by
  intro p K G N s u u' hu hu' hmod hlev
  have hdvd : ((p ^ (K + N) : ℕ) : ℤ) ∣ (u : ℤ) - (u' : ℤ) := by
    have : u' ≡ u [MOD p ^ (K + N)] := hmod.symm
    rw [Nat.modEq_iff_dvd] at this
    exact this
  have hdiff : ∀ l ≤ s, ((G.step^[l] u : ℕ) : ℚ) - ((G.step^[l] u' : ℕ) : ℚ) =
      G.lam u l * ((u : ℚ) - (u' : ℚ)) := by
    intro l
    induction l with
    | zero => intro _; simp [G.lam_zero]
    | succ l ih =>
      intro hl
      have ih' := ih (by omega)
      have hm := UU1.mod_eq_of_diff G N u u' _ _ l hdvd ih' (hlev l (by omega))
      have hc : G.cls (G.step^[l] u') = G.cls (G.step^[l] u) := by
        apply Fin.ext; exact hm.symm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        UU1.diff_step G _ _ (G.iterate_pos u l hu) (G.iterate_pos u' l hu') hc, ih',
        G.lam_add u l 1]
      have h1 : G.lam (G.step^[l] u) 1 = G.slope (G.cls (G.step^[l] u)) := by
        simp [PMap.lam]
      rw [h1]; ring
  refine ⟨fun l hl => ?_, hdiff, fun hs => ?_⟩
  · apply Fin.ext
    exact (UU1.mod_eq_of_diff G N u u' _ _ l hdvd (hdiff l hl.le) (hlev l hl)).symm
  · apply Fin.ext
    exact (UU1.mod_eq_of_diff G N u u' _ _ s hdvd (hdiff s le_rfl) hs).symm

namespace UU1

variable {p K : ℕ} (G : PMap p K)

/-- Two points of the same class (the first lemma with $N = 0$): the classes stay aligned while the level is $\ge 0$. -/
lemma same_cls (u u' s : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u') (hc : G.cls u = G.cls u')
    (hlev : ∀ l < s, -((0 : ℕ) : ℤ) ≤ G.lev u l) :
    (∀ l < s, G.cls (G.step^[l] u') = G.cls (G.step^[l] u)) ∧
      (-((0 : ℕ) : ℤ) ≤ G.lev u s → G.cls (G.step^[s] u') = G.cls (G.step^[s] u)) := by
  have hmod : u % p ^ (K + 0) = u' % p ^ (K + 0) := by
    have := congrArg Fin.val hc
    simpa [PMap.cls, PMap.clsJ] using this
  obtain ⟨h1, -, h3⟩ := lemma1 p K G 0 s u u' hu hu' hmod hlev
  exact ⟨h1, h3⟩

lemma hasReturn_of (u u' : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u') (hc : G.cls u = G.cls u')
    (h : G.HasReturn u) : G.HasReturn u' := by
  obtain ⟨s, hs1, hs, hmin⟩ := first_return G u h
  obtain ⟨h1, -⟩ := same_cls G u u' s hu hu' hc (nonneg_lt G u s hmin)
  have := (agree G u u' s h1 s le_rfl).2
  exact ⟨s, hs1, by rw [this]; exact hs⟩

end UU1

/-- Independence of the representative (the step "times per class"). -/
theorem rep_indep : rep_indep_stmt := by
  intro p K G u u' hu hu' hc
  refine ⟨⟨UU1.hasReturn_of G u u' hu hu' hc, UU1.hasReturn_of G u' u hu' hu hc.symm⟩, ?_, ?_⟩
  · rintro s ⟨-, -, hmin⟩
    obtain ⟨h1, -⟩ := UU1.same_cls G u u' s hu hu' hc (UU1.nonneg_lt G u s hmin)
    have hag := UU1.agree G u u' s h1
    exact ⟨(hag s le_rfl).2, fun i hi => hag i hi⟩
  · intro t ht hnn hct
    have hlev : ∀ l < t, -((0 : ℕ) : ℤ) ≤ G.lev u l :=
      UU1.nonneg_lt G u t fun i hi1 hit => hnn i hi1 hit.le
    obtain ⟨h1, h3⟩ := UU1.same_cls G u u' t hu hu' hc hlev
    have hag := UU1.agree G u u' t h1
    refine ⟨fun l hl1 hlt => ?_, ?_⟩
    · rw [(hag l hlt).2]; exact hnn l hl1 hlt
    · rw [h3 (by simpa using hnn t ht le_rfl), hct, hc]

namespace PMap

variable {p K : ℕ} (G : PMap p K)

/-- Properties of the first return time (at the representative $u^*$). -/
lemma sig_spec (c : Fin (p ^ K)) (h : G.SigmaFin c) :
    1 ≤ G.sig c ∧ G.lev (G.rep c) (G.sig c) < 0 ∧
      ∀ i, 1 ≤ i → i < G.sig c → 0 ≤ G.lev (G.rep c) i := by
  have h' : G.HasReturn (G.rep c) := h
  unfold sig
  split_ifs
  refine ⟨(Nat.find_spec h').1, (Nat.find_spec h').2, fun i hi1 his => ?_⟩
  by_contra hneg
  exact Nat.find_min h' his ⟨hi1, lt_of_not_ge hneg⟩

/-- At every positive point $u$, the $\sigma$ of its class is its first return time, and the products of slopes at times $\le \sigma$ depend only on the class. -/
lemma sig_point (hall : G.AllSigmaFin) (u : ℕ) (hu : 1 ≤ u) :
    1 ≤ G.sig (G.cls u) ∧ G.lev u (G.sig (G.cls u)) < 0 ∧
      (∀ i, 1 ≤ i → i < G.sig (G.cls u) → 0 ≤ G.lev u i) ∧
      (∀ i ≤ G.sig (G.cls u), G.lam u i = G.lam (G.rep (G.cls u)) i) := by
  set c := G.cls u with hcdef
  obtain ⟨hs1, hs, hmin⟩ := G.sig_spec c (hall c)
  have hc : G.cls (G.rep c) = G.cls u := G.cls_rep c
  obtain ⟨-, h2, -⟩ := rep_indep p K G (G.rep c) u (G.rep_pos c) hu hc
  obtain ⟨hlev, hag⟩ := h2 (G.sig c) ⟨hs1, hs, hmin⟩
  refine ⟨hs1, by rw [hlev]; exact hs, fun i hi1 his => ?_, fun i hi => (hag i hi).1⟩
  rw [(hag i his.le).2]; exact hmin i hi1 his

/-- $\iota_\sigma \ge -K$ ($\iota_{\sigma-1} \ge 0$ and a one-step drop $\ge -K$). -/
lemma lev_sig_ge (hall : G.AllSigmaFin) (u : ℕ) (hu : 1 ≤ u) :
    -(K : ℤ) ≤ G.lev u (G.sig (G.cls u)) := by
  obtain ⟨hs1, -, hmin, -⟩ := G.sig_point hall u hu
  obtain ⟨m, hm⟩ : ∃ m, G.sig (G.cls u) = m + 1 := ⟨G.sig (G.cls u) - 1, by omega⟩
  rw [hm, G.lev_add, G.lev_one]
  have h0 : 0 ≤ G.lev u m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [G.lev_zero]
    · exact hmin m hm0 (by omega)
  have := G.iota_ge (G.cls (G.step^[m] u))
  linarith

/-- The return map has positive values. -/
lemma retMap_pos (u : ℕ) (hu : 1 ≤ u) : 1 ≤ G.retMap u := G.iterate_pos u _ hu

end PMap

end Collatz.Buchi.R3.H1
