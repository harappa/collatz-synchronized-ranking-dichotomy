import CollatzProof.Buchi.R3.Q5ORD.Statements
import CollatzProof.Buchi.R3.H1.U_U10

/-!
# Proof of the statements of `R3/Q5ORD` (no `sorry`)

The statements `q5ord_stmt`, `q5ord_F_stmt`, `q5ord_orbit_stmt`, `q5ord_orbit_B_stmt`, `exF_stmt`
are proved (axioms: propext, Classical.choice, Quot.sound). The implementation is split into parts of this file.

Parts: NU2 (the machine comparing valuations), GRAPH (components and levels), CONTR (weights on contracting components),
EXP (periodic points of expanding cycles), AUT (automaticity of the constructed order), MAIN (assembly), EXF (the example $f$, optional).

-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5ORD

open Collatz.SyncDicho Collatz.Buchi

/-! ## Shared definitions -/

/-- The 2-adic valuation $\nu_2(d x - n)$ ($\top$ if $d x = n$). -/
noncomputable def nu2A (d : ℕ) (n : ℤ) (x : ℕ) : ℕ∞ :=
  if (d : ℤ) * (x : ℤ) = n then ⊤ else ((padicValInt 2 ((d : ℤ) * (x : ℤ) - n) : ℕ) : ℕ∞)

/-- The component has an expanding closed walk (type EXP1 or INF). -/
def ExpComp {M : ℕ} (g : FMap M) (s : Fin M) : Prop :=
  ∃ (L : ℕ) (p : ℕ → Fin M), ExpandingWalk g L p ∧ SameComp g s (p 0)

/-- The data of the order (classes are read by the residue `x % M`). -/
structure OrdData where
  M : ℕ
  lv : ℕ → ℕ
  isExp : ℕ → Bool
  a : ℕ → ℕ
  den : ℕ
  num : ℕ → ℤ

namespace OrdData

variable (D : OrdData)

/-- The quantity $\kappa$ within a level: on an expanding component the fuel $\nu_2(\mathrm{den}\,x - \mathrm{num}_s)$, otherwise $a_s x$. -/
noncomputable def kappa (x : ℕ) : ℕ∞ :=
  if D.isExp (x % D.M) then nu2A D.den (D.num (x % D.M)) x else ((D.a (x % D.M) * x : ℕ) : ℕ∞)

/-- The lexicographic key $(\ell(x), \kappa(x), x)$. -/
noncomputable def key (x : ℕ) : ℕ ×ₗ (ℕ∞ ×ₗ ℕ) := toLex (D.lv (x % D.M), toLex (D.kappa x, x))

/-- The constructed order: `rel y x` is $y \prec x$. -/
def rel (y x : ℕ) : Prop := D.key y < D.key x

end OrdData

/-! ## Part NU2 of this file -/

namespace UNU2

lemma enat_add_one_lt (a b : ℕ∞) : a + 1 < b + 1 ↔ a < b := by
  induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe <;> simp

lemma enat_add_one_eq (a b : ℕ∞) : a + 1 = b + 1 ↔ a = b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with h1 | h1 | h1
    · have := (enat_add_one_lt a b).mpr h1; rw [h] at this; exact absurd this (lt_irrefl _)
    · exact h1
    · have := (enat_add_one_lt b a).mpr h1; rw [h] at this; exact absurd this (lt_irrefl _)
  · rintro rfl; rfl

lemma enat_pos_add_one (a : ℕ∞) : 0 < a + 1 := by
  induction a using ENat.recTopCoe <;> simp

/-- The 2-adic valuation of an integer (⊤ at 0). -/
noncomputable def nu2' (z : ℤ) : ℕ∞ := if z = 0 then ⊤ else ((padicValInt 2 z : ℕ) : ℕ∞)

lemma nu2A_eq (d : ℕ) (n : ℤ) (x : ℕ) : nu2A d n x = nu2' ((d : ℤ) * (x : ℤ) - n) := by
  unfold nu2A nu2'
  by_cases h : (d : ℤ) * (x : ℤ) = n
  · rw [if_pos h, if_pos (sub_eq_zero.mpr h)]
  · rw [if_neg h, if_neg (sub_ne_zero.mpr h)]

lemma nu2'_odd (z : ℤ) (h : z % 2 = 1) : nu2' z = 0 := by
  have hz : z ≠ 0 := by omega
  unfold nu2'
  rw [if_neg hz]
  have : padicValInt 2 z = 0 := padicValInt.eq_zero_of_not_dvd (by omega)
  rw [this]; rfl

lemma nu2'_two_mul (z : ℤ) : nu2' (2 * z) = nu2' z + 1 := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold nu2'
  by_cases hz : z = 0
  · subst hz; simp
  · rw [if_neg (by omega), if_neg hz, padicValInt.mul (by norm_num) hz,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, padicValInt.self (by norm_num)]
    push_cast; ring

/-- Clamping to an interval (the identity when the bound is kept). -/
def clampI (K : ℕ) (z : ℤ) : Set.Icc (-(K : ℤ)) K :=
  if h : -(K : ℤ) ≤ z ∧ z ≤ K then ⟨z, h⟩ else ⟨0, by constructor <;> omega⟩

lemma clampI_val {K : ℕ} {z : ℤ} (h : -(K : ℤ) ≤ z ∧ z ≤ K) : ((clampI K z : Set.Icc (-(K : ℤ)) K) : ℤ) = z := by
  unfold clampI; rw [dif_pos h]

lemma carry_bound {K d : ℕ} (hd : d ≤ K) {c : ℤ} (hc : -(K : ℤ) ≤ c ∧ c ≤ K) {p : ℕ} (hp : p < 2) :
    -(K : ℤ) ≤ (c + d * p) / 2 ∧ (c + d * p) / 2 ≤ K := by
  have hd' : (d : ℤ) ≤ K := by exact_mod_cast hd
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> simp <;> omega

abbrev St (K₁ K₂ : ℕ) := Set.Icc (-(K₁ : ℤ)) K₁ × Set.Icc (-(K₂ : ℤ)) K₂ × Fin 4

/-- One step. Result 0: not yet determined, 1: left first, 2: right first, 3: simultaneous. Once determined, it does not move. -/
def nstep (d₁ d₂ K₁ K₂ : ℕ) (q : St K₁ K₂) (p : ℕ × ℕ) : St K₁ K₂ :=
  if q.2.2 ≠ 0 then q else
    (clampI K₁ ((q.1 + d₁ * p.1) / 2), clampI K₂ ((q.2.1 + d₂ * p.2) / 2),
      if (q.1 + d₁ * p.1 : ℤ) % 2 = 1 ∧ (q.2.1 + d₂ * p.2 : ℤ) % 2 = 1 then 3
      else if (q.1 + d₁ * p.1 : ℤ) % 2 = 1 then 1
      else if (q.2.1 + d₂ * p.2 : ℤ) % 2 = 1 then 2 else 0)

def nDFA (d₁ d₂ K₁ K₂ : ℕ) (q₀ : St K₁ K₂) (acc : Set (St K₁ K₂)) : DFA (ℕ × ℕ) (St K₁ K₂) where
  step := nstep d₁ d₂ K₁ K₂
  start := q₀
  accept := acc

lemma frozen (d₁ d₂ K₁ K₂ : ℕ) (q₀ : St K₁ K₂) (acc : Set (St K₁ K₂)) :
    ∀ (w : List (ℕ × ℕ)) (q : St K₁ K₂), q.2.2 ≠ 0 → (nDFA d₁ d₂ K₁ K₂ q₀ acc).evalFrom q w = q := by
  intro w
  induction w with
  | nil => intro q _; rfl
  | cons p w ih =>
    intro q hq
    rw [DFA.evalFrom_cons]
    have : (nDFA d₁ d₂ K₁ K₂ q₀ acc).step q p = q := by
      show nstep d₁ d₂ K₁ K₂ q p = q
      unfold nstep; rw [if_pos hq]
    rw [this]; exact ih q hq

def AccLt {K₁ K₂ : ℕ} (q : St K₁ K₂) : Prop := q.2.2 = 1 ∨ (q.2.2 = 0 ∧ nu2' q.1 < nu2' q.2.1)
def AccEq {K₁ K₂ : ℕ} (q : St K₁ K₂) : Prop := q.2.2 = 3 ∨ (q.2.2 = 0 ∧ nu2' q.1 = nu2' q.2.1)

lemma nu2'_odd' (z : ℤ) : nu2' (1 + 2 * z) = 0 := nu2'_odd _ (by omega)

lemma enat_not_lt_zero (a : ℕ∞) : ¬ a < 0 := by simp

lemma st2 {K₁ K₂ : ℕ} (a : Set.Icc (-(K₁ : ℤ)) K₁) (b : Set.Icc (-(K₂ : ℤ)) K₂) :
    ¬ AccLt ((a, b, 2) : St K₁ K₂) ∧ ¬ AccEq ((a, b, 2) : St K₁ K₂) := by
  constructor
  · rintro (h | ⟨h, -⟩)
    · change (2 : Fin 4) = 1 at h; exact absurd h (by decide)
    · change (2 : Fin 4) = 0 at h; exact absurd h (by decide)
  · rintro (h | ⟨h, -⟩)
    · change (2 : Fin 4) = 3 at h; exact absurd h (by decide)
    · change (2 : Fin 4) = 0 at h; exact absurd h (by decide)

lemma st1 {K₁ K₂ : ℕ} (a : Set.Icc (-(K₁ : ℤ)) K₁) (b : Set.Icc (-(K₂ : ℤ)) K₂) :
    AccLt ((a, b, 1) : St K₁ K₂) ∧ ¬ AccEq ((a, b, 1) : St K₁ K₂) := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro (h | ⟨h, -⟩)
  · change (1 : Fin 4) = 3 at h; exact absurd h (by decide)
  · change (1 : Fin 4) = 0 at h; exact absurd h (by decide)

lemma st3 {K₁ K₂ : ℕ} (a : Set.Icc (-(K₁ : ℤ)) K₁) (b : Set.Icc (-(K₂ : ℤ)) K₂) :
    ¬ AccLt ((a, b, 3) : St K₁ K₂) ∧ AccEq ((a, b, 3) : St K₁ K₂) := by
  refine ⟨?_, Or.inl rfl⟩
  rintro (h | ⟨h, -⟩)
  · change (3 : Fin 4) = 1 at h; exact absurd h (by decide)
  · change (3 : Fin 4) = 0 at h; exact absurd h (by decide)

lemma run (d₁ d₂ K₁ K₂ : ℕ) (h₁ : d₁ ≤ K₁) (h₂ : d₂ ≤ K₂) (q₀ : St K₁ K₂) (acc : Set (St K₁ K₂)) :
    ∀ (w : List (ℕ × ℕ)), (∀ p ∈ w, p.1 < 2 ∧ p.2 < 2) →
      ∀ (c₁ : Set.Icc (-(K₁ : ℤ)) K₁) (c₂ : Set.Icc (-(K₂ : ℤ)) K₂),
        (AccLt ((nDFA d₁ d₂ K₁ K₂ q₀ acc).evalFrom (c₁, c₂, 0) w) ↔
          nu2' ((d₁ : ℤ) * (Nat.ofDigits 2 (w.map Prod.fst) : ℕ) + c₁) <
            nu2' ((d₂ : ℤ) * (Nat.ofDigits 2 (w.map Prod.snd) : ℕ) + c₂)) ∧
        (AccEq ((nDFA d₁ d₂ K₁ K₂ q₀ acc).evalFrom (c₁, c₂, 0) w) ↔
          nu2' ((d₁ : ℤ) * (Nat.ofDigits 2 (w.map Prod.fst) : ℕ) + c₁) =
            nu2' ((d₂ : ℤ) * (Nat.ofDigits 2 (w.map Prod.snd) : ℕ) + c₂)) := by
  intro w
  induction w with
  | nil =>
    intro _ c₁ c₂
    simp [AccLt, AccEq]
  | cons p w ih =>
    intro hw c₁ c₂
    have hp := hw p List.mem_cons_self
    have hw' : ∀ p ∈ w, p.1 < 2 ∧ p.2 < 2 := fun p' hp' => hw p' (List.mem_cons_of_mem _ hp')
    rw [DFA.evalFrom_cons]
    set t₁ : ℤ := (c₁ : ℤ) + d₁ * p.1 with ht₁
    set t₂ : ℤ := (c₂ : ℤ) + d₂ * p.2 with ht₂
    have hb₁ : -(K₁ : ℤ) ≤ t₁ / 2 ∧ t₁ / 2 ≤ K₁ := carry_bound h₁ c₁.2 hp.1
    have hb₂ : -(K₂ : ℤ) ≤ t₂ / 2 ∧ t₂ / 2 ≤ K₂ := carry_bound h₂ c₂.2 hp.2
    set Y := Nat.ofDigits 2 (w.map Prod.fst)
    set X := Nat.ofDigits 2 (w.map Prod.snd)
    have hV₁ : (d₁ : ℤ) * ((Nat.ofDigits 2 ((p :: w).map Prod.fst) : ℕ) : ℤ) + c₁ =
        t₁ % 2 + 2 * ((d₁ : ℤ) * (Y : ℤ) + t₁ / 2) := by
      have hm : t₁ % 2 + 2 * (t₁ / 2) = t₁ := by omega
      simp only [List.map_cons, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination (-1 : ℤ) * hm
    have hV₂ : (d₂ : ℤ) * ((Nat.ofDigits 2 ((p :: w).map Prod.snd) : ℕ) : ℤ) + c₂ =
        t₂ % 2 + 2 * ((d₂ : ℤ) * (X : ℤ) + t₂ / 2) := by
      have hm : t₂ % 2 + 2 * (t₂ / 2) = t₂ := by omega
      simp only [List.map_cons, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination (-1 : ℤ) * hm
    rw [hV₁, hV₂]
    have hs : (nDFA d₁ d₂ K₁ K₂ q₀ acc).step (c₁, c₂, 0) p =
        (clampI K₁ (t₁ / 2), clampI K₂ (t₂ / 2),
          if t₁ % 2 = 1 ∧ t₂ % 2 = 1 then 3 else if t₁ % 2 = 1 then 1 else if t₂ % 2 = 1 then 2 else 0) := by
      show nstep d₁ d₂ K₁ K₂ (c₁, c₂, 0) p = _
      unfold nstep; simp only [ne_eq, not_true_eq_false, if_false]
      rfl
    rw [hs]
    rcases Int.emod_two_eq_zero_or_one t₁ with e₁ | e₁ <;>
      rcases Int.emod_two_eq_zero_or_one t₂ with e₂ | e₂
    · -- Both 0: advance
      simp only [e₁, e₂, zero_ne_one, false_and, if_false, zero_add]
      obtain ⟨ih₁, ih₂⟩ := ih hw' (clampI K₁ (t₁ / 2)) (clampI K₂ (t₂ / 2))
      rw [clampI_val hb₁, clampI_val hb₂] at ih₁ ih₂
      rw [ih₁, ih₂, nu2'_two_mul, nu2'_two_mul, enat_add_one_lt, enat_add_one_eq]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · -- Right first
      simp only [e₁, e₂, zero_ne_one, false_and, if_false, if_true, zero_add]
      rw [frozen _ _ _ _ _ _ _ _ (by exact (by decide : (2 : Fin 4) ≠ 0))]
      rw [nu2'_two_mul, nu2'_odd']
      have hS := st2 (clampI K₁ (t₁ / 2)) (clampI K₂ (t₂ / 2))
      exact ⟨⟨fun h => absurd h hS.1, fun h => absurd h (enat_not_lt_zero _)⟩,
        ⟨fun h => absurd h hS.2, fun h => absurd h (enat_pos_add_one _).ne'⟩⟩
    · -- Left first
      simp only [e₁, e₂, zero_ne_one, and_false, if_false, if_true, zero_add]
      rw [frozen _ _ _ _ _ _ _ _ (by exact (by decide : (1 : Fin 4) ≠ 0))]
      rw [nu2'_two_mul, nu2'_odd']
      have hS := st1 (clampI K₁ (t₁ / 2)) (clampI K₂ (t₂ / 2))
      exact ⟨⟨fun _ => enat_pos_add_one _, fun _ => hS.1⟩,
        ⟨fun h => absurd h hS.2, fun h => absurd h.symm (enat_pos_add_one _).ne'⟩⟩
    · -- Simultaneous
      simp only [e₁, e₂, and_self, if_true]
      rw [frozen _ _ _ _ _ _ _ _ (by exact (by decide : (3 : Fin 4) ≠ 0))]
      rw [nu2'_odd', nu2'_odd']
      have hS := st3 (clampI K₁ (t₁ / 2)) (clampI K₂ (t₂ / 2))
      exact ⟨⟨fun h => absurd h hS.1, fun h => absurd h (lt_irrefl _)⟩, ⟨fun _ => rfl, fun _ => hS.2⟩⟩

lemma rec_nu2_both (d₁ d₂ : ℕ) (n₁ n₂ : ℤ) :
    R3.F34.l4_Rec 2 (fun y x => nu2A d₁ n₁ y < nu2A d₂ n₂ x) ∧
      R3.F34.l4_Rec 2 (fun y x => nu2A d₁ n₁ y = nu2A d₂ n₂ x) := by
  set K₁ : ℕ := d₁ + n₁.natAbs
  set K₂ : ℕ := d₂ + n₂.natAbs
  have hc₁ : -(K₁ : ℤ) ≤ -n₁ ∧ -n₁ ≤ K₁ := by constructor <;> omega
  have hc₂ : -(K₂ : ℤ) ≤ -n₂ ∧ -n₂ ≤ K₂ := by constructor <;> omega
  set q₀ : St K₁ K₂ := (⟨-n₁, hc₁⟩, ⟨-n₂, hc₂⟩, 0)
  have hk : (2 : ℕ) ≤ 2 := le_rfl
  have key : ∀ y x, (AccLt ((nDFA d₁ d₂ K₁ K₂ q₀ {q | AccLt q}).evalFrom q₀ (encPair 2 y x)) ↔
        nu2A d₁ n₁ y < nu2A d₂ n₂ x) ∧
      (AccEq ((nDFA d₁ d₂ K₁ K₂ q₀ {q | AccEq q}).evalFrom q₀ (encPair 2 y x)) ↔
        nu2A d₁ n₁ y = nu2A d₂ n₂ x) := by
    intro y x
    have hdig := encPair_digits_lt hk y x
    have hX : Nat.ofDigits 2 ((encPair 2 y x).map Prod.snd) = x := by
      rw [map_snd_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
    have hY : Nat.ofDigits 2 ((encPair 2 y x).map Prod.fst) = y := by
      rw [map_fst_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
    have r1 := (run d₁ d₂ K₁ K₂ (by omega) (by omega) q₀ {q | AccLt q} (encPair 2 y x) hdig
      ⟨-n₁, hc₁⟩ ⟨-n₂, hc₂⟩).1
    have r2 := (run d₁ d₂ K₁ K₂ (by omega) (by omega) q₀ {q | AccEq q} (encPair 2 y x) hdig
      ⟨-n₁, hc₁⟩ ⟨-n₂, hc₂⟩).2
    rw [hX, hY] at r1 r2
    rw [nu2A_eq, nu2A_eq]
    simp only [sub_eq_add_neg]
    exact ⟨r1, r2⟩
  refine ⟨⟨_, inferInstance, nDFA d₁ d₂ K₁ K₂ q₀ {q | AccLt q}, fun y x => ?_⟩,
    ⟨_, inferInstance, nDFA d₁ d₂ K₁ K₂ q₀ {q | AccEq q}, fun y x => ?_⟩⟩
  · rw [DFA.mem_accepts]; exact (key y x).1
  · rw [DFA.mem_accepts]; exact (key y x).2

end UNU2

theorem rec_nu2_lt (d₁ d₂ : ℕ) (n₁ n₂ : ℤ) :
    R3.F34.l4_Rec 2 (fun y x => nu2A d₁ n₁ y < nu2A d₂ n₂ x) := (UNU2.rec_nu2_both d₁ d₂ n₁ n₂).1

theorem rec_nu2_eq (d₁ d₂ : ℕ) (n₁ n₂ : ℤ) :
    R3.F34.l4_Rec 2 (fun y x => nu2A d₁ n₁ y = nu2A d₂ n₂ x) := (UNU2.rec_nu2_both d₁ d₂ n₁ n₂).2

/-- The decrease of the valuation in one step ($A$ odd, $2(dy - n_2) = A(dx - n_1)$, $dx \ne n_1$). -/
theorem nu2A_step (d A : ℕ) (n₁ n₂ : ℤ) (x y : ℕ) (hA : A % 2 = 1)
    (h : 2 * ((d : ℤ) * (y : ℤ) - n₂) = (A : ℤ) * ((d : ℤ) * (x : ℤ) - n₁))
    (hx : (d : ℤ) * (x : ℤ) ≠ n₁) : nu2A d n₂ y < nu2A d n₁ x := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hX : (d : ℤ) * (x : ℤ) - n₁ ≠ 0 := sub_ne_zero.mpr hx
  have hA0 : (A : ℤ) ≠ 0 := by exact_mod_cast (show A ≠ 0 by omega)
  have hY : (d : ℤ) * (y : ℤ) - n₂ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h
    exact (mul_ne_zero hA0 hX) h.symm
  have hy : (d : ℤ) * (y : ℤ) ≠ n₂ := fun h0 => hY (sub_eq_zero.mpr h0)
  have hv := congrArg (padicValInt 2) h
  rw [padicValInt.mul (by norm_num) hY, padicValInt.mul hA0 hX,
    padicValInt.eq_zero_of_not_dvd (show ¬ ((2 : ℕ) : ℤ) ∣ (A : ℤ) by omega),
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, padicValInt.self (by norm_num)] at hv
  simp only [nu2A, if_neg hx, if_neg hy]
  exact_mod_cast (show padicValInt 2 ((d : ℤ) * (y : ℤ) - n₂) < padicValInt 2 ((d : ℤ) * (x : ℤ) - n₁) by omega)

/-! ## Part GRAPH of this file -/

section G
variable {M : ℕ} (g : FMap M)

open Classical in
noncomputable def reachSet (s : Fin M) : Finset (Fin M) := Finset.univ.filter (fun t => Reach g s t)

open Classical in
noncomputable def compMin (s : Fin M) : ℕ :=
  ((Finset.univ.filter (fun t => SameComp g s t)).image (fun t : Fin M => (t : ℕ))).min'
    ⟨(s : ℕ), Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, rfl⟩⟩

lemma compMin_spec (s : Fin M) : ∃ u : Fin M, SameComp g s u ∧ (u : ℕ) = compMin g s := by
  classical
  have h := Finset.min'_mem (((Finset.univ.filter (fun t => SameComp g s t)).image (fun t : Fin M => (t : ℕ))))
    ⟨(s : ℕ), Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, rfl⟩⟩
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
  exact ⟨u, by simpa using hu, by rw [he]; rfl⟩

lemma compMin_lt (s : Fin M) : compMin g s < M := by
  obtain ⟨u, -, hu⟩ := compMin_spec g s
  rw [← hu]; exact u.isLt

lemma sameComp_trans {s t u : Fin M} (h1 : SameComp g s t) (h2 : SameComp g t u) : SameComp g s u :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

lemma sameComp_symm {s t : Fin M} (h : SameComp g s t) : SameComp g t s := ⟨h.2, h.1⟩

lemma lv_eq_of_same {s t : Fin M} (h : SameComp g s t) :
    M * (reachSet g s).card + compMin g s = M * (reachSet g t).card + compMin g t := by
  classical
  have hr : reachSet g s = reachSet g t := by
    ext u; simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hu => h.2.trans hu, fun hu => h.1.trans hu⟩
  have hc : compMin g s = compMin g t := by
    unfold compMin
    congr 2
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hu => sameComp_trans g (sameComp_symm g h) hu, fun hu => sameComp_trans g h hu⟩
  rw [hr, hc]

theorem exists_level : ∃ lv : Fin M → ℕ,
    (∀ s t, SameComp g s t ↔ lv s = lv t) ∧ (∀ s t, g.Edge s t → lv t ≤ lv s) := by
  classical
  refine ⟨fun s => M * (reachSet g s).card + compMin g s, fun s t => ⟨lv_eq_of_same g, fun h => ?_⟩, ?_⟩
  · have hs := compMin_lt g s
    have ht := compMin_lt g t
    have hmod : compMin g s = compMin g t := by
      have := congrArg (· % M) h
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at this
      exact this
    obtain ⟨u, hsu, hu⟩ := compMin_spec g s
    obtain ⟨u', htu, hu'⟩ := compMin_spec g t
    have : u = u' := Fin.ext (by rw [hu, hu', hmod])
    subst this
    exact sameComp_trans g hsu (sameComp_symm g htu)
  · intro s t he
    have hsub : reachSet g t ⊆ reachSet g s := by
      intro u hu
      simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact Relation.ReflTransGen.head he hu
    by_cases hts : Reach g t s
    · have hst : SameComp g s t := ⟨Relation.ReflTransGen.single he, hts⟩
      exact (lv_eq_of_same g hst).symm.le
    · have hss : reachSet g t ⊂ reachSet g s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hts ?_⟩
        have : s ∈ reachSet g s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
        rw [← heq] at this
        simpa [reachSet] using this
      have hc := Finset.card_lt_card hss
      have h1 := compMin_lt g t
      have : M * (reachSet g t).card + M ≤ M * (reachSet g s).card := by
        have := Nat.mul_le_mul_left M hc
        rw [Nat.mul_succ] at this; exact this
      show M * (reachSet g t).card + compMin g t ≤ M * (reachSet g s).card + compMin g s
      omega

theorem expComp_congr {s t : Fin M} (h : SameComp g s t) : ExpComp g s ↔ ExpComp g t := by
  constructor
  · rintro ⟨L, p, hp, h1, h2⟩
    exact ⟨L, p, hp, h.2.trans h1, h2.trans h.1⟩
  · rintro ⟨L, p, hp, h1, h2⟩
    exact ⟨L, p, hp, h.1.trans h1, h2.trans h.2⟩

theorem succ_unique (hI : ¬ HasINF g) {s t₁ t₂ : Fin M} (hs : ExpComp g s)
    (h₁ : g.Edge s t₁) (h₂ : g.Edge s t₂) (c₁ : SameComp g s t₁) (c₂ : SameComp g s t₂) : t₁ = t₂ := by
  by_contra hne
  obtain ⟨L, p, hp, hs1, hs2⟩ := hs
  apply hI
  refine ⟨L, p, hp, s, t₁, t₂, ⟨hs1, hs2⟩, ⟨c₁.2.trans hs1, hs2.trans c₁.1⟩,
    ⟨c₂.2.trans hs1, hs2.trans c₂.1⟩, hne, h₁, h₂⟩

/-! ## Part CONTR of this file -/

open Classical in
/-- The map $g'$ with the classes of expanding components stopped (the plan of part CONTR). -/
noncomputable def restrictNE : FMap M where
  br s := if ExpComp g s then none else g.br s
  two_le := g.two_le
  F1 s β h := by
    by_cases hs : ExpComp g s
    · simp [hs] at h
    · simp only [hs, if_false] at h; exact g.F1 s β h
  F2 s β h := by
    by_cases hs : ExpComp g s
    · simp [hs] at h
    · simp only [hs, if_false] at h; exact g.F2 s β h
  F3 s β h := by
    by_cases hs : ExpComp g s
    · simp [hs] at h
    · simp only [hs, if_false] at h; exact g.F3 s β h
  F4 s β h := by
    by_cases hs : ExpComp g s
    · simp [hs] at h
    · simp only [hs, if_false] at h; exact g.F4 s β h

lemma restrictNE_br_of {s : Fin M} (hs : ¬ ExpComp g s) : (restrictNE g).br s = g.br s := by
  classical
  simp [restrictNE, hs]

lemma restrictNE_br_exp {s : Fin M} (hs : ExpComp g s) : (restrictNE g).br s = none := by
  classical
  simp [restrictNE, hs]

lemma restrictNE_edge {u v : Fin M} (h : (restrictNE g).Edge u v) :
    g.Edge u v ∧ ¬ ExpComp g u ∧ ¬ ExpComp g v := by
  obtain ⟨β, hβ, hv, hc⟩ := h
  have hu : ¬ ExpComp g u := by
    intro hu; rw [restrictNE_br_exp g hu] at hβ; cases hβ
  have hv' : ¬ ExpComp g v := by
    intro hv'; simp [FMap.ActiveClass, restrictNE_br_exp g hv'] at hv
  rw [restrictNE_br_of g hu] at hβ
  refine ⟨⟨β, hβ, ?_, hc⟩, hu, hv'⟩
  simpa [FMap.ActiveClass, restrictNE_br_of g hv'] using hv

lemma edge_restrictNE {u v : Fin M} (h : g.Edge u v) (hu : ¬ ExpComp g u) (hv : ¬ ExpComp g v) :
    (restrictNE g).Edge u v := by
  obtain ⟨β, hβ, hva, hc⟩ := h
  refine ⟨β, by rw [restrictNE_br_of g hu]; exact hβ, ?_, hc⟩
  simpa [FMap.ActiveClass, restrictNE_br_of g hv] using hva

lemma restrictNE_coefA {u : Fin M} (hu : ¬ ExpComp g u) : (restrictNE g).coefA u = g.coefA u := by
  simp [FMap.coefA, restrictNE_br_of g hu]

lemma restrictNE_coefD {u : Fin M} (hu : ¬ ExpComp g u) : (restrictNE g).coefD u = g.coefD u := by
  simp [FMap.coefD, restrictNE_br_of g hu]

lemma restrictNE_noExp : (restrictNE g).NoExpanding := by
  intro L q hq
  obtain ⟨hL, hq0, hw⟩ := hq
  have hne : ∀ i < L, ¬ ExpComp g (q i) := fun i hi => (restrictNE_edge g (hw i hi)).2.1
  have hA : (restrictNE g).prodA L q = g.prodA L q :=
    Finset.prod_congr rfl (fun i hi => restrictNE_coefA g (hne i (Finset.mem_range.mp hi)))
  have hD : (restrictNE g).prodD L q = g.prodD L q :=
    Finset.prod_congr rfl (fun i hi => restrictNE_coefD g (hne i (Finset.mem_range.mp hi)))
  rw [hA, hD]
  by_contra hlt
  push Not at hlt
  apply hne 0 hL
  refine ⟨L, q, ⟨⟨hL, hq0, fun i hi => (restrictNE_edge g (hw i hi)).1⟩, hlt⟩, ?_, ?_⟩ <;>
    exact Relation.ReflTransGen.refl

theorem exists_contr_weight (hd : ∀ s β, g.br s = some β → 2 ≤ β.d) :
    ∃ a : Fin M → ℕ, (∀ s, 1 ≤ a s) ∧
      ∀ s t β, g.br s = some β → g.Edge s t → SameComp g s t → ¬ ExpComp g s → β.A * a t < β.d * a s := by
  have hn : (restrictNE g).NoNeutral := by
    apply FMap.noNeutral_of_two_le_d
    intro s β hβ
    by_cases hs : ExpComp g s
    · rw [restrictNE_br_exp g hs] at hβ; cases hβ
    · rw [restrictNE_br_of g hs] at hβ; exact hd s β hβ
  obtain ⟨a, ha1, ha⟩ := (restrictNE g).potential (restrictNE_noExp g) hn
  refine ⟨a, ha1, fun s t β hβ he hst hs => ?_⟩
  have ht : ¬ ExpComp g t := fun ht => hs ((expComp_congr g hst).mpr ht)
  exact ha s t β (by rw [restrictNE_br_of g hs]; exact hβ) (edge_restrictNE g he hs ht)

/-! ## Part EXP of this file -/

lemma exists_succ {s : Fin M} (hs : ExpComp g s) :
    ∃ t, g.Edge s t ∧ SameComp g s t := by
  obtain ⟨L, p, ⟨⟨hL, hp0, hw⟩, -⟩, h1, h2⟩ := hs
  have hk : ∀ k, 1 ≤ k → k ≤ L → Relation.TransGen g.Edge (p 0) (p k) := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · exact Relation.TransGen.single (hw 0 (by omega))
      · exact (ih hk' (by omega)).tail (hw k (by omega))
  have hcyc : Relation.TransGen g.Edge (p 0) (p 0) := by
    have := hk L hL le_rfl; rwa [hp0] at this
  have hss : Relation.TransGen g.Edge s s :=
    Relation.TransGen.trans_right h1 (Relation.TransGen.trans_left hcyc h2)
  obtain ⟨t, he, hts⟩ := Relation.TransGen.head'_iff.mp hss
  exact ⟨t, he, Relation.ReflTransGen.single he, hts⟩

open Classical in
/-- The successor within an expanding component (the class itself for classes that are not expanding). -/
noncomputable def succE (s : Fin M) : Fin M :=
  if h : ExpComp g s then Classical.choose (exists_succ g h) else s

lemma succE_spec {s : Fin M} (h : ExpComp g s) : g.Edge s (succE g s) ∧ SameComp g s (succE g s) := by
  classical
  simp only [succE, dif_pos h]
  exact Classical.choose_spec (exists_succ g h)

lemma succE_eq (hI : ¬ HasINF g) {s t : Fin M} (h : ExpComp g s) (he : g.Edge s t) (hst : SameComp g s t) :
    t = succE g s :=
  succ_unique g hI h he (succE_spec g h).1 hst (succE_spec g h).2

lemma reach_iter (hI : ¬ HasINF g) {s : Fin M} (hs : ExpComp g s) :
    ∀ u, Reach g u s → SameComp g s u → ∃ k, (succE g)^[k] u = s := by
  intro u hu
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun u _ => SameComp g s u → ∃ k, (succE g)^[k] u = s) hu ?_ ?_
  · intro _; exact ⟨0, rfl⟩
  · intro a c hac hcs ih hsa
    have hsc : SameComp g s c := ⟨hsa.1.tail hac, hcs⟩
    have ha : ExpComp g a := (expComp_congr g hsa).mp hs
    have hac' : SameComp g a c := sameComp_trans g (sameComp_symm g hsa) hsc
    have hceq := succE_eq g hI ha hac hac'
    obtain ⟨k, hk⟩ := ih hsc
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply, ← hceq, hk]

lemma exists_period (hI : ¬ HasINF g) {s : Fin M} (hs : ExpComp g s) :
    ∃ k, 1 ≤ k ∧ Function.IsPeriodicPt (succE g) k s := by
  obtain ⟨he, hst⟩ := succE_spec g hs
  obtain ⟨k, hk⟩ := reach_iter g hI hs (succE g s) hst.2 hst
  exact ⟨k + 1, by omega, by
    show (succE g)^[k + 1] s = s
    rw [Function.iterate_succ_apply, hk]⟩

open Classical in
noncomputable def perE (hI : ¬ HasINF g) (v : Fin M) : ℕ :=
  if h : ExpComp g v then Classical.choose (exists_period g hI h) else 1

lemma perE_pos (hI : ¬ HasINF g) (v : Fin M) : 1 ≤ perE g hI v := by
  classical
  unfold perE
  split_ifs with h
  · exact (Classical.choose_spec (exists_period g hI h)).1
  · exact le_rfl

/-- The common period $K = \prod_v k_v$. -/
noncomputable def perK (hI : ¬ HasINF g) : ℕ := ∏ v, perE g hI v

lemma perK_pos (hI : ¬ HasINF g) : 1 ≤ perK g hI :=
  Finset.one_le_prod (fun v _ => perE_pos g hI v)

lemma perK_periodic (hI : ¬ HasINF g) {v : Fin M} (hv : ExpComp g v) :
    Function.IsPeriodicPt (succE g) (perK g hI) v := by
  classical
  have hp : Function.IsPeriodicPt (succE g) (perE g hI v) v := by
    have := (Classical.choose_spec (exists_period g hI hv)).2
    simpa [perE, dif_pos hv] using this
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v => perE g hI v) (Finset.mem_univ v)
  have : perK g hI = perE g hI v * c := hc
  rw [this]; exact hp.mul_const c

/-! Compositions of affine maps over the rationals -/

/-- One step $\varphi_u(z) = (A_u z + b_u)/2$. -/
noncomputable def phiQ (u : Fin M) (z : ℚ) : ℚ := ((g.coefA u : ℚ) * z + (g.coefB u : ℚ)) / 2

/-- $\Phi_k(v, z)$: $k$ steps from $v$ following successors. -/
noncomputable def PhiQ : ℕ → Fin M → ℚ → ℚ
  | 0, _, z => z
  | k + 1, v, z => PhiQ k (succE g v) (phiQ g v z)

noncomputable def alQ : ℕ → Fin M → ℚ
  | 0, _ => 1
  | k + 1, v => alQ k (succE g v) * ((g.coefA v : ℚ) / 2)

noncomputable def gaQ : ℕ → Fin M → ℚ
  | 0, _ => 0
  | k + 1, v => alQ g k (succE g v) * ((g.coefB v : ℚ) / 2) + gaQ k (succE g v)

noncomputable def NA : ℕ → Fin M → ℕ
  | 0, _ => 1
  | k + 1, v => NA k (succE g v) * g.coefA v

lemma PhiQ_eq : ∀ k v z, PhiQ g k v z = alQ g k v * z + gaQ g k v := by
  intro k
  induction k with
  | zero => intro v z; simp [PhiQ, alQ, gaQ]
  | succ k ih =>
    intro v z
    simp only [PhiQ, alQ, gaQ, ih, phiQ]
    ring

lemma PhiQ_succ' : ∀ k v z, PhiQ g (k + 1) v z = phiQ g ((succE g)^[k] v) (PhiQ g k v z) := by
  intro k
  induction k with
  | zero => intro v z; simp [PhiQ]
  | succ k ih =>
    intro v z
    rw [PhiQ, ih (succE g v) (phiQ g v z), Function.iterate_succ_apply]
    rfl

lemma alQ_mul : ∀ k v, alQ g k v * 2 ^ k = (NA g k v : ℚ) := by
  intro k
  induction k with
  | zero => intro v; simp [alQ, NA]
  | succ k ih =>
    intro v
    simp only [alQ, NA]
    push_cast
    rw [← ih (succE g v), pow_succ]
    ring

lemma NA_odd (hodd : ∀ u, g.coefA u % 2 = 1) : ∀ k v, NA g k v % 2 = 1 := by
  intro k
  induction k with
  | zero => intro v; simp [NA]
  | succ k ih =>
    intro v
    simp only [NA]
    rw [Nat.mul_mod, ih, hodd]

lemma alQ_ne_one (hodd : ∀ u, g.coefA u % 2 = 1) {k : ℕ} (hk : 1 ≤ k) (v : Fin M) : alQ g k v ≠ 1 := by
  intro h
  have h1 := alQ_mul g k v
  rw [h, one_mul] at h1
  have h2 : (2 : ℕ) ^ k = NA g k v := by exact_mod_cast h1
  have h3 := NA_odd g hodd k v
  rw [← h2] at h3
  have : (2 : ℕ) ^ k % 2 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]; simp
  omega

/-- The fixed point $\xi_v$. -/
noncomputable def xiQ (K : ℕ) (v : Fin M) : ℚ := gaQ g K v / (1 - alQ g K v)

lemma xiQ_fixed (hodd : ∀ u, g.coefA u % 2 = 1) {K : ℕ} (hK : 1 ≤ K) (v : Fin M) :
    PhiQ g K v (xiQ g K v) = xiQ g K v := by
  have hne : (1 : ℚ) - alQ g K v ≠ 0 := sub_ne_zero.mpr (Ne.symm (alQ_ne_one g hodd hK v))
  rw [PhiQ_eq, xiQ]
  field_simp
  ring

lemma xiQ_unique (hodd : ∀ u, g.coefA u % 2 = 1) {K : ℕ} (hK : 1 ≤ K) (v : Fin M) {z : ℚ}
    (hz : PhiQ g K v z = z) : z = xiQ g K v := by
  have hne : (1 : ℚ) - alQ g K v ≠ 0 := sub_ne_zero.mpr (Ne.symm (alQ_ne_one g hodd hK v))
  rw [PhiQ_eq] at hz
  rw [xiQ, eq_div_iff hne]
  linarith

lemma xiQ_rel (hI : ¬ HasINF g) (hodd : ∀ u, g.coefA u % 2 = 1) {u : Fin M} (hu : ExpComp g u) :
    xiQ g (perK g hI) (succE g u) = phiQ g u (xiQ g (perK g hI) u) := by
  set K := perK g hI
  have hK := perK_pos g hI
  symm
  apply xiQ_unique g hodd hK
  have hper : (succE g)^[K] u = u := perK_periodic g hI hu
  have : PhiQ g (K + 1) u (xiQ g K u) = phiQ g ((succE g)^[K] u) (PhiQ g K u (xiQ g K u)) :=
    PhiQ_succ' g K u _
  rw [hper, xiQ_fixed g hodd hK u] at this
  have h2 : PhiQ g K (succE g u) (phiQ g u (xiQ g K u)) = PhiQ g (K + 1) u (xiQ g K u) := rfl
  rw [h2, this]

theorem exists_exp_fuel (hd : AllD2 g) (hI : ¬ HasINF g) :
    ∃ (den : ℕ) (num : Fin M → ℤ), 1 ≤ den ∧
      ∀ s t β, g.br s = some β → g.Edge s t → SameComp g s t → ExpComp g s →
        (β.d : ℤ) * num t = (β.A : ℤ) * num s + β.b * (den : ℤ) := by
  classical
  have h2M : 2 ∣ M := by
    obtain ⟨s0⟩ : Nonempty (Fin M) := ⟨⟨0, by have := g.two_le; omega⟩⟩
    obtain ⟨β, hβ, hβd⟩ := hd s0
    have := (g.F2 s0 β hβ).2; rwa [hβd] at this
  have hodd : ∀ u, g.coefA u % 2 = 1 := by
    intro u
    obtain ⟨β, hβ, -⟩ := hd u
    rw [g.coefA_of hβ]
    have hc := (g.F1 u β hβ).2
    exact Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right h2M hc))
  set K := perK g hI
  set ξ : Fin M → ℚ := fun v => xiQ g K v
  set den : ℕ := ∏ v, (ξ v).den with hden
  have hscale : ∀ v, ∃ n : ℤ, (n : ℚ) = (den : ℚ) * ξ v := by
    intro v
    have hsplit := Finset.prod_erase_mul Finset.univ (fun t => (ξ t).den) (Finset.mem_univ v)
    set E := ∏ t ∈ Finset.univ.erase v, (ξ t).den
    refine ⟨(E : ℤ) * (ξ v).num, ?_⟩
    rw [hden, ← hsplit]
    push_cast
    rw [mul_assoc, Rat.den_mul_eq_num]
  choose num hnum using hscale
  refine ⟨den, num, Finset.one_le_prod (fun v _ => (ξ v).den_pos), ?_⟩
  intro s t β hβ he hst hs
  have ht := succE_eq g hI hs he hst
  have hrel := xiQ_rel g hI hodd hs
  rw [← ht] at hrel
  have hβd : β.d = 2 := by
    obtain ⟨β', h1, h2⟩ := hd s; rw [hβ] at h1; cases h1; exact h2
  have hA := g.coefA_of hβ
  have hB := g.coefB_of hβ
  have key : ((β.d : ℤ) * num t : ℚ) = ((β.A : ℤ) * num s + β.b * (den : ℤ) : ℤ) := by
    push_cast
    rw [hnum t, hnum s, hβd]
    have : ξ t = phiQ g s (ξ s) := hrel
    rw [this, phiQ, hA, hB]
    push_cast
    ring
  exact_mod_cast key

end G

/-! ## Part AUT of this file -/

/-- The comparison for each pair of classes $(s, t)$. -/
noncomputable def OrdData.pairRel (D : OrdData) (s t y x : ℕ) : Prop :=
  D.lv s < D.lv t ∨ (D.lv s = D.lv t ∧
    ((if D.isExp s then nu2A D.den (D.num s) y else ((D.a s * y : ℕ) : ℕ∞)) <
        (if D.isExp t then nu2A D.den (D.num t) x else ((D.a t * x : ℕ) : ℕ∞)) ∨
      ((if D.isExp s then nu2A D.den (D.num s) y else ((D.a s * y : ℕ) : ℕ∞)) =
        (if D.isExp t then nu2A D.den (D.num t) x else ((D.a t * x : ℕ) : ℕ∞)) ∧ y < x)))

lemma rec_pairRel (D : OrdData) (s t : ℕ) (hst : D.lv s = D.lv t → D.isExp s = D.isExp t) :
    R3.F34.l4_Rec 2 (D.pairRel s t) := by
  have hk : (2 : ℕ) ≤ 2 := le_rfl
  have hlt : R3.F34.l4_Rec 2 (fun y x => y < x) :=
    R3.F34.l4_rec_congr (fun y x => by simp) (R3.H1.rec_lin_lt hk 1 1 0 0)
  by_cases hl : D.lv s = D.lv t
  · have he := hst hl
    have hK : R3.F34.l4_Rec 2 (fun y x =>
        ((if D.isExp s then nu2A D.den (D.num s) y else ((D.a s * y : ℕ) : ℕ∞)) <
            (if D.isExp t then nu2A D.den (D.num t) x else ((D.a t * x : ℕ) : ℕ∞)) ∨
          ((if D.isExp s then nu2A D.den (D.num s) y else ((D.a s * y : ℕ) : ℕ∞)) =
            (if D.isExp t then nu2A D.den (D.num t) x else ((D.a t * x : ℕ) : ℕ∞)) ∧ y < x))) := by
      cases hs : D.isExp s
      · rw [hs] at he
        have he' : D.isExp t = false := he.symm
        simp only [he', Bool.false_eq_true, if_false]
        refine R3.F34.l4_rec_or ?_ (R3.F34.l4_rec_and ?_ hlt)
        · exact R3.F34.l4_rec_congr (fun y x => by simp; norm_cast)
            (R3.H1.rec_lin_lt hk (D.a s) (D.a t) 0 0)
        · exact R3.F34.l4_rec_congr (fun y x => by simp; norm_cast)
            (R3.F34.l4_rec_lin hk (D.a s) (D.a t) 0 0)
      · rw [hs] at he
        have he' : D.isExp t = true := he.symm
        simp only [he', if_true]
        exact R3.F34.l4_rec_or (rec_nu2_lt _ _ _ _)
          (R3.F34.l4_rec_and (rec_nu2_eq _ _ _ _) hlt)
    refine R3.F34.l4_rec_congr (fun y x => ?_) hK
    simp only [OrdData.pairRel, hl, lt_irrefl, false_or, true_and]
  · have hc : R3.F34.l4_Rec 2 (fun _ _ => D.lv s < D.lv t) := by
      by_cases hP : D.lv s < D.lv t
      · exact R3.F34.l4_rec_congr (fun y x => by simp [hP]) (R3.F34.l4_rec_not (R3.F34.l4_rec_false 2))
      · exact R3.F34.l4_rec_congr (fun y x => by simp [hP]) (R3.F34.l4_rec_false 2)
    refine R3.F34.l4_rec_congr (fun y x => ?_) hc
    simp only [OrdData.pairRel, hl, false_and, or_false]

theorem rel_rec (D : OrdData) (hM : 1 ≤ D.M)
    (hsep : ∀ s t, s < D.M → t < D.M → D.lv s = D.lv t → D.isExp s = D.isExp t) :
    R3.F34.l4_Rec 2 D.rel := by
  have hk : (2 : ℕ) ≤ 2 := le_rfl
  have hinner : ∀ t, t < D.M → R3.F34.l4_Rec 2 (fun y x => ∃ s, s < D.M ∧
      (y % D.M = s ∧ (x % D.M = t ∧ D.pairRel s t y x))) := by
    intro t ht
    refine R3.F34.l4_rec_bigor (fun s y x => y % D.M = s ∧ (x % D.M = t ∧ D.pairRel s t y x)) D.M
      (fun s hs => ?_)
    exact R3.F34.l4_rec_and (R3.H1.UU10.rec_swap (R3.F34.l4_rec_mod hk hM s hs))
      (R3.F34.l4_rec_and (R3.F34.l4_rec_mod hk hM t ht) (rec_pairRel D s t (hsep s t hs ht)))
  have h := R3.F34.l4_rec_bigor (k := 2) (fun t y x => ∃ s, s < D.M ∧
      (y % D.M = s ∧ (x % D.M = t ∧ D.pairRel s t y x))) D.M hinner
  refine R3.F34.l4_rec_congr (fun y x => ?_) h
  have hyM : y % D.M < D.M := Nat.mod_lt _ (by omega)
  have hxM : x % D.M < D.M := Nat.mod_lt _ (by omega)
  have hiff : D.rel y x ↔ D.pairRel (y % D.M) (x % D.M) y x := by
    simp only [OrdData.rel, OrdData.key, OrdData.kappa, OrdData.pairRel, Prod.Lex.lt_iff, ofLex_toLex]
  rw [hiff]
  constructor
  · rintro ⟨t, -, s, -, rfl, rfl, h⟩; exact h
  · intro h; exact ⟨x % D.M, hxM, y % D.M, hyM, rfl, rfl, h⟩

/-! ## Part MAIN of this file -/

theorem rel_order (D : OrdData) :
    (∀ x, ¬ D.rel x x) ∧ (∀ x y z, D.rel x y → D.rel y z → D.rel x z) ∧
      (∀ x y, D.rel x y ∨ x = y ∨ D.rel y x) ∧ WellFounded D.rel := by
  have hinj : Function.Injective D.key := by
    intro x y h
    have := congrArg (fun z => (ofLex (ofLex z).2).2) h
    simpa [OrdData.key] using this
  refine ⟨fun x => lt_irrefl _, fun x y z h1 h2 => lt_trans h1 h2, fun x y => ?_, ?_⟩
  · rcases lt_trichotomy (D.key x) (D.key y) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hinj h))
    · exact Or.inr (Or.inr h)
  · exact InvImage.wf D.key wellFounded_lt

theorem q5ord_orbit_B : q5ord_orbit_B_stmt := by
  intro f R B hwf hdesc x
  by_contra hne
  push Not at hne
  -- The orbit descends forever along R
  have key : ∀ j, R (f^[j + 1] x) (f^[j] x) := by
    intro j
    rw [Function.iterate_succ_apply']
    exact hdesc _ (hne j)
  obtain ⟨z, ⟨j, rfl⟩, hmin⟩ := hwf.has_min (Set.range fun j => f^[j] x) ⟨x, 0, rfl⟩
  exact hmin _ ⟨j + 1, rfl⟩ (key j)

/-- Assembly (the main theorem built from the lemmas above). -/
theorem q5ord_asm : q5ord_stmt := by
  intro m g hd hI
  classical
  have hd2 : ∀ s β, g.br s = some β → 2 ≤ β.d := by
    intro s β hβ
    obtain ⟨β', h1, h2⟩ := hd s
    rw [hβ] at h1; cases h1; omega
  have hdeq : ∀ s β, g.br s = some β → β.d = 2 := by
    intro s β hβ
    obtain ⟨β', h1, h2⟩ := hd s
    rw [hβ] at h1; cases h1; exact h2
  obtain ⟨lv, hlv, hlvE⟩ := exists_level g
  obtain ⟨a, ha1, ha⟩ := exists_contr_weight g hd2
  obtain ⟨den, num, hden, hnum⟩ := exists_exp_fuel g hd hI
  have hMpos : 0 < 2 ^ m := by have := g.two_le; omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have := g.two_le; rw [h] at this; norm_num at this
    · exact h
  set fc : ℕ → Fin (2 ^ m) := fun r => ⟨r % 2 ^ m, Nat.mod_lt _ hMpos⟩ with hfc
  have hfc_cls : ∀ x, fc (x % 2 ^ m) = g.cls x := fun x => Fin.ext (Nat.mod_mod _ _)
  set D : OrdData := ⟨2 ^ m, fun r => lv (fc r), fun r => decide (ExpComp g (fc r)), fun r => a (fc r), den,
    fun r => num (fc r)⟩ with hD
  have hsep : ∀ s t, s < D.M → t < D.M → D.lv s = D.lv t → D.isExp s = D.isExp t := by
    intro s t _ _ h
    have hst : SameComp g (fc s) (fc t) := (hlv _ _).mpr h
    simp only [hD, decide_eq_decide]
    exact expComp_congr g hst
  obtain ⟨hirr, htr, htri, hwf⟩ := rel_order D
  refine ⟨D.rel, rel_rec D (by simp [hD]; omega) hsep, hirr, htr, htri, hwf, ?_⟩
  set Bb : ℕ := (∑ t, a t) * (∑ s, (g.coefB s).natAbs) + ∑ s, (num s).natAbs with hBb
  refine ⟨Bb, fun x hxB => ?_⟩
  have hx1 : 1 ≤ x := by omega
  set s := g.cls x with hs
  obtain ⟨β, hβ, hβd⟩ := hd s
  obtain ⟨hsx, hsx1⟩ := g.step_spec x hx1 hβ
  rw [hβd] at hsx
  have hact : ∀ u : Fin (2 ^ m), g.ActiveClass u := by
    intro u; obtain ⟨γ, hγ, -⟩ := hd u; simp [FMap.ActiveClass, hγ]
  set t := g.cls (g.step x) with ht
  have he : g.Edge s t := g.edge_of_step x ⟨hx1, hact _⟩ (hact _)
  have hkey : ∀ y, D.key y = toLex (lv (g.cls y), toLex (D.kappa y, y)) := by
    intro y; simp only [OrdData.key, hD, hfc_cls]
  have hbs : β.b.natAbs ≤ ∑ s, (g.coefB s).natAbs := by
    have := Finset.single_le_sum (f := fun s => (g.coefB s).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
    rw [g.coefB_of hβ] at this; exact this
  show D.key (g.step x) < D.key x
  rw [hkey, hkey, Prod.Lex.lt_iff]
  rcases lt_or_eq_of_le (hlvE s t he) with hlt | heq
  · left; exact hlt
  · right
    refine ⟨heq, ?_⟩
    have hst : SameComp g s t := (hlv s t).mpr heq.symm
    show toLex (D.kappa (g.step x), g.step x) < toLex (D.kappa x, x)
    rw [Prod.Lex.lt_iff]; left
    have hκ : ∀ y, D.kappa y = if ExpComp g (g.cls y) then nu2A den (num (g.cls y)) y
        else ((a (g.cls y) * y : ℕ) : ℕ∞) := by
      intro y; simp only [OrdData.kappa, hD, hfc_cls, decide_eq_true_eq]
    show D.kappa (g.step x) < D.kappa x
    rw [hκ, hκ]
    by_cases hE : ExpComp g s
    · have hEt : ExpComp g t := (expComp_congr g hst).mp hE
      rw [if_pos hEt, if_pos hE]
      have hrel := hnum s t β hβ he hst hE
      rw [hβd] at hrel
      have hA : β.A % 2 = 1 := by
        have hc := (g.F1 s β hβ).2
        have h2 : Nat.Coprime β.A 2 :=
          Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (by omega)) hc
        exact Nat.odd_iff.mp (Nat.coprime_two_right.mp h2)
      apply nu2A_step den β.A (num s) (num t) x (g.step x) hA
      · have : ((2 : ℕ) : ℤ) * (g.step x : ℤ) = β.A * x + β.b := hsx
        push_cast at this hrel
        linear_combination (den : ℤ) * this - hrel
      · intro hc
        have h1 : (x : ℤ) ≤ |(num s)| := by
          have : (x : ℤ) ≤ (den : ℤ) * x := by
            have : (1 : ℤ) ≤ den := by exact_mod_cast hden
            nlinarith
          rw [hc] at this; exact this.trans (le_abs_self _)
        have h2 : (num s).natAbs ≤ ∑ s, (num s).natAbs :=
          Finset.single_le_sum (f := fun s => (num s).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
        have h3 : (x : ℤ) ≤ ((num s).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact h1
        have : x ≤ (num s).natAbs := by exact_mod_cast h3
        omega
    · have hEt : ¬ ExpComp g t := fun h => hE ((expComp_congr g hst).mpr h)
      rw [if_neg hEt, if_neg hE]
      have hp := ha s t β hβ he hst hE
      rw [hβd] at hp
      have hat : a t ≤ ∑ t, a t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      have hB' : a t * β.b.natAbs < x := by
        have := Nat.mul_le_mul hat hbs
        omega
      have key : a t * g.step x < a s * x := by
        have hp' : ((β.A * a t : ℕ) : ℤ) + 1 ≤ ((2 * a s : ℕ) : ℤ) := by exact_mod_cast hp
        have hB'' : ((a t * β.b.natAbs : ℕ) : ℤ) < (x : ℤ) := by exact_mod_cast hB'
        push_cast at hp' hB'' hsx
        have hat0 : (0 : ℤ) ≤ a t := Int.natCast_nonneg _
        have hx0 : (0 : ℤ) ≤ x := Int.natCast_nonneg _
        have h5 : (a t : ℤ) * β.b < x := by
          have : (a t : ℤ) * (β.b : ℤ) ≤ (a t : ℤ) * |β.b| := mul_le_mul_of_nonneg_left (le_abs_self _) hat0
          linarith
        have : (2 : ℤ) * ((a t : ℤ) * (g.step x : ℤ)) < 2 * ((a s : ℤ) * x) := by
          have e : (2 : ℤ) * ((a t : ℤ) * (g.step x : ℤ)) = (a t : ℤ) * ((β.A : ℤ) * x + β.b) := by
            rw [← hsx]; ring
          rw [e]; nlinarith
        have := lt_of_mul_lt_mul_left this (by norm_num : (0 : ℤ) ≤ 2)
        exact_mod_cast this
      exact_mod_cast key

theorem q5ord : q5ord_stmt := q5ord_asm
theorem q5ord_F : q5ord_F_stmt := by
  intro m g hd hI
  obtain ⟨R, hR, hirr, htr, htri, hwf, B, hB⟩ := q5ord m g hd hI
  refine ⟨R, hR, hirr, htr, htri, hwf, B, hB, fun B' n hBB' => ?_⟩
  rw [Fcount, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxB, hlen, hall⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : x = 0 := by
      have h0 : Nat.digits 2 x = [] := by simpa [R3.H2.bitLen] using hlen
      exact Nat.digits_eq_nil_iff_eq_zero.mp h0
    omega
  · obtain ⟨-, hnot⟩ := hall 1 le_rfl hn
    exact hnot (by simpa using hB x (by omega))
theorem q5ord_orbit : q5ord_orbit_stmt := by
  intro m g hd hI
  obtain ⟨R, -, -, -, -, hwf, B, hB⟩ := q5ord m g hd hI
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := q5ord_orbit_B g.step R B hwf hB x
  refine ⟨j, ?_, hj⟩
  -- Positivity is preserved
  have hpos : ∀ i, 1 ≤ g.step^[i] x := by
    intro i
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨β, hβ, -⟩ := hd (g.cls (g.step^[i] x))
      exact (g.step_spec _ ih hβ).2
  exact hpos j

/-! ## Part EXF of this file (optional) -/

namespace UEXF

/-- The map $f$ of the accompanying paper as an `FMap 8`. -/
def gF : FMap (2 ^ 3) where
  br s := some (fBr s)
  two_le := by norm_num
  F1 s β h := by
    obtain rfl := Option.some.inj h
    exact (by decide : ∀ s : Fin (2 ^ 3), 1 ≤ (fBr s).A ∧ Nat.Coprime (fBr s).A (2 ^ 3)) s
  F2 s β h := by
    obtain rfl := Option.some.inj h
    exact (by decide : ∀ s : Fin (2 ^ 3), 1 ≤ (fBr s).d ∧ (fBr s).d ∣ 2 ^ 3) s
  F3 s β h := by
    obtain rfl := Option.some.inj h
    exact (by decide : ∀ s : Fin (2 ^ 3),
      ((fBr s).d : ℤ) ∣ ((fBr s).A : ℤ) * ((s : ℕ) : ℤ) + (fBr s).b) s
  F4 s β h := by
    obtain rfl := Option.some.inj h
    intro x hx hxs
    have hxs' : x % 8 = (s : ℕ) := by simpa using hxs
    have hs : (s : ℕ) < 8 := by simpa using s.isLt
    simp only [fBr]
    split_ifs with h1 h2 h3 <;> push_cast <;> omega

lemma step_eq : ∀ n, 1 ≤ n → gF.step n = R3.H2.fMap n := by
  intro n hn
  simp only [FMap.step, gF, FMap.cls, fBr, R3.H2.fMap]
  split_ifs <;> push_cast <;> omega

/-- The edge condition (the congruence of `Edge` itself). -/
def E (u t : Fin (2 ^ 3)) : Prop :=
  Int.ModEq (((2 ^ 3) / (fBr u).d : ℕ) : ℤ) ((t : ℕ) : ℤ)
    ((((fBr u).A : ℤ) * ((u : ℕ) : ℤ) + (fBr u).b) / ((fBr u).d : ℤ))

instance (u t : Fin (2 ^ 3)) : Decidable (E u t) := by unfold E; infer_instance

lemma edge_E {u t : Fin (2 ^ 3)} (h : gF.Edge u t) : E u t := by
  obtain ⟨β, hβ, -, hm⟩ := h
  obtain rfl := Option.some.inj hβ
  exact hm

/-- A table of reachability from above. -/
def rl : ℕ → List ℕ
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7]
  | 1 => [1, 5]
  | 2 => [1, 2, 5]
  | 3 => [1, 3, 5]
  | 4 => [1, 2, 3, 4, 5, 6, 7]
  | 5 => [1, 5]
  | 6 => [1, 3, 5, 6, 7]
  | 7 => [1, 3, 5, 7]
  | _ => []

def RB (a b : Fin (2 ^ 3)) : Prop := (b : ℕ) ∈ rl a

instance (a b : Fin (2 ^ 3)) : Decidable (RB a b) := by unfold RB; infer_instance

lemma rb_refl : ∀ a : Fin (2 ^ 3), RB a a := by decide
lemma rb_step : ∀ a u t : Fin (2 ^ 3), RB a u → E u t → RB a t := by decide
lemma rb_A3 : ∀ a b : Fin (2 ^ 3), E a b → RB b a → (fBr a).A = 3 → (a : ℕ) = 7 := by decide
lemma rb_seven : ∀ u : Fin (2 ^ 3), RB u 7 → RB 7 u → (u : ℕ) = 7 := by decide
lemma A13 : ∀ a : Fin (2 ^ 3), (fBr a).A = 1 ∨ (fBr a).A = 3 := by decide
lemma d2 : ∀ a : Fin (2 ^ 3), (fBr a).d = 2 := by decide

lemma reach_RB {a b : Fin (2 ^ 3)} (h : Reach gF a b) : RB a b := by
  induction h with
  | refl => exact rb_refl a
  | tail _ he ih => exact rb_step _ _ _ ih (edge_E he)

lemma walk_reach {L : ℕ} {p : ℕ → Fin (2 ^ 3)} (hw : gF.Walk L p) :
    ∀ i j, i ≤ j → j ≤ L → Reach gF (p i) (p j) := by
  intro i j hij hjL
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact Relation.ReflTransGen.refl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (ih (by omega) (by omega)) (hw j (by omega))

lemma noINF : ¬ HasINF gF := by
  rintro ⟨L, p, ⟨⟨hL, hp0, hw⟩, hexp⟩, u, t₁, t₂, hu, h₁, h₂, hne, -, -⟩
  -- The vertices of a closed walk pass through 7
  have h7 : ∃ i, i < L ∧ ((p i : Fin (2 ^ 3)) : ℕ) = 7 := by
    by_contra hno
    push_neg at hno
    have hA : gF.prodA L p = 1 := by
      unfold FMap.prodA
      refine Finset.prod_eq_one (fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      rw [gF.coefA_of (rfl : gF.br (p i) = some (fBr (p i)))]
      rcases A13 (p i) with h | h
      · exact h
      · exfalso
        have hE := edge_E (hw i hi')
        have hR : RB (p (i + 1)) (p i) := by
          apply reach_RB
          have r1 := walk_reach hw (i + 1) L (by omega) le_rfl
          rw [hp0] at r1
          exact r1.trans (walk_reach hw 0 i (by omega) (by omega))
        exact hno i hi' (rb_A3 _ _ hE hR h)
    have hD : 0 < gF.prodD L p := by
      unfold FMap.prodD
      refine Finset.prod_pos (fun i _ => ?_)
      rw [gF.coefD_of (rfl : gF.br (p i) = some (fBr (p i))), d2]
      norm_num
    omega
  obtain ⟨i, hiL, hi7⟩ := h7
  have hsc : SameComp gF (p i) (p 0) := by
    refine ⟨?_, walk_reach hw 0 i (by omega) (by omega)⟩
    have := walk_reach hw i L (by omega) le_rfl
    rwa [hp0] at this
  have hseven : ∀ v, SameComp gF v (p 0) → (v : ℕ) = 7 := by
    intro v hv
    have hvi : SameComp gF v (p i) := ⟨hv.1.trans hsc.2, hsc.1.trans hv.2⟩
    have e7 : p i = 7 := Fin.ext hi7
    rw [e7] at hvi
    exact rb_seven v (reach_RB hvi.1) (reach_RB hvi.2)
  exact hne (Fin.ext ((hseven t₁ h₁).trans (hseven t₂ h₂).symm))

end UEXF

theorem exF : exF_stmt :=
  ⟨UEXF.gF, fun _ => rfl, fun s => ⟨fBr s, rfl, UEXF.d2 s⟩, UEXF.noINF, UEXF.step_eq⟩


/-! ## Checks of small cases (`decide`, concrete `example`s) -/

/-- (F1)–(F3) for the branches of the example $f$ (a finite check). -/
example : ∀ s : Fin (2 ^ 3), 1 ≤ (fBr s).A ∧ Nat.Coprime (fBr s).A (2 ^ 3) := by decide
example : ∀ s : Fin (2 ^ 3), (fBr s).d = 2 := by decide
example : ∀ s : Fin (2 ^ 3), ((fBr s).d : ℤ) ∣ ((fBr s).A : ℤ) * ((s : ℕ) : ℤ) + (fBr s).b := by decide

lemma pv12 : padicValInt 2 12 = 2 := by
  rw [padicValInt, show (12:ℤ).natAbs = 2^2 * 3 by norm_num,
    padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow]
  simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide)]

lemma pv8 : padicValInt 2 8 = 3 := by
  rw [padicValInt, show (8:ℤ).natAbs = 2^3 by norm_num, padicValNat.prime_pow]

/-- An instance of `nu2A_step`: $-1$ is the fixed point of $(3x+1)/2$, and $x = 7 \mapsto 11$ gives $\nu_2(8) = 3 > \nu_2(12) = 2$. -/
example : nu2A 1 (-1) 11 < nu2A 1 (-1) 7 := by
  have h1 : nu2A 1 (-1) 11 = 2 := by
    simp only [nu2A]; norm_num [pv12]
  have h2 : nu2A 1 (-1) 7 = 3 := by
    simp only [nu2A]; norm_num [pv8]
  rw [h1, h2]; decide

/-- The same instance satisfies the hypotheses of `nu2A_step` ($2(11+1) = 3(7+1)$, $7 \ne -1$). -/
example : 2 * ((1 : ℤ) * ((11 : ℕ) : ℤ) - (-1)) = ((3 : ℕ) : ℤ) * ((1 : ℤ) * ((7 : ℕ) : ℤ) - (-1)) ∧
    (1 : ℤ) * ((7 : ℕ) : ℤ) ≠ -1 := by norm_num

/-- Without `hx`, `nu2A_step` is false (for $dx = n_1$ both sides are $\top$, and `<` fails). -/
example : (2 : ℤ) * ((1 : ℤ) * ((5 : ℕ) : ℤ) - 5) = ((3 : ℕ) : ℤ) * ((1 : ℤ) * ((5 : ℕ) : ℤ) - 5) ∧
    ¬ (nu2A 1 5 5 < nu2A 1 5 5) := ⟨by norm_num, lt_irrefl _⟩

/-- The periodic point itself ($x = \xi$) gives $\top$. -/
example : nu2A 3 6 2 = ⊤ := by simp [nu2A]

/-- A concrete check of `rel_order`: with the data $M = 2$, levels $\ell = (1, 0)$ (class 0 on top), contracting type, $a = 1$,
$3 \prec 2$ (level 0 < level 1) and $1 \prec 3$ ($1 < 3$ within the same level). -/
def D0 : OrdData := ⟨2, fun r => if r = 0 then 1 else 0, fun _ => false, fun _ => 1, 1, fun _ => 0⟩

example : D0.rel 3 2 ∧ D0.rel 1 3 ∧ ¬ D0.rel 2 3 := by
  simp [OrdData.rel, OrdData.key, OrdData.kappa, D0, Prod.Lex.lt_iff]

/-! ## Type check: an instance of well-foundedness of the type of the key -/

example : WellFoundedLT (ℕ ×ₗ (ℕ∞ ×ₗ ℕ)) := inferInstance
example : LinearOrder (ℕ ×ₗ (ℕ∞ ×ₗ ℕ)) := inferInstance

end Collatz.Buchi.R3.Q5ORD
