/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_AUTD`.
Written proof: the automaticity lemma (d).

Outline: a deterministic machine reading the pair word `encPair 2 y x` from the low digits. The states are
* $c_1 \in [-K_1, K_1]$ ($K_1 = d + \lvert n\rvert$): the carry of $U = dy - n$ (`UNU2.clampI`, `UNU2.carry_bound`),
* $c_2 \in [0, p]$: the carry of $V = px$,
* $r \in [0, K+1]$: the distance from the last 1 among the digits of $V$ so far (a virtual 1 is placed at position $-1$; capped at $K + 1$),
* the phase: 0 (the first 1 of $U$ not yet seen), 1 (waiting for a 1 of $V$), 2 (decided true).
Invariant (`UAUTD.run`): for the remaining values $U, V$ and the state, "accepted $\iff$ `Pred`". In phase 0, `Qp K r U V` is
"$U \ne 0$, and $\nu_2(U) + r \le K$ if $V = 0$, $\nu_2(U) < \mathrm{len}(V) + K$ if $V \ne 0$".
Initially $r = 1$, and `Qp K 1 (dy - n) (px)` is $\nu_2(dy - n) < \mathrm{len}(px) + K$ (`UAUTD.top`). The $\min(i, K)$ of
the states in the written proof is absorbed into $r$ by the placement of the virtual 1 (initial value 1 of $r$). $d = 0$ and $p = 0$ also go through without a case split.
-/
import CollatzProof.Buchi.R3.LevL.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UAUTD

/-- The predicate of phase 0: $U \ne 0$, and $\nu_2(U) + r \le K$ if $V = 0$, $\nu_2(U) < \mathrm{len}(V) + K$ if $V \ne 0$. -/
def Qp (K r : ℕ) (U : ℤ) (V : ℕ) : Prop :=
  U ≠ 0 ∧ (if V = 0 then padicValInt 2 U + r ≤ K else padicValInt 2 U < R3.H2.bitLen V + K)

/-- The predicate of each phase (phase 1 is $V \ne 0$, phase 2 is true). -/
def Pred (K : ℕ) (ph : Fin 3) (r : ℕ) (U : ℤ) (V : ℕ) : Prop :=
  if ph = 0 then Qp K r U V else if ph = 1 then V ≠ 0 else True

lemma pv_two_mul {U : ℤ} (hU : U ≠ 0) : padicValInt 2 (2 * U) = padicValInt 2 U + 1 := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValInt.mul (by norm_num) hU, show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num,
    padicValInt.self (by norm_num)]
  ring

lemma pv_odd (U : ℤ) : padicValInt 2 (2 * U + 1) = 0 :=
  padicValInt.eq_zero_of_not_dvd (by push_cast; omega)

lemma bitLen_zero : R3.H2.bitLen 0 = 0 := by simp [R3.H2.bitLen]

lemma bitLen_two_mul_add {V e : ℕ} (he : e < 2) (h : 2 * V + e ≠ 0) :
    R3.H2.bitLen (2 * V + e) = R3.H2.bitLen V + 1 := by
  unfold R3.H2.bitLen
  rw [Nat.digits_def' (by norm_num) (by omega), List.length_cons]
  congr 3
  omega

lemma bitLen_pos {V : ℕ} (h : V ≠ 0) : 1 ≤ R3.H2.bitLen V := by
  unfold R3.H2.bitLen
  rw [Nat.digits_def' (by norm_num) (by omega), List.length_cons]
  omega

lemma Q_even (K r : ℕ) (U : ℤ) (V e : ℕ) (he : e < 2) :
    Qp K r (2 * U) (2 * V + e) ↔ Qp K (if e = 1 then 1 else min (r + 1) (K + 1)) U V := by
  unfold Qp
  by_cases hU : U = 0
  · subst hU; simp
  have h2U : 2 * U ≠ 0 := by omega
  rw [pv_two_mul hU]
  simp only [ne_eq, h2U, hU, not_false_eq_true, true_and]
  by_cases hV : V = 0
  · subst hV
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · simp only [mul_zero, add_zero, ite_true, show ((0 : ℕ) = 1) = False from by simp, ite_false]
      omega
    · have h1 : R3.H2.bitLen (2 * 0 + 1) = R3.H2.bitLen 0 + 1 := bitLen_two_mul_add (by norm_num) (by norm_num)
      rw [bitLen_zero] at h1
      simp only [mul_zero, zero_add, ite_true, show ((1 : ℕ) = 0) = False from by simp, ite_false] at h1 ⊢
      rw [h1]
      omega
  · have hne : 2 * V + e ≠ 0 := by omega
    rw [ite_eq_right hne, ite_eq_right hV, bitLen_two_mul_add he hne]
    omega

lemma Q_odd (K r : ℕ) (U : ℤ) (V : ℕ) :
    Qp K r (2 * U + 1) V ↔ (r ≤ K ∨ V ≠ 0) := by
  unfold Qp
  rw [pv_odd]
  have h : 2 * U + 1 ≠ 0 := by omega
  simp only [ne_eq, h, not_false_eq_true, true_and, zero_add]
  by_cases hV : V = 0
  · simp [hV]
  · rw [ite_eq_right hV]
    have := bitLen_pos hV
    constructor
    · intro _; exact Or.inr hV
    · intro _; omega

/-- The update of the phase ($t_1$, $t_2$ are the sums of carry and digit). -/
def newPh (K r : ℕ) (ph : Fin 3) (t₁ : ℤ) (t₂ : ℕ) : Fin 3 :=
  if ph = 0 then (if t₁ % 2 = 1 then (if r ≤ K ∨ t₂ % 2 = 1 then 2 else 1) else 0)
  else if ph = 1 then (if t₂ % 2 = 1 then 2 else 1) else 2

/-- The update of the distance (1 if the digit of $V$ is 1; otherwise increase by 1, capped at $K + 1$). -/
def newR (K r t₂ : ℕ) : Fin (K + 2) :=
  ⟨if t₂ % 2 = 1 then 1 else min (r + 1) (K + 1), by split_ifs <;> omega⟩

lemma newR_val (K r t₂ : ℕ) :
    (newR K r t₂ : ℕ) = if t₂ % 2 = 1 then 1 else min (r + 1) (K + 1) := rfl

/-- The core of the one-step invariant. -/
lemma core (K : ℕ) (ph : Fin 3) (r : ℕ) (U' t₁ : ℤ) (V' t₂ : ℕ) :
    Pred K (newPh K r ph t₁ t₂) (newR K r t₂ : ℕ) (U' + t₁ / 2) (V' + t₂ / 2) ↔
      Pred K ph r (2 * U' + t₁) (2 * V' + t₂) := by
  have h1 : 2 * U' + t₁ = 2 * (U' + t₁ / 2) + t₁ % 2 := by omega
  have h2 : 2 * V' + t₂ = 2 * (V' + t₂ / 2) + t₂ % 2 := by omega
  rw [h1, h2, newR_val]
  generalize U' + t₁ / 2 = U
  generalize V' + t₂ / 2 = V
  have hne10 : (1 : Fin 3) ≠ 0 := by decide
  have hne20 : (2 : Fin 3) ≠ 0 := by decide
  have hne21 : (2 : Fin 3) ≠ 1 := by decide
  have hP2 : ∀ r' U V, Pred K 2 r' U V := by
    intro r' U V; simp only [Pred, ite_eq_right hne20, ite_eq_right hne21]
  have hP1 : ∀ r' U V, Pred K 1 r' U V ↔ V ≠ 0 := by
    intro r' U V; simp only [Pred, ite_eq_right hne10, ite_true]
  have he₂ : t₂ % 2 < 2 := Nat.mod_lt _ (by norm_num)
  unfold newPh
  by_cases h0 : ph = 0
  · subst h0
    simp only [ite_true]
    rcases Int.emod_two_eq_zero_or_one t₁ with e₁ | e₁
    · rw [e₁, add_zero]
      simp only [show ((0 : ℤ) = 1) = False from by simp, ite_false]
      simp only [Pred, ite_true]
      exact (Q_even K r U V (t₂ % 2) he₂).symm
    · rw [e₁]
      simp only [ite_true]
      have hR : Pred K 0 r (2 * U + 1) (2 * V + t₂ % 2) ↔ (r ≤ K ∨ 2 * V + t₂ % 2 ≠ 0) := by
        simp only [Pred, ite_true]; exact Q_odd K r U (2 * V + t₂ % 2)
      rw [hR]
      by_cases hc : r ≤ K ∨ t₂ % 2 = 1
      · rw [ite_eq_left hc]
        refine ⟨fun _ => ?_, fun _ => hP2 _ _ _⟩
        rcases hc with hc | hc
        · exact Or.inl hc
        · exact Or.inr (by omega)
      · rw [ite_eq_right hc, hP1]
        push Not at hc
        omega
  · by_cases h1 : ph = 1
    · subst h1
      simp only [ite_eq_right hne10, ite_true]
      have hR : Pred K 1 r (2 * U + t₁ % 2) (2 * V + t₂ % 2) ↔ 2 * V + t₂ % 2 ≠ 0 := hP1 _ _ _
      rw [hR]
      by_cases hc : t₂ % 2 = 1
      · rw [ite_eq_left hc]
        exact ⟨fun _ => by omega, fun _ => hP2 _ _ _⟩
      · rw [ite_eq_right hc, hP1]
        omega
    · simp only [ite_eq_right h0, ite_eq_right h1]
      have hR : Pred K ph r (2 * U + t₁ % 2) (2 * V + t₂ % 2) := by
        simp only [Pred, ite_eq_right h0, ite_eq_right h1]
      exact ⟨fun _ => hR, fun _ => hP2 _ _ _⟩

/-! ## The machine -/

/-- States: the carry of $U$, the carry of $V$, the distance $r$, the phase. -/
abbrev St (K₁ p K : ℕ) := Set.Icc (-(K₁ : ℤ)) K₁ × Fin (p + 1) × Fin (K + 2) × Fin 3

/-- Truncation to $[0, p]$ (the identity when the bound is preserved). -/
def clampF (p z : ℕ) : Fin (p + 1) := if h : z < p + 1 then ⟨z, h⟩ else 0

lemma clampF_val {p z : ℕ} (h : z ≤ p) : (clampF p z : ℕ) = z := by
  unfold clampF; rw [dite_eq_left (by omega)]

/-- One step: $t_1 = c_1 + d\,y_i$, $t_2 = c_2 + p\,x_i$. -/
def astep (d p K K₁ : ℕ) (q : St K₁ p K) (a : ℕ × ℕ) : St K₁ p K :=
  (UNU2.clampI K₁ (((q.1 : ℤ) + d * a.1) / 2), clampF p (((q.2.1 : ℕ) + p * a.2) / 2),
    newR K q.2.2.1 ((q.2.1 : ℕ) + p * a.2),
    newPh K q.2.2.1 q.2.2.2 ((q.1 : ℤ) + d * a.1) ((q.2.1 : ℕ) + p * a.2))

/-- Acceptance: read the state as the predicate with remaining values 0. -/
def acc (K₁ p K : ℕ) (q : St K₁ p K) : Prop := Pred K q.2.2.2 q.2.2.1 q.1 q.2.1

/-- The machine of the automaticity lemma (d). -/
def aDFA (d p K K₁ : ℕ) (q₀ : St K₁ p K) : DFA (ℕ × ℕ) (St K₁ p K) where
  step := astep d p K K₁
  start := q₀
  accept := {q | acc K₁ p K q}

/-- The invariant of the machine: accepted $\iff$ the predicate for the remaining values $U = d\,Y + c_1$, $V = p\,X + c_2$. -/
lemma run (d p K K₁ : ℕ) (hd : d ≤ K₁) (q₀ : St K₁ p K) :
    ∀ (w : List (ℕ × ℕ)), (∀ a ∈ w, a.1 < 2 ∧ a.2 < 2) → ∀ q : St K₁ p K,
      (acc K₁ p K ((aDFA d p K K₁ q₀).evalFrom q w) ↔
        Pred K q.2.2.2 q.2.2.1 ((d : ℤ) * ((Nat.ofDigits 2 (w.map Prod.fst) : ℕ) : ℤ) + q.1)
          (p * Nat.ofDigits 2 (w.map Prod.snd) + q.2.1)) := by
  intro w
  induction w with
  | nil =>
    intro _ q
    simp [acc, DFA.evalFrom_nil]
  | cons a w ih =>
    intro hw q
    have ha := hw a List.mem_cons_self
    have hw' : ∀ b ∈ w, b.1 < 2 ∧ b.2 < 2 := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    rw [DFA.evalFrom_cons]
    have hstep : (aDFA d p K K₁ q₀).step q a = astep d p K K₁ q a := rfl
    rw [hstep, ih hw' (astep d p K K₁ q a)]
    have hb₁ := UNU2.carry_bound hd q.1.2 ha.1
    have hc₁ : ((astep d p K K₁ q a).1 : ℤ) = ((q.1 : ℤ) + d * a.1) / 2 := UNU2.clampI_val hb₁
    have hpa : p * a.2 ≤ p := by
      rcases (show a.2 = 0 ∨ a.2 = 1 by omega) with h | h <;> simp [h]
    have hq2 : (q.2.1 : ℕ) ≤ p := Nat.lt_succ_iff.mp q.2.1.isLt
    have hc₂ : ((astep d p K K₁ q a).2.1 : ℕ) = ((q.2.1 : ℕ) + p * a.2) / 2 :=
      clampF_val (by omega)
    have hr : (astep d p K K₁ q a).2.2.1 = newR K q.2.2.1 ((q.2.1 : ℕ) + p * a.2) := rfl
    have hph : (astep d p K K₁ q a).2.2.2 =
        newPh K q.2.2.1 q.2.2.2 ((q.1 : ℤ) + d * a.1) ((q.2.1 : ℕ) + p * a.2) := rfl
    rw [hc₁, hc₂, hr, hph]
    simp only [List.map_cons, Nat.ofDigits_cons]
    have e1 : (d : ℤ) * (((a.1 + 2 * Nat.ofDigits 2 (w.map Prod.fst) : ℕ)) : ℤ) + q.1 =
        2 * ((d : ℤ) * ((Nat.ofDigits 2 (w.map Prod.fst) : ℕ) : ℤ)) + ((q.1 : ℤ) + d * a.1) := by
      push_cast; ring
    have e2 : p * (a.2 + 2 * Nat.ofDigits 2 (w.map Prod.snd)) + (q.2.1 : ℕ) =
        2 * (p * Nat.ofDigits 2 (w.map Prod.snd)) + ((q.2.1 : ℕ) + p * a.2) := by ring
    rw [e1, e2]
    exact core K q.2.2.2 q.2.2.1 _ _ _ _

/-- The predicate of the initial state is the desired relation. -/
lemma top (d : ℕ) (n : ℤ) (p K y x : ℕ) :
    Qp K 1 ((d : ℤ) * (y : ℤ) + -n) (p * x + 0) ↔
      nu2A d n y < ((R3.H2.bitLen (p * x) + K : ℕ) : ℕ∞) := by
  rw [add_zero, ← sub_eq_add_neg]
  unfold Qp nu2A
  by_cases h : (d : ℤ) * (y : ℤ) = n
  · rw [ite_eq_left h]
    have h0 : (d : ℤ) * (y : ℤ) - n = 0 := sub_eq_zero.mpr h
    simp [h0]
  · rw [ite_eq_right h]
    have h' : (d : ℤ) * (y : ℤ) - n ≠ 0 := sub_ne_zero.mpr h
    rw [ENat.natCast_lt_natCast]
    simp only [ne_eq, h', not_false_eq_true, true_and]
    by_cases hV : p * x = 0
    · rw [ite_eq_left hV, hV, bitLen_zero]
      omega
    · rw [ite_eq_right hV]

end UAUTD

/-- The automaticity lemma, part (d): $\nu_2(dy - n) < \mathrm{len}(px) + K$ (false if $dy = n$) is automatic in base 2 with least-significant-digit alignment. -/
theorem rec_nu2_lt_len (d : ℕ) (n : ℤ) (p K : ℕ) :
    R3.F34.l4_Rec 2 (fun y x => nu2A d n y < ((R3.H2.bitLen (p * x) + K : ℕ) : ℕ∞)) := by
  set K₁ : ℕ := d + n.natAbs
  have hc₁ : -(K₁ : ℤ) ≤ -n ∧ -n ≤ K₁ := by constructor <;> omega
  let q₀ : UAUTD.St K₁ p K := (⟨-n, hc₁⟩, 0, ⟨1, by omega⟩, 0)
  refine ⟨_, inferInstance, UAUTD.aDFA d p K K₁ q₀, fun y x => ?_⟩
  rw [DFA.mem_accepts]
  have hdig := encPair_digits_lt (le_refl 2) y x
  have hX : Nat.ofDigits 2 ((encPair 2 y x).map Prod.snd) = x := by
    rw [map_snd_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hY : Nat.ofDigits 2 ((encPair 2 y x).map Prod.fst) = y := by
    rw [map_fst_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hr := UAUTD.run d p K K₁ (by omega) q₀ (encPair 2 y x) hdig q₀
  rw [hX, hY] at hr
  show UAUTD.acc K₁ p K ((UAUTD.aDFA d p K K₁ q₀).evalFrom q₀ (encPair 2 y x)) ↔ _
  rw [hr]
  have hq : UAUTD.Pred K q₀.2.2.2 q₀.2.2.1 ((d : ℤ) * (y : ℤ) + q₀.1) (p * x + q₀.2.1) ↔
      UAUTD.Qp K 1 ((d : ℤ) * (y : ℤ) + -n) (p * x + 0) := by
    simp only [UAUTD.Pred, q₀, ite_true]
    rfl
  rw [hq]
  exact UAUTD.top d n p K y x

end Collatz.Buchi.R3.LevL
