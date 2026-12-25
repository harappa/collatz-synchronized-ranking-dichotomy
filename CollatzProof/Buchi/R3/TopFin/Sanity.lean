import CollatzProof.Buchi.R3.TopFin.Main
import CollatzProof.Buchi.TopShortCheck

/-!
# Sanity checks of the statement of the proposition on finite lower sets

Finite checks and counterexamples, not a proof of the main theorem.

* (a) **Not vacuous**: there are relations satisfying the hypotheses (recognized with leading-digit alignment by a machine with finitely many states,
  transitive, every lower set finite): `len y < len x` (`lenLt_hyps`), `len y ≤ len x` **with loops** (`lenLe_hyps`, `x ≺ x` for every `x`),
  and the usual `<` (`lt_hyps`, every base `k ≥ 2`).
* (b) **Controls**: dropping transitivity makes it false (`len y ≤ len x + 1`, not transitive: `noTrans_false`). Dropping finiteness of lower sets makes it
  false (the full relation: `noFin_false`). Supplement: dropping automaticity with leading-digit alignment gives a statement equivalent to the existence of an
  orbit of `T` that is not bounded above (`noAuto_iff`; an open question, shown neither false nor true here).
* (c) **Replacing the map by ⌊n/2⌋**: `topFin_stmt` agrees by definition with `topFinW_for T`, which has the map as a parameter
  (`topFin_iff`), and `topFinW_for (· / 2)` is false (`not_topFinW_half`: base 2, `len y < len x`). For every base `k ≥ 2`,
  `<` satisfies the descent of ⌊n/2⌋ (`half_fails_every_base`). Hence the proposition on finite lower sets uses a property of `T` (the climb of the orbit of
  `2^a - 1`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.TopFin.Sanity

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.TopFin

/-! ## 0. Tools -/

lemma encTop_snd (k y x : ℕ) :
    (encTop k y x).map Prod.snd =
      (digUp k x).map some ++
        List.replicate (max (digUp k y).length (digUp k x).length - (digUp k x).length) none := by
  unfold encTop
  apply List.map_snd_zip
  simp only [List.length_append, List.length_map, List.length_replicate]
  omega

lemma fin_of_len_le {k : ℕ} (hk : 2 ≤ k) (P : ℕ → Prop) (m : ℕ)
    (h : ∀ y, P y → (Nat.digits k y).length ≤ m) : {y | P y}.Finite :=
  (Set.finite_Iio (k ^ m)).subset fun y hy => (Nat.digits_length_le_iff (by omega) y).mp (h y hy)

lemma len_lt_of_lt_len {k y x : ℕ} (h : (Nat.digits k y).length < (Nat.digits k x).length) : y < x := by
  by_contra hc
  push Not at hc
  have := Nat.le_length_digits_le k x y hc
  omega

/-- The machine accepting the full relation. -/
def allTop : DFA (Option ℕ × Option ℕ) Unit := ⟨fun _ _ => (), (), Set.univ⟩

/-! ## (a) Not vacuous: `len y < len x` -/

def lenLt (k : ℕ) : ℕ → ℕ → Prop := fun y x => (Nat.digits k y).length < (Nat.digits k x).length

theorem lenLt_hyps (k : ℕ) (hk : 2 ≤ k) :
    RelRecognizedTop k (lenLt k) lenDFA ∧ (∀ x y z, lenLt k x y → lenLt k y z → lenLt k x z) ∧
      (∀ x, {y | lenLt k y x}.Finite) :=
  ⟨len_recognized k, fun _ _ _ h1 h2 => lt_trans h1 h2,
    fun x => fin_of_len_le hk _ (Nat.digits k x).length fun _ h => le_of_lt h⟩

/-- The proposition on finite lower sets applied to `len y < len x` (in every base `k ≥ 2`). -/
example (k : ℕ) (hk : 2 ≤ k) : ¬ ∀ n, 2 < n → (Nat.digits k (T n)).length < (Nat.digits k n).length :=
  topFin.{0} hk (lenLt_hyps k hk).1 (lenLt_hyps k hk).2.1 (lenLt_hyps k hk).2.2

/-! ## (a) Not vacuous: `len y ≤ len x` with loops -/

/-- A machine reading whether a blank has appeared on the right track (it accepts if none has). -/
def leDFA : DFA (Option ℕ × Option ℕ) Bool where
  step b p := b || p.2.isNone
  start := false
  accept := {false}

lemma leDFA_evalFrom_true (w : List (Option ℕ × Option ℕ)) : leDFA.evalFrom true w = true := by
  induction w with
  | nil => rfl
  | cons p w ih => simpa [DFA.evalFrom_cons, leDFA] using ih

lemma leDFA_evalFrom_false (w : List (Option ℕ × Option ℕ)) :
    leDFA.evalFrom false w = true ↔ ∃ p ∈ w, p.2 = none := by
  induction w with
  | nil => simp [DFA.evalFrom_nil]
  | cons p w ih =>
    rw [DFA.evalFrom_cons]
    rcases hp : p.2 with _ | a
    · have : leDFA.step false p = true := by simp [leDFA, hp]
      rw [this, leDFA_evalFrom_true]
      exact ⟨fun _ => ⟨p, List.mem_cons_self, hp⟩, fun _ => rfl⟩
    · have : leDFA.step false p = false := by simp [leDFA, hp]
      rw [this, ih]
      constructor
      · rintro ⟨q, hq, hq1⟩; exact ⟨q, List.mem_cons_of_mem _ hq, hq1⟩
      · rintro ⟨q, hq, hq1⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [hp] at hq1; exact absurd hq1 (by simp)
        · exact ⟨q, hq, hq1⟩

def lenLe (k : ℕ) : ℕ → ℕ → Prop := fun y x => (Nat.digits k y).length ≤ (Nat.digits k x).length

lemma lenLe_recognized (k : ℕ) : RelRecognizedTop k (lenLe k) leDFA := by
  intro y x
  rw [DFA.mem_accepts]
  show leDFA.evalFrom false (encTop k y x) ∈ ({false} : Set Bool) ↔ _
  rw [Set.mem_singleton_iff]
  have hb : ∀ b : Bool, b = false ↔ ¬ b = true := by decide
  rw [hb, leDFA_evalFrom_false]
  have h : (∃ p ∈ encTop k y x, p.2 = none) ↔ none ∈ (encTop k y x).map Prod.snd := by
    simp [List.mem_map]
  rw [h, encTop_snd, List.mem_append]
  simp only [List.mem_map, reduceCtorEq, and_false, exists_false, false_or, List.mem_replicate,
    and_true]
  simp only [lenLe, digUp, List.length_reverse]
  omega

/-- An example with loops: transitive, every lower set finite, recognized with leading-digit alignment, and moreover `x ≺ x` for every `x`
(neither irreflexive nor well-founded; it does not satisfy the hypotheses of the proposition on per-step descent with leading-digit alignment). -/
theorem lenLe_hyps (k : ℕ) (hk : 2 ≤ k) :
    RelRecognizedTop k (lenLe k) leDFA ∧ (∀ x y z, lenLe k x y → lenLe k y z → lenLe k x z) ∧
      (∀ x, {y | lenLe k y x}.Finite) ∧ (∀ x, lenLe k x x) ∧ ¬ WellFounded (lenLe k) :=
  ⟨lenLe_recognized k, fun _ _ _ h1 h2 => le_trans h1 h2,
    fun x => fin_of_len_le hk _ (Nat.digits k x).length fun _ h => h, fun _ => le_rfl,
    fun hwf => (hwf.irrefl.irrefl 0) le_rfl⟩

/-- The proposition on finite lower sets applied to `len y ≤ len x` with loops (in every base `k ≥ 2`). -/
example (k : ℕ) (hk : 2 ≤ k) : ¬ ∀ n, 2 < n → (Nat.digits k (T n)).length ≤ (Nat.digits k n).length :=
  topFin.{0} hk (lenLe_hyps k hk).1 (lenLe_hyps k hk).2.1 (lenLe_hyps k hk).2.2.1

/-! ## (a) Not vacuous: the usual `<` (every base `k ≥ 2`) -/

/-- States of the comparing machine: equal, smaller, larger (with equal lengths so far), left exhausted first (accept), right exhausted first (reject). -/
inductive Cmp | eq | lt | gt | acc | rej
  deriving DecidableEq

instance : Fintype Cmp :=
  Fintype.ofList [Cmp.eq, Cmp.lt, Cmp.gt, Cmp.acc, Cmp.rej] (by intro x; cases x <;> simp)

def ltStep : Cmp → Option ℕ × Option ℕ → Cmp
  | .acc, _ => .acc
  | .rej, _ => .rej
  | _, (none, _) => .acc
  | _, (some _, none) => .rej
  | .eq, (some a, some b) => if a < b then .lt else if b < a then .gt else .eq
  | .lt, (some _, some _) => .lt
  | .gt, (some _, some _) => .gt

/-- The machine reading `<` with leading-digit alignment (compares lexicographically from the leading digit; if the lengths differ, the shorter is smaller). -/
def ltTop : DFA (Option ℕ × Option ℕ) Cmp where
  step := ltStep
  start := .eq
  accept := {s | s = .lt ∨ s = .acc}

def cmpSt (u v : ℕ) : Cmp := if u < v then .lt else if v < u then .gt else .eq

lemma cmpSt_self (u : ℕ) : cmpSt u u = .eq := by simp [cmpSt]

lemma ltStep_cmp {k u v a b : ℕ} (ha : a < k) (hb : b < k) :
    ltStep (cmpSt u v) (some a, some b) = cmpSt (k * u + a) (k * v + b) := by
  rcases lt_trichotomy u v with h | h | h
  · have h1 : k * (u + 1) ≤ k * v := Nat.mul_le_mul_left _ h
    have h2 : k * u + a < k * v + b := by rw [mul_add] at h1; omega
    simp [cmpSt, h, ltStep, h2]
  · subst h
    simp only [ltStep, cmpSt]
    by_cases hab : a < b
    · simp [hab]
    · by_cases hba : b < a
      · simp [hab, hba]
      · simp [hab, hba]
  · have h1 : k * (v + 1) ≤ k * u := Nat.mul_le_mul_left _ h
    have h2 : k * v + b < k * u + a := by rw [mul_add] at h1; omega
    have h3 : ¬ u < v := by omega
    have h4 : ¬ k * u + a < k * v + b := by omega
    simp [cmpSt, h, h3, ltStep, h2, h4]

lemma ltTop_acc (w : List (Option ℕ × Option ℕ)) : ltTop.evalFrom .acc w = .acc := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [DFA.evalFrom_cons]; exact ih

lemma ltTop_rej (w : List (Option ℕ × Option ℕ)) : ltTop.evalFrom .rej w = .rej := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [DFA.evalFrom_cons]; exact ih

/-- Reading digit sequences of the same length side by side reaches the state of the comparison of their values. -/
lemma ltTop_pairs {k : ℕ} : ∀ (D E : List ℕ), D.length = E.length → Dig k D → Dig k E → ∀ u v,
    ltTop.evalFrom (cmpSt u v)
        ((List.zip D E).map (fun ab => ((some ab.1 : Option ℕ), (some ab.2 : Option ℕ)))) =
      cmpSt (k ^ D.length * u + valUp k D) (k ^ D.length * v + valUp k E) := by
  intro D
  induction D with
  | nil =>
    intro E hE _ _ u v
    have : E = [] := List.length_eq_zero_iff.mp hE.symm
    subst this
    simp [valUp, DFA.evalFrom_nil]
  | cons a D ih =>
    intro E hE hD hEd u v
    cases E with
    | nil => simp at hE
    | cons b E =>
      have hE' : D.length = E.length := by simpa using hE
      rw [List.zip_cons_cons, List.map_cons, DFA.evalFrom_cons]
      show ltTop.evalFrom (ltStep (cmpSt u v) (some a, some b)) _ = _
      rw [ltStep_cmp (hD a List.mem_cons_self) (hEd b List.mem_cons_self),
        ih E hE' (fun d hd => hD d (List.mem_cons_of_mem _ hd))
          (fun d hd => hEd d (List.mem_cons_of_mem _ hd))]
      have hva : valUp k (a :: D) = k ^ D.length * a + valUp k D := by
        rw [show a :: D = [a] ++ D from rfl, valUp_append]; simp [valUp]
      have hvb : valUp k (b :: E) = k ^ E.length * b + valUp k E := by
        rw [show b :: E = [b] ++ E from rfl, valUp_append]; simp [valUp]
      rw [hva, hvb, ← hE', List.length_cons]
      congr 1 <;> ring

/-- A word in which a blank appears on the left track and none on the right track leads from a live state to acceptance. -/
lemma ltTop_to_acc : ∀ (w : List (Option ℕ × Option ℕ)), (∀ p ∈ w, p.2 ≠ none) →
    (∃ p ∈ w, p.1 = none) → ∀ s, s ≠ .rej → ltTop.evalFrom s w = .acc := by
  intro w
  induction w with
  | nil => intro _ h; simp at h
  | cons p w ih =>
    intro h2 h1 s hs
    rw [DFA.evalFrom_cons]
    show ltTop.evalFrom (ltStep s p) w = _
    obtain ⟨p1, p2⟩ := p
    rcases p1 with _ | a
    · have : ltStep s (none, p2) = .acc := by cases s <;> simp [ltStep] at hs ⊢
      rw [this, ltTop_acc]
    · rcases p2 with _ | b
      · exact absurd rfl (h2 _ List.mem_cons_self)
      · have hne : ltStep s (some a, some b) ≠ .rej := by
          cases s <;> simp [ltStep] at hs ⊢
          split_ifs <;> simp
        apply ih (fun q hq => h2 q (List.mem_cons_of_mem _ hq)) _ _ hne
        obtain ⟨q, hq, hq1⟩ := h1
        rcases List.mem_cons.mp hq with rfl | hq
        · simp at hq1
        · exact ⟨q, hq, hq1⟩

/-- A word in which a blank appears on the right track and none on the left track leads from a live state to rejection. -/
lemma ltTop_to_rej : ∀ (w : List (Option ℕ × Option ℕ)), (∀ p ∈ w, p.1 ≠ none) →
    (∃ p ∈ w, p.2 = none) → ∀ s, s ≠ .acc → ltTop.evalFrom s w = .rej := by
  intro w
  induction w with
  | nil => intro _ h; simp at h
  | cons p w ih =>
    intro h1 h2 s hs
    rw [DFA.evalFrom_cons]
    show ltTop.evalFrom (ltStep s p) w = _
    obtain ⟨p1, p2⟩ := p
    rcases p1 with _ | a
    · exact absurd rfl (h1 _ List.mem_cons_self)
    · rcases p2 with _ | b
      · have : ltStep s (some a, none) = .rej := by cases s <;> simp [ltStep] at hs ⊢
        rw [this, ltTop_rej]
      · have hne : ltStep s (some a, some b) ≠ .acc := by
          cases s <;> simp [ltStep] at hs ⊢
          split_ifs <;> simp
        apply ih (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) _ _ hne
        obtain ⟨q, hq, hq1⟩ := h2
        rcases List.mem_cons.mp hq with rfl | hq
        · simp at hq1
        · exact ⟨q, hq, hq1⟩

/-- The usual `<` is recognized with leading-digit alignment by `ltTop` (5 states) in every base `k ≥ 2`. -/
theorem lt_recognized {k : ℕ} (hk : 2 ≤ k) : RelRecognizedTop k (· < ·) ltTop := by
  intro y x
  rw [DFA.mem_accepts]
  show ltTop.evalFrom Cmp.eq (encTop k y x) ∈ {s | s = Cmp.lt ∨ s = Cmp.acc} ↔ y < x
  have hfst := encTop_fst k y x
  have hsnd := encTop_snd k y x
  have hly : (digUp k y).length = (Nat.digits k y).length := len_digUp k y
  have hlx : (digUp k x).length = (Nat.digits k x).length := len_digUp k x
  rcases lt_trichotomy (Nat.digits k y).length (Nat.digits k x).length with h | h | h
  · -- The left is shorter: accept, `y < x`
    have hyx : y < x := len_lt_of_lt_len h
    have hs2 : ∀ p ∈ encTop k y x, p.2 ≠ none := by
      intro p hp h0
      have : none ∈ (encTop k y x).map Prod.snd := List.mem_map.mpr ⟨p, hp, h0⟩
      rw [hsnd, List.mem_append] at this
      rcases this with h' | h'
      · simp at h'
      · have := (List.mem_replicate.mp h').1; omega
    have hs1 : ∃ p ∈ encTop k y x, p.1 = none := by
      have : none ∈ (encTop k y x).map Prod.fst := by
        rw [hfst, List.mem_append]; right
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      obtain ⟨p, hp, h0⟩ := List.mem_map.mp this
      exact ⟨p, hp, h0⟩
    rw [ltTop_to_acc _ hs2 hs1 _ (by simp)]
    simp [hyx]
  · -- The same length: comparison
    have henc : encTop k y x =
        (List.zip (digUp k y) (digUp k x)).map
          (fun ab => ((some ab.1 : Option ℕ), (some ab.2 : Option ℕ))) := by
      unfold encTop
      have e1 : max (digUp k y).length (digUp k x).length - (digUp k y).length = 0 := by omega
      have e2 : max (digUp k y).length (digUp k x).length - (digUp k x).length = 0 := by omega
      rw [e1, e2, List.replicate_zero, List.append_nil, List.append_nil, zip_map_some_some]
    rw [henc, ← cmpSt_self 0, ltTop_pairs _ _ (by omega) (digUp_dig hk y) (digUp_dig hk x),
      valUp_digUp, valUp_digUp]
    simp only [mul_zero, zero_add, cmpSt, Set.mem_ofPred_eq]
    split_ifs with h1 h2 <;> simp_all
  · -- The left is longer: reject, `¬ y < x`
    have hxy : x < y := len_lt_of_lt_len h
    have hs1 : ∀ p ∈ encTop k y x, p.1 ≠ none := by
      intro p hp h0
      have : none ∈ (encTop k y x).map Prod.fst := List.mem_map.mpr ⟨p, hp, h0⟩
      rw [hfst, List.mem_append] at this
      rcases this with h' | h'
      · simp at h'
      · have := (List.mem_replicate.mp h').1; omega
    have hs2 : ∃ p ∈ encTop k y x, p.2 = none := by
      have : none ∈ (encTop k y x).map Prod.snd := by
        rw [hsnd, List.mem_append]; right
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      obtain ⟨p, hp, h0⟩ := List.mem_map.mp this
      exact ⟨p, hp, h0⟩
    rw [ltTop_to_rej _ hs1 hs2 _ (by simp)]
    simp only [Set.mem_ofPred_eq, reduceCtorEq, or_self, false_iff, not_lt]
    exact hxy.le

theorem lt_hyps {k : ℕ} (hk : 2 ≤ k) :
    RelRecognizedTop k (· < ·) ltTop ∧ (∀ x y z : ℕ, x < y → y < z → x < z) ∧
      (∀ x : ℕ, {y : ℕ | y < x}.Finite) :=
  ⟨lt_recognized hk, fun _ _ _ => lt_trans, fun x => Set.finite_Iio x⟩

/-- The proposition on finite lower sets applied to `<`: `T n < n` does not hold for all `n > 2` (in every base `k ≥ 2`). -/
example (k : ℕ) (hk : 2 ≤ k) : ¬ ∀ n, 2 < n → T n < n :=
  topFin.{0} hk (lt_hyps hk).1 (lt_hyps hk).2.1 (lt_hyps hk).2.2

/-! ## (b) Control: dropping transitivity makes it false -/

/-- States counting the blanks of the right track, capped at 2. -/
inductive C3 | zero | one | many
  deriving DecidableEq

instance : Fintype C3 :=
  Fintype.ofList [C3.zero, C3.one, C3.many] (by intro x; cases x <;> simp)

/-- The capped count (0, 1, 2 or more). -/
def C3.cap : ℕ → C3
  | 0 => .zero
  | 1 => .one
  | _ + 2 => .many

def C3.succ : C3 → C3
  | .zero => .one
  | .one => .many
  | .many => .many

lemma C3.succ_cap (n : ℕ) : (C3.cap n).succ = C3.cap (n + 1) := by
  rcases n with _ | _ | n <;> rfl

lemma C3.cap_mem_iff (m : ℕ) : C3.cap m ∈ {s | s = C3.zero ∨ s = C3.one} ↔ m ≤ 1 := by
  rcases m with _ | _ | m <;> simp [C3.cap]

/-- Accepts if the right track has at most 1 blank (`len y ≤ len x + 1`). -/
def le1DFA : DFA (Option ℕ × Option ℕ) C3 where
  step s p := if p.2.isNone then s.succ else s
  start := .zero
  accept := {s | s = .zero ∨ s = .one}

lemma le1DFA_evalFrom (w : List (Option ℕ × Option ℕ)) (n : ℕ) :
    le1DFA.evalFrom (C3.cap n) w = C3.cap (n + w.countP (fun p => p.2.isNone)) := by
  induction w generalizing n with
  | nil => simp [DFA.evalFrom_nil]
  | cons p w ih =>
    rw [DFA.evalFrom_cons, List.countP_cons]
    show le1DFA.evalFrom (if p.2.isNone then (C3.cap n).succ else C3.cap n) w = _
    by_cases hp : p.2.isNone = true
    · have e : (if p.2.isNone then (C3.cap n).succ else C3.cap n) = C3.cap (n + 1) := by
        simp [hp, C3.succ_cap]
      rw [e, ih]
      congr 1
      simp only [hp, ↓reduceIte]
      omega
    · have e : (if p.2.isNone then (C3.cap n).succ else C3.cap n) = C3.cap n := by
        simp [hp]
      rw [e, ih]
      congr 1
      simp [hp]

def lenLe1 (k : ℕ) : ℕ → ℕ → Prop := fun y x => (Nat.digits k y).length ≤ (Nat.digits k x).length + 1

lemma lenLe1_recognized (k : ℕ) : RelRecognizedTop k (lenLe1 k) le1DFA := by
  intro y x
  rw [DFA.mem_accepts]
  show le1DFA.evalFrom (C3.cap 0) (encTop k y x) ∈ {s | s = C3.zero ∨ s = C3.one} ↔ _
  rw [le1DFA_evalFrom, zero_add]
  have hc : (encTop k y x).countP (fun p => p.2.isNone) =
      max (digUp k y).length (digUp k x).length - (digUp k x).length := by
    have : (encTop k y x).countP (fun p => p.2.isNone) =
        ((encTop k y x).map Prod.snd).countP (fun o => o.isNone) := by
      rw [List.countP_map]; rfl
    rw [this, encTop_snd, List.countP_append, List.countP_map, List.countP_replicate]
    simp
  rw [hc, len_digUp, len_digUp, C3.cap_mem_iff]
  unfold lenLe1
  omega

lemma T_le_two_mul (n : ℕ) : T n ≤ 2 * n := by
  unfold T; split_ifs <;> omega

lemma lenLe1_desc {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : lenLe1 k (T n) n := by
  show (Nat.digits k (T n)).length ≤ (Nat.digits k n).length + 1
  rw [Nat.digits_length_le_iff (by omega)]
  have h1 : n < k ^ (Nat.digits k n).length := Nat.lt_base_pow_length_digits (by omega)
  have h2 : 2 * n ≤ k * n := Nat.mul_le_mul_right _ hk
  have h3 : k * n < k * k ^ (Nat.digits k n).length := Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h4 : k ^ ((Nat.digits k n).length + 1) = k * k ^ (Nat.digits k n).length := by ring
  have := T_le_two_mul n
  omega

/-- `len y ≤ len x + 1` is not transitive (base 2: `4 ≺ 2 ≺ 1` but `4 ⊀ 1`). -/
lemma lenLe1_not_trans : ¬ ∀ x y z, lenLe1 2 x y → lenLe1 2 y z → lenLe1 2 x z := by
  intro h
  have := h 4 2 1 (by simp [lenLe1]) (by simp [lenLe1])
  simp [lenLe1] at this

/-- The statement of the proposition on finite lower sets with transitivity dropped. -/
def topFin_noTrans : Prop :=
  ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ},
      RelRecognizedTop k R A → (∀ x, {y | R y x}.Finite) → ¬ ∀ n, 2 < n → R (T n) n

/-- Dropping transitivity makes it false: `len y ≤ len x + 1` is recognized, has finite lower sets, and `T n ≺ n` for every `n` (the same in every
base `k ≥ 2`; base 2 here). -/
theorem noTrans_false : ¬ topFin_noTrans := fun h =>
  h (k := 2) le_rfl (lenLe1_recognized 2)
    (fun x => fin_of_len_le le_rfl _ ((Nat.digits 2 x).length + 1) fun _ h => h)
    (fun n _ => lenLe1_desc le_rfl n)

/-! ## (b) Control: dropping finiteness of lower sets makes it false -/

/-- The statement of the proposition on finite lower sets with finiteness of lower sets dropped. -/
def topFin_noFin : Prop :=
  ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ},
      RelRecognizedTop k R A → (∀ x y z, R x y → R y z → R x z) → ¬ ∀ n, 2 < n → R (T n) n

/-- Dropping finiteness of lower sets makes it false: the full relation (transitive, recognized by a machine with 1 state). -/
theorem noFin_false : ¬ topFin_noFin := fun h =>
  h (k := 2) le_rfl (R := fun _ _ => True) (A := allTop)
    (fun y x => by simp [DFA.mem_accepts, allTop]) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)

/-! ## (b) Supplement: dropping automaticity gives a statement equivalent to the existence of a divergent orbit (an open question) -/

/-- The statement of the proposition on finite lower sets with automaticity with leading-digit alignment dropped. -/
def topFin_noAuto : Prop :=
  ∀ {R : ℕ → ℕ → Prop}, (∀ x y z, R x y → R y z → R x z) → (∀ x, {y | R y x}.Finite) →
    ¬ ∀ n, 2 < n → R (T n) n

/-- The one-step relation: `y = T x` and `x > 2`. -/
def stepT (y x : ℕ) : Prop := y = T x ∧ 2 < x

lemma transGen_stepT {y x : ℕ} (h : Relation.TransGen stepT y x) : ∃ j, 1 ≤ j ∧ y = T^[j] x := by
  induction h with
  | single h => exact ⟨1, le_rfl, by simpa using h.1⟩
  | tail _ hbc ih =>
    obtain ⟨j, hj, hy⟩ := ih
    refine ⟨j + 1, by omega, ?_⟩
    rw [hy, hbc.1, Function.iterate_succ_apply]

/-- The statement with automaticity dropped is equivalent to the existence of an orbit of `T` that is not bounded above (the open part of the Collatz problem;
both directions use only transitivity and finiteness of lower sets). -/
theorem noAuto_iff : topFin_noAuto ↔ ∃ x, ¬ BddAbove (Set.range fun i => T^[i] x) := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    apply h (R := Relation.TransGen stepT) (fun _ _ _ h1 h2 => h1.trans h2) _
      (fun n hn => Relation.TransGen.single ⟨rfl, hn⟩)
    intro x
    obtain ⟨M, hM⟩ := hall x
    apply (Set.finite_Iic M).subset
    intro y hy
    obtain ⟨j, -, rfl⟩ := transGen_stepT hy
    exact hM ⟨j, rfl⟩
  · rintro ⟨x0, hx0⟩ R htrans hfin hdesc
    -- The orbit stays above 2 (once it is at most 2, it is bounded)
    have hbig : ∀ i, 2 < T^[i] x0 := by
      intro i
      by_contra hle
      push Not at hle
      apply hx0
      refine ⟨max ((Finset.range i).sup fun j => T^[j] x0) 2, ?_⟩
      rintro _ ⟨j, rfl⟩
      show T^[j] x0 ≤ _
      rcases lt_or_ge j i with hj | hj
      · exact le_max_of_le_left (Finset.le_sup (f := fun j => T^[j] x0) (Finset.mem_range.mpr hj))
      · have : T^[j] x0 = T^[j - i] (T^[i] x0) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [this]
        exact le_max_of_le_right (AutoWF2e.iter_small _ hle _)
    have hrel : ∀ j, 1 ≤ j → R (T^[j] x0) x0 := fun j hj =>
      AutoWF.rel_iter_chain htrans hdesc x0 j (fun i _ => hbig i) j hj le_rfl
    obtain ⟨M, hM⟩ := (hfin x0).bddAbove
    apply hx0
    refine ⟨max M x0, ?_⟩
    rintro _ ⟨j, rfl⟩
    rcases Nat.eq_zero_or_pos j with h0 | hj
    · subst h0; exact le_max_right _ _
    · exact le_max_of_le_left (hM (hrel j hj))

/-! ## (c) Replacing the map by ⌊n/2⌋ -/

/-- The statement of the proposition on finite lower sets with the map `f` as a parameter. -/
def topFinW_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ},
      RelRecognizedTop k R A → (∀ x y z, R x y → R y z → R x z) →
        (∀ x, {y | R y x}.Finite) → ¬ ∀ n, 2 < n → R (f n) n

theorem topFin_iff : topFin_stmt.{0} ↔ topFinW_for T := Iff.rfl

lemma len_half_lt (n : ℕ) (hn : 0 < n) : lenLt 2 (n / 2) n := by
  show (Nat.digits 2 (n / 2)).length < (Nat.digits 2 n).length
  rw [Nat.digits_def' (by norm_num) hn, List.length_cons]
  omega

/-- For ⌊n/2⌋ the conclusion is false (base 2, `len y < len x`). -/
theorem not_topFinW_half : ¬ topFinW_for (· / 2) := fun h =>
  h (k := 2) le_rfl (lenLt_hyps 2 le_rfl).1 (lenLt_hyps 2 le_rfl).2.1 (lenLt_hyps 2 le_rfl).2.2
    (fun n hn => len_half_lt n (by omega))

/-- For every base `k ≥ 2`, a relation satisfying the hypotheses (the usual `<`) satisfies the per-step descent of ⌊n/2⌋. -/
theorem half_fails_every_base (k : ℕ) (hk : 2 ≤ k) :
    ∃ (R : ℕ → ℕ → Prop) (A : DFA (Option ℕ × Option ℕ) Cmp), RelRecognizedTop k R A ∧
      (∀ x y z, R x y → R y z → R x z) ∧ (∀ x, {y | R y x}.Finite) ∧ ∀ n, 2 < n → R (n / 2) n :=
  ⟨(· < ·), ltTop, lt_recognized hk, fun _ _ _ => lt_trans, fun x => Set.finite_Iio x,
    fun n hn => Nat.div_lt_self (by omega) (by norm_num)⟩

end Collatz.Buchi.R3.TopFin.Sanity
