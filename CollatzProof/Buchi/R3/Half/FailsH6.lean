-- Namespace: Collatz.Buchi.R3.Half.
/- A copy of a check file for the statements of `R3/H6`.
At the end, `za_for` and `za_msb_for` with the map as an argument, and `Iff.rfl` with `za_stmt` and `za_msb_stmt`, are added. -/
/-
Checks of the statements of `R3/H6` (no `sorry`).
Contents: (1) general lemmas on the length and the last digit of `zd`, (2) a nontrivial relation satisfying hypotheses (i)(ii)(iii) simultaneously,
`zlen y < zlen x` (versions reading from the least and from the most significant digit), (3) `za_stmt` and `za_msb_stmt`
with the map replaced by `n / 2` are false, (4) without well-foundedness they are false (the full relation).
-/
import CollatzProof.Buchi.R3.H6.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.Half.FailsH6Aux

open Collatz.Buchi Collatz.Buchi.R3.H6

lemma zdAux_zero_arg : ∀ fuel, zdAux fuel 0 = []
  | 0 => rfl
  | _ + 1 => by simp [zdAux]

lemma two_le_greatestFib {n : ℕ} (hn : n ≠ 0) : 2 ≤ Nat.greatestFib n := by
  rw [Nat.le_greatestFib]; simp; omega

/-- The general form of `zd`: its length is `greatestFib n - 1`, and its last digit is 1. -/
lemma zdAux_spec : ∀ fuel n, n ≤ fuel → n ≠ 0 →
    (zdAux fuel n).length = Nat.greatestFib n - 1 ∧ (zdAux fuel n).getLast? = some 1 := by
  intro fuel
  induction fuel with
  | zero => intro n h1 h2; omega
  | succ fuel ih =>
    intro n hle hn
    have hG := two_le_greatestFib hn
    have hfibpos : 1 ≤ Nat.fib (Nat.greatestFib n) := Nat.fib_pos.mpr (by omega)
    have hfle := Nat.fib_greatestFib_le n
    set G := Nat.greatestFib n with hGdef
    set r := n - Nat.fib G with hr
    have hinner : (zdAux fuel r).length ≤ G - 2 := by
      by_cases hr0 : r = 0
      · rw [hr0, zdAux_zero_arg]; simp
      · have := (ih r (by omega) hr0).1
        rw [this]
        have hlt : Nat.greatestFib r < G := by
          rw [Nat.greatestFib_lt]
          have h1 : n < Nat.fib (G + 1) := Nat.lt_fib_greatestFib_add_one n
          have h3 : Nat.fib (G + 1) ≤ 2 * Nat.fib G := by
            obtain ⟨k, hk⟩ : ∃ k, G = k + 1 := ⟨G - 1, by omega⟩
            rw [hk]
            have hm : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
            have hk2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
            rw [show k + 1 + 1 = k + 2 by omega, hk2]
            omega
          omega
        omega
    have hunf : zdAux (fuel + 1) n = padTo (G - 2) (zdAux fuel r) ++ [1] := by
      simp [zdAux, hn, hGdef, hr]
    rw [hunf]
    refine ⟨?_, by simp⟩
    simp [padTo]
    omega

lemma zlen_zero : zlen 0 = 0 := rfl

lemma zlen_of_ne {n : ℕ} (hn : n ≠ 0) : zlen n = Nat.greatestFib n - 1 :=
  (zdAux_spec n n le_rfl hn).1

lemma zd_getLast {n : ℕ} (hn : n ≠ 0) : (zd n).getLast? = some 1 :=
  (zdAux_spec n n le_rfl hn).2

lemma zlen_pos {n : ℕ} (hn : n ≠ 0) : 0 < zlen n := by
  rw [zlen_of_ne hn]; have := two_le_greatestFib hn; omega

lemma zlen_eq_zero_iff {n : ℕ} : zlen n = 0 ↔ n = 0 := by
  constructor
  · intro h; by_contra hn; have := zlen_pos hn; omega
  · rintro rfl; rfl

/-- For `n > 2`, the Zeckendorf length of `n / 2` is strictly shorter. -/
lemma zlen_half_lt {n : ℕ} (hn : 2 < n) : zlen (n / 2) < zlen n := by
  have h2 : n / 2 ≠ 0 := by omega
  rw [zlen_of_ne h2, zlen_of_ne (by omega)]
  have hg := two_le_greatestFib h2
  have hfle := Nat.fib_greatestFib_le (n / 2)
  set g := Nat.greatestFib (n / 2)
  have : g + 1 ≤ Nat.greatestFib n := by
    rw [Nat.le_greatestFib]
    obtain ⟨k, hk⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rw [hk] at hfle ⊢
    have hm : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
    have hk2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [show k + 1 + 1 = k + 2 by omega, hk2]
    omega
  omega

/-! ## The last letter of a pair word -/

lemma length_padTo {L : ℕ} {l : List ℕ} (h : l.length ≤ L) : (padTo L l).length = L := by
  simp [padTo]; omega

lemma padTo_self' {l : List ℕ} : padTo l.length l = l := by simp [padTo]

lemma getLast?_fst_zip {a b : List ℕ} (h : a.length = b.length) :
    (List.zip a b).getLast?.map Prod.fst = a.getLast? := by
  rw [← List.getLast?_map, List.map_fst_zip (by omega)]

lemma getLast?_snd_zip {a b : List ℕ} (h : a.length = b.length) :
    (List.zip a b).getLast?.map Prod.snd = b.getLast? := by
  rw [← List.getLast?_map, List.map_snd_zip (by omega)]

lemma getLast?_padTo_lt {L : ℕ} {l : List ℕ} (h : l.length < L) : (padTo L l).getLast? = some 0 := by
  unfold padTo
  obtain ⟨k, hk⟩ : ∃ k, L - l.length = k + 1 := ⟨L - l.length - 1, by omega⟩
  rw [hk, List.replicate_succ', ← List.append_assoc]; simp

/-- The last letter of the pair word is `(0, 1)` ⇔ `zlen y < zlen x`. -/
lemma encPairZ_last (y x : ℕ) : (encPairZ y x).getLast? = some (0, 1) ↔ zlen y < zlen x := by
  have hy := length_padTo (L := max (zd y).length (zd x).length) (l := zd y) (le_max_left _ _)
  have hx := length_padTo (L := max (zd y).length (zd x).length) (l := zd x) (le_max_right _ _)
  have h1 := getLast?_fst_zip (hy.trans hx.symm)
  have h2 := getLast?_snd_zip (hy.trans hx.symm)
  unfold encPairZ
  set e := List.zip (padTo (max (zd y).length (zd x).length) (zd y))
    (padTo (max (zd y).length (zd x).length) (zd x))
  unfold zlen
  constructor
  · intro he
    rw [he] at h1 h2
    simp only [Option.map_some] at h1 h2
    -- The last letter of the left track is 0, so the left track ends in padding 0s or is empty.
    by_contra hc
    push Not at hc
    have hmax : max (zd y).length (zd x).length = (zd y).length := max_eq_left hc
    rw [hmax, padTo_self'] at h1
    by_cases hy0 : y = 0
    · subst hy0; simp [zd, zdAux] at h1
    · rw [zd_getLast hy0] at h1; simp at h1
  · intro hlt
    have hmax : max (zd y).length (zd x).length = (zd x).length := max_eq_right hlt.le
    have hx0 : x ≠ 0 := by
      intro h; subst h; simp [zd, zdAux] at hlt
    rw [hmax] at h1 h2
    rw [padTo_self', zd_getLast hx0] at h2
    rw [getLast?_padTo_lt hlt] at h1
    cases hlast : e.getLast? with
    | none => rw [hlast] at h1; simp at h1
    | some p =>
      rw [hlast] at h1 h2
      simp only [Option.map_some, Option.some.injEq] at h1 h2
      rw [← h1, ← h2]

/-! ## A DFA reading from the least significant digit: whether the last letter is `(0, 1)` -/

def lastDFA : DFA (ℕ × ℕ) Bool := ⟨fun _ a => decide (a = (0, 1)), false, {true}⟩

lemma lastDFA_accepts (w : List (ℕ × ℕ)) : w ∈ lastDFA.accepts ↔ w.getLast? = some (0, 1) := by
  rw [DFA.mem_accepts]
  rcases List.eq_nil_or_concat w with h | ⟨L, b, h⟩
  · subst h; simp [DFA.eval, lastDFA, DFA.evalFrom]
  · subst h
    simp [DFA.eval, DFA.evalFrom_append_singleton, lastDFA]

lemma lenRel_recZ : RelRecognizedByZ (fun y x => zlen y < zlen x) lastDFA := by
  intro y x
  rw [lastDFA_accepts, encPairZ_last]

/-! ## A DFA reading from the most significant digit: whether the first letter is `(0, 1)` -/

def firstDFA : DFA (ℕ × ℕ) (Option Bool) :=
  ⟨fun s a => match s with
    | none => some (decide (a = (0, 1)))
    | some b => some b, none, {some true}⟩

lemma firstDFA_evalFrom_some (b : Bool) : ∀ w, firstDFA.evalFrom (some b) w = some b
  | [] => rfl
  | _ :: w => by
    rw [DFA.evalFrom_cons]; exact firstDFA_evalFrom_some b w

lemma firstDFA_accepts (w : List (ℕ × ℕ)) : w ∈ firstDFA.accepts ↔ w.head? = some (0, 1) := by
  rw [DFA.mem_accepts]
  cases w with
  | nil => simp [DFA.eval, DFA.evalFrom, firstDFA]
  | cons a w =>
    simp only [DFA.eval, DFA.evalFrom_cons]
    have : firstDFA.step firstDFA.start a = some (decide (a = (0, 1))) := rfl
    rw [this, firstDFA_evalFrom_some]
    simp [firstDFA]

lemma lenRel_recZMsb : RelRecognizedByZMsb (fun y x => zlen y < zlen x) firstDFA := by
  intro y x
  rw [firstDFA_accepts, List.head?_reverse, encPairZ_last]

/-! ## A nontrivial example satisfying the hypotheses simultaneously -/

lemma lenRel_trans : ∀ x y z : ℕ, zlen x < zlen y → zlen y < zlen z → zlen x < zlen z :=
  fun _ _ _ h1 h2 => h1.trans h2

lemma lenRel_wf : WellFounded (fun y x : ℕ => zlen y < zlen x) := (measure zlen).wf

/-- A non-empty relation satisfying (i)(ii)(iii) simultaneously. The conclusion of `za_stmt` (`T` does not descend at every step) also holds
concretely for this relation: `T 3 = 5`, `zlen 5 = 4 > 3 = zlen 3`. -/
example : RelRecognizedByZ (fun y x => zlen y < zlen x) lastDFA ∧
    RelRecognizedByZMsb (fun y x => zlen y < zlen x) firstDFA ∧
    (∀ x y z : ℕ, zlen x < zlen y → zlen y < zlen z → zlen x < zlen z) ∧
    WellFounded (fun y x : ℕ => zlen y < zlen x) ∧ zlen 1 < zlen 4 ∧ ¬ zlen (T 3) < zlen 3 :=
  ⟨lenRel_recZ, lenRel_recZMsb, lenRel_trans, lenRel_wf, by decide, by decide⟩

/-! ## Contrast: replacing the map by `n / 2` makes it false -/

/-- The statement `za_stmt` with `T` replaced by `n / 2` (it can be written with the same type). -/
def za_half_stmt : Prop :=
  ∀ {τ : Type} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedByZ R N →
    (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (n / 2) n

theorem za_half_false : ¬ za_half_stmt := fun h =>
  h lenRel_recZ lenRel_trans lenRel_wf (fun _ hn => zlen_half_lt hn)

def za_msb_half_stmt : Prop :=
  ∀ {τ : Type} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedByZMsb R N →
    (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (n / 2) n

theorem za_msb_half_false : ¬ za_msb_half_stmt := fun h =>
  h lenRel_recZMsb lenRel_trans lenRel_wf (fun _ hn => zlen_half_lt hn)

/-! ## Contrast: without well-foundedness it is false (the full relation) -/

def allDFA : DFA (ℕ × ℕ) Unit := ⟨fun _ _ => (), (), Set.univ⟩

theorem za_without_wf_false :
    ¬ (∀ {τ : Type} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedByZ R N →
      (∀ x y z, R x y → R y z → R x z) → ¬ ∀ n, 2 < n → R (T n) n) := fun h =>
  h (R := fun _ _ => True) (N := allDFA) (fun _ _ => by simp [allDFA, DFA.mem_accepts])
    (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)

/-! ## A check of the form of the statement: a concrete corollary about `T` follows from `za_stmt` (the types match) -/

example (h : za_stmt.{0}) : ¬ ∀ n, 2 < n → zlen (T n) < zlen n :=
  h lenRel_recZ lenRel_trans lenRel_wf

example (h : za_msb_stmt.{0}) : ¬ ∀ n, 2 < n → zlen (T n) < zlen n :=
  h lenRel_recZMsb lenRel_trans lenRel_wf

end Collatz.Buchi.R3.Half.FailsH6Aux


/-! ## Addition: connection with the statements (`Iff.rfl`) -/

namespace Collatz.Buchi.R3.Half.FailsH6

open Collatz.Buchi Collatz.Buchi.R3.H6

def za_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedByZ R N →
    (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (f n) n

def za_msb_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedByZMsb R N →
    (∀ x y z, R x y → R y z → R x z) → WellFounded R → ¬ ∀ n, 2 < n → R (f n) n

example : za_stmt.{0} ↔ za_for T := Iff.rfl
example : za_msb_stmt.{0} ↔ za_msb_for T := Iff.rfl

theorem not_za_half : ¬ za_for (· / 2) := FailsH6Aux.za_half_false
theorem not_za_msb_half : ¬ za_msb_for (· / 2) := FailsH6Aux.za_msb_half_false

end Collatz.Buchi.R3.Half.FailsH6
