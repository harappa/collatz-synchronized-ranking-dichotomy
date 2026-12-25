/-
A short route to Proposition `prop:top` of the accompanying paper (Theorem A with leading-digit alignment).

Statement (`prop_top`): for a base `k ≥ 2` and a transitive, well-founded relation `≺` (`R y x` means `y ≺ x`) recognized by a
deterministic finite automaton with leading-digit alignment (`def:top`), it is not the case that `T n ≺ n` for all `n > 2`.
For every base `k ≥ 2`, with no hypotheses (the standard three axioms).

The skeleton of the proof follows the short route of the written proof (from ascents to good points, then the last step, minimal elements), but instead of densities it uses
a combinatorial argument with "good states" and "words that kill all states that are not good":
* `goodPt_of_ascent` (in place of the corresponding lemma of the short route): if the orbit climbs by at least `Λ + 1` digits in length and the lower `Λ` digits of the number reached
  kill all states that are not good, the starting point is a good point.
* `fam_of_goodPt` (in place of the corresponding lemma of the short route): the set below a good point contains a family whose lower digits are free and on top of which cycles can be lined up.
* `final_even`, `final_odd`, `final3_even`, `final3_odd` (in place of the last step of the short route): the family contains a good point.
  For odd bases, the binary classes are matched by blocks (super-blocks) and all classes are killed at once (`mak`, `mak3`).
  For bases divisible by 3, the 3-adic part is matched by the number `d` of the following even steps (`exists_pow_neg_one`, LTE).
-/
import CollatzProof.Buchi.AutoWFOdd
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Collatz.Buchi
namespace TopShort

open AutoWF

/-! ### The pair word with leading-digit alignment (`def:top` of the accompanying paper) -/

/-- The sequence of digits from the most significant one, `dig↑_k(n)` (`Nat.digits` is from the least significant). `digUp k 0 = []`. -/
def digUp (k n : ℕ) : List ℕ := (Nat.digits k n).reverse

/-- The pair word with leading-digit alignment `⟨y, x⟩↑_k`. `none` is the blank `□`. The left track is `y`, the right track is `x`. -/
def encTop (k y x : ℕ) : List (Option ℕ × Option ℕ) :=
  List.zip
    ((digUp k y).map some ++
      List.replicate (max (digUp k y).length (digUp k x).length - (digUp k y).length) none)
    ((digUp k x).map some ++
      List.replicate (max (digUp k y).length (digUp k x).length - (digUp k x).length) none)

/-- A relation `R` (`R y x` means `y ≺ x`) is recognized by a deterministic finite automaton `A` in base `k` with leading-digit alignment. -/
def RelRecognizedTop {σ : Type*} (k : ℕ) (R : ℕ → ℕ → Prop)
    (A : DFA (Option ℕ × Option ℕ) σ) : Prop :=
  ∀ y x, encTop k y x ∈ A.accepts ↔ R y x

/-! ### Words and tails -/

/-- The tail letter `(d, □)`. -/
def tl (d : ℕ) : Option ℕ × Option ℕ := (some d, none)

/-- A word of digits (each entry less than `k`). -/
def Dig (k : ℕ) (w : List ℕ) : Prop := ∀ d ∈ w, d < k

lemma Dig.append {k : ℕ} {u v : List ℕ} (hu : Dig k u) (hv : Dig k v) : Dig k (u ++ v) := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact hu d h
  · exact hv d h

lemma Dig.nil (k : ℕ) : Dig k [] := by intro d hd; simp at hd

lemma Dig.of_append_left {k : ℕ} {u v : List ℕ} (h : Dig k (u ++ v)) : Dig k u :=
  fun d hd => h d (List.mem_append_left _ hd)

lemma Dig.of_append_right {k : ℕ} {u v : List ℕ} (h : Dig k (u ++ v)) : Dig k v :=
  fun d hd => h d (List.mem_append_right _ hd)

lemma Dig.take {k : ℕ} {u : List ℕ} (h : Dig k u) (n : ℕ) : Dig k (u.take n) :=
  fun d hd => h d (List.mem_of_mem_take hd)

lemma Dig.drop {k : ℕ} {u : List ℕ} (h : Dig k u) (n : ℕ) : Dig k (u.drop n) :=
  fun d hd => h d (List.mem_of_mem_drop hd)

lemma Dig.replicate_zero {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : Dig k (List.replicate n 0) := by
  intro d hd; rw [List.eq_of_mem_replicate hd]; omega

lemma digits_dig {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : Dig k (Nat.digits k n) :=
  fun _ hd => Nat.digits_lt_base (by omega) hd

section Auto

variable {σ : Type*} (k : ℕ) (A : DFA (Option ℕ × Option ℕ) σ)

/-- From the state `q`, reading the tail of the word `w` read from the least significant digit (`(the reverse of w, □)` read from the most significant) is accepted. -/
def acc (q : σ) (w : List ℕ) : Prop := A.evalFrom q ((w.reverse).map tl) ∈ A.accept

/-- The set of accepted tails can return to acceptance at the top after the lower digits `v`, whatever `z` is inserted (a good state). -/
def good (q : σ) : Prop :=
  ∃ v, Dig k v ∧ ∀ z, Dig k z → ∃ φ, Dig k φ ∧ acc A q (v ++ z ++ φ)

/-- The word `w` kills the state `q`: however `w` is extended upward, it is not accepted. -/
def kills (q : σ) (w : List ℕ) : Prop := ∀ φ, Dig k φ → ¬ acc A q (w ++ φ)

/-- The word `w` kills all states that are not good. -/
def KillAll (w : List ℕ) : Prop := ∀ q, ¬ good k A q → kills k A q w

/-- The letters of the upper part (`ωL` is the word of the upper digits read from the least significant, lined up with the digits of `x`). -/
def headW (ωL : List ℕ) (x : ℕ) : List (Option ℕ × Option ℕ) :=
  (List.zip ωL.reverse (digUp k x)).map (fun ab => (some ab.1, some ab.2))

/-- A good point: there is a word `ωL` for the upper part (of length `len x`, with nonzero most significant digit) such that the state after reading it is good. -/
def GoodPt (x : ℕ) : Prop :=
  ∃ ωL : List ℕ, Dig k ωL ∧ ωL.length = (Nat.digits k x).length ∧
    (∃ h : ωL ≠ [], ωL.getLast h ≠ 0) ∧ good k A (A.evalFrom A.start (headW k ωL x))

end Auto

/-! ### Lemmas on the encoding -/

lemma zip_map_some_replicate {α : Type*} (l : List ℕ) :
    List.zip (l.map some) (List.replicate l.length (none : Option α)) =
      l.map (fun d => (some d, none)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

lemma zip_map_some_some (l₁ l₂ : List ℕ) :
    List.zip (l₁.map some) (l₂.map some) =
      (List.zip l₁ l₂).map (fun ab => ((some ab.1 : Option ℕ), (some ab.2 : Option ℕ))) := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l ih => cases l₂ with
    | nil => simp
    | cons b l₂ => simp [ih]

/-- Encoding: the number obtained by attaching the tail `w` below the upper part `ωL` (of the same length as `x`, with nonzero most significant digit). -/
lemma enc_top {k : ℕ} (hk : 2 ≤ k) {ωL w : List ℕ} {x : ℕ} (hω : Dig k ωL)
    (hlen : ωL.length = (Nat.digits k x).length) (hne : ωL ≠ []) (hlast : ωL.getLast hne ≠ 0)
    (hw : Dig k w) :
    Nat.digits k (Nat.ofDigits k (w ++ ωL)) = w ++ ωL ∧
    encTop k (Nat.ofDigits k (w ++ ωL)) x = headW k ωL x ++ (w.reverse.map tl) := by
  have hdig : Nat.digits k (Nat.ofDigits k (w ++ ωL)) = w ++ ωL := by
    apply Nat.digits_ofDigits k (by omega)
    · exact Dig.append hw hω
    · intro h
      rw [List.getLast_append_of_ne_nil _ hne]
      exact hlast
  refine ⟨hdig, ?_⟩
  unfold encTop headW
  rw [show digUp k (Nat.ofDigits k (w ++ ωL)) = ωL.reverse ++ w.reverse by
    rw [digUp, hdig, List.reverse_append]]
  have hx : (digUp k x).length = ωL.length := by rw [digUp, List.length_reverse, hlen]
  simp only [List.length_append, List.length_reverse, hx]
  have h1 : max (ωL.length + w.length) ωL.length - (ωL.length + w.length) = 0 := by omega
  have h2 : max (ωL.length + w.length) ωL.length - ωL.length = w.length := by omega
  rw [h1, h2, List.replicate_zero, List.append_nil, List.map_append,
    List.zip_append (by simp [hx])]
  congr 1
  · rw [zip_map_some_some]
  · rw [show w.length = w.reverse.length by simp, zip_map_some_replicate]
    rfl

/-- From the encoding to the relation: `ofDigits (w ++ ωL) ≺ x` is the acceptance of the tail `w` at the state after reading the upper part. -/
lemma rel_iff_acc {σ : Type*} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    {ωL w : List ℕ} {x : ℕ} (hω : Dig k ωL)
    (hlen : ωL.length = (Nat.digits k x).length) (hne : ωL ≠ []) (hlast : ωL.getLast hne ≠ 0)
    (hw : Dig k w) :
    R (Nat.ofDigits k (w ++ ωL)) x ↔ acc A (A.evalFrom A.start (headW k ωL x)) w := by
  rw [← hA, (enc_top hk hω hlen hne hlast hw).2, DFA.mem_accepts]
  unfold DFA.eval acc
  rw [DFA.evalFrom_of_append]

/-- Decomposition: if `len y ≥ len x` and `x ≠ 0`, the digits of `y` consist of the lower `len y - len x` digits and an upper part of the same length as `x`. -/
lemma decomp {k : ℕ} (hk : 2 ≤ k) {y x : ℕ} (hx : x ≠ 0)
    (hle : (Nat.digits k x).length ≤ (Nat.digits k y).length) :
    let H := (Nat.digits k y).length - (Nat.digits k x).length
    let w := (Nat.digits k y).take H
    let ωL := (Nat.digits k y).drop H
    Dig k w ∧ Dig k ωL ∧ ωL.length = (Nat.digits k x).length ∧
      (∃ h : ωL ≠ [], ωL.getLast h ≠ 0) ∧ y = Nat.ofDigits k (w ++ ωL) := by
  intro H w ωL
  have hd := digits_dig hk y
  have hxl : 0 < (Nat.digits k x).length := by
    rw [List.length_pos_iff]; exact Nat.digits_ne_nil_iff_ne_zero.mpr hx
  have hy : y ≠ 0 := by
    intro h0
    have : (Nat.digits k y).length = 0 := by rw [h0]; simp
    omega
  have hωlen : ωL.length = (Nat.digits k x).length := by
    show ((Nat.digits k y).drop ((Nat.digits k y).length - (Nat.digits k x).length)).length = _
    rw [List.length_drop]; omega
  have hωne : ωL ≠ [] := by
    intro h
    have h' : ωL.length = 0 := by rw [h]; rfl
    omega
  refine ⟨hd.take _, hd.drop _, hωlen, ⟨hωne, ?_⟩, ?_⟩
  · have : ωL.getLast hωne = (Nat.digits k y).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hy) := by
      simp only [ωL]
      rw [List.getLast_drop]
    rw [this]; exact Nat.getLast_digit_ne_zero k hy
  · simp only [w, ωL, List.take_append_drop, Nat.ofDigits_digits]


/-! ### States (sets of states) of the tail machine reading from the least significant digit, and recurrence of good states -/

section Rec

variable {σ : Type*} {k : ℕ} {A : DFA (Option ℕ × Option ℕ) σ}

variable (A) in
/-- The state of the tail machine after reading the word `w` of lower digits: the set of states that accept `w` as a tail. -/
def Sb (w : List ℕ) : Set σ := {r | acc A r w}

lemma acc_append (q : σ) (u z : List ℕ) :
    acc A q (u ++ z) ↔ acc A (A.evalFrom q ((z.reverse).map tl)) u := by
  unfold acc
  rw [List.reverse_append, List.map_append, DFA.evalFrom_of_append]

lemma Sb_append_congr {u u' : List ℕ} (h : Sb A u = Sb A u') (z : List ℕ) :
    Sb A (u ++ z) = Sb A (u' ++ z) := by
  ext r
  simp only [Sb, Set.mem_ofPred_eq, acc_append]
  exact Set.ext_iff.mp h _

lemma kills_iff (q : σ) (w : List ℕ) : kills k A q w ↔ ∀ φ, Dig k φ → q ∉ Sb A (w ++ φ) :=
  Iff.rfl

lemma kills_congr {q : σ} {w w' : List ℕ} (h : Sb A w = Sb A w') :
    kills k A q w ↔ kills k A q w' := by
  rw [kills_iff, kills_iff]
  constructor
  · intro H φ hφ; rw [← Sb_append_congr h φ]; exact H φ hφ
  · intro H φ hφ; rw [Sb_append_congr h φ]; exact H φ hφ

lemma kills_mono {q : σ} {w t : List ℕ} (h : kills k A q w) (ht : Dig k t) :
    kills k A q (w ++ t) := by
  intro φ hφ
  rw [List.append_assoc]
  exact h _ (ht.append hφ)

lemma KillAll_mono {w t : List ℕ} (h : KillAll k A w) (ht : Dig k t) : KillAll k A (w ++ t) :=
  fun q hq => kills_mono (h q hq) ht

lemma KillAll_congr {w w' : List ℕ} (h : Sb A w = Sb A w') (z : List ℕ) :
    KillAll k A (w ++ z) ↔ KillAll k A (w' ++ z) := by
  have h' := Sb_append_congr h z
  constructor
  · intro H q hq; exact (kills_congr h').mp (H q hq)
  · intro H q hq; exact (kills_congr h').mpr (H q hq)

/-- A good state has a recurrent accepted state (one that can return wherever it is extended). -/
lemma good_rec [Finite σ] {q : σ} (hq : good k A q) :
    ∃ w0, Dig k w0 ∧ acc A q w0 ∧
      ∀ z, Dig k z → ∃ c, Dig k c ∧ Sb A (w0 ++ z ++ c) = Sb A w0 := by
  classical
  obtain ⟨v, hv, hgood⟩ := hq
  let Reach : List ℕ → Set (Set σ) := fun u => {S | ∃ z, Dig k z ∧ Sb A (u ++ z) = S}
  have hfin : ∀ u, (Reach u).Finite := fun u => Set.toFinite _
  have hex : ∃ m, ∃ z, Dig k z ∧ (Reach (v ++ z)).ncard = m := ⟨_, [], Dig.nil k, rfl⟩
  obtain ⟨zs, hzs, hm⟩ := Nat.find_spec hex
  have hmin : ∀ z, Dig k z → Nat.find hex ≤ (Reach (v ++ z)).ncard :=
    fun z hz => Nat.find_min' hex ⟨z, hz, rfl⟩
  have hsub : ∀ z1, Dig k z1 → Reach (v ++ zs ++ z1) ⊆ Reach (v ++ zs) := by
    rintro z1 hz1 S ⟨z, hz, rfl⟩
    exact ⟨z1 ++ z, hz1.append hz, by simp [List.append_assoc]⟩
  have heq : ∀ z1, Dig k z1 → Reach (v ++ zs ++ z1) = Reach (v ++ zs) := by
    intro z1 hz1
    refine Set.eq_of_subset_of_ncard_le (hsub z1 hz1) ?_ (hfin _)
    rw [hm]
    have := hmin (zs ++ z1) (hzs.append hz1)
    simpa [List.append_assoc] using this
  have hret : ∀ z1, Dig k z1 → ∃ z2, Dig k z2 ∧ Sb A (v ++ zs ++ z1 ++ z2) = Sb A (v ++ zs) := by
    intro z1 hz1
    have hmem : Sb A (v ++ zs) ∈ Reach (v ++ zs ++ z1) := by
      rw [heq z1 hz1]; exact ⟨[], Dig.nil k, by simp⟩
    obtain ⟨z2, hz2, h⟩ := hmem
    exact ⟨z2, hz2, h⟩
  obtain ⟨φ, hφ, hacc⟩ := hgood zs hzs
  refine ⟨v ++ zs ++ φ, (hv.append hzs).append hφ, hacc, ?_⟩
  intro z hz
  obtain ⟨z2, hz2, h2⟩ := hret (φ ++ z) (hφ.append hz)
  refine ⟨z2 ++ φ, hz2.append hφ, ?_⟩
  have := Sb_append_congr h2 φ
  simpa [List.append_assoc] using this

/-! ### Killing words: an extension that kills all states that are not good, with uniform length -/

lemma kill_ext_finset (s : Finset σ) (hs : ∀ q ∈ s, ¬ good k A q) :
    ∀ w, Dig k w → ∃ z, Dig k z ∧ ∀ q ∈ s, kills k A q (w ++ z) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro w _; exact ⟨[], Dig.nil k, by simp⟩
  | insert q s hqs ih =>
    intro w hw
    obtain ⟨z1, hz1, hK1⟩ := ih (fun q' hq' => hs q' (Finset.mem_insert_of_mem hq')) w hw
    have hng := hs q (Finset.mem_insert_self q s)
    unfold good at hng
    push Not at hng
    obtain ⟨z2, hz2, hK2⟩ := hng (w ++ z1) (hw.append hz1)
    refine ⟨z1 ++ z2, hz1.append hz2, ?_⟩
    intro q' hq'
    rcases Finset.mem_insert.mp hq' with rfl | hq'
    · intro φ hφ
      have := hK2 φ hφ
      simpa [List.append_assoc] using this
    · have := kills_mono (hK1 q' hq') hz2
      simpa [List.append_assoc] using this

lemma kill_ext [Fintype σ] : ∀ w, Dig k w → ∃ z, Dig k z ∧ KillAll k A (w ++ z) := by
  classical
  intro w hw
  obtain ⟨z, hz, hK⟩ := kill_ext_finset (k := k) (A := A)
    (Finset.univ.filter (fun q => ¬ good k A q)) (fun q hq => (Finset.mem_filter.mp hq).2) w hw
  exact ⟨z, hz, fun q hq => hK q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)⟩

/-- A killing extension of uniform length `W`. -/
lemma kill_uniform [Fintype σ] (hk : 1 ≤ k) :
    ∃ W, ∀ w, Dig k w → ∃ z, Dig k z ∧ z.length = W ∧ KillAll k A (w ++ z) := by
  classical
  have hS : ∀ S : Set σ, ∃ n, ∀ w, Dig k w → Sb A w = S →
      ∃ z, Dig k z ∧ z.length ≤ n ∧ KillAll k A (w ++ z) := by
    intro S
    by_cases h : ∃ w0, Dig k w0 ∧ Sb A w0 = S
    · obtain ⟨w0, hw0, hS0⟩ := h
      obtain ⟨z, hz, hK⟩ := kill_ext (k := k) (A := A) w0 hw0
      exact ⟨z.length, fun w _ hSw => ⟨z, hz, le_rfl,
        (KillAll_congr (hSw.trans hS0.symm) z).mpr hK⟩⟩
    · exact ⟨0, fun w hw hSw => absurd ⟨w, hw, hSw⟩ h⟩
  choose N hN using hS
  obtain ⟨B, hB⟩ := (Set.finite_range N).bddAbove
  refine ⟨B, fun w hw => ?_⟩
  obtain ⟨z, hz, hzl, hK⟩ := hN (Sb A w) w hw rfl
  have hNB : N (Sb A w) ≤ B := hB ⟨_, rfl⟩
  refine ⟨z ++ List.replicate (B - z.length) 0, hz.append (Dig.replicate_zero hk _), ?_, ?_⟩
  · simp; omega
  · have := KillAll_mono hK (Dig.replicate_zero hk (B - z.length))
    simpa [List.append_assoc] using this

end Rec

/-! ### Families: sets of numbers whose lower digits are free and on top of which cycles can be lined up -/

/-- The set `P` contains a family: a fixed lower word `w0`, a free word `z`, a connecting word `c z`, a class of cycles `Lp`
(containing the empty word and closed under concatenation), cycles `β₁ β₂` of the same length with different values, and a top value `top`. -/
def Fam (k : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ (w0 : List ℕ) (c : List ℕ → List ℕ) (Lp : List ℕ → Prop) (β₁ β₂ : List ℕ) (top : ℕ),
    Dig k w0 ∧ (∀ z, Dig k z → Dig k (c z)) ∧ Lp [] ∧
    (∀ β β', Lp β → Lp β' → Lp (β ++ β')) ∧ Lp β₁ ∧ Lp β₂ ∧
    β₁.length = β₂.length ∧ Nat.ofDigits k β₁ < Nat.ofDigits k β₂ ∧ 1 ≤ top ∧
    ∀ z, Dig k z → ∀ β, Lp β →
      P (Nat.ofDigits k (w0 ++ z ++ c z ++ β) + k ^ (w0 ++ z ++ c z ++ β).length * top)

/-- The set of all numbers contains a family. -/
lemma fam_univ {k : ℕ} (_hk : 2 ≤ k) : Fam k (fun _ => True) := by
  refine ⟨[], fun _ => [], fun _ => True, [0], [1], 1, Dig.nil k, fun _ _ => Dig.nil k, trivial,
    fun _ _ _ _ => trivial, trivial, trivial, rfl, ?_, le_rfl, fun _ _ _ _ => trivial⟩
  simp [Nat.ofDigits]

lemma ofDigits_pos_of_getLast {k : ℕ} (hk : 2 ≤ k) {l : List ℕ} (hne : l ≠ [])
    (hlast : l.getLast hne ≠ 0) : 1 ≤ Nat.ofDigits k l := by
  by_contra h
  have h0 : Nat.ofDigits k l = 0 := by omega
  exact hlast (Nat.digits_zero_of_eq_zero (by omega) h0 _ (List.getLast_mem hne))

/-- The core of families: build a family from two cycles `β₁ β₂` (of the same length, with values `β₁ < β₂`). -/
lemma fam_of_loops {σ : Type*} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A) {x : ℕ}
    {ωL : List ℕ} (hω : Dig k ωL) (hlen : ωL.length = (Nat.digits k x).length) (hne : ωL ≠ [])
    (hlast : ωL.getLast hne ≠ 0) {w0 : List ℕ} (hw0 : Dig k w0)
    (hacc : acc A (A.evalFrom A.start (headW k ωL x)) w0)
    (c : List ℕ → List ℕ) (hc : ∀ z, Dig k z → Dig k (c z) ∧ Sb A (w0 ++ z ++ c z) = Sb A w0)
    {β₁ β₂ : List ℕ} (h₁ : Dig k β₁) (h₂ : Dig k β₂) (hl : β₁.length = β₂.length)
    (hlt : Nat.ofDigits k β₁ < Nat.ofDigits k β₂)
    (hloop₁ : ∀ u, Sb A u = Sb A w0 → Sb A (u ++ β₁) = Sb A w0)
    (hloop₂ : ∀ u, Sb A u = Sb A w0 → Sb A (u ++ β₂) = Sb A w0) :
    Fam k (fun y => R y x) := by
  let Lp : List ℕ → Prop := fun β => Dig k β ∧ ∀ u, Sb A u = Sb A w0 → Sb A (u ++ β) = Sb A w0
  refine ⟨w0, c, Lp, β₁, β₂, Nat.ofDigits k ωL, hw0, fun z hz => (hc z hz).1,
    ⟨Dig.nil k, fun u hu => by rw [List.append_nil]; exact hu⟩, ?_, ⟨h₁, hloop₁⟩, ⟨h₂, hloop₂⟩,
    hl, hlt, ofDigits_pos_of_getLast hk hne hlast, ?_⟩
  · rintro β β' ⟨hd, hb⟩ ⟨hd', hb'⟩
    exact ⟨hd.append hd', fun u hu => by rw [← List.append_assoc]; exact hb' _ (hb u hu)⟩
  intro z hz β ⟨hβd, hβ⟩
  set W := w0 ++ z ++ c z ++ β with hW
  have hWd : Dig k W := ((hw0.append hz).append (hc z hz).1).append hβd
  have hSW : Sb A W = Sb A w0 := hβ _ (hc z hz).2
  have hmem : acc A (A.evalFrom A.start (headW k ωL x)) W := by
    have : A.evalFrom A.start (headW k ωL x) ∈ Sb A W := by rw [hSW]; exact hacc
    exact this
  have hR := (rel_iff_acc hk hA hω hlen hne hlast hWd).mpr hmem
  rw [Nat.ofDigits_append] at hR
  exact hR

/-- The set below a good point contains a family (in place of the corresponding lemma of the short route). -/
lemma fam_of_goodPt {σ : Type*} [Finite σ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A) {x : ℕ}
    (hx : GoodPt k A x) : Fam k (fun y => R y x) := by
  obtain ⟨ωL, hω, hlen, ⟨hne, hlast⟩, hgood⟩ := hx
  obtain ⟨w0, hw0, hacc, hrec⟩ := good_rec hgood
  have hrec' : ∀ z, ∃ c, Dig k z → Dig k c ∧ Sb A (w0 ++ z ++ c) = Sb A w0 := by
    intro z
    by_cases hz : Dig k z
    · obtain ⟨c, hc, h⟩ := hrec z hz; exact ⟨c, fun _ => ⟨hc, h⟩⟩
    · exact ⟨[], fun h => absurd h hz⟩
  choose c hc using hrec'
  have hd0 : Dig k [0] := by intro d hd; simp at hd; omega
  have hd1 : Dig k [1] := by intro d hd; simp at hd; omega
  set L₁ := [0] ++ c [0] with hL₁
  set L₂ := [1] ++ c [1] with hL₂
  have hL₁d : Dig k L₁ := hd0.append (hc [0] hd0).1
  have hL₂d : Dig k L₂ := hd1.append (hc [1] hd1).1
  have hloopL : ∀ L, (L = L₁ ∨ L = L₂) → ∀ u, Sb A u = Sb A w0 → Sb A (u ++ L) = Sb A w0 := by
    intro L hL u hu
    rw [Sb_append_congr hu L]
    rcases hL with rfl | rfl
    · rw [hL₁, ← List.append_assoc]; exact (hc [0] hd0).2
    · rw [hL₂, ← List.append_assoc]; exact (hc [1] hd1).2
  have hloop2 : ∀ L L', (L = L₁ ∨ L = L₂) → (L' = L₁ ∨ L' = L₂) →
      ∀ u, Sb A u = Sb A w0 → Sb A (u ++ (L ++ L')) = Sb A w0 := by
    intro L L' hL hL' u hu
    rw [← List.append_assoc]
    exact hloopL L' hL' _ (hloopL L hL u hu)
  have hmod1 : Nat.ofDigits k (L₁ ++ L₂) % k = 0 := by
    have e : Nat.ofDigits k (L₁ ++ L₂) = 0 + k * Nat.ofDigits k (c [0] ++ L₂) := by
      rw [hL₁]; exact Nat.ofDigits_cons
    rw [e, Nat.add_mul_mod_self_left, Nat.zero_mod]
  have hmod2 : Nat.ofDigits k (L₂ ++ L₁) % k = 1 := by
    have e : Nat.ofDigits k (L₂ ++ L₁) = 1 + k * Nat.ofDigits k (c [1] ++ L₁) := by
      rw [hL₂]; exact Nat.ofDigits_cons
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hne' : Nat.ofDigits k (L₁ ++ L₂) ≠ Nat.ofDigits k (L₂ ++ L₁) := by
    intro h; rw [h] at hmod1; omega
  have hlen' : (L₁ ++ L₂).length = (L₂ ++ L₁).length := by simp; omega
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact fam_of_loops hk hA hω hlen hne hlast hw0 hacc c hc (hL₁d.append hL₂d)
      (hL₂d.append hL₁d) hlen' hlt (hloop2 _ _ (Or.inl rfl) (Or.inr rfl))
      (hloop2 _ _ (Or.inr rfl) (Or.inl rfl))
  · exact fam_of_loops hk hA hω hlen hne hlast hw0 hacc c hc (hL₂d.append hL₁d)
      (hL₁d.append hL₂d) hlen'.symm hlt (hloop2 _ _ (Or.inr rfl) (Or.inl rfl))
      (hloop2 _ _ (Or.inl rfl) (Or.inr rfl))

/-! ### Words of lower digits, and lifting of congruences -/

/-- The word of the lower `m` digits of `N` (from the least significant, padded with 0). -/
def lw (k m N : ℕ) : List ℕ := (List.range m).map (fun i => N / k ^ i % k)

lemma lw_length (k m N : ℕ) : (lw k m N).length = m := by simp [lw]

lemma lw_dig {k : ℕ} (hk : 1 ≤ k) (m N : ℕ) : Dig k (lw k m N) := by
  intro d hd
  simp only [lw, List.mem_map] at hd
  obtain ⟨i, -, rfl⟩ := hd
  exact Nat.mod_lt _ (by omega)

lemma ofDigits_lw {k : ℕ} (_hk : 2 ≤ k) (m N : ℕ) : Nat.ofDigits k (lw k m N) = N % k ^ m := by
  induction m with
  | zero => simp [lw, Nat.mod_one]
  | succ m ih =>
    have e : lw k (m + 1) N = lw k m N ++ [N / k ^ m % k] := by simp [lw, List.range_succ]
    rw [e, Nat.ofDigits_append, ih, lw_length, Nat.ofDigits_singleton, Nat.mod_pow_succ]

lemma lw_congr {k m N N' : ℕ} (_hk : 2 ≤ k) (h : N ≡ N' [MOD k ^ m]) : lw k m N = lw k m N' := by
  unfold lw
  apply List.map_congr_left
  intro i hi
  have hi' : i + 1 ≤ m := List.mem_range.mp hi
  have key : ∀ M, M / k ^ i % k = M % k ^ m % (k ^ i * k) / k ^ i := by
    intro M
    rw [Nat.mod_mod_of_dvd _ (by rw [← pow_succ]; exact pow_dvd_pow k hi'),
      Nat.mod_mul_right_div_self]
  rw [key N, key N', h]

lemma lw_add (k m m' N : ℕ) : lw k (m + m') N = lw k m N ++ lw k m' (N / k ^ m) := by
  unfold lw
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, pow_add, Nat.div_div_eq_div_mul]

lemma lw_ofDigits {k : ℕ} (hk : 2 ≤ k) {l : List ℕ} (hl : Dig k l) :
    lw k l.length (Nat.ofDigits k l) = l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hd : d < k := hl d List.mem_cons_self
    have hl' : Dig k l := fun e he => hl e (List.mem_cons_of_mem _ he)
    rw [List.length_cons, add_comm, lw_add, Nat.ofDigits_cons]
    have h1 : (d + k * Nat.ofDigits k l) / k ^ 1 = Nat.ofDigits k l := by
      rw [pow_one, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, zero_add]
    rw [h1, ih hl']
    simp [lw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

lemma take_digits_eq_lw {k : ℕ} (hk : 2 ≤ k) {m N : ℕ} (hm : m ≤ (Nat.digits k N).length) :
    (Nat.digits k N).take m = lw k m N := by
  apply List.ext_getElem
  · simp [lw_length]; omega
  · intro i h1 h2
    rw [List.getElem_take]
    have h3 : i < (Nat.digits k N).length := by simp at h1; omega
    have := Nat.getD_digits N i hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, Option.getD_some] at this
    rw [this]
    simp [lw]

/-- Lifting of congruences: if `u` is coprime to `k` and `t1 ≡ τ (mod k^m)`, there is `E` with `t1 + u k^m E ≡ τ (mod k^Λ)`. -/
lemma lift {k u m Λ t1 τ : ℕ} (hk : 2 ≤ k) (hu : Nat.Coprime u k) (hm : m ≤ Λ)
    (h : t1 ≡ τ [MOD k ^ m]) : ∃ E, t1 + u * k ^ m * E ≡ τ [MOD k ^ Λ] := by
  have hle : t1 ≤ τ + k ^ Λ * t1 := by
    have : t1 ≤ k ^ Λ * t1 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hcong : t1 ≡ τ + k ^ Λ * t1 [MOD k ^ m] := by
    have h0 : k ^ Λ * t1 ≡ 0 [MOD k ^ m] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow k hm) t1)
    have := Nat.ModEq.add_left τ h0
    rw [add_zero] at this
    exact h.trans this.symm
  obtain ⟨δ', hδ'⟩ := (Nat.modEq_iff_dvd' hle).mp hcong
  have hsum : t1 + k ^ m * δ' = τ + k ^ Λ * t1 := by omega
  have hfin : t1 + k ^ m * δ' ≡ τ [MOD k ^ Λ] := by
    rw [hsum]
    have : k ^ Λ * t1 ≡ 0 [MOD k ^ Λ] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have := Nat.ModEq.add_left τ this
    simpa using this
  by_cases hΛ : Λ = m
  · subst hΛ
    refine ⟨0, ?_⟩
    simpa using h
  · have hK1 : 1 < k ^ (Λ - m) := Nat.one_lt_pow (by omega) (by omega)
    obtain ⟨u', hu'⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hu.pow_right (Λ - m)) hK1
    refine ⟨u' * δ', ?_⟩
    have huu : u * u' ≡ 1 [MOD k ^ (Λ - m)] := by
      unfold Nat.ModEq; rw [hu'.2, Nat.mod_eq_of_lt hK1]
    have h2 : k ^ m * (u * u' * δ') ≡ k ^ m * (1 * δ') [MOD k ^ m * k ^ (Λ - m)] :=
      Nat.ModEq.mul_left' (k ^ m) (Nat.ModEq.mul_right δ' huu)
    rw [← pow_add, show m + (Λ - m) = Λ by omega, one_mul] at h2
    have h3 : t1 + u * k ^ m * (u' * δ') = t1 + k ^ m * (u * u' * δ') := by ring
    rw [h3]
    exact (Nat.ModEq.add_left t1 h2).trans hfin

/-! ### Classes of ascents (the form used in the short route) -/

lemma T_iter_two_pow_mul : ∀ d μ : ℕ, T^[d] (2 ^ d * μ) = μ := by
  intro d
  induction d with
  | zero => intro μ; simp
  | succ d ih =>
    intro μ
    rw [Function.iterate_succ_apply]
    have : T (2 ^ (d + 1) * μ) = 2 ^ d * μ := by
      unfold T
      have e : 2 ^ (d + 1) * μ = 2 * (2 ^ d * μ) := by ring
      rw [e]; simp
    rw [this, ih]

/-- Classes of ascents: `a` steps follow the parities of `s`, the next `J` steps are odd, and the next `d` steps are even. Every `y` in that class
satisfies `3^J y ≤ 2^M (T^M y + 1)`, and `2^d T^M y + 1` is divisible by `3^J` (`M = a + J + d`). -/
lemma ascent_class (a J d s : ℕ) (hs : s < 2 ^ a) :
    ∃ ρ, ρ < 2 ^ (a + J + d) ∧ ρ % 2 ^ a = s ∧ ∀ y, y % 2 ^ (a + J + d) = ρ →
      3 ^ J * y ≤ 2 ^ (a + J + d) * (T^[a + J + d] y + 1) ∧
      (2 ^ d * T^[a + J + d] y + 1) % 3 ^ J = 0 := by
  obtain ⟨e, he⟩ := T_iter_add a s
  -- l0: 3^J l0 ≡ 1 (mod 2^d), l0 ≥ 1
  obtain ⟨E0, hE0⟩ := lift (k := 2) (u := 3 ^ J) (m := 0) (Λ := d) (t1 := 0) (τ := 1)
    le_rfl (Nat.Coprime.pow_left J (by decide)) (Nat.zero_le _) (by simp [Nat.ModEq])
  set l0 := E0 + 2 ^ d with hl0
  have hl0pos : 1 ≤ l0 := by have := Nat.one_le_two_pow (n := d); omega
  have hl0mod : 3 ^ J * l0 ≡ 1 [MOD 2 ^ d] := by
    have h1 : 3 ^ J * l0 = 0 + 3 ^ J * 2 ^ 0 * E0 + 2 ^ d * 3 ^ J := by rw [hl0]; ring
    rw [h1]
    have : 2 ^ d * 3 ^ J ≡ 0 [MOD 2 ^ d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa using Nat.ModEq.add hE0 this
  set c := 2 ^ J * l0 - 1 with hc
  have hc1 : c + 1 = 2 ^ J * l0 := by
    have : 1 ≤ 2 ^ J * l0 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  obtain ⟨m0, hm0⟩ := lift (k := 2) (u := 3 ^ e) (m := 0) (Λ := J + d) (t1 := T^[a] s) (τ := c)
    le_rfl (Nat.Coprime.pow_left e (by decide)) (Nat.zero_le _) (by rw [pow_zero]; exact Nat.modEq_one)
  rw [pow_zero, mul_one] at hm0
  set M := a + J + d with hM
  have hMsplit : 2 ^ M = 2 ^ a * 2 ^ (J + d) := by rw [hM, ← pow_add]; ring_nf
  have hadvd : 2 ^ a ∣ 2 ^ M := pow_dvd_pow 2 (by omega)
  refine ⟨(s + 2 ^ a * m0) % 2 ^ M, Nat.mod_lt _ (by positivity), ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ hadvd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  intro y hy
  have hya : y % 2 ^ a = s := by
    rw [← Nat.mod_mod_of_dvd y hadvd, hy, Nat.mod_mod_of_dvd _ hadvd, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs]
  have hyq : y / 2 ^ a ≡ m0 [MOD 2 ^ (J + d)] := by
    unfold Nat.ModEq
    rw [← Nat.mod_mul_right_div_self, ← hMsplit, hy, hMsplit, Nat.mod_mul_right_div_self,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hs, zero_add]
  have hydec : y = s + 2 ^ a * (y / 2 ^ a) := by rw [← hya]; exact (Nat.mod_add_div y _).symm
  have hTa : T^[a] y = T^[a] s + 3 ^ e * (y / 2 ^ a) := by rw [hydec, he]; congr 2; rw [← hydec]
  have hTac : T^[a] y ≡ c [MOD 2 ^ (J + d)] := by
    rw [hTa]
    exact (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ hyq)).trans hm0
  have hTa1 : T^[a] y + 1 ≡ 2 ^ J * l0 [MOD 2 ^ J * 2 ^ d] := by
    rw [← hc1, ← pow_add]; exact Nat.ModEq.add_right 1 hTac
  have hdvdJ : 2 ^ J ∣ T^[a] y + 1 := by
    have h := Nat.ModEq.of_mul_right (2 ^ d) hTa1
    exact (Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))))
  obtain ⟨lam, hlam⟩ := hdvdJ
  have hlampos : 1 ≤ lam := by
    rcases Nat.eq_zero_or_pos lam with h0 | h0
    · rw [h0] at hlam; omega
    · exact h0
  have hlammod : lam ≡ l0 [MOD 2 ^ d] := by
    rw [hlam] at hTa1; exact Nat.ModEq.mul_left_cancel' (by positivity) hTa1
  have hTa' : T^[a] y = 2 ^ J * lam - 1 := by omega
  have hTaJ : T^[J] (T^[a] y) = 3 ^ J * lam - 1 := by
    rw [hTa', T_iter_mersenne_mul J lam hlampos J le_rfl]; simp
  have h3mod : 3 ^ J * lam ≡ 1 [MOD 2 ^ d] := (Nat.ModEq.mul_left _ hlammod).trans hl0mod
  have h3pos : 1 ≤ 3 ^ J * lam := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨μ, hμ⟩ := (Nat.modEq_iff_dvd' h3pos).mp h3mod.symm
  have hTM : T^[M] y = μ := by
    rw [hM, show a + J + d = d + (J + a) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, hTaJ, hμ, T_iter_two_pow_mul]
  rw [hTM]
  have hyle := le_two_pow_T_iter a y
  have h2d : 2 ^ d * μ + 1 = 3 ^ J * lam := by omega
  refine ⟨?_, ?_⟩
  · have e1 : y ≤ 2 ^ a * (2 ^ J * lam) := by
      rw [hTa'] at hyle; exact hyle.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc 3 ^ J * y ≤ 3 ^ J * (2 ^ a * (2 ^ J * lam)) := Nat.mul_le_mul_left _ e1
      _ = 2 ^ a * 2 ^ J * (3 ^ J * lam) := by ring
      _ = 2 ^ a * 2 ^ J * (2 ^ d * μ + 1) := by rw [h2d]
      _ ≤ 2 ^ a * 2 ^ J * (2 ^ d * (μ + 1)) := by
          apply Nat.mul_le_mul_left; nlinarith [Nat.one_le_two_pow (n := d)]
      _ = 2 ^ M * (μ + 1) := by rw [hM]; ring
  · rw [h2d]; simp

/-! ### Lengths, and from ascents to good points (the form used in the short route) -/

lemma len_add_le {k y N c : ℕ} (hk : 2 ≤ k) (hy : y ≠ 0) (h : k ^ c * y ≤ N) :
    (Nat.digits k y).length + c ≤ (Nat.digits k N).length := by
  have h1 := Nat.base_pow_length_digits_le k y (by omega) hy
  have h2 : N < k ^ (Nat.digits k N).length := Nat.lt_base_pow_length_digits (by omega)
  have h3 : k ^ ((Nat.digits k y).length + c) < k ^ ((Nat.digits k N).length + 1) := by
    calc k ^ ((Nat.digits k y).length + c) = k ^ (Nat.digits k y).length * k ^ c := pow_add _ _ _
      _ ≤ k * y * k ^ c := Nat.mul_le_mul_right _ h1
      _ = k * (k ^ c * y) := by ring
      _ ≤ k * N := Nat.mul_le_mul_left _ h
      _ < k * k ^ (Nat.digits k N).length := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      _ = k ^ ((Nat.digits k N).length + 1) := by ring
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < k)).mp h3
  omega

/-- From ascents to good points: if the orbit of `y` climbs by a factor of at least `k^(Λ+1)` in `M` steps and the lower `Λ` digits of the number reached
kill all states that are not good, then `y` is a good point. -/
lemma goodPt_of_ascent {σ : Type*} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    {y M Λ : ℕ} (hM : 1 ≤ M) (hy : 3 * 2 ^ M ≤ y) (hgrow : k ^ (Λ + 1) * y ≤ T^[M] y)
    (hK : KillAll k A (lw k Λ (T^[M] y))) : GoodPt k A y := by
  have hchain : R (T^[M] y) y := by
    refine rel_iter_chain htrans hdesc y M (fun i hi => ?_) M hM le_rfl
    have h1 := le_two_pow_T_iter i y
    have h2 : 2 ^ i ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hi.le
    by_contra hc
    push Not at hc
    have : 2 ^ i * T^[i] y ≤ 2 ^ M * 2 := Nat.mul_le_mul h2 hc
    have := Nat.one_le_two_pow (n := M)
    omega
  set Y := T^[M] y with hY
  have hy0 : y ≠ 0 := by have := Nat.one_le_two_pow (n := M); omega
  have hlen := len_add_le hk hy0 hgrow
  obtain ⟨hw, hω, hωlen, ⟨hne, hlast⟩, hYeq⟩ := decomp hk (y := Y) (x := y) hy0 (by omega)
  set H := (Nat.digits k Y).length - (Nat.digits k y).length with hH
  set w := (Nat.digits k Y).take H with hwdef
  set ωL := (Nat.digits k Y).drop H with hωdef
  have hR : R (Nat.ofDigits k (w ++ ωL)) y := by rw [← hYeq]; exact hchain
  have hacc := (rel_iff_acc hk hA hω hωlen hne hlast hw).mp hR
  refine ⟨ωL, hω, hωlen, ⟨hne, hlast⟩, ?_⟩
  by_contra hng
  have hkill := hK _ hng
  have hΛH : Λ ≤ H := by omega
  have hwsplit : w = lw k Λ Y ++ w.drop Λ := by
    have e1 : w.take Λ = lw k Λ Y := by
      rw [hwdef, List.take_take, min_eq_left hΛH]
      exact take_digits_eq_lw hk (by omega)
    rw [← e1, List.take_append_drop]
  have := hkill (w.drop Λ) (hw.drop Λ)
  rw [← hwsplit] at this
  exact this hacc


/-! ### Congruences of orbits, lower digits that kill many classes at once (`mak`), and super-blocks of cycles -/

lemma T_iter_congr {M Q y y' : ℕ} (h : y ≡ y' [MOD 2 ^ M * Q]) :
    T^[M] y ≡ T^[M] y' [MOD Q] := by
  wlog hle : y ≤ y' generalizing y y'
  · exact (this h.symm (by omega)).symm
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp h
  obtain ⟨e, he⟩ := T_iter_add M y
  have hy' : y' = y + 2 ^ M * (Q * q) := by rw [← mul_assoc, ← hq]; omega
  rw [hy', he]
  have h0 : 3 ^ e * (Q * q) ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.mpr ⟨3 ^ e * q, by ring⟩
  simpa using (Nat.ModEq.add_left (T^[M] y) h0).symm

lemma ofDigits_append_lt {k : ℕ} (_hk : 2 ≤ k) {w z : List ℕ} :
    Nat.ofDigits k (w ++ z) % k ^ w.length = Nat.ofDigits k w % k ^ w.length := by
  rw [Nat.ofDigits_append, Nat.add_mul_mod_self_left]

/-- `mak`: for odd bases, in each of finitely many classes, the lower digits of the image under `T^M` kill all states that are not good. -/
lemma mak {σ : Type*} [Fintype σ] {k : ℕ} {A : DFA (Option ℕ × Option ℕ) σ} (hk : 2 ≤ k)
    (hk2 : Nat.Coprime 2 k) (hk3 : Nat.Coprime 3 k) {W : ℕ}
    (hW : ∀ w, Dig k w → ∃ z, Dig k z ∧ z.length = W ∧ KillAll k A (w ++ z))
    (M m0 A0 : ℕ) (ρ : ℕ → ℕ) :
    ∀ j, ∃ Y, Y ≡ A0 [MOD k ^ m0] ∧ ∀ s, s < j → ∀ y, y ≡ ρ s [MOD 2 ^ M] →
      y ≡ Y [MOD k ^ (m0 + j * W)] → KillAll k A (lw k (m0 + j * W) (T^[M] y)) := by
  intro j
  induction j with
  | zero => exact ⟨A0, rfl, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | succ j ih =>
    obtain ⟨Y, hYA, hY⟩ := ih
    set Λj := m0 + j * W with hΛj
    have hcop : Nat.Coprime (2 ^ M) (k ^ Λj) := Nat.Coprime.pow M Λj hk2
    obtain ⟨y0, hy0a, hy0b⟩ := Nat.chineseRemainder hcop (ρ j) Y
    set t := T^[M] y0 with ht
    obtain ⟨zk, hzkd, hzkl, hK⟩ := hW (lw k Λj t) (lw_dig (by omega) _ _)
    set τ := Nat.ofDigits k (lw k Λj t ++ zk) with hτ
    have hτt : τ ≡ t [MOD k ^ Λj] := by
      unfold Nat.ModEq
      have := ofDigits_append_lt hk (w := lw k Λj t) (z := zk)
      rw [lw_length] at this
      rw [hτ, this, ofDigits_lw hk, Nat.mod_mod]
    obtain ⟨e, he⟩ := T_iter_add M y0
    obtain ⟨E, hE⟩ := lift (u := 3 ^ e) (m := Λj) (Λ := Λj + W) (t1 := t) (τ := τ) hk
      (Nat.Coprime.pow_left e hk3) (by omega) hτt.symm
    set y1 := y0 + 2 ^ M * (k ^ Λj * E) with hy1
    have hTy1 : T^[M] y1 = t + 3 ^ e * k ^ Λj * E := by rw [hy1, he, ht]; ring
    have hy1y0 : y1 ≡ y0 [MOD k ^ Λj] := by
      have : 2 ^ M * (k ^ Λj * E) ≡ 0 [MOD k ^ Λj] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ M * E, by ring⟩
      have h := Nat.ModEq.add_left y0 this
      rw [add_zero] at h
      exact h
    have hy1y02 : y1 ≡ y0 [MOD 2 ^ M] := by
      have : 2 ^ M * (k ^ Λj * E) ≡ 0 [MOD 2 ^ M] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨k ^ Λj * E, rfl⟩
      have h := Nat.ModEq.add_left y0 this
      rw [add_zero] at h
      exact h
    have hm0 : k ^ m0 ∣ k ^ Λj := pow_dvd_pow k (by omega)
    refine ⟨y1, ?_, ?_⟩
    · exact ((hy1y0.trans hy0b).of_dvd hm0).trans hYA
    intro s hs y hys hyY
    have hΛ' : m0 + (j + 1) * W = Λj + W := by rw [hΛj]; ring
    rw [hΛ'] at hyY ⊢
    have hdvd : k ^ Λj ∣ k ^ (Λj + W) := pow_dvd_pow k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
    · have hyY' : y ≡ Y [MOD k ^ Λj] := ((hyY.of_dvd hdvd).trans hy1y0).trans hy0b
      have := hY s hs y hys hyY'
      rw [lw_add]
      exact KillAll_mono this (lw_dig (by omega) _ _)
    · have h2 : y ≡ y1 [MOD 2 ^ M] := hys.trans (hy0a.symm.trans hy1y02.symm)
      have hboth : y ≡ y1 [MOD 2 ^ M * k ^ (Λj + W)] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow M (Λj + W) hk2)).mp ⟨h2, hyY⟩
      have hT : T^[M] y ≡ τ [MOD k ^ (Λj + W)] := by
        have := T_iter_congr hboth
        rw [hTy1] at this
        exact this.trans hE
      rw [lw_congr hk hT]
      have hlen : (lw k Λj t ++ zk).length = Λj + W := by simp [lw_length, hzkl]
      rw [← hlen, hτ, lw_ofDigits hk ((lw_dig (by omega) _ _).append hzkd)]
      exact hK

/-- In a class closed under concatenation, the word obtained by repeating the same word `n` times. -/
lemma rep_word {k Q : ℕ} {Lp : List ℕ → Prop} (hLp0 : Lp [])
    (hLpA : ∀ β β', Lp β → Lp β' → Lp (β ++ β')) {γ : List ℕ} (hγ : Lp γ)
    (hkγ : k ^ γ.length ≡ 1 [MOD Q]) :
    ∀ n, Lp (List.replicate n γ).flatten ∧ k ^ (List.replicate n γ).flatten.length ≡ 1 [MOD Q] ∧
      Nat.ofDigits k (List.replicate n γ).flatten ≡ n * Nat.ofDigits k γ [MOD Q] := by
  intro n
  induction n with
  | zero => exact ⟨hLp0, by simp [Nat.ModEq.refl], by simp [Nat.ModEq.refl]⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.replicate_succ, List.flatten_cons]
    refine ⟨hLpA _ _ hγ h1, ?_, ?_⟩
    · rw [List.length_append, pow_add]
      simpa using Nat.ModEq.mul hkγ h2
    · rw [Nat.ofDigits_append]
      have := Nat.ModEq.add_left (Nat.ofDigits k γ) (Nat.ModEq.mul hkγ h3)
      have e : (n + 1) * Nat.ofDigits k γ = Nat.ofDigits k γ + 1 * (n * Nat.ofDigits k γ) := by
        ring
      rw [e]; exact this

/-- Super-blocks: if `k^φ ≡ 1 (mod Q)`, the class of cycles has a word with value `c δ` and `k^length ≡ 1` (`δ = β₂ - β₁`). -/
lemma super_word {k Q : ℕ} (hQ : 1 ≤ Q) {Lp : List ℕ → Prop} (hLp0 : Lp [])
    (hLpA : ∀ β β', Lp β → Lp β' → Lp (β ++ β')) {β₁ β₂ : List ℕ} (h₁ : Lp β₁) (h₂ : Lp β₂)
    (hl : β₁.length = β₂.length) (hlt : Nat.ofDigits k β₁ < Nat.ofDigits k β₂) {φ : ℕ}
    (hφ : 1 ≤ φ) (hkφ : k ^ φ ≡ 1 [MOD Q]) (c : ℕ) :
    ∃ β, Lp β ∧ k ^ β.length ≡ 1 [MOD Q] ∧
      Nat.ofDigits k β ≡ c * (Nat.ofDigits k β₂ - Nat.ofDigits k β₁) [MOD Q] := by
  set ρ := (List.replicate (φ - 1) β₁).flatten with hρ
  have hρL : Lp ρ := (rep_word (k := k) (Q := 1) hLp0 hLpA h₁ (Nat.modEq_one) (φ - 1)).1
  set γ₁ := β₁ ++ ρ with hγ₁
  set γ₂ := β₂ ++ ρ with hγ₂
  have hlen₁ : γ₁.length = φ * β₁.length := by
    rw [hγ₁, hρ, List.length_append]; simp
    have : φ = (φ - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  have hlen₂ : γ₂.length = φ * β₁.length := by rw [hγ₂, List.length_append, ← hl]; rw [← hlen₁, hγ₁, List.length_append]
  have hk₁ : k ^ γ₁.length ≡ 1 [MOD Q] := by
    rw [hlen₁, pow_mul]; simpa using Nat.ModEq.pow β₁.length hkφ
  have hk₂ : k ^ γ₂.length ≡ 1 [MOD Q] := by
    rw [hlen₂, pow_mul]; simpa using Nat.ModEq.pow β₁.length hkφ
  have hv : Nat.ofDigits k γ₂ = Nat.ofDigits k γ₁ + (Nat.ofDigits k β₂ - Nat.ofDigits k β₁) := by
    rw [hγ₁, hγ₂, Nat.ofDigits_append, Nat.ofDigits_append, hl]; omega
  obtain ⟨a1, a2, a3⟩ := rep_word hLp0 hLpA (hLpA _ _ h₂ hρL) hk₂ c
  obtain ⟨b1, b2, b3⟩ := rep_word hLp0 hLpA (hLpA _ _ h₁ hρL) hk₁ (c * (Q - 1))
  refine ⟨(List.replicate c γ₂).flatten ++ (List.replicate (c * (Q - 1)) γ₁).flatten,
    hLpA _ _ a1 b1, ?_, ?_⟩
  · rw [List.length_append, pow_add]
    have := Nat.ModEq.mul a2 b2
    rw [one_mul] at this
    exact this
  · rw [Nat.ofDigits_append]
    have := Nat.ModEq.add a3 (Nat.ModEq.mul a2 b3)
    refine this.trans ?_
    rw [hv, one_mul]
    have e : c * (Nat.ofDigits k γ₁ + (Nat.ofDigits k β₂ - Nat.ofDigits k β₁)) +
        c * (Q - 1) * Nat.ofDigits k γ₁ =
        c * (Nat.ofDigits k β₂ - Nat.ofDigits k β₁) + Q * (c * Nat.ofDigits k γ₁) := by
      have : Q = (Q - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    rw [e]
    have h0 : Q * (c * Nat.ofDigits k γ₁) ≡ 0 [MOD Q] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa using Nat.ModEq.add_left (c * (Nat.ofDigits k β₂ - Nat.ofDigits k β₁)) h0

lemma fam_val (k : ℕ) (L₁ L₂ β : List ℕ) (top : ℕ) :
    Nat.ofDigits k (L₁ ++ L₂ ++ β) + k ^ (L₁ ++ L₂ ++ β).length * top =
      Nat.ofDigits k L₁ + k ^ L₁.length *
        (Nat.ofDigits k L₂ + k ^ L₂.length * (Nat.ofDigits k β + k ^ β.length * top)) := by
  simp only [Nat.ofDigits_append, List.length_append, pow_add]
  ring

lemma grow_of {J M Λ k y t : ℕ} (hJ : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J)
    (h : 3 ^ J * y ≤ 2 ^ M * (t + 1)) (hy : 1 ≤ y) : k ^ (Λ + 1) * y ≤ t := by
  have h1 : 2 ^ M * ((k ^ (Λ + 1) + 1) * y) ≤ 2 ^ M * (t + 1) := by
    calc 2 ^ M * ((k ^ (Λ + 1) + 1) * y) = (2 ^ M * (k ^ (Λ + 1) + 1)) * y := by ring
      _ ≤ 3 ^ J * y := Nat.mul_le_mul_right _ hJ.le
      _ ≤ _ := h
  have h2 := Nat.le_of_mul_le_mul_left h1 (by positivity)
  rw [add_mul, one_mul] at h2
  omega

lemma big_of {k n M y : ℕ} (hk : 2 ≤ k) (hn : M + 2 ≤ n) (hy : k ^ n ≤ y) : 3 * 2 ^ M ≤ y := by
  have h1 : 2 ^ n ≤ k ^ n := Nat.pow_le_pow_left hk n
  have h2 : 2 ^ (M + 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h3 : 2 ^ (M + 2) = 4 * 2 ^ M := by ring
  omega

lemma low_ofDigits {k : ℕ} (hk : 2 ≤ k) {w0 : List ℕ} (hw0 : Dig k w0) (Y m R : ℕ)
    (hY : Y ≡ Nat.ofDigits k w0 [MOD k ^ w0.length]) :
    Nat.ofDigits k (w0 ++ (lw k m (Y / k ^ w0.length) ++ List.replicate R 0)) =
      Y % k ^ (w0.length + m) := by
  have hA : Nat.ofDigits k w0 < k ^ w0.length := Nat.ofDigits_lt_base_pow_length (by omega) hw0
  rw [Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, mul_zero, add_zero,
    ofDigits_lw hk, pow_add, Nat.mod_mul]
  congr 1
  unfold Nat.ModEq at hY
  rw [hY, Nat.mod_eq_of_lt hA]

lemma exists_J (K : ℕ) : ∃ J, 2 ≤ J ∧ K * 2 ^ J < 3 ^ J := by
  obtain ⟨J, hJ2, hJ⟩ := exists_three_pow_gt K
  exact ⟨J, hJ2, by omega⟩


/-! ### The last step: the family contains a good point (bases not divisible by 3) -/

/-- Odd bases (not divisible by 3). -/
lemma final_odd {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (hodd : k % 2 = 1)
    (hk3 : Nat.Coprime 3 k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    {P : ℕ → Prop} (hP : Fam k P) : ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨w0, c, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hfam⟩ := hP
  have hk2 : Nat.Coprime 2 k := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  set δ := Nat.ofDigits k β₂ - Nat.ofDigits k β₁ with hδdef
  have hδ0 : δ ≠ 0 := by omega
  obtain ⟨ν, δ', hδ'odd, hδ⟩ := Nat.exists_eq_two_pow_mul_odd hδ0
  obtain ⟨W, hW⟩ := kill_uniform (k := k) (A := A) (by omega)
  set Λ := m0 + 2 ^ ν * W with hΛ
  obtain ⟨J, hJ2, hJ⟩ := exists_J (2 ^ ν * (k ^ (Λ + 1) + 1))
  have hasc : ∀ s, ∃ ρ, ρ < 2 ^ (ν + J) ∧ ρ % 2 ^ ν = s % 2 ^ ν ∧
      ∀ y, y % 2 ^ (ν + J) = ρ → 3 ^ J * y ≤ 2 ^ (ν + J) * (T^[ν + J] y + 1) := by
    intro s
    obtain ⟨ρ, h1, h2, h3⟩ := ascent_class ν J 0 (s % 2 ^ ν) (Nat.mod_lt _ (by positivity))
    simp only [add_zero] at h1 h3
    exact ⟨ρ, h1, by simpa using h2, fun y hy => (h3 y hy).1⟩
  choose ρ hρlt hρmod hρ using hasc
  set M := ν + J with hM
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) = 2 ^ ν * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [hM, pow_add]; ring
      _ < 3 ^ J := hJ
  obtain ⟨Y, hYA, hYK⟩ := mak hk hk2 hk3 hW M m0 A0 ρ (2 ^ ν)
  set z := lw k (2 ^ ν * W) (Y / k ^ m0) ++ List.replicate (M + 2) 0 with hz
  have hzd : Dig k z := (lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _)
  have hL1 : Nat.ofDigits k (w0 ++ z) = Y % k ^ Λ := low_ofDigits hk hw0 Y (2 ^ ν * W) (M + 2) hYA
  have hL1len : (w0 ++ z).length = Λ + (M + 2) := by
    simp only [hz, List.length_append, lw_length, List.length_replicate, hΛ, hm0]; ring
  set φ := Nat.totient (2 ^ M) with hφ
  have hφpos : 1 ≤ φ := Nat.totient_pos.mpr (by positivity)
  have hkφ : k ^ φ ≡ 1 [MOD 2 ^ M] := Nat.ModEq.pow_totient (Nat.Coprime.pow_left M hk2).symm
  set L1 := w0 ++ z with hL1def
  set L2 := c z with hL2def
  set C := Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length * top) with hC
  set u := k ^ L1.length * k ^ L2.length * δ' with hu
  have hu2 : Nat.Coprime u 2 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hk2.symm)
      (Nat.Coprime.pow_left _ hk2.symm)) (Nat.coprime_two_right.mpr hδ'odd)
  set s0 := C % 2 ^ ν with hs0
  have hCρ : C ≡ ρ s0 [MOD 2 ^ ν] := by
    unfold Nat.ModEq; rw [hρmod, hs0, Nat.mod_mod]
  obtain ⟨E, hE⟩ := lift (k := 2) (u := u) (m := ν) (Λ := M) (t1 := C) (τ := ρ s0) le_rfl hu2
    (by omega) hCρ
  obtain ⟨β, hβ, hβlen, hβval⟩ :=
    super_word (Q := 2 ^ M) (Nat.one_le_two_pow) hLp0 hLpA h₁ h₂ hl hlt hφpos hkφ E
  have hPy := hfam z hzd β hβ
  have hyval := fam_val k L1 L2 β top
  set y := Nat.ofDigits k (L1 ++ L2 ++ β) + k ^ (L1 ++ L2 ++ β).length * top with hy
  have hy2 : y ≡ ρ s0 [MOD 2 ^ M] := by
    rw [hyval]
    have e1 : Nat.ofDigits k β + k ^ β.length * top ≡ E * δ + 1 * top [MOD 2 ^ M] :=
      Nat.ModEq.add hβval (Nat.ModEq.mul_right _ hβlen)
    have e2 := Nat.ModEq.add_left (Nat.ofDigits k L1) (Nat.ModEq.mul_left (k ^ L1.length)
      (Nat.ModEq.add_left (Nat.ofDigits k L2) (Nat.ModEq.mul_left (k ^ L2.length) e1)))
    have e3 : Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length *
        (E * δ + 1 * top)) = C + u * 2 ^ ν * E := by
      rw [hC, hu, hδ]; ring
    rw [e3] at e2
    exact e2.trans hE
  have hyK : y ≡ Y [MOD k ^ Λ] := by
    rw [hyval]
    unfold Nat.ModEq
    have e : k ^ L1.length = k ^ Λ * k ^ (M + 2) := by rw [hL1len, pow_add]
    rw [e, mul_assoc, Nat.add_mul_mod_self_left, hL1, Nat.mod_mod]
  have hyρ : y % 2 ^ M = ρ s0 := by
    have := hy2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt (hρlt s0)]
  have hs0lt : s0 < 2 ^ ν := Nat.mod_lt _ (by positivity)
  have hK := hYK s0 hs0lt y (by unfold Nat.ModEq; rw [hyρ, Nat.mod_eq_of_lt (hρlt s0)]) hyK
  have hylow : k ^ L1.length ≤ y := by
    have h1 : k ^ L1.length ≤ k ^ (L1 ++ L2 ++ β).length :=
      Nat.pow_le_pow_right (by omega) (by simp only [List.length_append]; omega)
    have h2 : k ^ (L1 ++ L2 ++ β).length ≤ k ^ (L1 ++ L2 ++ β).length * top :=
      Nat.le_mul_of_pos_right _ htop
    rw [hy]; omega
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hylow
  have hgrow := grow_of hJ' (hρ s0 y hyρ) hy1
  have hbig : 3 * 2 ^ M ≤ y := big_of hk (by rw [hL1len]; omega) hylow
  exact ⟨y, hPy, goodPt_of_ascent hk hA htrans hdesc (by omega) hbig hgrow hK⟩

/-- Even bases (not divisible by 3). -/
lemma final_even {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0)
    (hk3 : Nat.Coprime 3 k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    {P : ℕ → Prop} (hP : Fam k P) : ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨w0, c, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hfam⟩ := hP
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  obtain ⟨a, o, hoodd, hko⟩ := Nat.exists_eq_two_pow_mul_odd (pow_ne_zero m0 (by omega : k ≠ 0))
  obtain ⟨W, hW⟩ := kill_uniform (k := k) (A := A) (by omega)
  set Λ := m0 + W with hΛ
  obtain ⟨J, hJ2, hJ⟩ := exists_J (2 ^ a * (k ^ (Λ + 1) + 1))
  obtain ⟨ρ, hρlt, hρmod, hρ⟩ := ascent_class a J 0 (A0 % 2 ^ a) (Nat.mod_lt _ (by positivity))
  simp only [add_zero] at hρlt hρ
  set M := a + J with hM
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) = 2 ^ a * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [hM, pow_add]; ring
      _ < 3 ^ J := hJ
  have ho2 : Nat.Coprime 2 o := Nat.coprime_two_left.mpr hoodd
  obtain ⟨ys, hys1, hys2⟩ := Nat.chineseRemainder (Nat.Coprime.pow_left M ho2) ρ A0
  have hysA : ys ≡ A0 [MOD k ^ m0] := by
    rw [hko]
    have h1 : ys ≡ A0 [MOD 2 ^ a] := (hys1.of_dvd (pow_dvd_pow 2 (by omega))).trans hρmod
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left a ho2)).mp ⟨h1, hys2⟩
  set t1 := T^[M] ys with ht1
  obtain ⟨zk, hzkd, hzkl, hK⟩ := hW (lw k m0 t1) (lw_dig (by omega) _ _)
  set τ := Nat.ofDigits k (lw k m0 t1 ++ zk) with hτ
  have hτt : τ ≡ t1 [MOD k ^ m0] := by
    unfold Nat.ModEq
    have := ofDigits_append_lt hk (w := lw k m0 t1) (z := zk)
    rw [lw_length] at this
    rw [hτ, this, ofDigits_lw hk, Nat.mod_mod]
  obtain ⟨e, he⟩ := T_iter_add M ys
  obtain ⟨E, hE⟩ := lift (u := 3 ^ e) (m := m0) (Λ := Λ) (t1 := t1) (τ := τ) hk
    (Nat.Coprime.pow_left e hk3) (by omega) hτt.symm
  set yr := ys + 2 ^ M * (k ^ m0 * E) with hyr
  have hTyr : T^[M] yr = t1 + 3 ^ e * k ^ m0 * E := by rw [hyr, he, ht1]; ring
  have hyrA : yr ≡ A0 [MOD k ^ m0] := by
    have : 2 ^ M * (k ^ m0 * E) ≡ 0 [MOD k ^ m0] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ M * E, by ring⟩
    have h := Nat.ModEq.add_left ys this
    rw [add_zero] at h
    exact h.trans hysA
  have hyr2 : yr ≡ ρ [MOD 2 ^ M] := by
    have : 2 ^ M * (k ^ m0 * E) ≡ 0 [MOD 2 ^ M] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨k ^ m0 * E, rfl⟩
    have h := Nat.ModEq.add_left ys this
    rw [add_zero] at h
    exact h.trans hys1
  set L := M + Λ + 2 with hL
  set z := lw k L (yr / k ^ m0) ++ List.replicate 0 0 with hz
  have hzd : Dig k z := (lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _)
  have hL1 : Nat.ofDigits k (w0 ++ z) = yr % k ^ (m0 + L) := low_ofDigits hk hw0 yr L 0 hyrA
  have hL1len : (w0 ++ z).length = m0 + L := by
    simp only [hz, List.length_append, lw_length, List.length_replicate, hm0]; ring
  have hPy := hfam z hzd [] hLp0
  set L1 := w0 ++ z with hL1def
  set L2 := c z with hL2def
  have hyval := fam_val k L1 L2 [] top
  set y := Nat.ofDigits k (L1 ++ L2 ++ []) + k ^ (L1 ++ L2 ++ []).length * top with hy
  have hyyr : y ≡ yr [MOD k ^ (m0 + L)] := by
    rw [hyval]
    unfold Nat.ModEq
    rw [hL1len, Nat.add_mul_mod_self_left, hL1, Nat.mod_mod]
  have hdvd : 2 ^ M * k ^ Λ ∣ k ^ (m0 + L) := by
    have h2M : 2 ^ M ∣ k ^ M := pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero heven) M
    have e : k ^ (m0 + L) = k ^ M * k ^ Λ * k ^ (m0 + 2) := by
      rw [show m0 + L = M + Λ + (m0 + 2) by omega, pow_add, pow_add]
    rw [e]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul_right h2M _) _
  have hyyr' : y ≡ yr [MOD 2 ^ M * k ^ Λ] := hyyr.of_dvd hdvd
  have hyρ : y % 2 ^ M = ρ := by
    have := (hyyr'.of_dvd (dvd_mul_right _ _)).trans hyr2
    unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hρlt]
  have hT : T^[M] y ≡ τ [MOD k ^ Λ] := by
    have := T_iter_congr hyyr'
    rw [hTyr] at this
    exact this.trans hE
  have hKy : KillAll k A (lw k Λ (T^[M] y)) := by
    rw [lw_congr hk hT]
    have hlen : (lw k m0 t1 ++ zk).length = Λ := by simp [lw_length, hzkl, hΛ]
    rw [← hlen, hτ, lw_ofDigits hk ((lw_dig (by omega) _ _).append hzkd)]
    exact hK
  have hylow : k ^ L1.length ≤ y := by
    have h1 : k ^ L1.length ≤ k ^ (L1 ++ L2 ++ []).length :=
      Nat.pow_le_pow_right (by omega) (by simp only [List.length_append]; omega)
    have h2 : k ^ (L1 ++ L2 ++ []).length ≤ k ^ (L1 ++ L2 ++ []).length * top :=
      Nat.le_mul_of_pos_right _ htop
    rw [hy]; omega
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hylow
  have hgrow := grow_of hJ' (hρ y hyρ).1 hy1
  have hbig : 3 * 2 ^ M ≤ y := big_of hk (by rw [hL1len]; omega) hylow
  exact ⟨y, hPy, goodPt_of_ascent hk hA htrans hdesc (by omega) hbig hgrow hKy⟩

/-! ### Main theorem (bases not divisible by 3) -/

theorem prop_top_of_not_dvd {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (hk3 : k % 3 ≠ 0)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n := by
  intro hdesc
  have hk3' : Nat.Coprime 3 k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
  have final : ∀ P, Fam k P → ∃ y, P y ∧ GoodPt k A y := fun P hP => by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact final_even hk h hk3' hA htrans hdesc hP
    · exact final_odd hk h hk3' hA htrans hdesc hP
  obtain ⟨y0, -, hy0⟩ := final _ (fam_univ hk)
  obtain ⟨x, hx, hmin⟩ := hwf.has_min {x | GoodPt k A x} ⟨y0, hy0⟩
  obtain ⟨y, hyx, hy⟩ := final _ (fam_of_goodPt hk hA hx)
  exact hmin y hy hyx


/-! ### Number-theoretic parts for bases divisible by 3 -/

/-- General lifting: if `b = a q` (`q ≥ 1`), `u` is coprime to `q`, and `t1 ≡ τ (mod a)`, then `t1 + u a E ≡ τ (mod a q)`. -/
lemma gen_lift {a q u t1 τ : ℕ} (hq : 1 ≤ q) (hu : Nat.Coprime u q)
    (h : t1 ≡ τ [MOD a]) : ∃ E, t1 + u * a * E ≡ τ [MOD a * q] := by
  have hle : t1 ≤ τ + a * q * t1 := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      have : t1 = τ := by simpa [Nat.ModEq] using h
      omega
    · have : t1 ≤ a * q * t1 := Nat.le_mul_of_pos_left _ (Nat.mul_pos h0 (by omega))
      omega
  have hcong : t1 ≡ τ + a * q * t1 [MOD a] := by
    have h0 : a * q * t1 ≡ 0 [MOD a] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right a q) t1)
    have := Nat.ModEq.add_left τ h0
    rw [add_zero] at this
    exact h.trans this.symm
  obtain ⟨δ', hδ'⟩ := (Nat.modEq_iff_dvd' hle).mp hcong
  have hsum : t1 + a * δ' = τ + a * q * t1 := by omega
  have hfin : t1 + a * δ' ≡ τ [MOD a * q] := by
    rw [hsum]
    have : a * q * t1 ≡ 0 [MOD a * q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have := Nat.ModEq.add_left τ this
    simpa using this
  rcases Nat.lt_or_ge 1 q with hq1 | hq1
  · obtain ⟨u', hu'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hq1
    refine ⟨u' * δ', ?_⟩
    have huu : u * u' ≡ 1 [MOD q] := by
      unfold Nat.ModEq; rw [hu'.2, Nat.mod_eq_of_lt hq1]
    have h2 : a * (u * u' * δ') ≡ a * (1 * δ') [MOD a * q] :=
      Nat.ModEq.mul_left' a (Nat.ModEq.mul_right δ' huu)
    rw [one_mul] at h2
    have h3 : t1 + u * a * (u' * δ') = t1 + a * (u * u' * δ') := by ring
    rw [h3]
    exact (Nat.ModEq.add_left t1 h2).trans hfin
  · have hq' : q = 1 := by omega
    subst hq'
    exact ⟨0, by simpa using h⟩

/-- LTE: `v₃(4^n - 1) = 1 + v₃(n)` (`n ≥ 1`). -/
lemma v3_four_pow (n : ℕ) (hn : n ≠ 0) : padicValNat 3 (4 ^ n - 1) = 1 + padicValNat 3 n := by
  have h := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1) (by decide) (by norm_num)
    (by norm_num) (by norm_num) hn
  rw [one_pow] at h
  rw [h]
  norm_num [padicValNat.self]

/-- Covering by powers modulo `3^N`: if `g = 4^n0` and `c = v₃(n0)`, then for every `u` with `u ≡ 1 (mod 3^(c+1))`
there is `i < 3^N` with `g^i ≡ u (mod 3^N)`. -/
lemma pow_surj3 (n0 N : ℕ) (hn0 : n0 ≠ 0) (hN : padicValNat 3 n0 + 1 ≤ N) (u : ℕ)
    (hu : u % 3 ^ (padicValNat 3 n0 + 1) = 1) :
    ∃ i, i < 3 ^ N ∧ (4 ^ n0) ^ i ≡ u [MOD 3 ^ N] := by
  classical
  set c := padicValNat 3 n0 with hc
  set g := 4 ^ n0 with hg
  set K := N - (c + 1) with hK
  have hNK : 3 ^ N = 3 ^ (c + 1) * 3 ^ K := by rw [← pow_add]; congr 1; omega
  have hg1 : 1 < g := Nat.one_lt_pow hn0 (by norm_num)
  have hval : ∀ n, n ≠ 0 → padicValNat 3 (g ^ n - 1) = c + 1 + padicValNat 3 n := by
    intro n hn
    rw [hg, ← pow_mul, v3_four_pow _ (Nat.mul_ne_zero hn0 hn), padicValNat.mul hn0 hn]
    ring
  have hgc : g ≡ 1 [MOD 3 ^ (c + 1)] := by
    have h1 := hval 1 one_ne_zero
    rw [pow_one, padicValNat_one_right, add_zero] at h1
    have hd : 3 ^ (c + 1) ∣ g - 1 :=
      (padicValNat_dvd_iff_le (p := 3) (by omega)).mpr (by rw [h1])
    exact ((Nat.modEq_iff_dvd' hg1.le).mpr hd).symm
  have hg3 : Nat.Coprime 3 g := by
    rw [hg, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h
    have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h)
    omega
  -- the image
  let f : ℕ → ℕ := fun i => g ^ i % 3 ^ N
  let S : Finset ℕ := (Finset.range (3 ^ K)).image (fun j => 1 + 3 ^ (c + 1) * j)
  have hmem : ∀ x, x < 3 ^ N → x % 3 ^ (c + 1) = 1 → x ∈ S := by
    intro x hx hx1
    refine Finset.mem_image.mpr ⟨x / 3 ^ (c + 1), Finset.mem_range.mpr ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hNK]; exact hx
    · have := Nat.mod_add_div x (3 ^ (c + 1)); omega
  have hc1 : 1 < 3 ^ (c + 1) := Nat.one_lt_pow (by omega) (by norm_num)
  have hdvdN : 3 ^ (c + 1) ∣ 3 ^ N := pow_dvd_pow 3 (by omega)
  have hsub : (Finset.range (3 ^ K)).image f ⊆ S := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    refine hmem _ (Nat.mod_lt _ (by positivity)) ?_
    show g ^ i % 3 ^ N % 3 ^ (c + 1) = 1
    rw [Nat.mod_mod_of_dvd _ hdvdN]
    have := Nat.ModEq.pow i hgc
    rw [one_pow] at this
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt hc1]
  have key : ∀ i j, j < 3 ^ K → f i = f j → i < j → False := by
    intro i j hj hij hlt
    have hgij : g ^ i * g ^ (j - i) = g ^ j := by rw [← pow_add]; congr 1; omega
    have hmodij : g ^ i * g ^ (j - i) ≡ g ^ i * 1 [MOD 3 ^ N] := by
      rw [mul_one, hgij]; exact hij.symm
    have hcop : Nat.gcd (3 ^ N) (g ^ i) = 1 :=
      Nat.Coprime.pow N i hg3
    have h1 := Nat.ModEq.cancel_left_of_coprime hcop hmodij
    have hpos : 1 ≤ g ^ (j - i) := Nat.one_le_pow _ _ (by omega)
    have hd : 3 ^ N ∣ g ^ (j - i) - 1 := (Nat.modEq_iff_dvd' hpos).mp h1.symm
    have hne0 : g ^ (j - i) - 1 ≠ 0 := by
      have : 1 < g ^ (j - i) := Nat.one_lt_pow (by omega) hg1
      omega
    have hle := (padicValNat_dvd_iff_le (p := 3) hne0).mp hd
    rw [hval _ (by omega)] at hle
    have hv : 3 ^ padicValNat 3 (j - i) ≤ j - i :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hvK : padicValNat 3 (j - i) < K := by
      by_contra hc'
      push Not at hc'
      have : 3 ^ K ≤ 3 ^ padicValNat 3 (j - i) := Nat.pow_le_pow_right (by norm_num) hc'
      omega
    omega
  have hinj : Set.InjOn f (Finset.range (3 ^ K) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i j hj hij hlt
    · exact key j i hi hij.symm hlt
  have hcard : S.card ≤ ((Finset.range (3 ^ K)).image f).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact (Finset.card_image_le).trans (by rw [Finset.card_range])
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu' : u % 3 ^ N ∈ S := by
    refine hmem _ (Nat.mod_lt _ (by positivity)) ?_
    rw [Nat.mod_mod_of_dvd _ hdvdN, hu]
  rw [← heq] at hu'
  obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp hu'
  refine ⟨i, ?_, ?_⟩
  · have : 3 ^ K ≤ 3 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le (Finset.mem_range.mp hi) this
  · exact hfi

/-- Powers of 4 are 1 on the cofactor: if `o` is coprime to 2, then `4^(φ(o) o^Λ) ≡ 1 (mod o^Λ)`. -/
lemma four_pow_one_mod {o : ℕ} (ho : Nat.Coprime 2 o) (Λ : ℕ) :
    4 ^ (Nat.totient o * o ^ Λ) ≡ 1 [MOD o ^ Λ] := by
  have h1 : 2 ^ Nat.totient o ≡ 1 [MOD o] := Nat.ModEq.pow_totient ho
  have h1' : (o : ℤ) ∣ ((2 : ℤ) ^ Nat.totient o) - 1 := by
    have := (Nat.modEq_iff_dvd.mp h1.symm)
    push_cast at this
    exact this
  have h2 := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := o) h1' Λ
  rw [one_pow, ← pow_mul] at h2
  have h3 : 2 ^ (Nat.totient o * o ^ Λ) ≡ 1 [MOD o ^ (Λ + 1)] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd]
    push_cast
    exact h2
  have h4 := (h3.of_dvd (pow_dvd_pow o (Nat.le_succ Λ))).pow 2
  rw [one_pow, ← pow_mul, mul_comm, pow_mul] at h4
  norm_num at h4
  exact h4

/-- Classes of even steps: within the class `ρ0` of `N` steps, there is a class in which the next `d` steps are even. -/
lemma class_even (N d ρ0 : ℕ) : ∃ ρ, ρ < 2 ^ (N + d) ∧ ρ % 2 ^ N = ρ0 % 2 ^ N ∧
    ∀ y, y % 2 ^ (N + d) = ρ → T^[N] y = 2 ^ d * T^[N + d] y := by
  obtain ⟨e, he⟩ := T_iter_add N ρ0
  obtain ⟨E, hE⟩ := lift (k := 2) (u := 3 ^ e) (m := 0) (Λ := d) (t1 := T^[N] ρ0) (τ := 0)
    le_rfl (Nat.Coprime.pow_left e (by decide)) (Nat.zero_le _)
    (by rw [pow_zero]; exact Nat.modEq_one)
  rw [pow_zero, mul_one] at hE
  have hdvd : 2 ^ N ∣ 2 ^ (N + d) := pow_dvd_pow 2 (by omega)
  refine ⟨(ρ0 + 2 ^ N * E) % 2 ^ (N + d), Nat.mod_lt _ (by positivity), ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_left]
  intro y hy
  have hyc : y ≡ ρ0 + 2 ^ N * E [MOD 2 ^ N * 2 ^ d] := by
    rw [← pow_add]; unfold Nat.ModEq; rw [hy]
  have hT := T_iter_congr hyc
  rw [he] at hT
  have h0 : T^[N] y ≡ 0 [MOD 2 ^ d] := hT.trans hE
  obtain ⟨μ, hμ⟩ := Nat.modEq_zero_iff_dvd.mp h0
  rw [show N + d = d + N by ring, Function.iterate_add_apply, hμ, T_iter_two_pow_mul]

lemma exists_J' (K N : ℕ) : ∃ J, N ≤ J ∧ K * 2 ^ J < 3 ^ J := by
  obtain ⟨J0, -, hJ0⟩ := exists_J K
  refine ⟨J0 + N, by omega, ?_⟩
  have h1 : 2 ^ N ≤ 3 ^ N := Nat.pow_le_pow_left (by norm_num) N
  rw [pow_add, pow_add]
  calc K * (2 ^ J0 * 2 ^ N) = (K * 2 ^ J0) * 2 ^ N := by ring
    _ < 3 ^ J0 * 2 ^ N := Nat.mul_lt_mul_of_pos_right hJ0 (by positivity)
    _ ≤ 3 ^ J0 * 3 ^ N := Nat.mul_le_mul_left _ h1

lemma v3_n0 {o : ℕ} (ho : 1 ≤ o) (ho3 : Nat.Coprime 3 o) (Λ : ℕ) :
    padicValNat 3 (Nat.totient o * o ^ Λ) = padicValNat 3 (Nat.totient o) := by
  have ht : Nat.totient o ≠ 0 := by
    have := Nat.totient_pos.mpr (show 0 < o by omega); omega
  rw [padicValNat.mul ht (pow_ne_zero _ (by omega)), padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp ho3)]
  ring

/-- A power producing `-1` modulo `3^N`: if `τ ≡ -1 (mod 3^(v₃ n0 + 1))`, then `(4^n0)^i τ ≡ -1 (mod 3^N)`. -/
lemma exists_pow_neg_one (n0 N τ : ℕ) (hn0 : n0 ≠ 0) (hN : padicValNat 3 n0 + 1 ≤ N)
    (hτ : (τ + 1) % 3 ^ (padicValNat 3 n0 + 1) = 0) :
    ∃ i, i < 3 ^ N ∧ ((4 ^ n0) ^ i * τ + 1) % 3 ^ N = 0 := by
  set c := padicValNat 3 n0 with hc
  have h3τ : Nat.Coprime τ 3 := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h
    have h1 : 3 ∣ τ + 1 :=
      (pow_dvd_pow 3 (by omega : 1 ≤ c + 1)).trans (by simpa using Nat.dvd_of_mod_eq_zero hτ)
    omega
  have h3N : 1 ≤ 3 ^ N := Nat.one_le_pow _ _ (by norm_num)
  have hcong : τ ≡ 3 ^ N - 1 [MOD 3 ^ (c + 1)] := by
    apply Nat.ModEq.add_right_cancel' 1
    have e : 3 ^ N - 1 + 1 = 3 ^ N := by omega
    rw [e]
    unfold Nat.ModEq
    rw [hτ, Nat.mod_eq_zero_of_dvd (pow_dvd_pow 3 hN)]
  obtain ⟨E, hE⟩ := lift (k := 3) (u := τ) (m := c + 1) (Λ := N) (t1 := τ) (τ := 3 ^ N - 1)
    (by norm_num) h3τ hN hcong
  have hc1 : 1 < 3 ^ (c + 1) := Nat.one_lt_pow (by omega) (by norm_num)
  have hx : (1 + 3 ^ (c + 1) * E) % 3 ^ (c + 1) = 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
  obtain ⟨i, hi, hgi⟩ := pow_surj3 n0 N hn0 hN _ hx
  refine ⟨i, hi, ?_⟩
  have h1 := Nat.ModEq.mul_right τ hgi
  have e2 : (1 + 3 ^ (c + 1) * E) * τ = τ + τ * 3 ^ (c + 1) * E := by ring
  rw [e2] at h1
  have h2 := Nat.ModEq.add_right 1 (h1.trans hE)
  rw [show 3 ^ N - 1 + 1 = 3 ^ N by omega] at h2
  unfold Nat.ModEq at h2
  rw [h2, Nat.mod_self]

lemma neg_one_class {F r : ℕ} (h : r ≡ 3 ^ F - 1 [MOD 3 ^ F]) : (r + 1) % 3 ^ F = 0 := by
  have h3 : 1 ≤ 3 ^ F := Nat.one_le_pow _ _ (by norm_num)
  have := Nat.ModEq.add_right 1 h
  rw [show 3 ^ F - 1 + 1 = 3 ^ F by omega] at this
  unfold Nat.ModEq at this
  rw [this, Nat.mod_self]

lemma mod_zero_of_dvd_of {x m m' : ℕ} (hm : m' ∣ m) (h : x % m = 0) : x % m' = 0 :=
  Nat.mod_eq_zero_of_dvd ((hm).trans (Nat.dvd_of_mod_eq_zero h))

/-- Even bases divisible by 3: `k = 3^f 2^g o` (`f ≥ 1`, `o` coprime to 6). -/
lemma final3_even {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0)
    {f g o : ℕ} (hf : 1 ≤ f) (hkf : k = 3 ^ f * (2 ^ g * o)) (ho2 : Nat.Coprime 2 o)
    (ho3 : Nat.Coprime 3 o) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    {P : ℕ → Prop} (hP : Fam k P) : ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨w0, cz, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hfam⟩ := hP
  have ho1 : 1 ≤ o := by
    rcases Nat.eq_zero_or_pos o with h0 | h0
    · subst h0; simp at ho2
    · exact h0
  have hkpow : ∀ n, k ^ n = 3 ^ (f * n) * (2 ^ (g * n) * o ^ n) := by
    intro n; rw [hkf, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  set a := g * m0 with ha
  set oo := 3 ^ (f * m0) * o ^ m0 with hoo
  have hkoo : k ^ m0 = 2 ^ a * oo := by rw [hkpow, hoo, ha]; ring
  have hoo2 : Nat.Coprime 2 oo :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) (Nat.Coprime.pow_right _ ho2)
  obtain ⟨W, hW⟩ := kill_uniform (k := k) (A := A) (by omega)
  set c := padicValNat 3 (Nat.totient o) with hc0
  set Λ := m0 + (c + 1) + W with hΛ
  set N := f * Λ with hN
  set n0 := Nat.totient o * o ^ Λ with hn0
  have hn0ne : n0 ≠ 0 := Nat.mul_ne_zero (by have := Nat.totient_pos.mpr (show 0 < o by omega); omega)
    (pow_ne_zero _ (by omega))
  have hv3 : padicValNat 3 n0 = c := v3_n0 ho1 ho3 Λ
  have h4 : 4 ^ n0 ≡ 1 [MOD o ^ Λ] := four_pow_one_mod ho2 Λ
  set D := 2 * n0 * 3 ^ N with hD
  obtain ⟨J, hJN, hJ⟩ := exists_J' (2 ^ (a + D) * (k ^ (Λ + 1) + 1)) N
  -- the first class (a steps and J steps)
  obtain ⟨ρ0, hρ0lt, hρ0mod, hρ0⟩ := ascent_class a J 0 (A0 % 2 ^ a) (Nat.mod_lt _ (by positivity))
  simp only [add_zero, pow_zero, one_mul] at hρ0lt hρ0
  -- the point y0 that fixes the lower o part
  obtain ⟨y0, hy0a, hy0b⟩ := Nat.chineseRemainder (Nat.Coprime.pow_left (a + J) hoo2) ρ0 A0
  set t1 := T^[a + J] y0 with ht1
  set F := f * (m0 + (c + 1)) with hF
  obtain ⟨r, hr1, hr2⟩ := Nat.chineseRemainder
    (Nat.Coprime.pow m0 F (Nat.Coprime.symm ho3)) t1 (3 ^ F - 1)
  set w := lw k (m0 + (c + 1)) r with hw
  obtain ⟨zk, hzkd, hzkl, hK⟩ := hW w (lw_dig (by omega) _ _)
  set τ := Nat.ofDigits k (w ++ zk) with hτ
  have hτlen : (w ++ zk).length = Λ := by simp [hw, lw_length, hzkl, hΛ]
  have hτw : τ ≡ r [MOD k ^ (m0 + (c + 1))] := by
    unfold Nat.ModEq
    have := ofDigits_append_lt hk (w := w) (z := zk)
    rw [hw, lw_length] at this
    rw [hτ, hw, this, ofDigits_lw hk, Nat.mod_mod]
  have hko : o ^ m0 ∣ k ^ (m0 + (c + 1)) := by
    rw [hkpow]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow o (by omega)) _) _
  have hk3 : 3 ^ F ∣ k ^ (m0 + (c + 1)) := by rw [hkpow, hF]; exact dvd_mul_right _ _
  have hτt1 : τ ≡ t1 [MOD o ^ m0] := (hτw.of_dvd hko).trans hr1
  have hτ3 : (τ + 1) % 3 ^ (c + 1) = 0 := by
    have h1 := neg_one_class (hτw.of_dvd hk3 |>.trans hr2)
    have hcF : c + 1 ≤ F := by
      rw [hF]; exact le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hf)
    exact mod_zero_of_dvd_of (pow_dvd_pow 3 hcF) h1
  have hcN : padicValNat 3 n0 + 1 ≤ N := by
    rw [hv3, hN]; exact le_trans (by omega : c + 1 ≤ Λ) (Nat.le_mul_of_pos_left _ hf)
  obtain ⟨i, hi, hiτ⟩ := exists_pow_neg_one n0 N τ hn0ne hcN (by rw [hv3]; exact hτ3)
  set d := 2 * n0 * i with hd
  have h2d : 2 ^ d = (4 ^ n0) ^ i := by rw [hd, pow_mul, pow_mul]; norm_num
  have hdD : d ≤ D := by rw [hd, hD]; exact Nat.mul_le_mul_left _ hi.le
  have h2do : 2 ^ d ≡ 1 [MOD o ^ Λ] := by
    rw [h2d]; simpa using Nat.ModEq.pow i h4
  have h2dτ : (2 ^ d * τ + 1) % 3 ^ N = 0 := by rw [h2d]; exact hiτ
  -- the second class (the next d steps)
  obtain ⟨ρ, hρlt, hρmod, hρ⟩ := class_even (a + J) d ρ0
  rw [Nat.mod_eq_of_lt hρ0lt] at hρmod
  set M := a + J + d with hM
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) ≤ 2 ^ (a + D) * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [mul_comm _ (2 ^ J), ← mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 3 ^ J := hJ
  -- combining the properties of the classes
  have hcls : ∀ y, y % 2 ^ M = ρ →
      3 ^ J * y ≤ 2 ^ M * (T^[M] y + 1) ∧ (2 ^ d * T^[M] y + 1) % 3 ^ J = 0 ∧
      T^[a + J] y = 2 ^ d * T^[M] y := by
    intro y hy
    have hyaJ : y % 2 ^ (a + J) = ρ0 := by
      rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : a + J ≤ M)), hy, hρmod]
    have h1 := hρ y hy
    obtain ⟨h2, h3⟩ := hρ0 y hyaJ
    rw [h1] at h2 h3
    refine ⟨?_, h3, h1⟩
    calc 3 ^ J * y ≤ 2 ^ (a + J) * (2 ^ d * T^[M] y + 1) := h2
      _ ≤ 2 ^ (a + J) * (2 ^ d * (T^[M] y + 1)) := by
          apply Nat.mul_le_mul_left
          rw [mul_add, mul_one]
          have := Nat.one_le_two_pow (n := d)
          omega
      _ = 2 ^ M * (T^[M] y + 1) := by rw [hM, pow_add 2 (a + J) d]; ring
  -- the point y*
  obtain ⟨ys, hys1, hys2⟩ := Nat.chineseRemainder (Nat.Coprime.pow_left M hoo2) ρ A0
  have hysM : ys % 2 ^ M = ρ := by
    unfold Nat.ModEq at hys1; rw [hys1, Nat.mod_eq_of_lt hρlt]
  set t2 := T^[M] ys with ht2
  have hdvd_o : o ^ m0 ∣ oo := dvd_mul_left _ _
  have ht2τ : t2 ≡ τ [MOD o ^ m0] := by
    have e1 : T^[a + J] ys = 2 ^ d * t2 := (hcls ys hysM).2.2
    have hy0ys : ys ≡ y0 [MOD 2 ^ (a + J) * o ^ m0] := by
      have hA : ys ≡ y0 [MOD 2 ^ (a + J)] := by
        unfold Nat.ModEq
        rw [← Nat.mod_mod_of_dvd ys (pow_dvd_pow 2 (by omega : a + J ≤ M)), hysM, hρmod]
        unfold Nat.ModEq at hy0a; rw [hy0a, Nat.mod_eq_of_lt hρ0lt]
      have hB : ys ≡ y0 [MOD o ^ m0] := (hys2.trans hy0b.symm).of_dvd hdvd_o
      exact (Nat.modEq_and_modEq_iff_modEq_mul
        (Nat.Coprime.pow _ _ ho2)).mp ⟨hA, hB⟩
    have h1 := T_iter_congr hy0ys
    rw [e1, ← ht1] at h1
    have h2 : 2 ^ d * t2 ≡ 1 * t2 [MOD o ^ m0] :=
      Nat.ModEq.mul_right t2 (h2do.of_dvd (pow_dvd_pow o (by omega)))
    rw [one_mul] at h2
    exact h2.symm.trans (h1.trans hτt1.symm)
  obtain ⟨e', he'⟩ := T_iter_add M ys
  have hu : Nat.Coprime (3 ^ e' * 3 ^ (f * m0)) (2 ^ (g * Λ) * o ^ (Λ - m0)) := by
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.mul_right (Nat.Coprime.pow _ _ (by decide))
        (Nat.Coprime.pow _ _ ho3)
    · exact Nat.Coprime.mul_right (Nat.Coprime.pow _ _ (by decide))
        (Nat.Coprime.pow _ _ ho3)
  obtain ⟨E, hE⟩ := gen_lift (a := o ^ m0) (q := 2 ^ (g * Λ) * o ^ (Λ - m0))
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) hu ht2τ
  set yr := ys + 2 ^ M * (oo * E) with hyr
  have hTyr : T^[M] yr = t2 + 3 ^ e' * 3 ^ (f * m0) * o ^ m0 * E := by
    rw [hyr, he', ht2, hoo]; ring
  have hyrM : yr % 2 ^ M = ρ := by rw [hyr, Nat.add_mul_mod_self_left, hysM]
  have hyrA : yr ≡ A0 [MOD k ^ m0] := by
    rw [hkoo]
    have hA : yr ≡ A0 [MOD 2 ^ a] := by
      unfold Nat.ModEq
      rw [← Nat.mod_mod_of_dvd yr (pow_dvd_pow 2 (by omega : a ≤ M)), hyrM,
        ← Nat.mod_mod_of_dvd ρ (pow_dvd_pow 2 (by omega : a ≤ a + J)), hρmod, hρ0mod]
    have hB : yr ≡ A0 [MOD oo] := by
      have : 2 ^ M * (oo * E) ≡ 0 [MOD oo] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ M * E, by ring⟩
      have h := Nat.ModEq.add_left ys this
      rw [add_zero] at h
      exact h.trans hys2
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left a hoo2)).mp ⟨hA, hB⟩
  -- T^M yr ≡ τ (mod k^Λ)
  have hTyrτ : T^[M] yr ≡ τ [MOD k ^ Λ] := by
    have hP2 : T^[M] yr ≡ τ [MOD 2 ^ (g * Λ) * o ^ Λ] := by
      rw [hTyr]
      have e : o ^ m0 * (2 ^ (g * Λ) * o ^ (Λ - m0)) = 2 ^ (g * Λ) * o ^ Λ := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by omega : m0 ≤ Λ)]
      rw [← e]
      have e2 : t2 + 3 ^ e' * 3 ^ (f * m0) * o ^ m0 * E =
          t2 + 3 ^ e' * 3 ^ (f * m0) * o ^ m0 * E := rfl
      exact hE
    have hP3 : T^[M] yr ≡ τ [MOD 3 ^ N] := by
      have h1 : (2 ^ d * T^[M] yr + 1) % 3 ^ N = 0 :=
        mod_zero_of_dvd_of (pow_dvd_pow 3 hJN) (hcls yr hyrM).2.1
      have h2 : 2 ^ d * T^[M] yr + 1 ≡ 2 ^ d * τ + 1 [MOD 3 ^ N] := by
        unfold Nat.ModEq; rw [h1, h2dτ]
      have h3 := Nat.ModEq.add_right_cancel' 1 h2
      exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow N d (by decide)) h3
    have hk3' : k ^ Λ = 3 ^ N * (2 ^ (g * Λ) * o ^ Λ) := by rw [hkpow, hN]
    rw [hk3']
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.mul_right
      (Nat.Coprime.pow _ _ (by decide)) (Nat.Coprime.pow _ _ ho3))).mp ⟨hP3, hP2⟩
  -- an element of the family
  set L := M + Λ + 2 with hL
  set z := lw k L (yr / k ^ m0) ++ List.replicate 0 0 with hz
  have hzd : Dig k z := (lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _)
  have hL1 : Nat.ofDigits k (w0 ++ z) = yr % k ^ (m0 + L) := low_ofDigits hk hw0 yr L 0 hyrA
  have hL1len : (w0 ++ z).length = m0 + L := by
    simp only [hz, List.length_append, lw_length, List.length_replicate, hm0]; ring
  have hPy := hfam z hzd [] hLp0
  set L1 := w0 ++ z with hL1def
  set L2 := cz z with hL2def
  have hyval := fam_val k L1 L2 [] top
  set y := Nat.ofDigits k (L1 ++ L2 ++ []) + k ^ (L1 ++ L2 ++ []).length * top with hy
  have hyyr : y ≡ yr [MOD k ^ (m0 + L)] := by
    rw [hyval]
    unfold Nat.ModEq
    rw [hL1len, Nat.add_mul_mod_self_left, hL1, Nat.mod_mod]
  have hdvd : 2 ^ M * k ^ Λ ∣ k ^ (m0 + L) := by
    have h2M : 2 ^ M ∣ k ^ M := pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero heven) M
    have e : k ^ (m0 + L) = k ^ M * k ^ Λ * k ^ (m0 + 2) := by
      rw [show m0 + L = M + Λ + (m0 + 2) by omega, pow_add, pow_add]
    rw [e]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul_right h2M _) _
  have hyyr' : y ≡ yr [MOD 2 ^ M * k ^ Λ] := hyyr.of_dvd hdvd
  have hyρ : y % 2 ^ M = ρ := by
    have := hyyr'.of_dvd (dvd_mul_right _ _)
    unfold Nat.ModEq at this; rw [this, hyrM]
  have hT : T^[M] y ≡ τ [MOD k ^ Λ] := (T_iter_congr hyyr').trans hTyrτ
  have hKy : KillAll k A (lw k Λ (T^[M] y)) := by
    rw [lw_congr hk hT, ← hτlen, hτ, lw_ofDigits hk ((lw_dig (by omega) _ _).append hzkd)]
    exact hK
  have hylow : k ^ L1.length ≤ y := by
    have h1 : k ^ L1.length ≤ k ^ (L1 ++ L2 ++ []).length :=
      Nat.pow_le_pow_right (by omega) (by simp only [List.length_append]; omega)
    have h2 : k ^ (L1 ++ L2 ++ []).length ≤ k ^ (L1 ++ L2 ++ []).length * top :=
      Nat.le_mul_of_pos_right _ htop
    rw [hy]; omega
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hylow
  have hgrow := grow_of hJ' (hcls y hyρ).1 hy1
  have hbig : 3 * 2 ^ M ≤ y := big_of hk (by rw [hL1len]; omega) hylow
  exact ⟨y, hPy, goodPt_of_ascent hk hA htrans hdesc (by omega) hbig hgrow hKy⟩


/-- The version of `mak` for odd bases divisible by 3: for each class, choose the number `d_s` of the following even steps. `k = 3^f o`. -/
lemma mak3 {σ : Type*} [Fintype σ] {k : ℕ} {A : DFA (Option ℕ × Option ℕ) σ} (hk : 2 ≤ k)
    {f o : ℕ} (hf : 1 ≤ f) (hkf : k = 3 ^ f * o) (ho2 : Nat.Coprime 2 o) (ho3 : Nat.Coprime 3 o)
    {W : ℕ} (hW : ∀ w, Dig k w → ∃ z, Dig k z ∧ z.length = W ∧ KillAll k A (w ++ z))
    (ν J m0 A0 c Λf n0 : ℕ) (hn0 : n0 ≠ 0) (hv3 : padicValNat 3 n0 = c)
    (h4 : 4 ^ n0 ≡ 1 [MOD o ^ Λf]) (hJ : f * Λf ≤ J)
    (ρ0 : ℕ → ℕ) (hρ0lt : ∀ s, ρ0 s < 2 ^ (ν + J))
    (hρ0 : ∀ s y, y % 2 ^ (ν + J) = ρ0 s → (T^[ν + J] y + 1) % 3 ^ J = 0)
    (ρc : ℕ → ℕ → ℕ) (hρcmod : ∀ s d, ρc s d % 2 ^ (ν + J) = ρ0 s)
    (hρc : ∀ s d y, y % 2 ^ (ν + J + d) = ρc s d → T^[ν + J] y = 2 ^ d * T^[ν + J + d] y) :
    ∀ j, m0 + j * (c + 1 + W) ≤ Λf → ∃ Y : ℕ, ∃ ds : ℕ → ℕ, Y ≡ A0 [MOD k ^ m0] ∧
      ∀ s, s < j → ds s < 2 * n0 * 3 ^ (f * Λf) ∧
        ∀ y, y % 2 ^ (ν + J + ds s) = ρc s (ds s) → y ≡ Y [MOD k ^ (m0 + j * (c + 1 + W))] →
          KillAll k A (lw k (m0 + j * (c + 1 + W)) (T^[ν + J + ds s] y)) := by
  have hk2 : Nat.Coprime 2 k := by
    rw [hkf]; exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) ho2
  have hkpow : ∀ n, k ^ n = 3 ^ (f * n) * o ^ n := by
    intro n; rw [hkf, mul_pow, ← pow_mul]
  have ho1 : 1 ≤ o := by
    rcases Nat.eq_zero_or_pos o with h0 | h0
    · subst h0; simp at ho2
    · exact h0
  intro j
  induction j with
  | zero => exact fun _ => ⟨A0, fun _ => 0, rfl, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | succ j ih =>
    intro hj
    obtain ⟨Y, ds, hYA, hY⟩ := ih (by nlinarith)
    set Λj := m0 + j * (c + 1 + W) with hΛj
    have hΛ' : m0 + (j + 1) * (c + 1 + W) = Λj + (c + 1) + W := by rw [hΛj]; ring
    rw [hΛ'] at hj ⊢
    obtain ⟨y0, hy0a, hy0b⟩ := Nat.chineseRemainder (Nat.Coprime.pow (ν + J) Λj hk2) (ρ0 j) Y
    have hy0J : y0 % 2 ^ (ν + J) = ρ0 j := by
      unfold Nat.ModEq at hy0a; rw [hy0a, Nat.mod_eq_of_lt (hρ0lt j)]
    set t1 := T^[ν + J] y0 with ht1
    set F := f * (Λj + (c + 1)) with hF
    obtain ⟨r, hr1, hr2⟩ := Nat.chineseRemainder
      (Nat.Coprime.pow Λj F (Nat.Coprime.symm ho3)) t1 (3 ^ F - 1)
    set w := lw k (Λj + (c + 1)) r with hw
    obtain ⟨zk, hzkd, hzkl, hK⟩ := hW w (lw_dig (by omega) _ _)
    set τ := Nat.ofDigits k (w ++ zk) with hτ
    have hτlen : (w ++ zk).length = Λj + (c + 1) + W := by simp [hw, lw_length, hzkl]
    have hτw : τ ≡ r [MOD k ^ (Λj + (c + 1))] := by
      unfold Nat.ModEq
      have := ofDigits_append_lt hk (w := w) (z := zk)
      rw [hw, lw_length] at this
      rw [hτ, hw, this, ofDigits_lw hk, Nat.mod_mod]
    have hko : o ^ Λj ∣ k ^ (Λj + (c + 1)) := by
      rw [hkpow]; exact Dvd.dvd.mul_left (pow_dvd_pow o (by omega)) _
    have hk3 : 3 ^ F ∣ k ^ (Λj + (c + 1)) := by rw [hkpow, hF]; exact dvd_mul_right _ _
    have hτt1 : τ ≡ t1 [MOD o ^ Λj] := (hτw.of_dvd hko).trans hr1
    have hτ3 : (τ + 1) % 3 ^ (c + 1) = 0 := by
      have h1 := neg_one_class (hτw.of_dvd hk3 |>.trans hr2)
      have hcF : c + 1 ≤ F := by
        rw [hF]; exact le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hf)
      exact mod_zero_of_dvd_of (pow_dvd_pow 3 hcF) h1
    set N := f * Λf with hN
    have hΛfN : f * (Λj + (c + 1) + W) ≤ N := Nat.mul_le_mul_left _ hj
    have hcN : padicValNat 3 n0 + 1 ≤ N := by
      rw [hv3]
      exact le_trans (le_trans (by omega : c + 1 ≤ Λj + (c + 1) + W)
        (Nat.le_mul_of_pos_left _ hf)) hΛfN
    obtain ⟨i, hi, hiτ⟩ := exists_pow_neg_one n0 N τ hn0 hcN (by rw [hv3]; exact hτ3)
    set d := 2 * n0 * i with hd
    have h2d : 2 ^ d = (4 ^ n0) ^ i := by rw [hd, pow_mul, pow_mul]; norm_num
    have hdD : d < 2 * n0 * 3 ^ N := by
      rw [hd]; exact Nat.mul_lt_mul_of_pos_left hi (by omega)
    have h2do : 2 ^ d ≡ 1 [MOD o ^ Λf] := by
      rw [h2d]; simpa using Nat.ModEq.pow i h4
    have h2dτ : (2 ^ d * τ + 1) % 3 ^ N = 0 := by rw [h2d]; exact hiτ
    obtain ⟨e, he⟩ := T_iter_add (ν + J) y0
    have hu : Nat.Coprime (3 ^ e * 3 ^ (f * Λj)) (o ^ (c + 1 + W)) :=
      Nat.Coprime.mul_left (Nat.Coprime.pow _ _ ho3) (Nat.Coprime.pow _ _ ho3)
    obtain ⟨E, hE⟩ := gen_lift (a := o ^ Λj) (q := o ^ (c + 1 + W))
      (Nat.one_le_pow _ _ (by omega)) hu hτt1.symm
    set y1 := y0 + 2 ^ (ν + J) * (k ^ Λj * E) with hy1
    have hTy1 : T^[ν + J] y1 = t1 + 3 ^ e * 3 ^ (f * Λj) * o ^ Λj * E := by
      rw [hy1, he, ht1, hkpow]; ring
    have hy1y0 : y1 ≡ y0 [MOD k ^ Λj] := by
      have : 2 ^ (ν + J) * (k ^ Λj * E) ≡ 0 [MOD k ^ Λj] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ (ν + J) * E, by ring⟩
      have h := Nat.ModEq.add_left y0 this
      rw [add_zero] at h
      exact h
    have hy1J : y1 % 2 ^ (ν + J) = ρ0 j := by rw [hy1, Nat.add_mul_mod_self_left, hy0J]
    refine ⟨y1, fun s => if s = j then d else ds s, ?_, ?_⟩
    · exact ((hy1y0.trans hy0b).of_dvd (pow_dvd_pow k (by omega))).trans hYA
    intro s hs
    have hdvdj : k ^ Λj ∣ k ^ (Λj + (c + 1) + W) := pow_dvd_pow k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
    · have hsj : s ≠ j := by omega
      simp only [hsj, ite_false]
      obtain ⟨hdsb, hds⟩ := hY s hs
      refine ⟨hdsb, fun y hyc hyY => ?_⟩
      have hyY' : y ≡ Y [MOD k ^ Λj] := ((hyY.of_dvd hdvdj).trans hy1y0).trans hy0b
      have := hds y hyc hyY'
      rw [show Λj + (c + 1) + W = Λj + (c + 1 + W) by ring, lw_add]
      exact KillAll_mono this (lw_dig (by omega) _ _)
    · simp only [ite_true]
      refine ⟨hdD, fun y hyc hyY => ?_⟩
      set Λn := Λj + (c + 1) + W with hΛn
      have hyJ : y % 2 ^ (ν + J) = ρ0 s := by
        rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : ν + J ≤ ν + J + d)), hyc,
          hρcmod]
      have e1 : T^[ν + J] y = 2 ^ d * T^[ν + J + d] y := hρc s d y hyc
      -- the 3 part
      have hP3 : T^[ν + J + d] y ≡ τ [MOD 3 ^ (f * Λn)] := by
        have h0 := hρ0 s y hyJ
        rw [e1] at h0
        have h1 : (2 ^ d * T^[ν + J + d] y + 1) % 3 ^ (f * Λn) = 0 :=
          mod_zero_of_dvd_of (pow_dvd_pow 3 (le_trans hΛfN hJ)) h0
        have h1' : (2 ^ d * τ + 1) % 3 ^ (f * Λn) = 0 :=
          mod_zero_of_dvd_of (pow_dvd_pow 3 hΛfN) h2dτ
        have h2 : 2 ^ d * T^[ν + J + d] y + 1 ≡ 2 ^ d * τ + 1 [MOD 3 ^ (f * Λn)] := by
          unfold Nat.ModEq; rw [h1, h1']
        exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ d (by decide))
          (Nat.ModEq.add_right_cancel' 1 h2)
      -- the o part
      have hPo : T^[ν + J + d] y ≡ τ [MOD o ^ Λn] := by
        have hyy1 : y ≡ y1 [MOD 2 ^ (ν + J) * o ^ Λn] := by
          have hA : y ≡ y1 [MOD 2 ^ (ν + J)] := by unfold Nat.ModEq; rw [hyJ, hy1J]
          have hB : y ≡ y1 [MOD o ^ Λn] :=
            hyY.of_dvd (by rw [hkpow]; exact dvd_mul_left _ _)
          exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ ho2)).mp ⟨hA, hB⟩
        have h1 := T_iter_congr hyy1
        rw [e1, hTy1] at h1
        have e2 : o ^ Λj * o ^ (c + 1 + W) = o ^ Λn := by
          rw [← pow_add, hΛn]; ring_nf
        rw [e2] at hE
        have h2 : 2 ^ d * T^[ν + J + d] y ≡ 1 * T^[ν + J + d] y [MOD o ^ Λn] :=
          Nat.ModEq.mul_right _ (h2do.of_dvd (pow_dvd_pow o (by omega)))
        rw [one_mul] at h2
        have e3 : t1 + 3 ^ e * 3 ^ (f * Λj) * o ^ Λj * E =
            t1 + 3 ^ e * 3 ^ (f * Λj) * o ^ Λj * E := rfl
        exact h2.symm.trans (h1.trans hE)
      have hT : T^[ν + J + d] y ≡ τ [MOD k ^ Λn] := by
        rw [hkpow]
        exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ ho3)).mp ⟨hP3, hPo⟩
      rw [lw_congr hk hT, ← hτlen, hτ, lw_ofDigits hk ((lw_dig (by omega) _ _).append hzkd)]
      exact hK

/-- Odd bases divisible by 3: `k = 3^f o` (`f ≥ 1`, `o` coprime to 6). -/
lemma final3_odd {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {f o : ℕ} (hf : 1 ≤ f)
    (hkf : k = 3 ^ f * o) (ho2 : Nat.Coprime 2 o) (ho3 : Nat.Coprime 3 o) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    {P : ℕ → Prop} (hP : Fam k P) : ∃ y, P y ∧ GoodPt k A y := by
  obtain ⟨w0, cz, Lp, β₁, β₂, top, hw0, hc, hLp0, hLpA, h₁, h₂, hl, hlt, htop, hfam⟩ := hP
  have hk2 : Nat.Coprime 2 k := by
    rw [hkf]; exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) ho2
  have ho1 : 1 ≤ o := by
    rcases Nat.eq_zero_or_pos o with h0 | h0
    · subst h0; simp at ho2
    · exact h0
  set m0 := w0.length with hm0
  set A0 := Nat.ofDigits k w0 with hA0
  set δ := Nat.ofDigits k β₂ - Nat.ofDigits k β₁ with hδdef
  have hδ0 : δ ≠ 0 := by omega
  obtain ⟨ν, δ', hδ'odd, hδ⟩ := Nat.exists_eq_two_pow_mul_odd hδ0
  obtain ⟨W, hW⟩ := kill_uniform (k := k) (A := A) (by omega)
  set c := padicValNat 3 (Nat.totient o) with hc0
  set Λ := m0 + 2 ^ ν * (c + 1 + W) with hΛ
  set N := f * Λ with hN
  set n0 := Nat.totient o * o ^ Λ with hn0
  have hn0ne : n0 ≠ 0 := Nat.mul_ne_zero
    (by have := Nat.totient_pos.mpr (show 0 < o by omega); omega) (pow_ne_zero _ (by omega))
  have hv3 : padicValNat 3 n0 = c := v3_n0 ho1 ho3 Λ
  have h4 : 4 ^ n0 ≡ 1 [MOD o ^ Λ] := four_pow_one_mod ho2 Λ
  set D := 2 * n0 * 3 ^ N with hD
  obtain ⟨J, hJN, hJ⟩ := exists_J' (2 ^ (ν + D) * (k ^ (Λ + 1) + 1)) N
  have hasc : ∀ s, ∃ ρ, ρ < 2 ^ (ν + J) ∧ ρ % 2 ^ ν = s % 2 ^ ν ∧
      ∀ y, y % 2 ^ (ν + J) = ρ →
        3 ^ J * y ≤ 2 ^ (ν + J) * (T^[ν + J] y + 1) ∧ (T^[ν + J] y + 1) % 3 ^ J = 0 := by
    intro s
    obtain ⟨ρ, h1, h2, h3⟩ := ascent_class ν J 0 (s % 2 ^ ν) (Nat.mod_lt _ (by positivity))
    simp only [add_zero, pow_zero, one_mul] at h1 h3
    exact ⟨ρ, h1, by simpa using h2, h3⟩
  choose ρ0 hρ0lt hρ0mod hρ0 using hasc
  have hce : ∀ s d, ∃ ρ, ρ < 2 ^ (ν + J + d) ∧ ρ % 2 ^ (ν + J) = ρ0 s ∧
      ∀ y, y % 2 ^ (ν + J + d) = ρ → T^[ν + J] y = 2 ^ d * T^[ν + J + d] y := by
    intro s d
    obtain ⟨ρ, h1, h2, h3⟩ := class_even (ν + J) d (ρ0 s)
    exact ⟨ρ, h1, by rw [h2, Nat.mod_eq_of_lt (hρ0lt s)], h3⟩
  choose ρc hρclt hρcmod hρc using hce
  obtain ⟨Y, ds, hYA, hYK⟩ := mak3 hk hf hkf ho2 ho3 hW ν J m0 A0 c Λ n0 hn0ne hv3 h4 hJN ρ0
    hρ0lt (fun s y hy => (hρ0 s y hy).2) ρc hρcmod hρc (2 ^ ν) le_rfl
  -- the lower word
  set Rr := ν + J + D + 2 with hRr
  set z := lw k (2 ^ ν * (c + 1 + W)) (Y / k ^ m0) ++ List.replicate Rr 0 with hz
  have hzd : Dig k z := (lw_dig (by omega) _ _).append (Dig.replicate_zero (by omega) _)
  have hL1 : Nat.ofDigits k (w0 ++ z) = Y % k ^ Λ :=
    low_ofDigits hk hw0 Y (2 ^ ν * (c + 1 + W)) Rr hYA
  have hL1len : (w0 ++ z).length = Λ + Rr := by
    simp only [hz, List.length_append, lw_length, List.length_replicate, hΛ, hm0]; ring
  set L1 := w0 ++ z with hL1def
  set L2 := cz z with hL2def
  set C := Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length * top) with hC
  set s0 := C % 2 ^ ν with hs0
  have hs0lt : s0 < 2 ^ ν := Nat.mod_lt _ (by positivity)
  obtain ⟨hd0D, hK0⟩ := hYK s0 hs0lt
  set d0 := ds s0 with hd0
  have hd0D' : d0 < D := by rw [hD, hN]; exact hd0D
  have hΛ1 : 1 ≤ Λ := by
    have : 1 ≤ 2 ^ ν * (c + 1 + W) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hJ1 : 1 ≤ J := le_trans (le_trans hΛ1 (Nat.le_mul_of_pos_left _ hf)) hJN
  set M := ν + J + d0 with hM
  set ρ := ρc s0 d0 with hρ
  have hJ' : 2 ^ M * (k ^ (Λ + 1) + 1) < 3 ^ J := by
    calc 2 ^ M * (k ^ (Λ + 1) + 1) ≤ 2 ^ (ν + D) * (k ^ (Λ + 1) + 1) * 2 ^ J := by
          rw [mul_comm _ (2 ^ J), ← mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 3 ^ J := hJ
  set φ := Nat.totient (2 ^ M) with hφ
  have hφpos : 1 ≤ φ := Nat.totient_pos.mpr (by positivity)
  have hkφ : k ^ φ ≡ 1 [MOD 2 ^ M] := Nat.ModEq.pow_totient (Nat.Coprime.pow_left M hk2).symm
  set u := k ^ L1.length * k ^ L2.length * δ' with hu
  have hu2 : Nat.Coprime u 2 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hk2.symm)
      (Nat.Coprime.pow_left _ hk2.symm)) (Nat.coprime_two_right.mpr hδ'odd)
  have hCρ : C ≡ ρ [MOD 2 ^ ν] := by
    unfold Nat.ModEq
    rw [hρ, ← Nat.mod_mod_of_dvd (ρc s0 d0) (pow_dvd_pow 2 (by omega : ν ≤ ν + J)), hρcmod,
      hρ0mod, hs0, Nat.mod_mod]
  obtain ⟨E, hE⟩ := lift (k := 2) (u := u) (m := ν) (Λ := M) (t1 := C) (τ := ρ) le_rfl hu2
    (by omega) hCρ
  obtain ⟨β, hβ, hβlen, hβval⟩ :=
    super_word (Q := 2 ^ M) (Nat.one_le_two_pow) hLp0 hLpA h₁ h₂ hl hlt hφpos hkφ E
  have hPy := hfam z hzd β hβ
  have hyval := fam_val k L1 L2 β top
  set y := Nat.ofDigits k (L1 ++ L2 ++ β) + k ^ (L1 ++ L2 ++ β).length * top with hy
  have hy2 : y ≡ ρ [MOD 2 ^ M] := by
    rw [hyval]
    have e1 : Nat.ofDigits k β + k ^ β.length * top ≡ E * δ + 1 * top [MOD 2 ^ M] :=
      Nat.ModEq.add hβval (Nat.ModEq.mul_right _ hβlen)
    have e2 := Nat.ModEq.add_left (Nat.ofDigits k L1) (Nat.ModEq.mul_left (k ^ L1.length)
      (Nat.ModEq.add_left (Nat.ofDigits k L2) (Nat.ModEq.mul_left (k ^ L2.length) e1)))
    have e3 : Nat.ofDigits k L1 + k ^ L1.length * (Nat.ofDigits k L2 + k ^ L2.length *
        (E * δ + 1 * top)) = C + u * 2 ^ ν * E := by
      rw [hC, hu, hδ]; ring
    rw [e3] at e2
    exact e2.trans hE
  have hyK : y ≡ Y [MOD k ^ Λ] := by
    rw [hyval]
    unfold Nat.ModEq
    have e : k ^ L1.length = k ^ Λ * k ^ Rr := by rw [hL1len, pow_add]
    rw [e, mul_assoc, Nat.add_mul_mod_self_left, hL1, Nat.mod_mod]
  have hyρ : y % 2 ^ M = ρ := by
    have := hy2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt (hρclt s0 d0)]
  have hK := hK0 y hyρ hyK
  have hyJ : y % 2 ^ (ν + J) = ρ0 s0 := by
    rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : ν + J ≤ M)), hyρ, hρ, hρcmod]
  have hasc1 := (hρ0 s0 y hyJ).1
  rw [hρc s0 d0 y hyρ] at hasc1
  have hasc2 : 3 ^ J * y ≤ 2 ^ M * (T^[M] y + 1) := by
    calc 3 ^ J * y ≤ 2 ^ (ν + J) * (2 ^ d0 * T^[M] y + 1) := hasc1
      _ ≤ 2 ^ (ν + J) * (2 ^ d0 * (T^[M] y + 1)) := by
          apply Nat.mul_le_mul_left
          rw [mul_add, mul_one]
          have := Nat.one_le_two_pow (n := d0)
          omega
      _ = 2 ^ M * (T^[M] y + 1) := by rw [hM, pow_add 2 (ν + J) d0]; ring
  have hylow : k ^ L1.length ≤ y := by
    have h1 : k ^ L1.length ≤ k ^ (L1 ++ L2 ++ β).length :=
      Nat.pow_le_pow_right (by omega) (by simp only [List.length_append]; omega)
    have h2 : k ^ (L1 ++ L2 ++ β).length ≤ k ^ (L1 ++ L2 ++ β).length * top :=
      Nat.le_mul_of_pos_right _ htop
    rw [hy]; omega
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ (by omega)) hylow
  have hgrow := grow_of hJ' hasc2 hy1
  have hbig : 3 * 2 ^ M ≤ y := big_of hk (by rw [hL1len]; omega) hylow
  exact ⟨y, hPy, goodPt_of_ascent hk hA htrans hdesc (by omega) hbig hgrow hK⟩


/-! ### Main theorem (every base `k ≥ 2`) -/

/-- The family contains a good point (for every base `k ≥ 2`). -/
lemma final_all {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    {P : ℕ → Prop} (hP : Fam k P) : ∃ y, P y ∧ GoodPt k A y := by
  by_cases h3 : k % 3 = 0
  · obtain ⟨f, k', hk'3, hkf⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 3
      (by norm_num)
    have hf : 1 ≤ f := by
      by_contra h
      have hf0 : f = 0 := by omega
      rw [hf0, pow_zero, one_mul] at hkf
      rw [hkf] at h3
      exact hk'3 (Nat.dvd_of_mod_eq_zero h3)
    have hk'0 : k' ≠ 0 := by
      rintro rfl; simp at hkf; omega
    obtain ⟨g, o, hoodd, hk'o⟩ := Nat.exists_eq_two_pow_mul_odd hk'0
    have ho2 : Nat.Coprime 2 o := Nat.coprime_two_left.mpr hoodd
    have ho3 : Nat.Coprime 3 o := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      intro h
      exact hk'3 (hk'o ▸ Dvd.dvd.mul_left h _)
    rw [hk'o] at hkf
    rcases Nat.mod_two_eq_zero_or_one k with he | hodd
    · exact final3_even hk he hf hkf ho2 ho3 hA htrans hdesc hP
    · have hg : g = 0 := by
        by_contra hg
        have h2 : 2 ∣ k := by
          rw [hkf]
          exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self 2 hg) _) _
        omega
      rw [hg, pow_zero, one_mul] at hkf
      exact final3_odd hk hf hkf ho2 ho3 hA htrans hdesc hP
  · have hk3' : Nat.Coprime 3 k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact final_even hk h hk3' hA htrans hdesc hP
    · exact final_odd hk h hk3' hA htrans hdesc hP

/-- Proposition `prop:top` of the accompanying paper: for a base `k ≥ 2` and a transitive, well-founded relation `R` (`R y x` means `y ≺ x`)
recognized by a deterministic finite automaton with leading-digit alignment, it is not the case that `T n ≺ n` for all `n > 2`. -/
theorem prop_top {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n := by
  intro hdesc
  obtain ⟨y0, -, hy0⟩ := final_all hk hA htrans hdesc (fam_univ hk)
  obtain ⟨x, hx, hmin⟩ := hwf.has_min {x | GoodPt k A x} ⟨y0, hy0⟩
  obtain ⟨y, hyx, hy⟩ := final_all hk hA htrans hdesc (fam_of_goodPt hk hA hx)
  exact hmin y hy hyx

end TopShort
end Collatz.Buchi
