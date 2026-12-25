import CollatzProof.Buchi.R3.PsiEx.Arith
import CollatzProof.Buchi.R3.TopFin.Pump

/-!
# A deterministic machine recognizing $\prec_\Psi$ with most-significant-digit alignment in base 3

The 10-state machine of the written proof is not copied; instead a separately built 9-state machine `psiDFA`
(with states `Ordering × Ordering`) is shown to be correct for general $y, x$ (`psi_recognized_by`).

Meaning of a state $(c, r)$ (after reading $i$ letters from the top; $D$, $E$ are the digit sequences of the left and right tracks):
* $r$: while both tracks are within their digits, the comparison of the values of $D$ and $E$ (lexicographic, since the lengths are equal).
* $c$: the comparison of the sequences $\mathrm{cut2}(D)$, $\mathrm{cut2}(E)$ obtained from $D$, $E$ by removing the trailing run of 2s
  (first by length, and by value if the lengths are equal; `keyCmp`).
When digits other than 2 come on both tracks, $c := r$ (the updated $r$); when on only one, the length decides and $c := \mathrm{gt}$ or $\mathrm{lt}$;
when on neither, $c$ is unchanged. Acceptance is $c = \mathrm{lt}$. The final $\mathrm{cut2}$ sequences are the digit sequences of $P(y)$ and $P(x)$
(`digUp_psiP`), whose first digit is not 0, so comparing by length and value is comparing the numbers (`keyCmp_digUp`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.PsiEx

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.TopFin

/-! ## The machine -/

/-- Comparison of natural numbers. -/
def cmpN (u v : ℕ) : Ordering := if u < v then .lt else if v < u then .gt else .eq

/-- The comparison of the whole values after reading the next lower pair of digits `(a, b)`. -/
def runStep (r : Ordering) (a b : ℕ) : Ordering :=
  match r with
  | .eq => cmpN a b
  | .lt => .lt
  | .gt => .gt

/-- The transition. -/
def psiStep : Ordering × Ordering → Option ℕ × Option ℕ → Ordering × Ordering
  | (c, r), (some a, some b) =>
      (if a ≠ 2 ∧ b ≠ 2 then runStep r a b else if a ≠ 2 then .gt else if b ≠ 2 then .lt else c,
        runStep r a b)
  | (c, r), (some a, none) => (if a ≠ 2 then .gt else c, r)
  | (c, r), (none, some b) => (if b ≠ 2 then .lt else c, r)
  | s, (none, none) => s

/-- The machine reading $\prec_\Psi$ with most-significant-digit alignment in base 3 (9 states). -/
def psiDFA : DFA (Option ℕ × Option ℕ) (Ordering × Ordering) where
  step := psiStep
  start := (.eq, .eq)
  accept := {s | s.1 = .lt}

/-! ## Meaning -/

/-- The sequence obtained from a digit sequence written from the most significant digit by removing the trailing run of 2s. -/
def cut2 (D : List ℕ) : List ℕ := (D.reverse.dropWhile is2).reverse

/-- Compare by length, and by value if the lengths are equal. -/
def keyCmp (A B : List ℕ) : Ordering :=
  if A.length < B.length then .lt else if B.length < A.length then .gt else cmpN (valUp 3 A) (valUp 3 B)

/-- The word pairing two digit sequences of the same length. -/
def pairs (D E : List ℕ) : List (Option ℕ × Option ℕ) :=
  (List.zip D E).map (fun ab => ((some ab.1 : Option ℕ), (some ab.2 : Option ℕ)))

lemma cmpN_self (u : ℕ) : cmpN u u = .eq := by simp [cmpN]

lemma cmpN_eq_lt_iff (u v : ℕ) : cmpN u v = .lt ↔ u < v := by
  unfold cmpN; split_ifs <;> simp_all

lemma runStep_cmp {u v a b : ℕ} (ha : a < 3) (hb : b < 3) :
    runStep (cmpN u v) a b = cmpN (3 * u + a) (3 * v + b) := by
  rcases lt_trichotomy u v with h | h | h
  · have h2 : 3 * u + a < 3 * v + b := by omega
    simp [cmpN, h, runStep, h2]
  · subst h
    simp only [runStep, cmpN]
    by_cases hab : a < b
    · simp [hab]
    · by_cases hba : b < a
      · simp [hab, hba]
      · simp [hab, hba]
  · have h2 : 3 * v + b < 3 * u + a := by omega
    have h3 : ¬ u < v := by omega
    have h4 : ¬ 3 * u + a < 3 * v + b := by omega
    simp [cmpN, h, h3, runStep, h2, h4]

lemma valUp_concat (D : List ℕ) (a : ℕ) : valUp 3 (D ++ [a]) = 3 * valUp 3 D + a := by
  rw [valUp_append]; simp [valUp]

lemma cut2_nil : cut2 [] = [] := by simp [cut2]

lemma cut2_concat (D : List ℕ) (a : ℕ) :
    cut2 (D ++ [a]) = if a = 2 then cut2 D else D ++ [a] := by
  unfold cut2
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons]
  by_cases ha : a = 2
  · simp [ha]
  · simp [ha]

lemma cut2_length_le (D : List ℕ) : (cut2 D).length ≤ D.length := by
  induction D using List.reverseRecOn with
  | nil => simp [cut2_nil]
  | append_singleton D a ih =>
    rw [cut2_concat]
    split_ifs
    · simp; omega
    · exact le_rfl

lemma cut2_append_all2 (D E : List ℕ) (h : ∀ a ∈ E, a = 2) : cut2 (D ++ E) = cut2 D := by
  induction E using List.reverseRecOn with
  | nil => simp
  | append_singleton E b ih =>
    rw [← List.append_assoc, cut2_concat, ite_eq_left (h b (by simp))]
    exact ih (fun a ha => h a (by simp [ha]))

lemma cut2_append_not (D E : List ℕ) (h : ∃ a ∈ E, a ≠ 2) : D.length < (cut2 (D ++ E)).length := by
  induction E using List.reverseRecOn with
  | nil => obtain ⟨a, ha, -⟩ := h; simp at ha
  | append_singleton E b ih =>
    rw [← List.append_assoc, cut2_concat]
    by_cases hb : b = 2
    · rw [ite_eq_left hb]
      apply ih
      obtain ⟨a, ha, ha2⟩ := h
      rcases List.mem_append.mp ha with ha | ha
      · exact ⟨a, ha, ha2⟩
      · simp at ha; omega
    · rw [ite_eq_right hb]; simp

/-- The $\mathrm{cut2}$ sequence is the digit sequence of $P(n)$. -/
lemma digUp_psiP (n : ℕ) : digUp 3 (psiP n) = cut2 (digUp 3 n) := by
  obtain ⟨t, ht, hm⟩ := psiP_decomp n
  have hn : n = (psiP n + 1) * 3 ^ t - 1 := by omega
  have hdrop : (Nat.digits 3 n).dropWhile is2 = Nat.digits 3 (psiP n) := by
    conv_lhs => rw [hn]
    rw [digits_rep2_append, dropWhile_rep2_append _ _ hm]
  unfold cut2 digUp
  rw [List.reverse_reverse, hdrop]

/-- `keyCmp` of digit sequences whose first digit is not 0 (`digUp`) is the comparison of the numbers. -/
lemma keyCmp_digUp (u v : ℕ) : keyCmp (digUp 3 u) (digUp 3 v) = .lt ↔ u < v := by
  unfold keyCmp
  rw [len_digUp, len_digUp, valUp_digUp, valUp_digUp]
  by_cases h1 : (Nat.digits 3 u).length < (Nat.digits 3 v).length
  · rw [ite_eq_left h1]
    exact ⟨fun _ => len_lt_of_lt_len' h1, fun _ => rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (Nat.digits 3 v).length < (Nat.digits 3 u).length
    · rw [ite_eq_left h2]
      have := len_lt_of_lt_len' h2
      constructor
      · intro h; cases h
      · intro h; omega
    · rw [ite_eq_right h2]; exact cmpN_eq_lt_iff u v
where
  len_lt_of_lt_len' {y x : ℕ} (h : (Nat.digits 3 y).length < (Nat.digits 3 x).length) : y < x := by
    by_contra hc
    have := Nat.le_length_digits_le 3 x y (not_lt.mp hc)
    omega

/-! ## Phase 1: both tracks within their digits -/

lemma pairs_concat {D E : List ℕ} (h : D.length = E.length) (a b : ℕ) :
    pairs (D ++ [a]) (E ++ [b]) = pairs D E ++ [((some a : Option ℕ), (some b : Option ℕ))] := by
  unfold pairs
  rw [List.zip_append h]
  simp

lemma phase1 : ∀ (D E : List ℕ), D.length = E.length → Dig 3 D → Dig 3 E →
    psiDFA.evalFrom (.eq, .eq) (pairs D E) =
      (keyCmp (cut2 D) (cut2 E), cmpN (valUp 3 D) (valUp 3 E)) := by
  intro D
  induction D using List.reverseRecOn with
  | nil =>
    intro E hE _ _
    have : E = [] := List.length_eq_zero_iff.mp hE.symm
    subst this
    simp [pairs, keyCmp, cut2_nil, cmpN_self, valUp]
  | append_singleton D a ih =>
    intro E hE hD hEd
    rcases List.eq_nil_or_concat E with h0 | ⟨E', b, rfl⟩
    · subst h0; simp at hE
    rw [List.concat_eq_append] at hE hEd ⊢
    have hlen : D.length = E'.length := by simpa using hE
    have ha : a < 3 := hD a (by simp)
    have hb : b < 3 := hEd b (by simp)
    rw [pairs_concat hlen, DFA.evalFrom_append_singleton,
      ih E' hlen (Dig.of_append_left hD) (Dig.of_append_left hEd)]
    rw [show psiDFA.step = psiStep from rfl]
    simp only [psiStep]
    rw [runStep_cmp ha hb, valUp_concat, valUp_concat, cut2_concat, cut2_concat]
    have hlD := cut2_length_le D
    have hlE := cut2_length_le E'
    by_cases ha2 : a = 2 <;> by_cases hb2 : b = 2
    · simp [ha2, hb2]
    · simp only [ha2, hb2, ite_true, ite_false, ne_eq, not_true_eq_false, false_and, not_false_eq_true]
      unfold keyCmp
      rw [ite_eq_left (by simp; omega)]
    · simp only [ha2, hb2, ite_true, ite_false, ne_eq, not_true_eq_false, and_false, not_false_eq_true]
      unfold keyCmp
      rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
    · simp only [ha2, hb2, ite_false, ne_eq, not_false_eq_true, and_self, ite_true]
      unfold keyCmp
      rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), valUp_concat, valUp_concat]

/-! ## Phase 2: one track blank -/

lemma phase2L (Y : List ℕ) : ∀ s : Ordering × Ordering,
    (psiDFA.evalFrom s (Y.map fun a => ((some a : Option ℕ), (none : Option ℕ)))).1 =
      if ∀ a ∈ Y, a = 2 then s.1 else .gt := by
  induction Y with
  | nil => intro s; simp [DFA.evalFrom_nil]
  | cons a Y ih =>
    intro s
    obtain ⟨c, r⟩ := s
    rw [List.map_cons, DFA.evalFrom_cons]
    show (psiDFA.evalFrom (psiStep (c, r) (some a, none)) _).1 = _
    rw [ih]
    simp only [psiStep, List.forall_mem_cons]
    by_cases ha : a = 2
    · simp [ha]
    · simp [ha]

lemma phase2R (X : List ℕ) : ∀ s : Ordering × Ordering,
    (psiDFA.evalFrom s (X.map fun b => ((none : Option ℕ), (some b : Option ℕ)))).1 =
      if ∀ b ∈ X, b = 2 then s.1 else .lt := by
  induction X with
  | nil => intro s; simp [DFA.evalFrom_nil]
  | cons b X ih =>
    intro s
    obtain ⟨c, r⟩ := s
    rw [List.map_cons, DFA.evalFrom_cons]
    show (psiDFA.evalFrom (psiStep (c, r) (none, some b)) _).1 = _
    rw [ih]
    simp only [psiStep, List.forall_mem_cons]
    by_cases hb : b = 2
    · simp [hb]
    · simp [hb]

lemma zip_replicate_map_some (l : List ℕ) :
    List.zip (List.replicate l.length (none : Option ℕ)) (l.map some) =
      l.map (fun d => ((none : Option ℕ), (some d : Option ℕ))) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

/-! ## Correctness -/

/-- The left one is longer or of the same length: the word is "phase 1 + a tail on the left only". -/
lemma encTop_ge {y x : ℕ} (h : (digUp 3 x).length ≤ (digUp 3 y).length) :
    encTop 3 y x = pairs ((digUp 3 y).take (digUp 3 x).length) (digUp 3 x) ++
      ((digUp 3 y).drop (digUp 3 x).length).map
        (fun a => ((some a : Option ℕ), (none : Option ℕ))) := by
  unfold encTop
  set Y := digUp 3 y
  set X := digUp 3 x
  have e1 : max Y.length X.length - Y.length = 0 := by omega
  have e2 : max Y.length X.length - X.length = (Y.drop X.length).length := by
    rw [List.length_drop]; omega
  rw [e1, e2, List.replicate_zero, List.append_nil]
  have hY : Y.map some = (Y.take X.length).map some ++ (Y.drop X.length).map some := by
    rw [← List.map_append, List.take_append_drop]
  rw [hY, List.zip_append (by simp; omega), zip_map_some_some, zip_map_some_replicate]
  rfl

/-- The right one is longer: the word is "phase 1 + a tail on the right only". -/
lemma encTop_lt {y x : ℕ} (h : (digUp 3 y).length < (digUp 3 x).length) :
    encTop 3 y x = pairs (digUp 3 y) ((digUp 3 x).take (digUp 3 y).length) ++
      ((digUp 3 x).drop (digUp 3 y).length).map
        (fun b => ((none : Option ℕ), (some b : Option ℕ))) := by
  unfold encTop
  set Y := digUp 3 y
  set X := digUp 3 x
  have e1 : max Y.length X.length - Y.length = (X.drop Y.length).length := by
    rw [List.length_drop]; omega
  have e2 : max Y.length X.length - X.length = 0 := by omega
  rw [e1, e2, List.replicate_zero, List.append_nil]
  have hX : X.map some = (X.take Y.length).map some ++ (X.drop Y.length).map some := by
    rw [← List.map_append, List.take_append_drop]
  rw [hX, List.zip_append (by simp; omega), zip_map_some_some, zip_replicate_map_some]
  rfl

/-- **(a)**: $\prec_\Psi$ is recognized by `psiDFA` (9 states) in base 3 with most-significant-digit alignment (all $y, x$). -/
theorem psi_recognized_by : RelRecognizedTop 3 psiRel psiDFA := by
  intro y x
  rw [DFA.mem_accepts]
  show (psiDFA.evalFrom (.eq, .eq) (encTop 3 y x)).1 = .lt ↔ psiP y < psiP x
  have hY := digUp_dig (by norm_num : 2 ≤ 3) y
  have hX := digUp_dig (by norm_num : 2 ≤ 3) x
  rcases le_or_gt (digUp 3 x).length (digUp 3 y).length with h | h
  · rw [encTop_ge h, DFA.evalFrom_of_append,
      phase1 _ _ (by simp; omega) (hY.take _) hX, phase2L]
    set Y := digUp 3 y with hYdef
    set X := digUp 3 x with hXdef
    have hsplit : Y = Y.take X.length ++ Y.drop X.length := (List.take_append_drop _ _).symm
    by_cases hall : ∀ a ∈ Y.drop X.length, a = 2
    · rw [ite_eq_left hall]
      have hc : cut2 (Y.take X.length) = cut2 Y := by
        conv_rhs => rw [hsplit]
        rw [cut2_append_all2 _ _ hall]
      simp only
      rw [hc, ← digUp_psiP, ← digUp_psiP, keyCmp_digUp]
    · rw [ite_eq_right hall]
      push Not at hall
      have h1 := cut2_append_not (Y.take X.length) (Y.drop X.length) hall
      rw [← hsplit, List.length_take, min_eq_left h] at h1
      have h2 := cut2_length_le X
      rw [← digUp_psiP, len_digUp 3 (psiP y)] at h1
      rw [← digUp_psiP, len_digUp 3 (psiP x)] at h2
      have : psiP x < psiP y := keyCmp_digUp.len_lt_of_lt_len' (by omega)
      constructor
      · intro hc; cases hc
      · intro hc; omega
  · rw [encTop_lt h, DFA.evalFrom_of_append,
      phase1 _ _ (by simp; omega) hY (hX.take _), phase2R]
    set Y := digUp 3 y with hYdef
    set X := digUp 3 x with hXdef
    have hsplit : X = X.take Y.length ++ X.drop Y.length := (List.take_append_drop _ _).symm
    by_cases hall : ∀ b ∈ X.drop Y.length, b = 2
    · rw [ite_eq_left hall]
      have hc : cut2 (X.take Y.length) = cut2 X := by
        conv_rhs => rw [hsplit]
        rw [cut2_append_all2 _ _ hall]
      simp only
      rw [hc, ← digUp_psiP, ← digUp_psiP, keyCmp_digUp]
    · rw [ite_eq_right hall]
      push Not at hall
      have h1 := cut2_append_not (X.take Y.length) (X.drop Y.length) hall
      rw [← hsplit, List.length_take, min_eq_left h.le] at h1
      have h2 := cut2_length_le Y
      rw [← digUp_psiP, len_digUp 3 (psiP x)] at h1
      rw [← digUp_psiP, len_digUp 3 (psiP y)] at h2
      have : psiP y < psiP x := keyCmp_digUp.len_lt_of_lt_len' (by omega)
      exact ⟨fun _ => this, fun _ => rfl⟩

end Collatz.Buchi.R3.PsiEx
