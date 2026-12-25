import CollatzProof.Buchi.R3.H4.Defs

/-!
# Implementation `U_U11s` of `R3/H4`: digit transducers for $T$

Shows `tTrans_even` and `tTrans_odd` without `sorry`. Auxiliary lemmas are in `…H4.UU11s`.

* Even bases (one branch, a lag of one digit): states `Option (Bool × Fin k × Fin (k/2) × Fin 3)`
  (start / parity, the lagging digit of `n`, half of the lagging digit of `u` (`= n` or `3n+1`), the carry of `u`),
  cardinality `3k^2 + 1 ≤ 6k^2 + 1`. The invariant is `2·(value of the emitted digits of T) + k^L·(2r + kc) = (value of the state) + k·a·(value read)`.
* Odd bases (two branches, no lag): states `Fin 3 × Fin 2` (the carry `e` of `u = a n + e₀`, the carry `c` of `u/2`),
  cardinality 6. At the end, `fin` flushes the upper digit `e` of `u` and succeeds only when the carry of `u/2` is 0.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

namespace UU11s

/-! ## Digit bands and `encPair` -/

/-- A digit word is the digit sequence of its value with 0s added on top. -/
lemma eq_digits_append_of_dig {k : ℕ} (hk : 2 ≤ k) :
    ∀ l : List ℕ, Dig k l → ∃ i, l = Nat.digits k (Nat.ofDigits k l) ++ List.replicate i 0
  | [], _ => ⟨0, by simp⟩
  | d :: l, h => by
    have hd : d < k := h d (by simp)
    have hl : Dig k l := fun x hx => h x (by simp [hx])
    obtain ⟨i, hi⟩ := eq_digits_append_of_dig hk l hl
    rw [Nat.ofDigits_cons]
    by_cases h0 : d = 0 ∧ Nat.ofDigits k l = 0
    · obtain ⟨rfl, h1⟩ := h0
      rw [h1] at hi ⊢
      refine ⟨i + 1, ?_⟩
      simp only [Nat.digits_zero, List.nil_append] at hi ⊢
      simp [hi, List.replicate_succ]
    · refine ⟨i, ?_⟩
      rw [Nat.digits_add k (by omega) d _ hd (by tauto), List.cons_append, ← hi]

/-- If the two bands are digit words, the pair word is `encPair` followed by `(0,0)` letters. -/
lemma pairs_eq_encPair_aux {k a b : ℕ} :
    ∀ (o : List (ℕ × ℕ)) (i j : ℕ), o.map Prod.fst = Nat.digits k a ++ List.replicate i 0 →
      o.map Prod.snd = Nat.digits k b ++ List.replicate j 0 →
      ∃ p, o = encPair k a b ++ List.replicate p (0, 0) := by
  intro o
  induction o using List.reverseRecOn with
  | nil =>
    intro i j h1 h2
    have hi : i = 0 := by have := congrArg List.length h1; simp at this; omega
    refine ⟨0, ?_⟩
    rw [List.replicate_zero, List.append_nil]
    exact eq_encPair_of_tracks h1 h2 (Or.inl hi)
  | append_singleton o x ih =>
    intro i j h1 h2
    by_cases hij : i = 0 ∨ j = 0
    · refine ⟨0, ?_⟩
      rw [List.replicate_zero, List.append_nil]
      exact eq_encPair_of_tracks h1 h2 hij
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [List.map_append, List.replicate_succ', ← List.append_assoc] at h1 h2
      obtain ⟨h1a, h1b⟩ := List.append_inj' h1 (by simp)
      obtain ⟨h2a, h2b⟩ := List.append_inj' h2 (by simp)
      obtain ⟨p, hp⟩ := ih i j h1a h2a
      refine ⟨p + 1, ?_⟩
      have hx : x = (0, 0) := by
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1b h2b
        exact Prod.ext h1b h2b
      rw [hp, hx, List.replicate_succ', List.append_assoc]

lemma pairs_eq_encPair {k : ℕ} (hk : 2 ≤ k) (o : List (ℕ × ℕ)) (h1 : Dig k (o.map Prod.fst))
    (h2 : Dig k (o.map Prod.snd)) :
    ∃ p, o = encPair k (Nat.ofDigits k (o.map Prod.fst)) (Nat.ofDigits k (o.map Prod.snd)) ++
      List.replicate p (0, 0) := by
  obtain ⟨i, hi⟩ := eq_digits_append_of_dig hk _ h1
  obtain ⟨j, hj⟩ := eq_digits_append_of_dig hk _ h2
  exact pairs_eq_encPair_aux o i j hi hj

lemma dig_append {k : ℕ} {l1 l2 : List ℕ} (h1 : Dig k l1) (h2 : Dig k l2) : Dig k (l1 ++ l2) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h1 d hd
  · exact h2 d hd

lemma ofDigits_append_zero (k : ℕ) (l : List ℕ) : Nat.ofDigits k (l ++ [0]) = Nat.ofDigits k l := by
  simp [Nat.ofDigits_append]

/-- The `cons` form of a run. -/
lemma run_cons {ρ : Type} (M : PairTrans ρ) (q : ρ) (d : ℕ) (w : List ℕ) :
    M.run q (d :: w) = ((M.run (M.step q d).1 w).1, (M.step q d).2 ++ (M.run (M.step q d).1 w).2) :=
  rfl

/-! ## Even bases -/

section Even

variable (k : ℕ) (hk0 : 0 < k) (hh0 : 0 < k / 2)

/-- The state for even bases. -/
abbrev EvSt (k : ℕ) := Option (Bool × Fin k × Fin (k / 2) × Fin 3)

/-- The multiplier `a` (1 if `n` is even, 3 if odd). -/
def mulA (b : Bool) : ℕ := if b then 3 else 1

/-- The addend `c₀` (0 if `n` is even, 1 if odd). -/
def addC (b : Bool) : ℕ := if b then 1 else 0

/-- The next state built from the value read `x` (the current digit of `u` and the next carry). -/
def evNext (b : Bool) (d x : ℕ) : EvSt k :=
  some (b, ⟨d % k, Nat.mod_lt _ hk0⟩, ⟨x % k / 2 % (k / 2), Nat.mod_lt _ hh0⟩, ⟨x / k % 3, Nat.mod_lt _ (by norm_num)⟩)

/-- The transducer for even bases. -/
def evTrans : PairTrans (EvSt k) where
  start := none
  step s d := match s with
    | none =>
      let b := decide (d % 2 = 1)
      (evNext k hk0 hh0 b d (mulA b * d + addC b), [])
    | some (b, nd, r, c) =>
      let x := mulA b * d + c.val
      (evNext k hk0 hh0 b d x, [(r.val + k / 2 * (x % k % 2), nd.val)])
  fin s := match s with
    | none => some []
    | some (_, nd, r, c) =>
      let V := r.val + k / 2 * c.val
      some [(V % k, nd.val), (V / k, 0)]

variable {k}

lemma mulA_le (b : Bool) : mulA b ≤ 3 := by cases b <;> simp [mulA]

lemma evNext_eq (b : Bool) (d x : ℕ) :
    evNext k hk0 hh0 b d x = some (b, ⟨d % k, Nat.mod_lt _ hk0⟩, ⟨x % k / 2 % (k / 2), Nat.mod_lt _ hh0⟩,
      ⟨x / k % 3, Nat.mod_lt _ (by norm_num)⟩) := rfl

omit hh0 in
lemma half_mod (hk0 : 0 < k) (he : k % 2 = 0) (x : ℕ) : x % k / 2 % (k / 2) = x % k / 2 := by
  apply Nat.mod_eq_of_lt
  have := Nat.mod_lt x hk0
  omega

lemma div_mod3 (hk0 : 0 < k) {x : ℕ} (hx : x < 3 * k) : x / k % 3 = x / k := by
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul hk0]; linarith

/-- The run invariant for even bases (from states other than the start). -/
lemma ev_run (he : k % 2 = 0) : ∀ (w : List ℕ), Dig k w → ∀ (b : Bool) (nd : Fin k) (r : Fin (k / 2))
    (c : Fin 3), ∃ (nd' : Fin k) (r' : Fin (k / 2)) (c' : Fin 3),
      ((evTrans k hk0 hh0).run (some (b, nd, r, c)) w).1 = some (b, nd', r', c') ∧
      2 * Nat.ofDigits k (((evTrans k hk0 hh0).run (some (b, nd, r, c)) w).2.map Prod.fst) +
          k ^ w.length * (2 * r'.val + k * c'.val) =
        2 * r.val + k * c.val + k * (mulA b * Nat.ofDigits k w) ∧
      (((evTrans k hk0 hh0).run (some (b, nd, r, c)) w).2.map Prod.snd) ++ [nd'.val] = nd.val :: w ∧
      Dig k (((evTrans k hk0 hh0).run (some (b, nd, r, c)) w).2.map Prod.fst)
  | [], _, b, nd, r, c => ⟨nd, r, c, rfl, by simp [PairTrans.run], by simp [PairTrans.run],
      by simp [PairTrans.run, Dig]⟩
  | d :: w, h, b, nd, r, c => by
    have hd : d < k := h d (by simp)
    have hw : Dig k w := fun x hx => h x (by simp [hx])
    set x := mulA b * d + c.val with hxdef
    have hx3 : x < 3 * k := by
      have ha := mulA_le b; have := c.isLt
      have : mulA b * d ≤ 3 * (k - 1) := Nat.mul_le_mul ha (by omega)
      have : 3 * (k - 1) + 3 = 3 * k := by omega
      omega
    have hs : (evTrans k hk0 hh0).step (some (b, nd, r, c)) d =
        (evNext k hk0 hh0 b d x, [(r.val + k / 2 * (x % k % 2), nd.val)]) := rfl
    obtain ⟨nd', r', c', h1, h2, h3, h4⟩ := ev_run he w hw b ⟨d % k, Nat.mod_lt _ hk0⟩
      ⟨x % k / 2 % (k / 2), Nat.mod_lt _ hh0⟩ ⟨x / k % 3, Nat.mod_lt _ (by norm_num)⟩
    have e1 : ((⟨x % k / 2 % (k / 2), Nat.mod_lt _ hh0⟩ : Fin (k / 2)) : ℕ) = x % k / 2 :=
      half_mod hk0 he x
    have e2 : ((⟨x / k % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) : ℕ) = x / k := div_mod3 hk0 hx3
    refine ⟨nd', r', c', ?_, ?_, ?_, ?_⟩
    · rw [run_cons, hs, evNext_eq]; exact h1
    · rw [run_cons, hs, evNext_eq, List.map_append, Nat.ofDigits_append, List.length_cons, pow_succ]
      simp only [List.map_cons, List.map_nil, List.length_singleton, pow_one,
        Nat.ofDigits_cons, Nat.ofDigits_nil]
      have hy : x % k % 2 + 2 * (x % k / 2) = x % k := Nat.mod_add_div _ 2
      have hxx : x % k + k * (x / k) = x := Nat.mod_add_div _ _
      have hk2 : 2 * (k / 2) = k := by omega
      linear_combination k * h2 + 2 * k * e1 + k ^ 2 * e2 + (x % k % 2) * hk2 + k * hy + k * hxx +
        k * hxdef
    · rw [run_cons, hs, evNext_eq, List.map_append, List.append_assoc, h3]
      simp [Nat.mod_eq_of_lt hd]
    · rw [run_cons, hs, evNext_eq, List.map_append]
      refine dig_append ?_ h4
      intro y hy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy
      have := r.isLt
      have : x % k % 2 ≤ 1 := by omega
      have : k / 2 * (x % k % 2) ≤ k / 2 := by nlinarith
      omega

/-- The final flush: adding the two lagging letters to an output satisfying the invariant gives `encPair (T n) n` followed by `(0,0)` letters. -/
lemma ev_final (hk : 2 ≤ k) (he : k % 2 = 0) {d : ℕ} {w : List ℕ} (hd : d < k) (hw : Dig k w)
    {O : List (ℕ × ℕ)} {nd' : Fin k} {r' : Fin (k / 2)} {c' : Fin 3}
    (h2 : 2 * Nat.ofDigits k (O.map Prod.fst) + k ^ w.length * (2 * r'.val + k * c'.val) =
      mulA (decide (d % 2 = 1)) * d + addC (decide (d % 2 = 1)) +
        k * (mulA (decide (d % 2 = 1)) * Nat.ofDigits k w))
    (h3 : O.map Prod.snd ++ [nd'.val] = d :: w) (h4 : Dig k (O.map Prod.fst)) :
    ∃ p, O ++ [((r'.val + k / 2 * c'.val) % k, nd'.val), ((r'.val + k / 2 * c'.val) / k, 0)] =
      encPair k (T (Nat.ofDigits k (d :: w))) (Nat.ofDigits k (d :: w)) ++ List.replicate p (0, 0) := by
  set V := r'.val + k / 2 * c'.val with hV
  set o := O ++ [(V % k, nd'.val), (V / k, 0)] with ho
  have hlen : O.length = w.length := by
    have := congrArg List.length h3; simp at this; omega
  have hVk : V / k < k := by
    have := r'.isLt; have := c'.isLt
    have : k / 2 * c'.val ≤ k / 2 * 2 := Nat.mul_le_mul_left _ (by omega)
    have : V < 2 * k := by omega
    rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
  have hsnd : o.map Prod.snd = (d :: w) ++ [0] := by
    rw [ho, List.map_append, ← h3]; simp
  have hfst : o.map Prod.fst = O.map Prod.fst ++ [V % k, V / k] := by
    rw [ho, List.map_append]; simp
  have d1 : Dig k (o.map Prod.fst) := by
    rw [hfst]; refine dig_append h4 ?_
    intro y hy; simp at hy
    rcases hy with rfl | rfl
    · exact Nat.mod_lt _ (by omega)
    · exact hVk
  have d2 : Dig k (o.map Prod.snd) := by
    rw [hsnd]; refine dig_append ?_ ?_
    · intro y hy; simp at hy; rcases hy with rfl | hy; exact hd; exact hw y hy
    · intro y hy; simp at hy; omega
  obtain ⟨p, hp⟩ := pairs_eq_encPair hk o d1 d2
  refine ⟨p, ?_⟩
  have vs : Nat.ofDigits k (o.map Prod.snd) = Nat.ofDigits k (d :: w) := by
    rw [hsnd, ofDigits_append_zero]
  have vf : Nat.ofDigits k (o.map Prod.fst) = Nat.ofDigits k (O.map Prod.fst) + k ^ w.length * V := by
    rw [hfst, Nat.ofDigits_append, List.length_map, hlen]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero]
    rw [Nat.mod_add_div]
  have hT : T (Nat.ofDigits k (d :: w)) = Nat.ofDigits k (O.map Prod.fst) + k ^ w.length * V := by
    have hk2 : 2 * (k / 2) = k := by omega
    have h2V : 2 * (k ^ w.length * V) = k ^ w.length * (2 * r'.val + k * c'.val) := by
      rw [hV]; linear_combination (k ^ w.length * c'.val) * hk2
    have hn : Nat.ofDigits k (d :: w) = d + k * Nat.ofDigits k w := Nat.ofDigits_cons
    have hpar : (d + k * Nat.ofDigits k w) % 2 = d % 2 := by
      obtain ⟨h, rfl⟩ : ∃ h, k = 2 * h := ⟨k / 2, by omega⟩
      rw [mul_assoc]; omega
    rw [hn]; unfold T
    rcases Nat.mod_two_eq_zero_or_one d with hd2 | hd2
    · have hb : decide (d % 2 = 1) = false := by simp [hd2]
      rw [hb] at h2; simp only [mulA, addC, Bool.false_eq_true, ↓reduceIte, one_mul, add_zero] at h2
      split_ifs <;> omega
    · have hb : decide (d % 2 = 1) = true := by simp [hd2]
      rw [hb] at h2; simp only [mulA, addC, ↓reduceIte] at h2
      have : 3 * (d + k * Nat.ofDigits k w) + 1 = 3 * d + 1 + k * (3 * Nat.ofDigits k w) := by ring
      split_ifs <;> omega
  rw [hp, vf, vs, hT]

/-- Correctness of the transducer for even bases. -/
lemma ev_out (hk : 2 ≤ k) (he : k % 2 = 0) (w : List ℕ) (hw : Dig k w) :
    ∃ o, (evTrans k hk0 hh0).out w = some o ∧
      ∃ p, o = encPair k (T (Nat.ofDigits k w)) (Nat.ofDigits k w) ++ List.replicate p (0, 0) := by
  cases w with
  | nil =>
    refine ⟨[], rfl, 0, ?_⟩
    simp [encPair, padTo, T]
  | cons d w =>
    have hd : d < k := hw d (by simp)
    have hw' : Dig k w := fun x hx => hw x (by simp [hx])
    set b := decide (d % 2 = 1) with hb
    set x := mulA b * d + addC b with hxdef
    have hx3 : x < 3 * k := by
      have hx : x ≤ 3 * d + 1 := by
        rw [hxdef]; cases b <;> (simp only [mulA, addC, Bool.false_eq_true, ↓reduceIte]; omega)
      omega
    have hs : (evTrans k hk0 hh0).step none d = (evNext k hk0 hh0 b d x, []) := rfl
    obtain ⟨nd', r', c', h1, h2, h3, h4⟩ := ev_run hk0 hh0 he w hw' b ⟨d % k, Nat.mod_lt _ hk0⟩
      ⟨x % k / 2 % (k / 2), Nat.mod_lt _ hh0⟩ ⟨x / k % 3, Nat.mod_lt _ (by norm_num)⟩
    have e1 : ((⟨x % k / 2 % (k / 2), Nat.mod_lt _ hh0⟩ : Fin (k / 2)) : ℕ) = x % k / 2 :=
      half_mod hk0 he x
    have e2 : ((⟨x / k % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) : ℕ) = x / k := div_mod3 hk0 hx3
    have hxe : (x % k) % 2 = 0 := by
      have hxev : x % 2 = 0 := by
        rw [hxdef, hb]
        rcases Nat.mod_two_eq_zero_or_one d with h | h <;>
          (simp only [h, mulA, addC, decide_true, decide_false, zero_ne_one, Bool.false_eq_true,
            ↓reduceIte]; omega)
      obtain ⟨h, rfl⟩ : ∃ h, k = 2 * h := ⟨k / 2, by omega⟩
      rw [Nat.mod_mul_right_mod]; exact hxev
    have hy : x % k % 2 + 2 * (x % k / 2) = x % k := Nat.mod_add_div _ 2
    have hxx : x % k + k * (x / k) = x := Nat.mod_add_div _ _
    have h2' : 2 * Nat.ofDigits k
        (((evTrans k hk0 hh0).run (some (b, ⟨d % k, Nat.mod_lt _ hk0⟩,
          ⟨x % k / 2 % (k / 2), Nat.mod_lt _ hh0⟩, ⟨x / k % 3, Nat.mod_lt _ (by norm_num)⟩)) w).2.map
            Prod.fst) + k ^ w.length * (2 * r'.val + k * c'.val) =
        mulA (decide (d % 2 = 1)) * d + addC (decide (d % 2 = 1)) +
          k * (mulA (decide (d % 2 = 1)) * Nat.ofDigits k w) := by
      rw [← hb, ← hxdef]
      linear_combination h2 + 2 * e1 + k * e2 + hy + hxx - hxe
    have h3' := h3.trans (by simp [Nat.mod_eq_of_lt hd] :
      ((⟨d % k, Nat.mod_lt _ hk0⟩ : Fin k) : ℕ) :: w = d :: w)
    obtain ⟨p, hp⟩ := ev_final hk he hd hw' h2' h3' h4
    refine ⟨_, ?_, p, hp⟩
    unfold PairTrans.out
    rw [show (evTrans k hk0 hh0).start = none from rfl, run_cons, hs, evNext_eq, h1]
    rfl

end Even

/-! ## Odd bases -/

section Odd

/-- One step for odd bases: `x = a d + e`, `u = x mod k` (a digit of `u = a n + e₀`), and the digit of `u/2`,
`m = (u + k c' - c)/2` (`c'` is the carry that fixes the parity). -/
def odStep (k a : ℕ) (s : Fin 3 × Fin 2) (d : ℕ) : (Fin 3 × Fin 2) × List (ℕ × ℕ) :=
  ((⟨(a * d + s.1.val) / k % 3, Nat.mod_lt _ (by norm_num)⟩,
      ⟨((a * d + s.1.val) % k + s.2.val) % 2, Nat.mod_lt _ (by norm_num)⟩),
    [(((a * d + s.1.val) % k + k * (((a * d + s.1.val) % k + s.2.val) % 2) - s.2.val) / 2, d)])

/-- One branch for odd bases (`u = a n + e₀`, assuming `T n = u/2`). `fin` flushes the upper digit of `u` and
succeeds only when the carry of `u/2` is 0. -/
def odTrans (k a e0 : ℕ) (he0 : e0 < 3) : PairTrans (Fin 3 × Fin 2) where
  start := (⟨e0, he0⟩, 0)
  step := odStep k a
  fin s := if (odStep k a s 0).1.2 = 0 then some (odStep k a s 0).2 else none

variable {k : ℕ}

/-- The bookkeeping for half a digit. -/
lemma half_digit (hk : 2 ≤ k) (ho : k % 2 = 1) {u c : ℕ} (hu : u < k) (hc : c < 2) :
    2 * ((u + k * ((u + c) % 2) - c) / 2) + c = u + k * ((u + c) % 2) ∧
      (u + k * ((u + c) % 2) - c) / 2 < k := by
  rcases Nat.mod_two_eq_zero_or_one (u + c) with h | h <;> rw [h] <;> omega

/-- The run invariant for odd bases. -/
lemma od_run (hk : 2 ≤ k) (ho : k % 2 = 1) {a : ℕ} (ha : a ≤ 3) :
    ∀ (w : List ℕ), Dig k w → ∀ s : Fin 3 × Fin 2,
      2 * Nat.ofDigits k (((odTrans k a 0 (by norm_num)).run s w).2.map Prod.fst) +
          k ^ w.length * ((odTrans k a 0 (by norm_num)).run s w).1.1.val + s.2.val =
        s.1.val + a * Nat.ofDigits k w + k ^ w.length * ((odTrans k a 0 (by norm_num)).run s w).1.2.val ∧
      ((odTrans k a 0 (by norm_num)).run s w).2.map Prod.snd = w ∧
      Dig k (((odTrans k a 0 (by norm_num)).run s w).2.map Prod.fst)
  | [], _, s => by simp [PairTrans.run, Dig]
  | d :: w, h, s => by
    have hd : d < k := h d (by simp)
    have hw : Dig k w := fun x hx => h x (by simp [hx])
    obtain ⟨i1, i2, i3⟩ := od_run hk ho ha w hw (odStep k a s d).1
    set x := a * d + s.1.val with hx
    have hx3 : x < 3 * k := by
      have := s.1.isLt
      have : a * d ≤ 3 * (k - 1) := Nat.mul_le_mul ha (by omega)
      omega
    have e1 : x / k % 3 = x / k := by
      apply Nat.mod_eq_of_lt; rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
    obtain ⟨hm1, hm2⟩ := half_digit hk ho (Nat.mod_lt x (by omega)) s.2.isLt
    have hxx : x % k + k * (x / k) = x := Nat.mod_add_div _ _
    have hst : (odTrans k a 0 (by norm_num)).step s d = odStep k a s d := rfl
    have hv1 : (odStep k a s d).1.1.val = x / k := e1
    have hv2 : (odStep k a s d).1.2.val = (x % k + s.2.val) % 2 := rfl
    have hout : (odStep k a s d).2 = [((x % k + k * ((x % k + s.2.val) % 2) - s.2.val) / 2, d)] := rfl
    rw [run_cons, hst, hout]
    generalize (odStep k a s d).1 = s1 at i1 i2 i3 hv1 hv2 ⊢
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_append, Nat.ofDigits_append, List.length_cons, pow_succ, List.map_cons,
        List.map_nil, List.length_nil, Nat.zero_add, Nat.ofDigits_cons, Nat.ofDigits_nil,
        mul_zero, add_zero]
      linear_combination k * i1 + hm1 - k * hv2 + k * hv1 + hxx + hx
    · rw [List.map_append, i2]
      simp
    · rw [List.map_append]
      refine dig_append ?_ i3
      intro y hy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      rw [hy]; exact hm2

lemma odTrans_run (k a e0 : ℕ) (he0 : e0 < 3) :
    ∀ q w, (odTrans k a e0 he0).run q w = (odTrans k a 0 (by norm_num)).run q w
  | _, [] => rfl
  | q, d :: w => by
    rw [run_cons, run_cons, odTrans_run k a e0 he0 _ w]
    rfl

/-- Correctness of one branch for odd bases: if it succeeds, the output is `encPair (T n) n` followed by `(0,0)` letters,
and it succeeds when the parity of `n` matches the branch. -/
lemma od_out (hk : 2 ≤ k) (ho : k % 2 = 1) (a e0 : ℕ) (he0 : e0 < 3)
    (hae : (a = 1 ∧ e0 = 0) ∨ (a = 3 ∧ e0 = 1)) (w : List ℕ) (hw : Dig k w) :
    (∀ o, (odTrans k a e0 he0).out w = some o →
      ∃ p, o = encPair k (T (Nat.ofDigits k w)) (Nat.ofDigits k w) ++ List.replicate p (0, 0)) ∧
    (Nat.ofDigits k w % 2 = e0 → (odTrans k a e0 he0).out w ≠ none) := by
  have ha : a ≤ 3 := by omega
  obtain ⟨i1, i2, i3⟩ := od_run hk ho ha w hw (⟨e0, he0⟩, 0)
  have hout : (odTrans k a e0 he0).out w =
      ((odTrans k a e0 he0).fin ((odTrans k a 0 (by norm_num)).run (⟨e0, he0⟩, 0) w).1).map
        (fun t => ((odTrans k a 0 (by norm_num)).run (⟨e0, he0⟩, 0) w).2 ++ t) := by
    unfold PairTrans.out; rw [odTrans_run]; rfl
  rw [hout]
  generalize ((odTrans k a 0 (by norm_num)).run (⟨e0, he0⟩, 0) w).1 = sf at i1 i2 i3 ⊢
  generalize ((odTrans k a 0 (by norm_num)).run (⟨e0, he0⟩, 0) w).2 = O at i1 i2 i3 ⊢
  simp only [Fin.val_zero, add_zero] at i1
  have hlt : sf.1.val < k := by have := sf.1.isLt; omega
  have hstep : odStep k a sf 0 = ((⟨sf.1.val / k % 3, Nat.mod_lt _ (by norm_num)⟩,
      ⟨(sf.1.val + sf.2.val) % 2, Nat.mod_lt _ (by norm_num)⟩),
      [((sf.1.val + k * ((sf.1.val + sf.2.val) % 2) - sf.2.val) / 2, 0)]) := by
    simp only [odStep, mul_zero, zero_add, Nat.mod_eq_of_lt hlt]
  obtain ⟨hm1, hm2⟩ := half_digit hk ho hlt sf.2.isLt
  set n := Nat.ofDigits k w with hn
  set K := k ^ w.length with hK
  set c2 := (sf.1.val + sf.2.val) % 2 with hc2
  set m := (sf.1.val + k * c2 - sf.2.val) / 2 with hm
  have hfin : (odTrans k a e0 he0).fin sf = if c2 = 0 then some [(m, 0)] else none := by
    show (if (odStep k a sf 0).1.2 = 0 then some (odStep k a sf 0).2 else none) = _
    rw [hstep]
    simp only [Fin.ext_iff, Fin.val_zero]
    rfl
  have hlen : O.length = w.length := by
    have := congrArg List.length i2; simpa using this
  -- Bookkeeping: `2 (F + K m) = e₀ + a n + K k c₂`
  have hE : 2 * (Nat.ofDigits k (O.map Prod.fst) + K * m) = e0 + a * n + K * k * c2 := by
    linear_combination i1 + K * hm1
  have hKk : K * k % 2 = 1 := by
    rw [hK, ← pow_succ]; exact Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr ho))
  refine ⟨?_, ?_⟩
  · intro o ho'
    rw [hfin] at ho'
    split_ifs at ho' with hc
    · simp only [Option.map_some, Option.some.injEq] at ho'
      subst ho'
      have d1 : Dig k ((O ++ [(m, 0)]).map Prod.fst) := by
        rw [List.map_append]; refine dig_append i3 ?_
        intro y hy; simp at hy; rw [hy]; exact hm2
      have d2 : Dig k ((O ++ [(m, 0)]).map Prod.snd) := by
        rw [List.map_append, i2]; refine dig_append hw ?_
        intro y hy; simp at hy; omega
      obtain ⟨p, hp⟩ := pairs_eq_encPair hk _ d1 d2
      refine ⟨p, ?_⟩
      have vs : Nat.ofDigits k ((O ++ [(m, 0)]).map Prod.snd) = n := by
        rw [List.map_append, i2]; simp only [List.map_cons, List.map_nil]
        exact ofDigits_append_zero k w
      have vf : Nat.ofDigits k ((O ++ [(m, 0)]).map Prod.fst) =
          Nat.ofDigits k (O.map Prod.fst) + K * m := by
        rw [List.map_append, Nat.ofDigits_append, List.length_map, hlen]
        simp only [List.map_cons, List.map_nil, Nat.ofDigits_singleton]
        rfl
      have hT : T n = Nat.ofDigits k (O.map Prod.fst) + K * m := by
        rw [hc, mul_zero, add_zero] at hE
        unfold T
        rcases hae with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · split_ifs <;> omega
        · split_ifs <;> omega
      rw [hp, vf, vs, hT]
    · simp at ho'
  · intro hpar hnone
    rw [hfin] at hnone
    split_ifs at hnone with hc
    · simp at hnone
    · have hc1 : c2 = 1 := by omega
      rw [hc1, mul_one] at hE
      rcases hae with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

end Odd

/-! ## The two theorems used by the other modules -/

end UU11s

open UU11s in
/-- Even bases: one branch, a lag of one digit (the parity of `n` is determined by the least significant digit). The states are
"start" or (parity, the lagging digit of `n`, the lagging digit of `m` (`= n` or `3n+1`), the carry of `m` ≤ 2), at most `6k^2 + 1` of them. -/
theorem tTrans_even {k : ℕ} (hk : 2 ≤ k) (he : k % 2 = 0) :
    ∃ (ρ : Type) (_ : Fintype ρ) (tr : Fin 1 → PairTrans ρ),
      Fintype.card ρ ≤ 6 * k ^ 2 + 1 ∧ TransSpec k tr := by
  have hk0 : 0 < k := by omega
  have hh0 : 0 < k / 2 := by omega
  refine ⟨EvSt k, inferInstance, fun _ => evTrans k hk0 hh0, ?_, ?_, ?_⟩
  · simp only [EvSt, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have : k / 2 ≤ k := Nat.div_le_self _ _
    have : k * (k / 2 * 3) ≤ k * (k * 3) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · intro w hw
    obtain ⟨o, ho, -⟩ := ev_out hk0 hh0 hk he w hw
    exact ⟨0, by rw [ho]; simp⟩
  · intro w hw i o ho
    obtain ⟨o', ho', hp⟩ := ev_out hk0 hh0 hk he w hw
    rw [ho'] at ho
    cases ho
    exact hp

open UU11s in
/-- Odd bases: two branches (`n/2` and `(3n+1)/2`, multiplication by `2^{-1}` in base `k`, carries ≤ 1 and ≤ 2). The parity is checked at the end
by whether the carry is 0 (`fin` is `none` otherwise). The states are at most 12, in a common type (a finer count gives 2 + 6 = 8). -/
theorem tTrans_odd {k : ℕ} (hk : 2 ≤ k) (ho : k % 2 = 1) :
    ∃ (ρ : Type) (_ : Fintype ρ) (tr : Fin 2 → PairTrans ρ),
      Fintype.card ρ ≤ 12 ∧ TransSpec k tr := by
  refine ⟨Fin 3 × Fin 2, inferInstance,
    fun i => if i = 0 then odTrans k 1 0 (by norm_num) else odTrans k 3 1 (by norm_num), ?_, ?_, ?_⟩
  · simp
  · intro w hw
    rcases Nat.mod_two_eq_zero_or_one (Nat.ofDigits k w) with h | h
    · exact ⟨0, by simpa using (od_out hk ho 1 0 (by norm_num) (Or.inl ⟨rfl, rfl⟩) w hw).2 h⟩
    · exact ⟨1, by simpa using (od_out hk ho 3 1 (by norm_num) (Or.inr ⟨rfl, rfl⟩) w hw).2 h⟩
  · intro w hw i o hio
    fin_cases i
    · exact (od_out hk ho 1 0 (by norm_num) (Or.inl ⟨rfl, rfl⟩) w hw).1 o (by simpa using hio)
    · exact (od_out hk ho 3 1 (by norm_num) (Or.inr ⟨rfl, rfl⟩) w hw).1 o (by simpa using hio)


end Collatz.Buchi.R3.H4
