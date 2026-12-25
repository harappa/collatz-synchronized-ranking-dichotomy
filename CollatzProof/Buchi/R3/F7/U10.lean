import CollatzProof.Buchi.R3.F7.Defs

/-!
# Module `F7.U10` of `R3/F7`

Proofs of the lemmas of module `F7.U10`.

Proofs for example `F7.rel_*` (`rel_i_stmt` to `rel_reading_stmt`).

* (i) Halting: since $g_h(x) + 1 = 3(x+1)/2$ for odd $x$, induction on $a$ with $2^a \nmid x + 1$.
* (ii) The abstraction graph is only the loop $1 \to 1$, with $A/d = 3/2$. From $\neg$(c), by `condB_to_condC` and
  `condA_to_condB`, $\neg$(b) and $\neg$(a).
* (iii) Automaticity: $R_h(y, x) \iff 2y = 3x + 1$ is recognized by an automaton reading from the low end whose states are the carries
  $c \in \{-1, 0, 1, 2\}$ (invariant $c_0 + 3X - 2Y = c_L k^L$, acceptance at $c_L = 0$;
  the Büchi–Bruyère theorem is not used). Well-foundedness by induction on $a$ with $2^a \nmid x + 1$ (one step of $R_h$ decreases $a$ by one).
* The reading: $g_h$ and $R_h$ satisfy all the hypotheses, and neither (b) nor (c) holds.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

/-! ## Basic shape of the map $g_h$ -/

lemma u10_br_cls (x : ℕ) :
    gh.br (gh.cls x) = if x % 2 = 1 then some ⟨3, 1, 2⟩ else none := rfl

lemma u10_activeClass_iff (x : ℕ) : gh.ActiveClass (gh.cls x) ↔ x % 2 = 1 := by
  unfold FMap.ActiveClass
  rw [u10_br_cls]
  split_ifs with h <;> simp [h]

lemma u10_step_odd {x : ℕ} (hx : x % 2 = 1) : gh.step x = (3 * x + 1) / 2 := by
  unfold FMap.step
  rw [u10_br_cls]
  simp only [hx, ↓reduceIte]
  omega

/-- If $2^{a+1} \nmid x + 1$ and $2y = 3x + 1$, then $2^a \nmid y + 1$ ($2(y+1) = 3(x+1)$). -/
lemma u10_not_dvd {a x y : ℕ} (hx : ¬ 2 ^ (a + 1) ∣ x + 1) (hy : 2 * y = 3 * x + 1) :
    ¬ 2 ^ a ∣ y + 1 := by
  intro h
  apply hx
  have h1 : 2 ^ (a + 1) ∣ 3 * (x + 1) := by
    have e : 3 * (x + 1) = (y + 1) * 2 := by omega
    rw [e, pow_succ]
    exact mul_dvd_mul_right h 2
  have hcop : Nat.Coprime (2 ^ (a + 1)) 3 :=
    Nat.Coprime.pow_left _ (by decide)
  exact hcop.dvd_of_dvd_mul_left h1

lemma u10_not_dvd_self (x : ℕ) : ¬ 2 ^ (x + 1) ∣ x + 1 := by
  intro h
  have := Nat.le_of_dvd (by omega) h
  have h2 : x + 1 < 2 ^ (x + 1) := Nat.lt_two_pow_self
  omega

/-! ## (i) Halting -/

lemma u10_halts : ∀ (a x : ℕ), ¬ 2 ^ a ∣ x + 1 → 1 ≤ x → gh.Halts x := by
  intro a
  induction a with
  | zero => intro x h _; simp at h
  | succ a ih =>
    intro x hx hx1
    by_cases hpar : x % 2 = 1
    · have hy := u10_step_odd hpar
      have h2 : 2 * gh.step x = 3 * x + 1 := by omega
      obtain ⟨j, hj, hend⟩ := ih (gh.step x) (u10_not_dvd hx h2) (by omega)
      refine ⟨j + 1, ?_, ?_⟩
      · intro i hi
        rcases i with _ | i
        · exact ⟨hx1, (u10_activeClass_iff x).2 hpar⟩
        · rw [Function.iterate_succ_apply]
          exact hj i (by omega)
      · rw [Function.iterate_succ_apply]
        exact hend
    · refine ⟨0, fun i hi => absurd hi (by omega), ?_⟩
      simp only [Function.iterate_zero, id]
      rw [u10_br_cls]
      simp only [hpar, ↓reduceIte]

/-- `F7.rel_*` (i). -/
theorem rel_i : rel_i_stmt := fun x hx => u10_halts (x + 1) x (u10_not_dvd_self x) hx

/-! ## (ii) The abstraction graph -/

lemma u10_activeClass (s : Fin 2) : gh.ActiveClass s ↔ (s : ℕ) = 1 := by
  fin_cases s <;> simp [FMap.ActiveClass, gh]

lemma u10_edge (s t : Fin 2) : gh.Edge s t ↔ ((s : ℕ) = 1 ∧ (t : ℕ) = 1) := by
  fin_cases s <;> fin_cases t <;> simp [FMap.Edge, FMap.ActiveClass, gh, Int.modEq_one]

lemma u10_closedWalk : gh.ClosedWalk 1 (fun _ => 1) :=
  ⟨le_rfl, rfl, fun _ _ => (u10_edge 1 1).2 ⟨rfl, rfl⟩⟩

lemma u10_prodA : gh.prodA 1 (fun _ => 1) = 3 := by
  simp [FMap.prodA, FMap.coefA, gh]

lemma u10_prodD : gh.prodD 1 (fun _ => 1) = 2 := by
  simp [FMap.prodD, FMap.coefD, gh]

lemma u10_not_condC : ¬ gh.CondC := by
  intro h
  have := h 1 _ u10_closedWalk
  rw [u10_prodA, u10_prodD] at this
  omega

lemma u10_not_condB : ¬ gh.CondB := fun h => u10_not_condC (FMap.condB_to_condC gh h)

lemma u10_not_condA : ¬ gh.CondA := fun h => u10_not_condB (FMap.condA_to_condB gh h)

/-- `F7.rel_*` (ii). -/
theorem rel_ii : rel_ii_stmt :=
  ⟨u10_activeClass, u10_edge, u10_closedWalk, u10_prodA, u10_prodD, u10_not_condC,
    u10_not_condA, u10_not_condB⟩

/-! ## (iii) Automaticity: an automaton reading from the low end whose states are the carries -/

/-- Encoding of the carry $c \in \{-1, 0, 1, 2\}$ (outside the range, the dead state `none`). -/
def u10_enc (c : ℤ) : Option (Fin 4) :=
  if h : -1 ≤ c ∧ c ≤ 2 then some ⟨(c + 1).toNat, by omega⟩ else none

/-- Reading a state: `i` is the carry `i - 1`. -/
def u10_dec (i : Fin 4) : ℤ := ((i : ℕ) : ℤ) - 1

/-- The automaton recognizing $2y = 3x + 1$ in base `k` (letters `(digit of y, digit of x)`). The state `some i` is
the carry $c = i - 1$: for the low $i$ digits read, $1 + 3(x \bmod k^i) - 2(y \bmod k^i) = c\,k^i$.
Reading the digits `(a, b)` gives $v = c + 3b - 2a$; if $k \mid v$ then $c' = v/k$, otherwise the run dies. Acceptance is $c = 0$. -/
def u10_relDFA (k : ℕ) : DFA (ℕ × ℕ) (Option (Fin 4)) where
  step s p :=
    match s with
    | none => none
    | some i =>
      if p.1 < k ∧ p.2 < k ∧ (k : ℤ) ∣ u10_dec i + 3 * (p.2 : ℤ) - 2 * (p.1 : ℤ) then
        u10_enc ((u10_dec i + 3 * (p.2 : ℤ) - 2 * (p.1 : ℤ)) / k)
      else none
  start := u10_enc 1
  accept := {u10_enc 0}

lemma u10_enc_spec {c : ℤ} (h1 : -1 ≤ c) (h2 : c ≤ 2) :
    ∃ i, u10_enc c = some i ∧ u10_dec i = c := by
  refine ⟨⟨(c + 1).toNat, by omega⟩, ?_, ?_⟩
  · simp [u10_enc, h1, h2]
  · simp only [u10_dec]; omega

lemma u10_enc_eq_zero_iff {c : ℤ} (h1 : -1 ≤ c) (h2 : c ≤ 2) : u10_enc c = u10_enc 0 ↔ c = 0 := by
  constructor
  · intro h
    have h0 : u10_enc 0 = some ⟨1, by norm_num⟩ := by simp [u10_enc]
    rw [h0] at h
    simp only [u10_enc, h1, h2, and_self, dite_true, Option.some.injEq, Fin.mk.injEq] at h
    omega
  · rintro rfl; rfl

lemma u10_evalFrom_none (k : ℕ) (w : List (ℕ × ℕ)) : (u10_relDFA k).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [DFA.evalFrom_cons]; exact ih

lemma u10_enc_zero_ne_none : u10_enc 0 ≠ none := by simp [u10_enc]

/-- Characterization of the run: reading the word `w` from a carry $c$ in the range reaches $c = 0$ ⟺ all digits are $< k$ and
$c + 3X - 2Y = 0$ ($X$, $Y$ are the values of the two tracks). -/
lemma u10_run (k : ℕ) (hk : 2 ≤ k) : ∀ (w : List (ℕ × ℕ)) (c : ℤ), -1 ≤ c → c ≤ 2 →
    ((u10_relDFA k).evalFrom (u10_enc c) w = u10_enc 0 ↔
      (∀ p ∈ w, p.1 < k ∧ p.2 < k) ∧
        c + 3 * ((Nat.ofDigits k (w.map Prod.snd) : ℕ) : ℤ) - 2 * ((Nat.ofDigits k (w.map Prod.fst) : ℕ) : ℤ) = 0) := by
  intro w
  induction w with
  | nil =>
    intro c h1 h2
    simp only [DFA.evalFrom_nil, List.map_nil, Nat.ofDigits_nil, List.not_mem_nil, Nat.cast_zero]
    rw [u10_enc_eq_zero_iff h1 h2]
    simp
  | cons p w ih =>
    intro c h1 h2
    obtain ⟨i, hi, hdi⟩ := u10_enc_spec h1 h2
    rw [DFA.evalFrom_cons, hi]
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
    simp only [List.map_cons, Nat.ofDigits_cons, List.mem_cons, forall_eq_or_imp, Nat.cast_add,
      Nat.cast_mul]
    by_cases hc : p.1 < k ∧ p.2 < k ∧ (k : ℤ) ∣ u10_dec i + 3 * (p.2 : ℤ) - 2 * (p.1 : ℤ)
    · obtain ⟨ha, hb, c', hc'⟩ := hc
      have hstep : (u10_relDFA k).step (some i) p = u10_enc c' := by
        simp only [u10_relDFA]
        have hdv : (k : ℤ) ∣ u10_dec i + 3 * (p.2 : ℤ) - 2 * (p.1 : ℤ) := ⟨c', hc'⟩
        simp only [ha, hb, hdv, and_self, ↓reduceIte]
        rw [hc', Int.mul_ediv_cancel_left _ (ne_of_gt hk0)]
      rw [hstep]
      rw [hdi] at hc'
      have ha' : (p.1 : ℤ) + 1 ≤ k := by exact_mod_cast ha
      have hb' : (p.2 : ℤ) + 1 ≤ k := by exact_mod_cast hb
      have hp1 : (0 : ℤ) ≤ p.1 := by positivity
      have hp2 : (0 : ℤ) ≤ p.2 := by positivity
      have hc1 : -1 ≤ c' := by nlinarith
      have hc2 : c' ≤ 2 := by nlinarith
      rw [ih c' hc1 hc2]
      set X : ℤ := ((Nat.ofDigits k (w.map Prod.snd) : ℕ) : ℤ)
      set Y : ℤ := ((Nat.ofDigits k (w.map Prod.fst) : ℕ) : ℤ)
      have e : c + 3 * ((p.2 : ℤ) + k * X) - 2 * ((p.1 : ℤ) + k * Y) = k * (c' + 3 * X - 2 * Y) := by
        linear_combination hc'
      rw [e, mul_eq_zero]
      simp only [ha, hb, true_and, ne_of_gt hk0, false_or]
    · have hstep : (u10_relDFA k).step (some i) p = none := by
        simp only [u10_relDFA]
        simp only [hc, ↓reduceIte]
      rw [hstep, u10_evalFrom_none]
      simp only [u10_enc_zero_ne_none.symm, false_iff, not_and]
      intro hab hw
      apply hc
      refine ⟨hab.1.1, hab.1.2, ?_⟩
      rw [hdi]
      refine ⟨-(3 * ((Nat.ofDigits k (w.map Prod.snd) : ℕ) : ℤ) - 2 * ((Nat.ofDigits k (w.map Prod.fst) : ℕ) : ℤ)), ?_⟩
      linear_combination hw

lemma u10_mem_digits_pad {k n L : ℕ} (hk : 2 ≤ k) {d : ℕ}
    (h : d ∈ Nat.digits k n ++ List.replicate L 0) : d < k := by
  rcases List.mem_append.mp h with h | h
  · exact Nat.digits_lt_base (by omega) h
  · rw [List.eq_of_mem_replicate h]; omega

lemma u10_recognized (k : ℕ) (hk : 2 ≤ k) : RelRecognizedBy k Rh (u10_relDFA k) := by
  intro y x
  rw [DFA.mem_accepts]
  change (u10_relDFA k).evalFrom (u10_enc 1) (encPair k y x) ∈ ({u10_enc 0} : Set _) ↔ Rh y x
  rw [Set.mem_singleton_iff, u10_run k hk _ 1 (by norm_num) (by norm_num),
    map_fst_encPair, map_snd_encPair, Nat.ofDigits_append_replicate_zero,
    Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits, Nat.ofDigits_digits]
  have hdig : ∀ p ∈ encPair k y x, p.1 < k ∧ p.2 < k := by
    intro p hp
    refine ⟨?_, ?_⟩
    · have := List.mem_map_of_mem (f := Prod.fst) hp
      rw [map_fst_encPair] at this
      exact u10_mem_digits_pad hk this
    · have := List.mem_map_of_mem (f := Prod.snd) hp
      rw [map_snd_encPair] at this
      exact u10_mem_digits_pad hk this
  rw [and_iff_right hdig]
  unfold Rh
  omega

/-! ## (iii) Irreflexivity, well-foundedness, descent at every step -/

lemma u10_irrefl (x : ℕ) : ¬ Rh x x := by
  rintro ⟨-, h⟩; omega

lemma u10_acc : ∀ (a x : ℕ), ¬ 2 ^ a ∣ x + 1 → Acc Rh x := by
  intro a
  induction a with
  | zero => intro x h; simp at h
  | succ a ih =>
    intro x hx
    exact Acc.intro x fun y hy => ih y (u10_not_dvd hx hy.2)

lemma u10_wf : WellFounded Rh := ⟨fun x => u10_acc (x + 1) x (u10_not_dvd_self x)⟩

lemma u10_step_rel (x : ℕ) (hx : gh.Active x) : Rh (gh.step x) x := by
  have hpar : x % 2 = 1 := (u10_activeClass_iff x).1 hx.2
  rw [u10_step_odd hpar]
  exact ⟨hpar, by omega⟩

/-- `F7.rel_*` (iii). -/
theorem rel_iii : rel_iii_stmt :=
  ⟨fun k hk => ⟨Option (Fin 4), inferInstance, u10_relDFA k, u10_recognized k hk⟩,
    u10_irrefl, u10_wf, u10_step_rel⟩

/-! ## The reading -/

/-- The reading of `F7.rel_*`. -/
theorem rel_reading : rel_reading_stmt := by
  intro h
  rcases h 2 gh Rh rel_iii.1 u10_irrefl u10_wf u10_step_rel with hb | hc
  · exact u10_not_condB hb
  · exact u10_not_condC hc

end Collatz.Buchi.R3.F7
