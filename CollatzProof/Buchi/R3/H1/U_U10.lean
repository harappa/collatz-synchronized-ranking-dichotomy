import CollatzProof.Buchi.R3.H1.U_U9

/-!
# `R3/H1`, module `U_U10`

The answer in the form of a relation (the "answers to the questions of the accompanying paper", every base $k \ge 2$). Main theorem `sharp_answer`.


Outline:
* The machine for the inequality $a y + c_1 < b x + c_2$ (`UU10.ltLinDFA`): from the low digits, split the value $V = q + bX - aY$ as
  $V = q'k^n + \rho$ ($0 \le \rho < k^n$), and keep the upper part $q' \in [-B, B]$ and a flag "$\rho > 0$?" in the state.
  After reading, $V > 0$ if $q' \ge 1$, or if $q' = 0$ and the flag is set. A rework of `F34.l4_linDFA` (the equation).
* The residue on the left track comes from a machine that swaps the tracks (`UU10.swapDFA`) and `F34.l4_rec_mod`.
* `sharp_answer` is the pullback $\Phi(y) < \Phi(x)$ of $\Phi(n) = a_{n \bmod 2^J}n$ from the corollary (`y5_2`, 1 ⇒ 3).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.F34

namespace UU10

/-! ## Swapping the tracks -/

/-- The machine reading the pair with the tracks swapped. -/
def swapDFA {σ : Type} (N : DFA (ℕ × ℕ) σ) : DFA (ℕ × ℕ) σ where
  step z p := N.step z p.swap
  start := N.start
  accept := N.accept

lemma swap_evalFrom {σ : Type} (N : DFA (ℕ × ℕ) σ) :
    ∀ (w : List (ℕ × ℕ)) (z : σ), (swapDFA N).evalFrom z w = N.evalFrom z (w.map Prod.swap) := by
  intro w
  induction w with
  | nil => intro z; rfl
  | cons p w ih =>
    intro z
    rw [DFA.evalFrom_cons, ih, List.map_cons, DFA.evalFrom_cons]
    rfl

lemma rec_swap {k : ℕ} {R : ℕ → ℕ → Prop} (hR : l4_Rec k R) : l4_Rec k (fun y x => R x y) := by
  obtain ⟨σ, hσ, N, hN⟩ := hR
  refine ⟨σ, hσ, swapDFA N, fun y x => ?_⟩
  have h := hN x y
  rw [DFA.mem_accepts] at h ⊢
  unfold DFA.eval at h ⊢
  rw [swap_evalFrom, encPair_swap]
  exact h

/-! ## The machine for a linear inequality -/

/-- One step: $t = q + b\,(\text{digit of } x) - a\,(\text{digit of } y)$; the upper part is $\lfloor t/k\rfloor$, and the flag is set if $t \bmod k \ne 0$. -/
def ltLinStep (k a b B : ℕ) (z : Set.Icc (-(B : ℤ)) B × Bool) (p : ℕ × ℕ) :
    Set.Icc (-(B : ℤ)) B × Bool :=
  (if h : -(B : ℤ) ≤ ((z.1 : ℤ) + b * p.2 - a * p.1) / k ∧ ((z.1 : ℤ) + b * p.2 - a * p.1) / k ≤ B
    then ⟨((z.1 : ℤ) + b * p.2 - a * p.1) / k, h⟩ else z.1,
   if ((z.1 : ℤ) + b * p.2 - a * p.1) % k = 0 then z.2 else true)

/-- The machine for a linear inequality. -/
def ltLinDFA (k a b B : ℕ) (q0 : Set.Icc (-(B : ℤ)) B) : DFA (ℕ × ℕ) (Set.Icc (-(B : ℤ)) B × Bool) where
  step := ltLinStep k a b B
  start := (q0, false)
  accept := {z | 1 ≤ (z.1 : ℤ) ∨ ((z.1 : ℤ) = 0 ∧ z.2 = true)}

/-- The invariant of the machine: $q + bX - aY = q'k^n + \rho$, $0 \le \rho < k^n$, and the flag is "$\rho > 0$, or the initial flag". -/
lemma ltLin_run (k a b B : ℕ) (hk : 2 ≤ k) (haB : a ≤ B) (hbB : b ≤ B) (q0 : Set.Icc (-(B : ℤ)) B) :
    ∀ (w : List (ℕ × ℕ)), (∀ p ∈ w, p.1 < k ∧ p.2 < k) →
      ∀ (q : Set.Icc (-(B : ℤ)) B) (f : Bool),
        ∃ ρ : ℤ, 0 ≤ ρ ∧ ρ < (k : ℤ) ^ w.length ∧
          (q : ℤ) + b * (Nat.ofDigits k (w.map Prod.snd) : ℕ) - a * (Nat.ofDigits k (w.map Prod.fst) : ℕ) =
            (((ltLinDFA k a b B q0).evalFrom (q, f) w).1 : ℤ) * (k : ℤ) ^ w.length + ρ ∧
          (((ltLinDFA k a b B q0).evalFrom (q, f) w).2 = true ↔ (0 < ρ ∨ f = true)) := by
  have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  intro w
  induction w with
  | nil =>
    intro _ q f
    refine ⟨0, le_rfl, by simp, ?_, ?_⟩
    · simp [DFA.evalFrom_nil]
    · simp [DFA.evalFrom_nil]
  | cons p w ih =>
    intro hw q f
    have hp := hw p List.mem_cons_self
    have hw' : ∀ p ∈ w, p.1 < k ∧ p.2 < k := fun p' hp' => hw p' (List.mem_cons_of_mem _ hp')
    set t : ℤ := (q : ℤ) + b * p.2 - a * p.1 with ht
    -- The range of the upper part
    have hq1 := q.2.1
    have hq2 := q.2.2
    have hp1 : (0 : ℤ) ≤ p.1 := Int.natCast_nonneg _
    have hp2 : (0 : ℤ) ≤ p.2 := Int.natCast_nonneg _
    have hp1k : (p.1 : ℤ) ≤ k - 1 := by have := hp.1; omega
    have hp2k : (p.2 : ℤ) ≤ k - 1 := by have := hp.2; omega
    have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg _
    have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg _
    have haB' : (a : ℤ) ≤ B := by exact_mod_cast haB
    have hbB' : (b : ℤ) ≤ B := by exact_mod_cast hbB
    have e1 : (a : ℤ) * p.1 ≤ B * (k - 1) := mul_le_mul haB' hp1k hp1 (by linarith)
    have e2 : (b : ℤ) * p.2 ≤ B * (k - 1) := mul_le_mul hbB' hp2k hp2 (by linarith)
    have e3 : (0 : ℤ) ≤ a * p.1 := mul_nonneg ha0 hp1
    have e4 : (0 : ℤ) ≤ b * p.2 := mul_nonneg hb0 hp2
    have hdm := Int.mul_ediv_add_emod t k
    have hm0 : 0 ≤ t % k := Int.emod_nonneg t hkpos.ne'
    have hm1 : t % k < k := Int.emod_lt_of_pos t hkpos
    have hrange : -(B : ℤ) ≤ t / k ∧ t / k ≤ B := by
      constructor
      · by_contra hneg
        push Not at hneg
        have : (k : ℤ) * (t / k) ≤ (k : ℤ) * (-(B : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left (by omega) hkpos.le
        nlinarith
      · by_contra hpos
        push Not at hpos
        have : (k : ℤ) * ((B : ℤ) + 1) ≤ (k : ℤ) * (t / k) :=
          mul_le_mul_of_nonneg_left (by omega) hkpos.le
        nlinarith
    have hstep : (ltLinDFA k a b B q0).step (q, f) p =
        (⟨t / k, hrange⟩, if t % k = 0 then f else true) := by
      show ltLinStep k a b B (q, f) p = _
      simp only [ltLinStep]
      rw [dif_pos hrange]
    rw [DFA.evalFrom_cons, hstep]
    obtain ⟨ρ, hρ0, hρ1, hV, hflag⟩ := ih hw' ⟨t / k, hrange⟩ (if t % k = 0 then f else true)
    set z' := (ltLinDFA k a b B q0).evalFrom (⟨t / k, hrange⟩, if t % k = 0 then f else true) w
    refine ⟨k * ρ + t % k, by positivity, ?_, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      have : ρ ≤ (k : ℤ) ^ w.length - 1 := by omega
      nlinarith
    · simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, Nat.cast_add, Nat.cast_mul]
      simp only at hV
      rw [pow_succ]
      linear_combination (k : ℤ) * hV - hdm - ht
    · rw [hflag]
      have hpos : 0 < (k : ℤ) * ρ + t % k ↔ 0 < ρ ∨ t % k ≠ 0 := by
        constructor
        · intro h
          by_contra hc
          push Not at hc
          rw [hc.2] at h
          nlinarith [hc.1]
        · rintro (h | h)
          · nlinarith
          · have : 0 < t % k := lt_of_le_of_ne hm0 (Ne.symm h)
            nlinarith
      rw [hpos]
      by_cases hz : t % k = 0 <;> simp [hz]

end UU10

/-- Linear inequalities $a y + c_1 < b x + c_2$ are recognized with least-significant-digit alignment in every base $k \ge 2$ (the inequality version of `F34.l4_rec_lin`). -/
lemma rec_lin_lt {k : ℕ} (hk : 2 ≤ k) (a b c₁ c₂ : ℕ) :
    R3.F34.l4_Rec k (fun y x => a * y + c₁ < b * x + c₂) := by
  set B : ℕ := a + b + c₁ + c₂ with hB
  have hr0 : ((c₂ : ℤ) - c₁) ∈ Set.Icc (-(B : ℤ)) B := by
    constructor <;> push_cast [hB] <;> omega
  refine ⟨_, inferInstance, UU10.ltLinDFA k a b B ⟨(c₂ : ℤ) - c₁, hr0⟩, fun y x => ?_⟩
  rw [DFA.mem_accepts]
  unfold DFA.eval
  have hdig := encPair_digits_lt hk y x
  have hX : Nat.ofDigits k ((encPair k y x).map Prod.snd) = x := by
    rw [map_snd_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hY : Nat.ofDigits k ((encPair k y x).map Prod.fst) = y := by
    rw [map_fst_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  obtain ⟨ρ, hρ0, hρ1, hV, hflag⟩ :=
    UU10.ltLin_run k a b B hk (by omega) (by omega) ⟨(c₂ : ℤ) - c₁, hr0⟩ (encPair k y x) hdig
      ⟨(c₂ : ℤ) - c₁, hr0⟩ false
  rw [hX, hY] at hV
  simp only [Bool.false_eq_true, or_false] at hflag
  show (UU10.ltLinDFA k a b B ⟨(c₂ : ℤ) - c₁, hr0⟩).evalFrom ((⟨(c₂ : ℤ) - c₁, hr0⟩, false))
      (encPair k y x) ∈ {z | 1 ≤ (z.1 : ℤ) ∨ ((z.1 : ℤ) = 0 ∧ z.2 = true)} ↔ _
  rw [Set.mem_setOf_eq, hflag]
  set n := (encPair k y x).length
  set q' : ℤ := (((UU10.ltLinDFA k a b B ⟨(c₂ : ℤ) - c₁, hr0⟩).evalFrom
    (⟨(c₂ : ℤ) - c₁, hr0⟩, false) (encPair k y x)).1 : ℤ)
  have hkn : (0 : ℤ) < (k : ℤ) ^ n := by positivity
  simp only at hV
  have key : a * y + c₁ < b * x + c₂ ↔ (0 : ℤ) < q' * (k : ℤ) ^ n + ρ := by
    rw [← hV]
    constructor
    · intro h
      have : ((a * y + c₁ : ℕ) : ℤ) < ((b * x + c₂ : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at this
      linarith
    · intro h
      have : ((a * y + c₁ : ℕ) : ℤ) < ((b * x + c₂ : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
  show _ ↔ a * y + c₁ < b * x + c₂
  rw [key]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · nlinarith
    · rw [h]; linarith
  · intro h
    rcases lt_trichotomy q' 0 with hq | hq | hq
    · exfalso
      have : q' * (k : ℤ) ^ n ≤ -((k : ℤ) ^ n) := by nlinarith
      linarith
    · right; refine ⟨hq, ?_⟩; rw [hq] at h; linarith
    · left; omega

/-- The pullback of a rank proportional per class is recognized in every base $k \ge 2$. -/
lemma rec_classProp_lt {k : ℕ} (hk : 2 ≤ k) {Q : ℕ} (hQ : 1 ≤ Q) (a : ℕ → ℕ) :
    R3.F34.l4_Rec k (fun y x => a (y % Q) * y < a (x % Q) * x) := by
  have hinner : ∀ s, s < Q → l4_Rec k (fun y x => ∃ s', s' < Q ∧
      (y % Q = s' ∧ (x % Q = s ∧ a s' * y + 0 < a s * x + 0))) := by
    intro s hs
    refine l4_rec_bigor (fun s' y x => y % Q = s' ∧ (x % Q = s ∧ a s' * y + 0 < a s * x + 0)) Q
      (fun s' hs' => ?_)
    exact l4_rec_and (UU10.rec_swap (l4_rec_mod hk hQ s' hs'))
      (l4_rec_and (l4_rec_mod hk hQ s hs) (rec_lin_lt hk (a s') (a s) 0 0))
  have h := l4_rec_bigor (k := k) (fun s y x => ∃ s', s' < Q ∧
      (y % Q = s' ∧ (x % Q = s ∧ a s' * y + 0 < a s * x + 0))) Q hinner
  refine l4_rec_congr (fun y x => ?_) h
  constructor
  · rintro ⟨s, -, s', -, rfl, rfl, h⟩
    simpa using h
  · intro h
    exact ⟨x % Q, Nat.mod_lt _ (by omega), y % Q, Nat.mod_lt _ (by omega), rfl, rfl, by simpa using h⟩

/-- Accompanying result: answers the question at the end of Section 7 of the second revision of the paper (in the paper: `Root.paper_outside_pow2_multiplier_answer`) in every base $k \ge 2$. -/
theorem sharp_answer : sharp_answer_stmt := by
  intro K G hP hreach k hk
  obtain ⟨J, a, -, F, hF⟩ := (y5_2 K G hP).2.1.mp ((y5_2 K G hP).1.mp hreach)
  let a' : ℕ → ℕ := fun m => if h : m < 2 ^ J then a ⟨m, h⟩ else 0
  have ha' : ∀ n, a' (n % 2 ^ J) = a (G.clsJ J n) := by
    intro n
    simp only [a', PMap.clsJ, dif_pos (Nat.mod_lt n (pow_pos two_pos J))]
  refine ⟨fun y x => a (G.clsJ J y) * y < a (G.clsJ J x) * x, ?_, ?_, ?_, F, hF⟩
  · obtain ⟨σ, hσ, N, hN⟩ := l4_rec_congr (fun y x => by rw [ha', ha'])
      (rec_classProp_lt hk (Q := 2 ^ J) Nat.one_le_two_pow a')
    exact ⟨σ, hσ, N, hN⟩
  · intro x y z h1 h2
    exact lt_trans h1 h2
  · exact InvImage.wf (fun n => a (G.clsJ J n) * n) wellFounded_lt

end Collatz.Buchi.R3.H1
