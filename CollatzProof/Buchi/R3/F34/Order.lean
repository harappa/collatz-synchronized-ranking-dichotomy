import CollatzProof.Buchi.R3.F34.Statements
import Mathlib.Computability.NFA

/-!
# Proof of the order propositions (accompanying paper)

The statements are `orderRecLow_stmt`, `orderWF_stmt`, `orderK_stmt`, `orderK0_stmt`,
`orderExists_stmt`, `orderExistsAll_stmt` in `Statements.lean`.

Outline:
1. Closure of recognition: negation, conjunction, disjunction, finite disjunctions (two machines read the same word `encPair k y x` side by side).
2. A linear equation `a y + c₁ = b x + c₂` (natural-number coefficients) is recognized, in every base `k ≥ 2`, by a machine that tracks from the low digits
   the carry of the difference (an integer in `[-B, B]`). `x = m` is a special case.
3. The residue condition `x mod Q = s` is recognized by a machine that tracks the residue and the power of `k` in `ZMod Q`.
4. The graph of `T^j` is recognized from 2 and 3 through the classwise formula `2^j T^j(x) = 3^(η s) x + β s` (`s = x mod 2^j`).
5. Well-foundedness: the rank is the first time at which the orbit reaches a value at most 2. Conversely, a minimal element of the set of orbit points.
Transitivity is not used.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F34

open Collatz.Buchi

/-! ## 1. Closure of recognition -/

/-- Recognized by a finite automaton in base `k` with least-significant-digit alignment. -/
def l4_Rec (k : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ), RelRecognizedBy k R N

lemma l4_rec_congr {k : ℕ} {R R' : ℕ → ℕ → Prop} (h : ∀ y x, R y x ↔ R' y x)
    (hR : l4_Rec k R) : l4_Rec k R' := by
  obtain ⟨σ, hσ, N, hN⟩ := hR
  exact ⟨σ, hσ, N, fun y x => (hN y x).trans (h y x)⟩

lemma l4_rec_not {k : ℕ} {R : ℕ → ℕ → Prop} (hR : l4_Rec k R) :
    l4_Rec k (fun y x => ¬ R y x) := by
  obtain ⟨σ, hσ, N, hN⟩ := hR
  refine ⟨σ, hσ, ⟨N.step, N.start, N.acceptᶜ⟩, fun y x => ?_⟩
  have h := hN y x
  rw [DFA.mem_accepts] at h ⊢
  exact (Set.mem_compl_iff _ _).trans (not_congr h)

/-- The machine running two machines side by side. -/
def l4_prod {σ₁ σ₂ : Type} (N₁ : DFA (ℕ × ℕ) σ₁) (N₂ : DFA (ℕ × ℕ) σ₂)
    (acc : Set (σ₁ × σ₂)) : DFA (ℕ × ℕ) (σ₁ × σ₂) where
  step z p := (N₁.step z.1 p, N₂.step z.2 p)
  start := (N₁.start, N₂.start)
  accept := acc

lemma l4_prod_evalFrom {σ₁ σ₂ : Type} (N₁ : DFA (ℕ × ℕ) σ₁) (N₂ : DFA (ℕ × ℕ) σ₂)
    (acc : Set (σ₁ × σ₂)) :
    ∀ (w : List (ℕ × ℕ)) (z : σ₁ × σ₂),
      (l4_prod N₁ N₂ acc).evalFrom z w = (N₁.evalFrom z.1 w, N₂.evalFrom z.2 w) := by
  intro w
  induction w with
  | nil => intro z; simp [DFA.evalFrom_nil]
  | cons p w ih =>
    intro z
    rw [DFA.evalFrom_cons, ih, DFA.evalFrom_cons, DFA.evalFrom_cons]
    rfl

lemma l4_prod_eval {σ₁ σ₂ : Type} (N₁ : DFA (ℕ × ℕ) σ₁) (N₂ : DFA (ℕ × ℕ) σ₂)
    (acc : Set (σ₁ × σ₂)) (w : List (ℕ × ℕ)) :
    (l4_prod N₁ N₂ acc).eval w = (N₁.eval w, N₂.eval w) :=
  l4_prod_evalFrom N₁ N₂ acc w _

lemma l4_rec_and {k : ℕ} {R₁ R₂ : ℕ → ℕ → Prop} (h₁ : l4_Rec k R₁) (h₂ : l4_Rec k R₂) :
    l4_Rec k (fun y x => R₁ y x ∧ R₂ y x) := by
  obtain ⟨σ₁, hσ₁, N₁, hN₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, N₂, hN₂⟩ := h₂
  refine ⟨σ₁ × σ₂, inferInstance, l4_prod N₁ N₂ {z | z.1 ∈ N₁.accept ∧ z.2 ∈ N₂.accept},
    fun y x => ?_⟩
  have e1 := hN₁ y x
  have e2 := hN₂ y x
  rw [DFA.mem_accepts] at e1 e2 ⊢
  rw [l4_prod_eval]
  exact and_congr e1 e2

lemma l4_rec_or {k : ℕ} {R₁ R₂ : ℕ → ℕ → Prop} (h₁ : l4_Rec k R₁) (h₂ : l4_Rec k R₂) :
    l4_Rec k (fun y x => R₁ y x ∨ R₂ y x) := by
  obtain ⟨σ₁, hσ₁, N₁, hN₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, N₂, hN₂⟩ := h₂
  refine ⟨σ₁ × σ₂, inferInstance, l4_prod N₁ N₂ {z | z.1 ∈ N₁.accept ∨ z.2 ∈ N₂.accept},
    fun y x => ?_⟩
  have e1 := hN₁ y x
  have e2 := hN₂ y x
  rw [DFA.mem_accepts] at e1 e2 ⊢
  rw [l4_prod_eval]
  exact or_congr e1 e2

lemma l4_rec_false (k : ℕ) : l4_Rec k (fun _ _ => False) :=
  ⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, fun _ _ => by
    rw [DFA.mem_accepts]; simp⟩

/-- Finite disjunctions. -/
lemma l4_rec_bigor {k : ℕ} (P : ℕ → ℕ → ℕ → Prop) :
    ∀ n, (∀ s, s < n → l4_Rec k (P s)) → l4_Rec k (fun y x => ∃ s, s < n ∧ P s y x) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact l4_rec_congr (fun y x => by simp) (l4_rec_false k)
  | succ n ih =>
    intro hP
    have h1 := ih (fun s hs => hP s (by omega))
    have h2 := hP n (by omega)
    refine l4_rec_congr (fun y x => ?_) (l4_rec_or h1 h2)
    constructor
    · rintro (⟨s, hs, h⟩ | h)
      · exact ⟨s, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨s, hs, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · exact Or.inl ⟨s, hs, h⟩
      · exact Or.inr h

/-! ## 2. The machine for a linear equation (the carry as the state) -/

/-- One carry step: proceed if `t = r + b·(digit of x) - a·(digit of y)` is divisible by `k` and `t / k` lies in `[-B, B]`. -/
def l4_linStep (k a b B : ℕ) :
    Option (Set.Icc (-(B : ℤ)) B) → ℕ × ℕ → Option (Set.Icc (-(B : ℤ)) B)
  | none, _ => none
  | some r, p =>
    if h : (k : ℤ) ∣ (r : ℤ) + b * p.2 - a * p.1 ∧
        -(B : ℤ) ≤ ((r : ℤ) + b * p.2 - a * p.1) / k ∧ ((r : ℤ) + b * p.2 - a * p.1) / k ≤ B
    then some ⟨((r : ℤ) + b * p.2 - a * p.1) / k, h.2⟩ else none

/-- The machine for a linear equation. -/
def l4_linDFA (k a b B : ℕ) (r0 : Set.Icc (-(B : ℤ)) B) :
    DFA (ℕ × ℕ) (Option (Set.Icc (-(B : ℤ)) B)) where
  step := l4_linStep k a b B
  start := some r0
  accept := {z | z = some ⟨0, by constructor <;> omega⟩}

lemma l4_lin_none (k a b B : ℕ) (r0 : Set.Icc (-(B : ℤ)) B) :
    ∀ w : List (ℕ × ℕ), (l4_linDFA k a b B r0).evalFrom none w = none := by
  intro w
  induction w with
  | nil => rfl
  | cons p w ih => rw [DFA.evalFrom_cons]; exact ih

/-- The invariant of the carry machine. `X` is the right track (`x`), `Y` is the left track (`y`). -/
lemma l4_lin_run (k a b B : ℕ) (hk : 2 ≤ k) (haB : a ≤ B) (hbB : b ≤ B)
    (r0 : Set.Icc (-(B : ℤ)) B) :
    ∀ (w : List (ℕ × ℕ)), (∀ p ∈ w, p.1 < k ∧ p.2 < k) →
      ∀ (r : Set.Icc (-(B : ℤ)) B) (r' : Set.Icc (-(B : ℤ)) B),
        (l4_linDFA k a b B r0).evalFrom (some r) w = some r' ↔
          (b : ℤ) * (Nat.ofDigits k (w.map Prod.snd) : ℕ) + (r : ℤ)
              - a * (Nat.ofDigits k (w.map Prod.fst) : ℕ) = (k : ℤ) ^ w.length * (r' : ℤ) := by
  intro w
  induction w with
  | nil =>
    intro _ r r'
    simp only [DFA.evalFrom_nil, Option.some.injEq, List.map_nil, Nat.ofDigits_nil,
      Nat.cast_zero, mul_zero, zero_add, sub_zero, List.length_nil, pow_zero, one_mul]
    constructor
    · intro h; rw [h]
    · intro h; exact Subtype.ext h
  | cons p w ih =>
    intro hw r r'
    have hp := hw p List.mem_cons_self
    have hw' : ∀ p ∈ w, p.1 < k ∧ p.2 < k := fun p' hp' => hw p' (List.mem_cons_of_mem _ hp')
    rw [DFA.evalFrom_cons]
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons]
    set X := Nat.ofDigits k (w.map Prod.snd)
    set Y := Nat.ofDigits k (w.map Prod.fst)
    set t : ℤ := (r : ℤ) + b * p.2 - a * p.1 with ht
    have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
    have hfull : (b : ℤ) * ((p.2 + k * X : ℕ) : ℤ) + (r : ℤ) - a * ((p.1 + k * Y : ℕ) : ℤ) =
        t + k * ((b : ℤ) * X - a * Y) := by
      push_cast; rw [ht]; ring
    rw [hfull]
    by_cases hc : (k : ℤ) ∣ t ∧ -(B : ℤ) ≤ t / k ∧ t / k ≤ B
    · have hs : (l4_linDFA k a b B r0).step (some r) p = some ⟨t / k, hc.2⟩ := by
        show l4_linStep k a b B (some r) p = _
        simp only [l4_linStep]
        rw [dif_pos hc]
      rw [hs, ih hw' ⟨t / k, hc.2⟩ r']
      obtain ⟨q, hq⟩ := hc.1
      have htk : t / k = q := by rw [hq]; exact Int.mul_ediv_cancel_left _ hkpos.ne'
      simp only
      rw [htk, hq, pow_succ]
      constructor
      · intro h
        linear_combination (k : ℤ) * h
      · intro h
        have h2 : (k : ℤ) * ((b : ℤ) * X + q - a * Y) = (k : ℤ) * ((k : ℤ) ^ w.length * r') := by
          linear_combination h
        have := mul_left_cancel₀ hkpos.ne' h2
        linear_combination this
    · have hs : (l4_linDFA k a b B r0).step (some r) p = none := by
        show l4_linStep k a b B (some r) p = _
        simp only [l4_linStep]
        rw [dif_neg hc]
      rw [hs, l4_lin_none]
      simp only [reduceCtorEq, false_iff]
      intro h
      apply hc
      have hdvd : (k : ℤ) ∣ t := by
        refine ⟨(k : ℤ) ^ w.length * r' - ((b : ℤ) * X - a * Y), ?_⟩
        rw [pow_succ] at h
        linear_combination h
      refine ⟨hdvd, ?_⟩
      obtain ⟨q, hq⟩ := hdvd
      have htk : t / k = q := by rw [hq]; exact Int.mul_ediv_cancel_left _ hkpos.ne'
      rw [htk]
      have hr1 := r.2.1
      have hr2 := r.2.2
      have hp1 : (0 : ℤ) ≤ p.1 := Int.natCast_nonneg _
      have hp2 : (0 : ℤ) ≤ p.2 := Int.natCast_nonneg _
      have hp1k : (p.1 : ℤ) ≤ k - 1 := by have := hp.1; omega
      have hp2k : (p.2 : ℤ) ≤ k - 1 := by have := hp.2; omega
      have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg _
      have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg _
      have haB' : (a : ℤ) ≤ B := by exact_mod_cast haB
      have hbB' : (b : ℤ) ≤ B := by exact_mod_cast hbB
      have e1 : (a : ℤ) * p.1 ≤ B * (k - 1) :=
        mul_le_mul haB' hp1k hp1 (by linarith)
      have e2 : (b : ℤ) * p.2 ≤ B * (k - 1) :=
        mul_le_mul hbB' hp2k hp2 (by linarith)
      have e3 : (0 : ℤ) ≤ a * p.1 := mul_nonneg ha0 hp1
      have e4 : (0 : ℤ) ≤ b * p.2 := mul_nonneg hb0 hp2
      have hqt : (k : ℤ) * q = (r : ℤ) + b * p.2 - a * p.1 := by rw [← hq]
      constructor
      · by_contra hneg
        push Not at hneg
        have : (k : ℤ) * q ≤ (k : ℤ) * (-(B : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left (by omega) hkpos.le
        nlinarith
      · by_contra hpos
        push Not at hpos
        have : (k : ℤ) * ((B : ℤ) + 1) ≤ (k : ℤ) * q :=
          mul_le_mul_of_nonneg_left (by omega) hkpos.le
        nlinarith

/-- A linear equation `a y + c₁ = b x + c₂` is recognized with least-significant-digit alignment in every base `k ≥ 2`. -/
lemma l4_rec_lin {k : ℕ} (hk : 2 ≤ k) (a b c₁ c₂ : ℕ) :
    l4_Rec k (fun y x => a * y + c₁ = b * x + c₂) := by
  set B : ℕ := a + b + c₁ + c₂ with hB
  have hr0 : ((c₂ : ℤ) - c₁) ∈ Set.Icc (-(B : ℤ)) B := by
    constructor <;> push_cast [hB] <;> omega
  refine ⟨_, inferInstance, l4_linDFA k a b B ⟨(c₂ : ℤ) - c₁, hr0⟩, fun y x => ?_⟩
  rw [DFA.mem_accepts]
  unfold DFA.eval
  have hdig := encPair_digits_lt hk y x
  have hX : Nat.ofDigits k ((encPair k y x).map Prod.snd) = x := by
    rw [map_snd_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hY : Nat.ofDigits k ((encPair k y x).map Prod.fst) = y := by
    rw [map_fst_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  show (l4_linDFA k a b B ⟨(c₂ : ℤ) - c₁, hr0⟩).evalFrom (some ⟨(c₂ : ℤ) - c₁, hr0⟩)
      (encPair k y x) ∈ {z | z = some ⟨0, by constructor <;> omega⟩} ↔ _
  rw [Set.mem_setOf_eq, l4_lin_run k a b B hk (by omega) (by omega) _ _ hdig, hX, hY]
  simp only [mul_zero]
  constructor
  · intro h
    have h' : ((a * y + c₁ : ℕ) : ℤ) = ((b * x + c₂ : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast h'
  · intro h
    have h' : ((a * y + c₁ : ℕ) : ℤ) = ((b * x + c₂ : ℕ) : ℤ) := by rw [h]
    push_cast at h'
    linarith

/-- `x = m`. -/
lemma l4_rec_xeq {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : l4_Rec k (fun _ x => x = m) :=
  l4_rec_congr (fun y x => by constructor <;> intro h <;> omega) (l4_rec_lin hk 0 1 m 0)

/-! ## 3. The machine for residues modulo `Q` -/

/-- The machine that tracks the residue modulo `Q` of the value on the right track (`x`) and the power of `k`. -/
def l4_modDFA (k Q : ℕ) (s : ℕ) : DFA (ℕ × ℕ) (ZMod Q × ZMod Q) where
  step z p := (z.1 + (p.2 : ZMod Q) * z.2, z.2 * (k : ZMod Q))
  start := (0, 1)
  accept := {z | z.1 = (s : ZMod Q)}

lemma l4_mod_run (k Q s : ℕ) :
    ∀ (w : List (ℕ × ℕ)) (r pw : ZMod Q),
      (l4_modDFA k Q s).evalFrom (r, pw) w =
        (r + pw * ((Nat.ofDigits k (w.map Prod.snd) : ℕ) : ZMod Q), pw * (k : ZMod Q) ^ w.length) := by
  intro w
  induction w with
  | nil => intro r pw; simp [DFA.evalFrom_nil]
  | cons p w ih =>
    intro r pw
    rw [DFA.evalFrom_cons]
    show (l4_modDFA k Q s).evalFrom (r + (p.2 : ZMod Q) * pw, pw * (k : ZMod Q)) w = _
    rw [ih]
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons]
    push_cast
    ext <;> ring

lemma l4_rec_mod {k : ℕ} (hk : 2 ≤ k) {Q : ℕ} (hQ : 1 ≤ Q) (s : ℕ) (hs : s < Q) :
    l4_Rec k (fun _ x => x % Q = s) := by
  have : NeZero Q := ⟨by omega⟩
  refine ⟨_, inferInstance, l4_modDFA k Q s, fun y x => ?_⟩
  rw [DFA.mem_accepts]
  unfold DFA.eval
  have hX : Nat.ofDigits k ((encPair k y x).map Prod.snd) = x := by
    rw [map_snd_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  show (l4_modDFA k Q s).evalFrom (0, 1) (encPair k y x) ∈ {z : ZMod Q × ZMod Q | z.1 = (s : ZMod Q)} ↔ _
  rw [Set.mem_setOf_eq, l4_mod_run, hX]
  simp only [zero_add, one_mul]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs]

/-- Classwise linear equations. -/
lemma l4_classLin {Q k : ℕ} (hQ : 1 ≤ Q) (hk : 2 ≤ k) (a b c : ℕ → ℕ) :
    l4_Rec k (fun y x => a (x % Q) * y = b (x % Q) * x + c (x % Q)) := by
  have h := l4_rec_bigor (k := k) (fun s y x => x % Q = s ∧ a s * y + 0 = b s * x + c s) Q
    (fun s hs => l4_rec_and (l4_rec_mod hk hQ s hs) (l4_rec_lin hk (a s) (b s) 0 (c s)))
  refine l4_rec_congr (fun y x => ?_) h
  constructor
  · rintro ⟨s, -, rfl, h⟩
    simpa using h
  · intro h
    exact ⟨x % Q, Nat.mod_lt _ (by omega), rfl, by simpa using h⟩

/-- A predicate on `x` alone that is true for all values from `X0` on. -/
lemma l4_rec_xpred {k : ℕ} (hk : 2 ≤ k) (p : ℕ → Prop) (X0 : ℕ) (hp : ∀ x, X0 ≤ x → p x) :
    l4_Rec k (fun _ x => p x) := by
  classical
  have h1 : l4_Rec k (fun y x => ¬ ∃ m, m < X0 ∧ x = m) :=
    l4_rec_not (l4_rec_bigor (fun m _ x => x = m) X0 (fun m _ => l4_rec_xeq hk m))
  have h2 : l4_Rec k (fun y x => ∃ m, m < X0 ∧ (p m ∧ x = m)) := by
    refine l4_rec_bigor (fun m _ x => p m ∧ x = m) X0 (fun m _ => ?_)
    by_cases hm : p m
    · exact l4_rec_congr (fun y x => by simp [hm]) (l4_rec_xeq hk m)
    · exact l4_rec_congr (fun y x => by simp [hm]) (l4_rec_false k)
  refine l4_rec_congr (fun y x => ?_) (l4_rec_or h1 h2)
  constructor
  · rintro (h | ⟨m, -, hm, rfl⟩)
    · apply hp
      by_contra hlt
      exact h ⟨x, by omega, rfl⟩
    · exact hm
  · intro hx
    by_cases hlt : x < X0
    · exact Or.inr ⟨x, hlt, hx, rfl⟩
    · exact Or.inl (fun ⟨m, hm, he⟩ => by omega)

/-! ## 4. The graph of `T^j` -/

/-- `T x mod 2^j` is determined by `x mod 2^(j+1)`. -/
lemma l4_T_mod (j x : ℕ) : T x % 2 ^ j = T (x % 2 ^ (j + 1)) % 2 ^ j := by
  have h2P : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  rw [h2P]
  generalize 2 ^ j = P
  have hx : x = 2 * P * (x / (2 * P)) + x % (2 * P) := (Nat.div_add_mod x (2 * P)).symm
  rw [mul_assoc] at hx
  generalize x % (2 * P) = r at hx ⊢
  generalize x / (2 * P) = q at hx
  subst hx
  have hpar : (2 * (P * q) + r) % 2 = r % 2 := by omega
  unfold T
  rw [hpar]
  split_ifs with h
  · have e : (2 * (P * q) + r) / 2 = r / 2 + P * q := by omega
    rw [e, Nat.add_mul_mod_self_left]
  · have e3 : P * (3 * q) = 3 * (P * q) := by ring
    have e : (3 * (2 * (P * q) + r) + 1) / 2 = (3 * r + 1) / 2 + P * (3 * q) := by
      rw [e3]; omega
    rw [e, Nat.add_mul_mod_self_left]

/-- The classwise formula: `2^j T^j(x) = 3^(η s) x + β s` (`s = x mod 2^j`). -/
lemma l4_Tj_class : ∀ j, ∃ η β : ℕ → ℕ, ∀ x,
    2 ^ j * T^[j] x = 3 ^ (η (x % 2 ^ j)) * x + β (x % 2 ^ j) := by
  intro j
  induction j with
  | zero => exact ⟨fun _ => 0, fun _ => 0, fun x => by simp⟩
  | succ j ih =>
    obtain ⟨η, β, h⟩ := ih
    refine ⟨fun s => if s % 2 = 0 then η (T s % 2 ^ j) else η (T s % 2 ^ j) + 1,
      fun s => if s % 2 = 0 then 2 * β (T s % 2 ^ j)
        else 3 ^ η (T s % 2 ^ j) + 2 * β (T s % 2 ^ j), fun x => ?_⟩
    have hpar : x % 2 ^ (j + 1) % 2 = x % 2 :=
      Nat.mod_mod_of_dvd x (dvd_pow_self 2 (by omega))
    have e1 : 2 ^ (j + 1) * T^[j + 1] x = 2 * (3 ^ η (T x % 2 ^ j) * T x + β (T x % 2 ^ j)) := by
      rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ j) 2, mul_assoc, h (T x)]
    rw [e1]
    beta_reduce
    rw [← l4_T_mod j x, hpar]
    set e := η (T x % 2 ^ j)
    set c := β (T x % 2 ^ j)
    by_cases hx : x % 2 = 0
    · have hT : 2 * T x = x := by unfold T; rw [if_pos hx]; omega
      rw [if_pos hx, if_pos hx]
      calc 2 * (3 ^ e * T x + c) = 3 ^ e * (2 * T x) + 2 * c := by ring
        _ = 3 ^ e * x + 2 * c := by rw [hT]
    · have hT : 2 * T x = 3 * x + 1 := by unfold T; rw [if_neg hx]; omega
      rw [if_neg hx, if_neg hx]
      calc 2 * (3 ^ e * T x + c) = 3 ^ e * (2 * T x) + 2 * c := by ring
        _ = 3 ^ (e + 1) * x + (3 ^ e + 2 * c) := by rw [hT]; ring

lemma l4_rec_Tj {k : ℕ} (hk : 2 ≤ k) (j : ℕ) : l4_Rec k (fun y x => y = T^[j] x) := by
  obtain ⟨η, β, h⟩ := l4_Tj_class j
  refine l4_rec_congr (fun y x => ?_)
    (l4_classLin (Q := 2 ^ j) Nat.one_le_two_pow hk (fun _ => 2 ^ j) (fun s => 3 ^ η s) β)
  show 2 ^ j * y = 3 ^ η (x % 2 ^ j) * x + β (x % 2 ^ j) ↔ y = T^[j] x
  rw [← h x]
  constructor
  · intro e; exact Nat.eq_of_mul_eq_mul_left (by positivity) e
  · intro e; rw [e]

/-- If `x ≥ 3·2^j`, then `T^i x > 2` (`i < j`). -/
lemma l4_gt_two_of_big (j x : ℕ) (hx : 3 * 2 ^ j ≤ x) : ∀ i, i < j → 2 < T^[i] x := by
  intro i hi
  have h1 := AutoWF.le_two_pow_T_iter i x
  have h2 : 3 * 2 ^ j = 2 ^ i * (3 * 2 ^ (j - i)) := by
    rw [show j = i + (j - i) by omega, pow_add]
    simp only [Nat.add_sub_cancel_left]
    ring
  have h3 : 2 ^ i * (3 * 2 ^ (j - i)) ≤ 2 ^ i * T^[i] x := by omega
  have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
  have h5 : 1 ≤ 2 ^ (j - i) := Nat.one_le_two_pow
  omega

/-! ## 5. Recognition (`orderRecLow`, and the recognition parts of `orderK` and `orderK0`) -/

theorem orderRecLow : orderRecLow_stmt := by
  intro k hk
  have h := l4_rec_and (l4_rec_xpred hk (fun x => 2 < x) 3 (fun x hx => by omega))
    (l4_rec_Tj hk 1)
  exact l4_rec_congr (fun y x => by simp [RT]) h

lemma l4_rec_RK {k : ℕ} (hk : 2 ≤ k) (K : ℕ) : l4_Rec k (RK K) := by
  have h := l4_rec_bigor (k := k)
    (fun j y x => (1 ≤ j ∧ ∀ i, i < j → 2 < T^[i] x) ∧ y = T^[j] x) (K + 1) (fun j _ => by
      refine l4_rec_and ?_ (l4_rec_Tj hk j)
      by_cases hj : 1 ≤ j
      · exact l4_rec_xpred hk (fun x => 1 ≤ j ∧ ∀ i, i < j → 2 < T^[i] x) (3 * 2 ^ j)
          (fun x hx => ⟨hj, l4_gt_two_of_big j x hx⟩)
      · exact l4_rec_congr (fun y x => by simp [hj]) (l4_rec_false k))
  refine l4_rec_congr (fun y x => ?_) h
  constructor
  · rintro ⟨j, hj, ⟨h1, h2⟩, h3⟩
    exact ⟨j, h1, by omega, h2, h3⟩
  · rintro ⟨j, h1, hjK, h2, h3⟩
    exact ⟨j, by omega, ⟨h1, h2⟩, h3⟩

lemma l4_rec_RK0 {k : ℕ} (hk : 2 ≤ k) (K : ℕ) : l4_Rec k (RK0 K) := by
  have h := l4_rec_bigor (k := k)
    (fun j y x => (1 ≤ j ∧ 2 < x) ∧ y = T^[j] x) (K + 1) (fun j _ => by
      refine l4_rec_and ?_ (l4_rec_Tj hk j)
      by_cases hj : 1 ≤ j
      · exact l4_rec_xpred hk (fun x => 1 ≤ j ∧ 2 < x) 3 (fun x hx => ⟨hj, by omega⟩)
      · exact l4_rec_congr (fun y x => by simp [hj]) (l4_rec_false k))
  refine l4_rec_congr (fun y x => ?_) h
  constructor
  · rintro ⟨j, hj, ⟨h1, h2⟩, h3⟩
    exact ⟨j, h1, by omega, h2, h3⟩
  · rintro ⟨j, h1, hjK, h2, h3⟩
    exact ⟨j, by omega, ⟨h1, h2⟩, h3⟩

/-! ## 6. Well-foundedness -/

lemma l4_T_small (n : ℕ) (hn : n ≤ 2) : T n ≤ 2 := by
  interval_cases n <;> decide

lemma l4_stay (x i : ℕ) (h : T^[i] x ≤ 2) : ∀ m, T^[m + i] x ≤ 2 := by
  intro m
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [show m + 1 + i = (m + i) + 1 by omega, Function.iterate_succ_apply']
    exact l4_T_small _ ih

lemma l4_T_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ T m := by
  unfold T; split_ifs <;> omega

lemma l4_iter_pos (n : ℕ) (hn : 1 ≤ n) : ∀ j, 1 ≤ T^[j] n := by
  intro j
  induction j with
  | zero => simpa using hn
  | succ j ih => rw [Function.iterate_succ_apply']; exact l4_T_pos _ ih

/-- If every orbit reaches a value at most 2 and `R y x` entails `x > 2` and `y = T^j x` (`j ≥ 1`), then `R` is well-founded. -/
lemma l4_wf {R : ℕ → ℕ → Prop} (hhit : ∀ z, ∃ j, T^[j] z ≤ 2)
    (hR : ∀ y x, R y x → 2 < x ∧ ∃ j, 1 ≤ j ∧ y = T^[j] x) : WellFounded R := by
  classical
  let h : ℕ → ℕ := fun z => Nat.find (hhit z)
  let h' : ℕ → ℕ := fun z => if z ≤ 2 then 0 else h z
  refine Subrelation.wf (r := InvImage (· < ·) h') (fun {y x} hyx => ?_)
    (InvImage.wf h' Nat.lt_wfRel.wf)
  obtain ⟨hx, j, hj, rfl⟩ := hR y x hyx
  show h' (T^[j] x) < h' x
  have hx' : h' x = h x := by simp only [h']; rw [if_neg (by omega)]
  rw [hx']
  have hspec : T^[h x] x ≤ 2 := Nat.find_spec (hhit x)
  have hpos : 1 ≤ h x := by
    by_contra h0
    have : h x = 0 := by omega
    rw [this] at hspec
    simp at hspec
    omega
  by_cases hy : T^[j] x ≤ 2
  · simp only [h']; rw [if_pos hy]; omega
  · simp only [h']; rw [if_neg hy]
    have hjle : j ≤ h x := by
      by_contra hlt
      apply hy
      have := l4_stay x (h x) hspec (j - h x)
      rwa [show j - h x + h x = j by omega] at this
    have hle : h (T^[j] x) ≤ h x - j := by
      apply Nat.find_min'
      rw [← Function.iterate_add_apply, show h x - j + j = h x by omega]
      exact hspec
    omega

lemma l4_hits_of_conj (hc : CollatzConj) : ∀ z, ∃ j, T^[j] z ≤ 2 := by
  intro z
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · exact ⟨0, by simp⟩
  · obtain ⟨j, hj⟩ := hc z hz
    exact ⟨j, by omega⟩

lemma l4_conj_of_wfRT (hwf : WellFounded RT) : CollatzConj := by
  intro n hn
  obtain ⟨m, ⟨j, rfl⟩, hmin⟩ := hwf.has_min (Set.range (fun j => T^[j] n)) ⟨n, 0, rfl⟩
  by_cases h2 : 2 < T^[j] n
  · exfalso
    exact hmin (T^[j + 1] n) ⟨j + 1, rfl⟩ ⟨h2, by rw [Function.iterate_succ_apply']⟩
  · have h1 := l4_iter_pos n hn j
    by_cases he : T^[j] n = 1
    · exact ⟨j, he⟩
    · have h22 : T^[j] n = 2 := by omega
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply', h22]
      decide

lemma l4_RT_sub_RK (K : ℕ) (hK : 1 ≤ K) {y x : ℕ} (h : RT y x) : RK K y x := by
  refine ⟨1, le_rfl, hK, fun i hi => ?_, by simpa using h.2⟩
  have : i = 0 := by omega
  subst this; simpa using h.1

lemma l4_RK_sub_RK0 (K : ℕ) {y x : ℕ} (h : RK K y x) : RK0 K y x := by
  obtain ⟨j, hj1, hjK, hgt, hy⟩ := h
  exact ⟨j, hj1, hjK, by simpa using hgt 0 (by omega), hy⟩

theorem orderWF : orderWF_stmt := by
  constructor
  · exact l4_conj_of_wfRT
  · intro hc
    refine l4_wf (l4_hits_of_conj hc) (fun y x h => ⟨h.1, 1, le_rfl, by simpa using h.2⟩)

theorem orderK : orderK_stmt := by
  intro K hK
  refine ⟨fun k hk => l4_rec_RK hk K, ?_, ?_⟩
  · intro hwf
    exact l4_conj_of_wfRT (Subrelation.wf (fun {y x} h => l4_RT_sub_RK K hK h) hwf)
  · intro hc
    refine l4_wf (l4_hits_of_conj hc) (fun y x h => ?_)
    obtain ⟨j, hj1, -, hgt, hy⟩ := h
    exact ⟨by simpa using hgt 0 (by omega), j, hj1, hy⟩

theorem orderK0 : orderK0_stmt := by
  intro K hK
  refine ⟨fun k hk => l4_rec_RK0 hk K, ?_, ?_⟩
  · intro hwf
    exact l4_conj_of_wfRT
      (Subrelation.wf (fun {y x} h => l4_RK_sub_RK0 K (l4_RT_sub_RK K hK h)) hwf)
  · intro hc
    refine l4_wf (l4_hits_of_conj hc) (fun y x h => ?_)
    obtain ⟨j, hj1, -, hx, hy⟩ := h
    exact ⟨hx, j, hj1, hy⟩

/-! ## 7. F4 (iv) -/

lemma l4_conj_of_desc {R : ℕ → ℕ → Prop} (hwf : WellFounded R)
    (hdesc : ∀ n, 2 < n → R (T n) n) : CollatzConj :=
  l4_conj_of_wfRT (Subrelation.wf (fun {y x} h => by rw [h.2]; exact hdesc x h.1) hwf)

theorem orderExists : orderExists_stmt := by
  constructor
  · rintro ⟨k, -, σ, _, N, R, -, hwf, hdesc⟩
    exact l4_conj_of_desc hwf hdesc
  · intro hc
    obtain ⟨σ, hσ, N, hN⟩ := orderRecLow 2 le_rfl
    exact ⟨2, le_rfl, σ, hσ, N, RT, hN, orderWF.mpr hc, fun n hn => ⟨hn, rfl⟩⟩

theorem orderExistsAll : orderExistsAll_stmt := by
  constructor
  · intro h
    obtain ⟨σ, _, N, R, -, hwf, hdesc⟩ := h 2 le_rfl
    exact l4_conj_of_desc hwf hdesc
  · intro hc k hk
    obtain ⟨σ, hσ, N, hN⟩ := orderRecLow k hk
    exact ⟨σ, hσ, N, RT, hN, orderWF.mpr hc, fun n hn => ⟨hn, rfl⟩⟩

/-! ## 8. Most-significant-digit alignment (`orderRecTop_stmt`)

Read backwards, a most-significant-digit-aligned word is read from the low digits (the shorter track has blanks at the bottom). Reading blanks as 0 gives
`encPair k (k^δy y) (k^δx x)` (`δ` is the number of blanks on the track). If `R_T` holds then `δ ≤ 1`, so the machine runs in parallel the least-significant-digit
machines for the three cases of the number of blanks (capped at 2), and finally the reversal of the regular language (`Language.IsRegular.reverse`) is taken. -/

/-- Read blanks as 0. -/
def l4_blank0 (p : Option ℕ × Option ℕ) : ℕ × ℕ := (p.1.getD 0, p.2.getD 0)

/-- Count blanks, capped at 2. -/
def l4_bump (c : Fin 3) (o : Option ℕ) : Fin 3 :=
  ⟨min (c.val + (if o.isNone then 1 else 0)) 2, by omega⟩

/-- The machine reading from the low digits: the numbers of blanks on the two tracks, and the three least-significant-digit machines. -/
def l4_topLow {σ₁ σ₂ σ₃ : Type} (N₁ : DFA (ℕ × ℕ) σ₁) (N₂ : DFA (ℕ × ℕ) σ₂)
    (N₃ : DFA (ℕ × ℕ) σ₃) : DFA (Option ℕ × Option ℕ) ((Fin 3 × Fin 3) × σ₁ × σ₂ × σ₃) where
  step z p := ((l4_bump z.1.1 p.1, l4_bump z.1.2 p.2),
    N₁.step z.2.1 (l4_blank0 p), N₂.step z.2.2.1 (l4_blank0 p), N₃.step z.2.2.2 (l4_blank0 p))
  start := ((0, 0), N₁.start, N₂.start, N₃.start)
  accept := {z | (z.1 = (0, 0) ∧ z.2.1 ∈ N₁.accept) ∨ (z.1 = (1, 0) ∧ z.2.2.1 ∈ N₂.accept) ∨
    (z.1 = (0, 1) ∧ z.2.2.2 ∈ N₃.accept)}

lemma l4_topLow_evalFrom {σ₁ σ₂ σ₃ : Type} (N₁ : DFA (ℕ × ℕ) σ₁) (N₂ : DFA (ℕ × ℕ) σ₂)
    (N₃ : DFA (ℕ × ℕ) σ₃) :
    ∀ (w : List (Option ℕ × Option ℕ)) (z : (Fin 3 × Fin 3) × σ₁ × σ₂ × σ₃),
      (l4_topLow N₁ N₂ N₃).evalFrom z w =
        (((w.map Prod.fst).foldl l4_bump z.1.1, (w.map Prod.snd).foldl l4_bump z.1.2),
          N₁.evalFrom z.2.1 (w.map l4_blank0), N₂.evalFrom z.2.2.1 (w.map l4_blank0),
          N₃.evalFrom z.2.2.2 (w.map l4_blank0)) := by
  intro w
  induction w with
  | nil => intro z; simp [DFA.evalFrom_nil]
  | cons p w ih =>
    intro z
    rw [DFA.evalFrom_cons, ih]
    simp only [List.map_cons, List.foldl_cons, DFA.evalFrom_cons]
    rfl

lemma l4_bump_some (l : List ℕ) : ∀ c : Fin 3, (l.map some).foldl l4_bump c = c := by
  induction l with
  | nil => intro c; rfl
  | cons a l ih =>
    intro c
    have h : l4_bump c (some a) = c := by
      apply Fin.ext; simp [l4_bump]; omega
    rw [List.map_cons, List.foldl_cons, h, ih]

lemma l4_bump_none (d : ℕ) : ∀ c : Fin 3,
    ((List.replicate d (none : Option ℕ)).foldl l4_bump c).val = min (c.val + d) 2 := by
  induction d with
  | zero => intro c; simp; omega
  | succ d ih =>
    intro c
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp [l4_bump]
    omega

lemma l4_encTop_snd (k y x : ℕ) :
    (TopShort.encTop k y x).map Prod.snd =
      (TopShort.digUp k x).map some ++
        List.replicate (max (TopShort.digUp k y).length (TopShort.digUp k x).length -
          (TopShort.digUp k x).length) none := by
  unfold TopShort.encTop
  apply List.map_snd_zip
  simp

lemma l4_rev_fst (k y x : ℕ) :
    (TopShort.encTop k y x).reverse.map Prod.fst =
      List.replicate (max (Nat.digits k y).length (Nat.digits k x).length -
        (Nat.digits k y).length) none ++ (Nat.digits k y).map some := by
  rw [List.map_reverse, TopShort.encTop_fst]
  simp [TopShort.digUp, List.reverse_append, List.map_reverse]

lemma l4_rev_snd (k y x : ℕ) :
    (TopShort.encTop k y x).reverse.map Prod.snd =
      List.replicate (max (Nat.digits k y).length (Nat.digits k x).length -
        (Nat.digits k x).length) none ++ (Nat.digits k x).map some := by
  rw [List.map_reverse, l4_encTop_snd]
  simp [TopShort.digUp, List.reverse_append, List.map_reverse]

lemma l4_track {k : ℕ} (hk : 2 ≤ k) (d n : ℕ) :
    (List.replicate d (none : Option ℕ) ++ (Nat.digits k n).map some).map (fun o => o.getD 0) =
      Nat.digits k (k ^ d * n) ++ List.replicate (if n = 0 then d else 0) 0 := by
  simp only [List.map_append, List.map_replicate, Option.getD_none, List.map_map]
  have e : ((fun o : Option ℕ => o.getD 0) ∘ some) = id := by funext a; rfl
  rw [e, List.map_id]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn, Nat.digits_base_pow_mul (by omega) (by omega)]
    simp

/-- The word read backwards, with blanks read as 0, is `encPair`. -/
lemma l4_rev_blank0 {k : ℕ} (hk : 2 ≤ k) (y x : ℕ) :
    (TopShort.encTop k y x).reverse.map l4_blank0 =
      encPair k (k ^ (max (Nat.digits k y).length (Nat.digits k x).length - (Nat.digits k y).length) * y)
        (k ^ (max (Nat.digits k y).length (Nat.digits k x).length - (Nat.digits k x).length) * x) := by
  have hf : ∀ w : List (Option ℕ × Option ℕ),
      (w.map l4_blank0).map Prod.fst = (w.map Prod.fst).map (fun o => o.getD 0) := by
    intro w; simp only [List.map_map]; rfl
  have hs : ∀ w : List (Option ℕ × Option ℕ),
      (w.map l4_blank0).map Prod.snd = (w.map Prod.snd).map (fun o => o.getD 0) := by
    intro w; simp only [List.map_map]; rfl
  apply eq_encPair_of_tracks
  · rw [hf, l4_rev_fst, l4_track hk]
  · rw [hs, l4_rev_snd, l4_track hk]
  · by_cases hy : y = 0
    · by_cases hx : x = 0
      · subst hy; subst hx; simp
      · right; rw [if_neg hx]
    · left; rw [if_neg hy]

lemma l4_T_iff (y x : ℕ) :
    y = T x ↔ (x % 2 = 0 ∧ 2 * y = x) ∨ (x % 2 = 1 ∧ 2 * y = 3 * x + 1) := by
  unfold T; split_ifs with h <;> omega

lemma l4_len_RT {k : ℕ} (hk : 2 ≤ k) {y x : ℕ} (h : RT y x) :
    (Nat.digits k y).length ≤ (Nat.digits k x).length + 1 ∧
      (Nat.digits k x).length ≤ (Nat.digits k y).length + 1 := by
  obtain ⟨hx, rfl⟩ := h
  have hT1 : T x ≤ 2 * x := by unfold T; split_ifs <;> omega
  have hT2 : x ≤ 2 * T x := by unfold T; split_ifs <;> omega
  have hT0 : 0 < T x := by unfold T; split_ifs <;> omega
  have h2k : ∀ m, 2 * m ≤ k * m := fun m => Nat.mul_le_mul_right m hk
  constructor
  · have h1 := Nat.le_length_digits_le k (T x) (k * x) (le_trans hT1 (h2k x))
    rw [Nat.digits_base_mul (by omega) (by omega)] at h1
    simpa using h1
  · have h1 := Nat.le_length_digits_le k x (k * T x) (le_trans hT2 (h2k (T x)))
    rw [Nat.digits_base_mul (by omega) hT0] at h1
    simpa using h1

/-- The relation in the case of one blank on the left track only (`Y = k y`). -/
def l4_R10 (k Y X : ℕ) : Prop :=
  2 < X ∧ ((X % 2 = 0 ∧ 2 * Y = k * X) ∨ (X % 2 = 1 ∧ 2 * Y = 3 * k * X + k))

/-- The relation in the case of one blank on the right track only (`X = k x`). -/
def l4_R01 (k Y X : ℕ) : Prop :=
  k * 2 < X ∧ ((X % (k * 2) = 0 ∧ k * 2 * Y = X) ∨ (X % (k * 2) = k ∧ k * 2 * Y = 3 * X + k))

lemma l4_R10_iff {k : ℕ} (hk : 2 ≤ k) (y x : ℕ) : l4_R10 k (k * y) x ↔ RT y x := by
  have hk0 : 0 < k := by omega
  unfold l4_R10 RT
  rw [l4_T_iff]
  have e1 : 2 * (k * y) = k * x ↔ 2 * y = x := by
    constructor
    · intro h; apply Nat.eq_of_mul_eq_mul_left hk0; linarith
    · intro h; rw [← h]; ring
  have e2 : 2 * (k * y) = 3 * k * x + k ↔ 2 * y = 3 * x + 1 := by
    constructor
    · intro h; apply Nat.eq_of_mul_eq_mul_left hk0; linarith
    · intro h
      calc 2 * (k * y) = k * (2 * y) := by ring
        _ = k * (3 * x + 1) := by rw [h]
        _ = 3 * k * x + k := by ring
  rw [e1, e2]

lemma l4_R01_iff {k : ℕ} (hk : 2 ≤ k) (y x : ℕ) : l4_R01 k y (k * x) ↔ RT y x := by
  have hk0 : 0 < k := by omega
  unfold l4_R01 RT
  rw [l4_T_iff, Nat.mul_mod_mul_left, Nat.mul_lt_mul_left hk0]
  have e1 : k * 2 * y = k * x ↔ 2 * y = x := by
    rw [mul_assoc]; exact Nat.mul_left_cancel_iff hk0
  have e2 : k * 2 * y = 3 * (k * x) + k ↔ 2 * y = 3 * x + 1 := by
    rw [show 3 * (k * x) + k = k * (3 * x + 1) by ring, mul_assoc]
    exact Nat.mul_left_cancel_iff hk0
  have e3 : k * (x % 2) = 0 ↔ x % 2 = 0 := by
    constructor
    · intro h; rcases Nat.mul_eq_zero.mp h with h | h <;> omega
    · intro h; rw [h, mul_zero]
  have e4 : k * (x % 2) = k ↔ x % 2 = 1 := by
    constructor
    · intro h
      rcases Nat.mod_two_eq_zero_or_one x with h' | h'
      · rw [h', mul_zero] at h; omega
      · exact h'
    · intro h; rw [h, mul_one]
  rw [e1, e2, e3, e4]

lemma l4_rec_R10 {k : ℕ} (hk : 2 ≤ k) : l4_Rec k (l4_R10 k) := by
  have h := l4_rec_and (l4_rec_xpred hk (fun X => 2 < X) 3 (fun X hX => by omega))
    (l4_rec_or (l4_rec_and (l4_rec_mod hk (by norm_num : 1 ≤ 2) 0 (by norm_num))
        (l4_rec_lin hk 2 k 0 0))
      (l4_rec_and (l4_rec_mod hk (by norm_num : 1 ≤ 2) 1 (by norm_num))
        (l4_rec_lin hk 2 (3 * k) 0 k)))
  exact l4_rec_congr (fun Y X => by simp [l4_R10]) h

lemma l4_rec_R01 {k : ℕ} (hk : 2 ≤ k) : l4_Rec k (l4_R01 k) := by
  have h := l4_rec_and (l4_rec_xpred hk (fun X => k * 2 < X) (k * 2 + 1) (fun X hX => by omega))
    (l4_rec_or (l4_rec_and (l4_rec_mod hk (by omega : 1 ≤ k * 2) 0 (by omega))
        (l4_rec_lin hk (k * 2) 1 0 0))
      (l4_rec_and (l4_rec_mod hk (by omega : 1 ≤ k * 2) k (by omega))
        (l4_rec_lin hk (k * 2) 3 0 k)))
  exact l4_rec_congr (fun Y X => by simp [l4_R01]) h

theorem orderRecTop : orderRecTop_stmt := by
  intro k hk
  obtain ⟨σ₁, h₁, N₁, hN₁⟩ := orderRecLow k hk
  obtain ⟨σ₂, h₂, N₂, hN₂⟩ := l4_rec_R10 hk
  obtain ⟨σ₃, h₃, N₃, hN₃⟩ := l4_rec_R01 hk
  have hreg : (l4_topLow N₁ N₂ N₃).accepts.reverse.IsRegular :=
    Language.IsRegular.reverse ⟨_, inferInstance, l4_topLow N₁ N₂ N₃, rfl⟩
  obtain ⟨σ, hσ, A, hA⟩ := hreg
  refine ⟨σ, hσ, A, fun y x => ?_⟩
  rw [hA]
  show (TopShort.encTop k y x).reverse ∈ (l4_topLow N₁ N₂ N₃).accepts ↔ RT y x
  rw [DFA.mem_accepts]
  unfold DFA.eval
  rw [l4_topLow_evalFrom, l4_rev_fst, l4_rev_snd, l4_rev_blank0 hk]
  set Ly := (Nat.digits k y).length
  set Lx := (Nat.digits k x).length
  set dy := max Ly Lx - Ly with hdy
  set dx := max Ly Lx - Lx with hdx
  have e1 := hN₁ (k ^ dy * y) (k ^ dx * x)
  have e2 := hN₂ (k ^ dy * y) (k ^ dx * x)
  have e3 := hN₃ (k ^ dy * y) (k ^ dx * x)
  rw [DFA.mem_accepts] at e1 e2 e3
  unfold DFA.eval at e1 e2 e3
  simp only [l4_topLow, Set.mem_setOf_eq, List.foldl_append, l4_bump_some, e1, e2, e3,
    Prod.mk.injEq, Fin.ext_iff, l4_bump_none, Fin.val_zero, Fin.val_one, zero_add]
  have hd : dy = 0 ∨ dx = 0 := by omega
  constructor
  · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩)
    · have h1 : dy = 0 := by omega
      have h2 : dx = 0 := by omega
      rw [h1, h2] at h; simpa using h
    · have h1 : dy = 1 := by omega
      have h2 : dx = 0 := by omega
      rw [h1, h2, pow_one, pow_zero, one_mul] at h
      exact (l4_R10_iff hk y x).mp h
    · have h1 : dy = 0 := by omega
      have h2 : dx = 1 := by omega
      rw [h1, h2, pow_one, pow_zero, one_mul] at h
      exact (l4_R01_iff hk y x).mp h
  · intro h
    have hl := l4_len_RT hk h
    have hdy1 : dy ≤ 1 := by omega
    have hdx1 : dx ≤ 1 := by omega
    rcases hd with h0 | h0
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdx1 with h1 | h1
      · left
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [h0, h1]; simpa using h
      · right; right
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [h0, h1, pow_one, pow_zero, one_mul]
        exact (l4_R01_iff hk y x).mpr h
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdy1 with h1 | h1
      · left
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [h0, h1]; simpa using h
      · right; left
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [h0, h1, pow_one, pow_zero, one_mul]
        exact (l4_R10_iff hk y x).mpr h

end Collatz.Buchi.R3.F34
