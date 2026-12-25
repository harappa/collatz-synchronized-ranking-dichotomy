import CollatzProof.Buchi.R3.H3.Statements
import CollatzProof.Buchi.AutoWFWindow

/-! # Statement check SH3 (H3)

A sanity check of the statements of `R3/H3`.
Its declarations are in the namespace `Collatz.Buchi.R3.Sanity2` (except the auxiliaries of H1, H3).
These are finite checks and counterexamples, not a proof of the main theorem. -/

/-! The check SH3: the hypotheses satisfied together (concrete examples), and the contrast obtained by changing the map. -/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3.SH3

open Collatz.Buchi Collatz.Buchi.R3.H3

/-! ## 1. Concrete examples satisfying the hypotheses together -/

/-- The hypotheses of `H3.r6blk`, `H3.r6bar` are met by the nontrivial relation `(<)` ($k$-automatic for every $k \ge 2$ with least-significant-digit alignment, transitive, well-founded). -/
example (k : ℕ) (hk : 2 ≤ k) : RelRecognizedBy k (· < ·) ltDFA ∧
    (∀ x y z : ℕ, x < y → y < z → x < z) ∧ WellFounded (· < · : ℕ → ℕ → Prop) :=
  ⟨lt_relRecognized hk, fun _ _ _ h1 h2 => h1.trans h2, wellFounded_lt⟩

/-- Also in the bases `2^e` (`e = 1, 3`). -/
example : RelRecognizedBy (2 ^ 1) (· < ·) ltDFA ∧ RelRecognizedBy (2 ^ 3) (· < ·) ltDFA :=
  ⟨lt_relRecognized (by norm_num), lt_relRecognized (by norm_num)⟩

/-- `H3.r6g`: with `X0 = 1`, `C(1)` is nonempty and has at least two distinct elements (it contains `{1,1}`, `{3}` and `{2,1}`). -/
example : inC 1 {1, 1} ∧ inC 1 {3} ∧ inC 1 {2, 1} := by
  refine ⟨⟨?_, ⟨1, by simp, odd_one⟩, ?_⟩, ⟨?_, ⟨3, by simp, by decide⟩, ?_⟩,
    ⟨?_, ⟨1, by simp, odd_one⟩, ?_⟩⟩
  · intro a ha; simp at ha; omega
  · rintro ⟨μ, h, -, -⟩
    have := congrArg Multiset.card h; simp at this
  · intro a ha; simp at ha; omega
  · rintro ⟨μ, h, -, hle⟩
    have : μ = 3 := by simpa using h.symm
    subst this; norm_num at hle
  · intro a ha; simp at ha; omega
  · rintro ⟨μ, h, -, -⟩
    have := congrArg Multiset.card h; simp at this

/-- With `X0 = 7`, `{3}` is in `S(7)` and outside `C(7)` (`B_3 = 7 ≤ 7`). -/
example : inS 7 {3} ∧ ¬ inC 7 {3} :=
  ⟨⟨3, rfl, by decide, by norm_num⟩, fun h => h.2.2 ⟨3, rfl, by decide, by norm_num⟩⟩

/-- A concrete edge: `x = 3 > 1`, `λ(3) = (2)`, `T 3 = 5`, `λ(5) = (1,1)`. -/
example : lamEdge 1 {2} {1, 1} := by
  refine ⟨3, by norm_num, ?_, ?_⟩
  · have h : pseq 3 = [1, 1] := by simp [pseq, bitsL, stages, elimStep]
    rw [lam, h]; decide
  · have hT : T 3 = 5 := by decide
    have h : pseq 5 = [2] := by simp [pseq, bitsL, stages, elimStep]
    rw [hT, lam, h]; decide

/-- The edge `1 → 2` (`x = B_3 = 7`, `T 7 = 11`) and the case `n = 2` of `n → 1` (`x = 5`, `T 5 = 8`) of the written proof. -/
example : runs 7 = 1 ∧ runs (T 7) = 2 ∧ runs 5 = 2 ∧ runs (T 5) = 1 := by decide


/-- The hypotheses of the lexicographic product lemma met together (`m = 1`, `pre 0` the full relation: a preorder, recognized by the one-state automaton accepting everything,
with empty strict part, hence well-founded). -/
example (k : ℕ) :
    (∀ j : Fin 1, ∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ),
      RelRecognizedBy k ((fun _ _ _ => True : Fin 1 → ℕ → ℕ → Prop) j) N) ∧
    (∀ (j : Fin 1) (x : ℕ), (fun _ _ _ => True : Fin 1 → ℕ → ℕ → Prop) j x x) ∧
    (∀ j : Fin 1, WellFounded (fun y x =>
      (fun _ _ _ => True : Fin 1 → ℕ → ℕ → Prop) j y x ∧ ¬ (fun _ _ _ => True : Fin 1 → ℕ → ℕ → Prop) j x y)) := by
  refine ⟨fun _ => ⟨Unit, inferInstance, ⟨fun _ _ => (), (), Set.univ⟩, fun y x => ?_⟩,
    fun _ _ => trivial, fun _ => ⟨fun a => ⟨a, fun _ h => (h.2 trivial).elim⟩⟩⟩
  simp [DFA.mem_accepts]

/-! ## 2. Contrast with a changed map: generalize the statements to a map `f`, check by `rfl` that they agree with the original statements for `f = T`,
and show that they are false for `f = (· / 2)` and `f = id`. -/

universe u v

def blkGen (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {P : Type v} [PartialOrder P] (F : ℕ → P) (X0 : ℕ),
        ¬ ∀ x, X0 < x →
          (F (runs (f x)) < F (runs x) ∨ (F (runs (f x)) = F (runs x) ∧ R (f x) x))

def barGen (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {P : Type v} [PartialOrder P] (F : Multiset ℕ → P) (X0 : ℕ),
        ¬ ∀ x, X0 < x →
          (F (lam (f x)) < F (lam x) ∨ (F (lam (f x)) = F (lam x) ∧ R (f x) x))

def lamEdgeGen (f : ℕ → ℕ) (X0 : ℕ) (π π' : Multiset ℕ) : Prop :=
  ∃ x, X0 < x ∧ lam x = π ∧ lam (f x) = π'

def gGen (f : ℕ → ℕ) : Prop :=
  ∀ X0 : ℕ, 1 ≤ X0 → ∀ π π' : Multiset ℕ, inC X0 π → inC X0 π' →
    Relation.ReflTransGen (lamEdgeGen f X0) π π'

example : blkGen.{u, v} T = r6blk_stmt.{u, v} := rfl
example : barGen.{u, v} T = r6bar_stmt.{u, v} := rfl
example : gGen T = r6g_stmt := rfl


/-- For the original map `T`, the same pair `{1,1}`, `{3}` is connected both ways by the cycle `{1,1} → {3} → {2,1} → {1,1}` inside `C(1)`
(`x = 9, 7, 11`, all `> 1`) (a small case of the conclusion of `H3.r6g`). -/
example : Relation.ReflTransGen (lamEdge 1) {1, 1} {3} ∧ Relation.ReflTransGen (lamEdge 1) {3} {1, 1} := by
  have e1 : lamEdge 1 {1, 1} {3} := by
    refine ⟨9, by norm_num, ?_, ?_⟩
    · have h : pseq 9 = [2] := by simp [pseq, bitsL, stages, elimStep]
      rw [lam, h]; decide
    · have hT : T 9 = 14 := by decide
      have h : pseq 14 = [1, 1, 1] := by simp [pseq, bitsL, stages, elimStep]
      rw [hT, lam, h]; decide
  have e2 : lamEdge 1 {3} {2, 1} := by
    refine ⟨7, by norm_num, ?_, ?_⟩
    · have h : pseq 7 = [1, 1, 1] := by simp [pseq, bitsL, stages, elimStep]
      rw [lam, h]; decide
    · have hT : T 7 = 11 := by decide
      have h : pseq 11 = [2, 1] := by simp [pseq, bitsL, stages, elimStep]
      rw [hT, lam, h]; decide
  have e3 : lamEdge 1 {2, 1} {1, 1} := by
    refine ⟨11, by norm_num, ?_, ?_⟩
    · have h : pseq 11 = [2, 1] := by simp [pseq, bitsL, stages, elimStep]
      rw [lam, h]; decide
    · have hT : T 11 = 17 := by decide
      have h : pseq 17 = [2] := by simp [pseq, bitsL, stages, elimStep]
      rw [hT, lam, h]; decide
  exact ⟨Relation.ReflTransGen.single e1,
    (Relation.ReflTransGen.single e2).tail e3⟩

/-- With `⌊n/2⌋` instead, the form of `H3.r6blk` is false (`R = (<)`, `F` constant). -/
theorem not_blkGen_half : ¬ blkGen.{0, 0} (· / 2) := by
  intro h
  refine h (k := 2) le_rfl (lt_relRecognized le_rfl) (fun _ _ _ h1 h2 => h1.trans h2)
    wellFounded_lt (P := Unit) (fun _ => ()) 0 ?_
  intro x hx
  exact Or.inr ⟨rfl, Nat.div_lt_self hx (by norm_num)⟩

/-- With `⌊n/2⌋` instead, the form of `H3.r6bar` is also false (the same witness, `e = 1`). -/
theorem not_barGen_half : ¬ barGen.{0, 0} (· / 2) := by
  intro h
  refine h (e := 1) le_rfl (lt_relRecognized (by norm_num)) (fun _ _ _ h1 h2 => h1.trans h2)
    wellFounded_lt (P := Unit) (fun _ => ()) 0 ?_
  intro x hx
  exact Or.inr ⟨rfl, Nat.div_lt_self hx (by norm_num)⟩

lemma inC_11 : inC 1 {1, 1} := by
  refine ⟨?_, ⟨1, by simp, odd_one⟩, ?_⟩
  · intro a ha; simp at ha; omega
  · rintro ⟨μ, h, -, -⟩
    have := congrArg Multiset.card h; simp at this

lemma inC_3 : inC 1 {3} := by
  refine ⟨?_, ⟨3, by simp, by decide⟩, ?_⟩
  · intro a ha; simp at ha; omega
  · rintro ⟨μ, h, -, hle⟩
    have : μ = 3 := by simpa using h.symm
    subst this; norm_num at hle

/-- With the identity map instead, the form of `H3.r6g` is false (the only edges are loops). -/
theorem not_gGen_id : ¬ gGen id := by
  intro h
  have hr := h 1 le_rfl {1, 1} {3} inC_11 inC_3
  have : ∀ a b, Relation.ReflTransGen (lamEdgeGen id 1) a b → a = b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ he ih =>
      obtain ⟨x, -, h1, h2⟩ := he
      exact ih.trans (h1.symm.trans h2)
  have := this _ _ hr
  revert this; decide

/-! ### The contrast for `H3.r6g` with `⌊n/2⌋`: the weight of λ (the sum of the parts) is the number of 1s, and halving does not increase it -/

lemma stages_sum (l : List Bool) : (stages l).sum = l.count true := by
  induction hc : l.count true using Nat.strong_induction_on generalizing l with
  | _ c ih =>
    rw [stages]
    split_ifs with hm
    · have h1 := elimStep_count l
      have h2 := elimStep_pos l hm
      rw [List.sum_cons, ih _ (by omega) _ rfl]
      omega
    · simp only [List.sum_nil]
      rw [← hc]; exact (List.count_eq_zero.mpr hm).symm

lemma ind_sum (c M : ℕ) :
    ((List.range M).map (fun i => if i + 1 ≤ c then 1 else 0)).sum = min c M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs <;> omega

lemma conj_sum_aux (p : List ℕ) (M : ℕ) :
    ((List.range M).map (fun i => (p.filter (fun c => decide (i + 1 ≤ c))).length)).sum =
      (p.map (fun c => min c M)).sum := by
  induction p with
  | nil => simp
  | cons c p ih =>
    have : (fun i => ((c :: p).filter (fun c => decide (i + 1 ≤ c))).length) =
        (fun i => (if i + 1 ≤ c then 1 else 0) + (p.filter (fun c => decide (i + 1 ≤ c))).length) := by
      funext i; rw [List.filter_cons]; split_ifs with h1 h2 h2 <;> simp_all; omega
    rw [this, List.sum_map_add, ih, ind_sum]
    simp

lemma le_foldr_max (p : List ℕ) : ∀ c ∈ p, c ≤ p.foldr max 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    intro c hc
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact le_max_left _ _
    · exact (ih c hc).trans (le_max_right _ _)

lemma conjP_sum (p : List ℕ) : (conjP p).sum = p.sum := by
  rw [conjP, Multiset.sum_coe, conj_sum_aux]
  have : ∀ c ∈ p, min c (p.foldr max 0) = c := fun c hc => min_eq_left (le_foldr_max p c hc)
  rw [List.map_congr_left this, List.map_id']

lemma lam_sum (n : ℕ) : (lam n).sum = (bitsL n).count true := by
  rw [lam, conjP_sum, pseq, stages_sum]

lemma bits_half (n : ℕ) : (bitsL (n / 2)).count true ≤ (bitsL n).count true := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : bitsL n = decide (n % 2 = 1) :: bitsL (n / 2) := by
      simp [bitsL, Nat.digits_def' (by norm_num : 1 < 2) hn]
    rw [this, List.count_cons]; omega

/-- With `⌊n/2⌋` instead, the form of `H3.r6g` is false (one cannot go from `{1,1}` to `{3}`: the weight cannot rise from 2 to 3). -/
theorem not_gGen_half : ¬ gGen (· / 2) := by
  intro h
  have hr := h 1 le_rfl {1, 1} {3} inC_11 inC_3
  have : ∀ a b, Relation.ReflTransGen (lamEdgeGen (· / 2) 1) a b → b.sum ≤ a.sum := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | tail _ he ih =>
      obtain ⟨x, -, h1, h2⟩ := he
      subst h1 h2
      rw [lam_sum] at ih ⊢
      exact (bits_half x).trans ih
  have := this _ _ hr
  simp at this


/-! ## 3. An attempt at a short proof: if `F` is constant, the conclusion of `H3.r6blk` is exactly the corollary `autoWF_X0_all`.
For general `F` there is no means to pass the strict descent steps of `F ∘ b` to `autoWF_X0_all` (the comparison of `b` is not automatic),
so this route stops at the constant case. -/
example {τ : Type} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) (htr : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {P : Type} [PartialOrder P] (c : P) (X0 : ℕ) :
    ¬ ∀ x, X0 < x → ((fun _ => c : ℕ → P) (runs (T x)) < (fun _ => c : ℕ → P) (runs x) ∨
      ((fun _ => c : ℕ → P) (runs (T x)) = (fun _ => c : ℕ → P) (runs x) ∧ R (T x) x)) := by
  intro h
  apply Collatz.Buchi.AutoWFWindow.autoWF_X0_all hk hN htr hwf (X0 + 1)
  intro n hn
  rcases h n (by omega) with h1 | h1
  · exact (lt_irrefl _ h1).elim
  · exact h1.2

end Collatz.Buchi.R3.H3.SH3

