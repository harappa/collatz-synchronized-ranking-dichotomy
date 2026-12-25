import CollatzProof.Buchi.R3.Paper2

/-!
# `J9` (d): `1 ≤ X0` in theorem `H3.r6g` cannot be dropped (false for `X0 = 0`)

The claim "false for $X_0 = 0$ (the class $(1)$ is a one-point component)" is confirmed in Lean.
$\lambda(x) = (1)$ only for $x$ with a single binary 1 (powers of 2), and their $T(x)$ is again a power of 2, so
in $G_\lambda(0)$ the only edges leaving the class $(1)$ return to $(1)$. Both $(1)$ and $(3)$ lie in $C(0)$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.J9

open Collatz.Buchi Collatz.Buchi.R3 Collatz.Buchi.R3.H3

/-- The number of binary 1s. -/
def ones (n : ℕ) : ℕ := (bitsL n).count true

lemma bitsL_pos (n : ℕ) (hn : 0 < n) : bitsL n = decide (n % 2 = 1) :: bitsL (n / 2) := by
  unfold bitsL
  rw [Nat.digits_def' (by norm_num) hn]
  rfl

lemma ones_pos (n : ℕ) (hn : 0 < n) : ones n = (if n % 2 = 1 then 1 else 0) + ones (n / 2) := by
  unfold ones
  rw [bitsL_pos n hn, List.count_cons]
  by_cases h : n % 2 = 1 <;> simp [h] <;> omega

lemma ones_zero_iff (n : ℕ) : ones n = 0 → n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    by_contra hn
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    rw [ones_pos n hp] at h
    have h1 : n % 2 = 0 := by by_contra h'; simp [show n % 2 = 1 by omega] at h
    have h2 : ones (n / 2) = 0 := by simp [h1] at h; exact h
    have := ih (n / 2) (by omega) h2
    omega

lemma ones_T (x : ℕ) (h : ones x = 1) : ones (T x) = 1 := by
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | hp
    · simp [ones, bitsL] at h
    · exact hp
  have e := ones_pos x hx
  by_cases hev : x % 2 = 0
  · have : T x = x / 2 := by simp [T, hev]
    rw [this]; simp [hev] at e; omega
  · have h1 : x % 2 = 1 := by omega
    simp only [h1, ↓reduceIte] at e
    have h0 : ones (x / 2) = 0 := by omega
    have hx1 : x = 1 := by have := ones_zero_iff _ h0; omega
    subst hx1
    decide

lemma stages_cons (l : List Bool) (h : true ∈ l) :
    stages l = (elimStep l).2 :: stages (elimStep l).1 := by
  rw [stages]; simp [h]

lemma stages_nil (l : List Bool) (h : true ∉ l) : stages l = [] := by
  rw [stages]; simp [h]

/-- If `λ(x) = (1)`, there is a single 1. -/
lemma ones_of_lam (x : ℕ) (h : lam x = {1}) : ones x = 1 := by
  unfold lam pseq at h
  have hl1 : ones x = (bitsL x).count true := rfl
  set l := bitsL x
  by_cases hl : true ∈ l
  · rw [stages_cons l hl] at h
    have ha : 0 < (elimStep l).2 := elimStep_pos l hl
    unfold conjP at h
    have hc := congrArg Multiset.card h
    simp only [Multiset.coe_card, List.length_map, List.length_range, Multiset.card_singleton,
      List.foldr_cons] at hc
    rw [List.foldr_cons, hc, List.range_one, List.map_singleton, Multiset.coe_singleton,
      Multiset.singleton_inj] at h
    have hfilt : ((elimStep l).2 :: stages (elimStep l).1).filter (fun c => decide (1 ≤ c)) =
        (elimStep l).2 :: (stages (elimStep l).1).filter (fun c => decide (1 ≤ c)) :=
      List.filter_cons_of_pos (by simp; omega)
    have h' : ((elimStep l).2 :: (stages (elimStep l).1).filter (fun c => decide (1 ≤ c))).length = 1 := by
      rw [← hfilt]; simpa using h
    have hs : true ∉ (elimStep l).1 := by
      intro ht
      have hb := elimStep_pos _ ht
      rw [stages_cons _ ht, List.filter_cons_of_pos (by simp; omega)] at h'
      simp at h'
    have hcnt := elimStep_count l
    have h0 : ((elimStep l).1).count true = 0 := List.count_eq_zero.mpr hs
    have hmax : max (elimStep l).2 ((stages (elimStep l).1).foldr max 0) = 1 := hc
    have ha1 : (elimStep l).2 = 1 := by omega
    omega
  · rw [stages_nil l hl] at h
    simp [conjP] at h

/-- If there is a single 1, then `λ = (1)`. -/
lemma lam_of_ones (x : ℕ) (h : ones x = 1) : lam x = {1} := by
  unfold lam pseq
  have hl1 : ones x = (bitsL x).count true := rfl
  set l := bitsL x
  have hl : true ∈ l := by
    by_contra hn
    have : l.count true = 0 := List.count_eq_zero.mpr hn
    omega
  rw [stages_cons l hl]
  have hcnt := elimStep_count l
  have ha := elimStep_pos l hl
  have ha1 : (elimStep l).2 = 1 := by omega
  have hs : true ∉ (elimStep l).1 := by
    intro ht
    have := List.count_pos_iff.mpr ht
    omega
  rw [stages_nil _ hs, ha1]
  decide

lemma edge_from_one (π' : Multiset ℕ) (h : lamEdge 0 {1} π') : π' = {1} := by
  obtain ⟨x, -, hx, rfl⟩ := h
  exact lam_of_ones _ (ones_T x (ones_of_lam x hx))

lemma inC0_one : inC 0 {1} := by
  refine ⟨by simp [IsPart], ⟨1, by simp, odd_one⟩, ?_⟩
  rintro ⟨μ, hμ, -, hle⟩
  rw [Multiset.singleton_inj] at hμ
  subst hμ
  norm_num at hle

lemma inC0_three : inC 0 {3} := by
  refine ⟨by simp [IsPart], ⟨3, by simp, by decide⟩, ?_⟩
  rintro ⟨μ, hμ, -, hle⟩
  rw [Multiset.singleton_inj] at hμ
  subst hμ
  norm_num at hle

/-- The form of `H3.r6g_stmt` with `1 ≤ X0` dropped. -/
def r6g_noX0_stmt : Prop :=
  ∀ X0 : ℕ, ∀ π π' : Multiset ℕ, inC X0 π → inC X0 π' →
    Relation.ReflTransGen (lamEdge X0) π π'

/-- For `X0 = 0`, $(3)$ cannot be reached from $(1)$. -/
theorem r6g_X0zero_false :
    ¬ ∀ π π' : Multiset ℕ, inC 0 π → inC 0 π' → Relation.ReflTransGen (lamEdge 0) π π' := by
  intro h
  have hr := h {1} {3} inC0_one inC0_three
  have key : ∀ π', Relation.ReflTransGen (lamEdge 0) {1} π' → π' = {1} := by
    intro π' hr'
    induction hr' with
    | refl => rfl
    | tail _ he ih => rw [ih] at he; exact edge_from_one _ he
  have := key _ hr
  rw [Multiset.singleton_inj] at this
  omega

theorem not_r6g_noX0 : ¬ r6g_noX0_stmt := fun h => r6g_X0zero_false (h 0)

end Collatz.Buchi.R3.J9

#print axioms Collatz.Buchi.R3.J9.r6g_X0zero_false
#print axioms Collatz.Buchi.R3.J9.not_r6g_noX0
