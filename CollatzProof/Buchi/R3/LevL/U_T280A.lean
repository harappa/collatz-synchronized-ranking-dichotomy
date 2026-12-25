/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_T280A`.
Written proof: the graph and components of the map $g_{280}$.

The map `g280` and the graph lemmas
are placed in the auxiliary namespace `UT280A`; `prodD_eq` clashes with the name of a lemma of the module `U_CONG`, so it is named `prodD_280`.

Difference from the written proof: the written proof shows that the component $\{0,2,4,6\}$ is not expanding by a cycle argument split into "pairs of 6 and the following 0 or
4, and 2" (the product of a nonempty closed walk is $< 1$); here, with the weight $\psi(s) = 2$ ($s \equiv 0 \bmod 4$), $\psi(s) = 1$ (otherwise)
on the even vertices, we check $A_s\psi(t) \le 2\psi(s)$ for each edge $s \to t$ leaving an even vertex, and show by a telescoping product that the product of a
closed walk is at most $2^L$ (a weak inequality suffices to refute expansion). Edges leaving even vertices go to even vertices, so
closed walks starting at an even vertex stay among even vertices. An expanding closed walk from an odd vertex has base point 3 or 5 (the self-loop components).
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_CONG
import CollatzProof.Buchi.R3.LevL.U_BEDGE

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UT280A

/-! ## The map $g_{280}$ and the table of edges -/

/-- The map $g_{280}$ (branches `br280`; (F1) to (F4) are checked class by class). -/
def g280 : FMap (2 ^ 3) where
  br := fun s => some (br280 s)
  two_le := by norm_num
  F1 := by
    intro s β h
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> decide
  F2 := by
    intro s β h
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> decide
  F3 := by
    intro s β h
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> decide
  F4 := by
    intro s β h x hx hxs
    simp only [Option.some.injEq] at h
    subst h
    fin_cases s <;> simp [br280, A280, b280] at hxs ⊢ <;> omega

theorem g280_allD2 : AllD2 g280 := fun _ => ⟨_, rfl, rfl⟩

/-- $\theta_s = (A_s s + b_s)/2$ of the table of successors: the edge $s \to t$ exists iff $t \equiv \theta_s \pmod 4$. -/
def th (s : Fin 8) : ℤ := (((A280 s : ℕ) : ℤ) * ((s : ℕ) : ℤ) + b280 s) / 2

theorem edge_iff_th (s t : Fin (2 ^ 3)) : g280.Edge s t ↔ ((t : ℕ) : ℤ) % 4 = th s % 4 := by
  constructor
  · rintro ⟨β, hβ, -, h⟩
    simp only [g280, Option.some.injEq] at hβ
    subst hβ
    simpa [br280, th, Int.ModEq] using h
  · intro h
    refine ⟨_, rfl, rfl, ?_⟩
    simpa [br280, th, Int.ModEq] using h

/-- The table of edges (the "successors" column of the table in the written proof). -/
theorem edge_dec (s t : Fin (2 ^ 3)) :
    g280.Edge s t ↔ ((t : ℕ) % 4 = [2, 0, 2, 3, 2, 1, 0, 1].getD s 0) := by
  rw [edge_iff_th]
  fin_cases s <;> fin_cases t <;> decide

/-! ## Reachability lemmas -/

theorem reach_to_3 (u : Fin (2 ^ 3)) (h : Reach g280 u 3) : u = 3 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head he _ ih =>
    subst ih
    rw [edge_dec] at he
    rename_i a _
    fin_cases a <;> simp_all

theorem reach_to_5 (u : Fin (2 ^ 3)) (h : Reach g280 u 5) : u = 3 ∨ u = 5 ∨ u = 7 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => simp
  | head he _ ih =>
    rw [edge_dec] at he
    rename_i a c _
    fin_cases a <;> fin_cases c <;> simp_all

theorem reach_from_5 (t : Fin (2 ^ 3)) (h : Reach g280 5 t) : t ≠ 3 ∧ t ≠ 7 := by
  induction h with
  | refl => decide
  | tail _ he ih =>
    rw [edge_dec] at he
    rename_i b c _
    fin_cases b <;> fin_cases c <;> simp_all

theorem reach_to_7 (u : Fin (2 ^ 3)) (h : Reach g280 u 7) : u = 3 ∨ u = 7 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => simp
  | head he _ ih =>
    rw [edge_dec] at he
    rename_i a c _
    fin_cases a <;> fin_cases c <;> simp_all

/-- From an even vertex one can reach only even vertices. -/
theorem reach_even {u t : Fin (2 ^ 3)} (h : Reach g280 u t) (hu : (u : ℕ) % 2 = 0) : (t : ℕ) % 2 = 0 := by
  induction h with
  | refl => exact hu
  | tail _ he ih =>
    rw [edge_dec] at he
    rename_i b c _
    fin_cases b <;> fin_cases c <;> simp_all

/-- An odd vertex can be reached only from odd vertices. -/
theorem reach_odd_back {u t : Fin (2 ^ 3)} (h : Reach g280 u t) (ht : (t : ℕ) % 2 = 1) : (u : ℕ) % 2 = 1 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ht
  | head he _ ih =>
    rw [edge_dec] at he
    rename_i a c _
    fin_cases a <;> fin_cases c <;> simp_all

theorem reach_3_5 : Reach g280 3 5 :=
  Relation.ReflTransGen.head ((edge_dec 3 7).2 (by decide))
    (Relation.ReflTransGen.single ((edge_dec 7 5).2 (by decide)))

theorem not_same_3_5 : ¬ SameComp g280 3 5 := by
  rintro ⟨-, h⟩
  exact (reach_from_5 3 h).1 rfl

theorem same_3 (x : Fin (2 ^ 3)) (h : SameComp g280 x 3) : x = 3 := reach_to_3 x h.1

theorem same_5 (x : Fin (2 ^ 3)) (h : SameComp g280 x 5) : x = 5 := by
  have a := reach_to_5 x h.1
  have b := reach_from_5 x h.2
  tauto

/-! ## The EXP1 components $\{3\}$ and $\{5\}$ -/

theorem exp1_3 : IsEXP1 g280 3 := by
  refine ⟨⟨1, fun _ => 3, ⟨⟨le_rfl, rfl, fun i _ => (edge_dec 3 3).2 (by decide)⟩, ?_⟩,
    Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, ?_⟩
  · simp [FMap.prodA, FMap.prodD, FMap.coefA, FMap.coefD, g280, br280, A280]
  · intro u t₁ t₂ _ h₁ h₂ _ _
    rw [reach_to_3 t₁ h₁.1, reach_to_3 t₂ h₂.1]

theorem exp1_5 : IsEXP1 g280 5 := by
  refine ⟨⟨1, fun _ => 5, ⟨⟨le_rfl, rfl, fun i _ => (edge_dec 5 5).2 (by decide)⟩, ?_⟩,
    Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, ?_⟩
  · simp [FMap.prodA, FMap.prodD, FMap.coefA, FMap.coefD, g280, br280, A280]
  · intro u t₁ t₂ _ h₁ h₂ _ _
    have a1 := reach_to_5 t₁ h₁.1
    have b1 := reach_from_5 t₁ h₁.2
    have a2 := reach_to_5 t₂ h₂.1
    have b2 := reach_from_5 t₂ h₂.2
    have e1 : t₁ = 5 := by tauto
    have e2 : t₂ = 5 := by tauto
    rw [e1, e2]

/-! ## An expanding closed walk has base point 3 or 5 -/

theorem walk_reach {L : ℕ} {p : ℕ → Fin (2 ^ 3)} (hw : g280.Walk L p) :
    ∀ i, i ≤ L → Reach g280 (p 0) (p i) := by
  intro i
  induction i with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ n ih => intro hn; exact Relation.ReflTransGen.tail (ih (by omega)) (hw n (by omega))

theorem walk_reach_back {L : ℕ} {p : ℕ → Fin (2 ^ 3)} (hw : g280.Walk L p) :
    ∀ i, i ≤ L → Reach g280 (p i) (p L) := by
  have key : ∀ k, k ≤ L → Reach g280 (p (L - k)) (p L) := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.sub_zero]; exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro hn
      have he := hw (L - (n + 1)) (by omega)
      rw [show L - (n + 1) + 1 = L - n by omega] at he
      exact Relation.ReflTransGen.head he (ih (by omega))
  intro i hi
  have := key (L - i) (by omega)
  rwa [show L - (L - i) = i by omega] at this

/-- The weight on the even vertices: $\psi(s) = 2$ ($s \equiv 0 \bmod 4$), $\psi(s) = 1$ (otherwise). -/
def psi (s : Fin (2 ^ 3)) : ℕ := if (s : ℕ) % 4 = 0 then 2 else 1

/-- For an edge $s \to t$ leaving an even vertex, $A_s\psi(t) \le 2\psi(s)$. -/
theorem edge_psi (s t : Fin (2 ^ 3)) (hs : (s : ℕ) % 2 = 0) (he : g280.Edge s t) :
    g280.coefA s * psi t ≤ 2 * psi s := by
  rw [edge_dec] at he
  fin_cases s <;> fin_cases t <;> simp_all [psi, FMap.coefA, g280, br280, A280]

theorem prodD_280 (L : ℕ) (p : ℕ → Fin (2 ^ 3)) : g280.prodD L p = 2 ^ L := by
  simp [FMap.prodD, FMap.coefD, g280, br280]

/-- A closed walk based at an even vertex is not expanding ($\Pi \le 2^L$). -/
theorem no_exp_even {L : ℕ} {p : ℕ → Fin (2 ^ 3)} (hcw : g280.ClosedWalk L p)
    (hev : ((p 0 : Fin (2 ^ 3)) : ℕ) % 2 = 0) : g280.prodA L p ≤ g280.prodD L p := by
  obtain ⟨hL, hcl, hw⟩ := hcw
  have hall : ∀ i, i ≤ L → ((p i : Fin (2 ^ 3)) : ℕ) % 2 = 0 := fun i hi => reach_even (walk_reach hw i hi) hev
  have tele : ∀ n, n ≤ L → g280.prodA n p * psi (p n) ≤ 2 ^ n * psi (p 0) := by
    intro n
    induction n with
    | zero => intro _; simp [FMap.prodA]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := edge_psi (p n) (p (n + 1)) (hall n (by omega)) (hw n (by omega))
      rw [FMap.prodA, Finset.prod_range_succ, ← FMap.prodA]
      calc g280.prodA n p * g280.coefA (p n) * psi (p (n + 1))
          = g280.prodA n p * (g280.coefA (p n) * psi (p (n + 1))) := by ring
        _ ≤ g280.prodA n p * (2 * psi (p n)) := Nat.mul_le_mul_left _ h2
        _ = 2 * (g280.prodA n p * psi (p n)) := by ring
        _ ≤ 2 * (2 ^ n * psi (p 0)) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ (n + 1) * psi (p 0) := by ring
  have h := tele L le_rfl
  rw [hcl] at h
  have hpos : 0 < psi (p 0) := by unfold psi; split_ifs <;> norm_num
  rw [prodD_280]
  exact Nat.le_of_mul_le_mul_right h hpos

/-- The base point of an expanding closed walk is 3 or 5. -/
theorem exp_walk_p0 {L : ℕ} {p : ℕ → Fin (2 ^ 3)} (h : ExpandingWalk g280 L p) : p 0 = 3 ∨ p 0 = 5 := by
  obtain ⟨hcw, hlt⟩ := h
  by_cases hev : ((p 0 : Fin (2 ^ 3)) : ℕ) % 2 = 0
  · exact absurd hlt (not_lt.2 (no_exp_even hcw hev))
  · obtain ⟨hL, hcl, hw⟩ := hcw
    have he : g280.Edge (p 0) (p 1) := hw 0 hL
    have hr : Reach g280 (p 1) (p 0) := by
      have := walk_reach_back hw 1 hL; rwa [hcl] at this
    generalize p 1 = q1 at he hr
    generalize p 0 = q0 at he hr hev ⊢
    rw [edge_dec] at he
    fin_cases q0
    · simp at hev
    · have := reach_odd_back hr (by decide)
      fin_cases q1 <;> simp_all
    · simp at hev
    · simp
    · simp at hev
    · simp
    · simp at hev
    · have := reach_to_7 q1 hr
      fin_cases q1 <;> simp_all

/-! ## No INF, $e^* = 2$ -/

theorem not_hasINF : ¬ HasINF g280 := by
  rintro ⟨L, p, hexp, u, t₁, t₂, -, h₁, h₂, hne, -, -⟩
  rcases exp_walk_p0 hexp with h | h <;> rw [h] at h₁ h₂
  · exact hne ((same_3 t₁ h₁).trans (same_3 t₂ h₂).symm)
  · exact hne ((same_5 t₁ h₁).trans (same_5 t₂ h₂).symm)

theorem exp1_mem (s : Fin (2 ^ 3)) (h : IsEXP1 g280 s) : s = 3 ∨ s = 5 := by
  obtain ⟨⟨L, p, hexp, hsc⟩, -⟩ := h
  rcases exp_walk_p0 hexp with h | h <;> rw [h] at hsc
  · exact Or.inl (same_3 s hsc)
  · exact Or.inr (same_5 s hsc)

theorem eStar_eq_two : eStar g280 = 2 := by
  classical
  unfold eStar
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun _ => ⟨![3, 5], ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · exact exp1_3
    · exact exp1_5
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    exact ⟨reach_3_5, not_same_3_5⟩
  · intro k hk _ hc
    obtain ⟨c, hc1, hc2⟩ := hc
    have d01 := (hc2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def])).2
    have d02 := (hc2 ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def])).2
    have d12 := (hc2 ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def])).2
    have m0 := exp1_mem _ (hc1 ⟨0, by omega⟩)
    have m1 := exp1_mem _ (hc1 ⟨1, by omega⟩)
    have m2 := exp1_mem _ (hc1 ⟨2, by omega⟩)
    have refl : ∀ x : Fin (2 ^ 3), SameComp g280 x x :=
      fun x => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    rcases m0 with e0 | e0 <;> rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2 <;>
      simp only [e0, e1, e2] at d01 d02 d12 <;>
      first | exact d01 (refl _) | exact d02 (refl _) | exact d12 (refl _)

end UT280A

/-- The map $g_{280}$ exists, belongs to the family, has no INF component, and $e^* = 2$. -/
theorem t280_graph : ∃ g : FMap (2 ^ 3), (∀ s, g.br s = some (br280 s)) ∧ AllD2 g ∧ ¬ HasINF g ∧ eStar g = 2 :=
  ⟨UT280A.g280, fun _ => rfl, UT280A.g280_allD2, UT280A.not_hasINF, UT280A.eStar_eq_two⟩

end Collatz.Buchi.R3.LevL
