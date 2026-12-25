import CollatzProof.Buchi.R3.H3.Defs
import CollatzProof.Buchi.R3.H3.U_L1
import CollatzProof.Buchi.R3.H3.U_L2
import CollatzProof.Buchi.R3.H3.U_K
import CollatzProof.Buchi.R3.H3.U_P

/-!
# Implementation `U_G6` of `R3/H3`

The lemmas are proved without `sorry`. It uses lemmas of the modules `U_L1`, `U_L2`, `U_K`, and `U_P`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H3.UG6`. Source: the proof of theorem `H3.r6g` in the written proof.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3.UG6

open Collatz.Buchi Collatz.Buchi.R3.H3 Multiset

/-- Close an equation of multisets by comparing counts. -/
macro "msext6" : tactic => `(tactic| (ext c; (simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate, Multiset.count_nsmul, Multiset.count_zero]); (try (split_ifs <;> omega))))

/-- The class $(1^a) \uplus (2^b)$ of $U^\ast$. -/
def UU (a b : ℕ) : Multiset ℕ := Multiset.replicate a 1 + Multiset.replicate b 2

theorem lam_zero : lam 0 = 0 := by simp [lam, pseq, bitsL, stages, conjP]

theorem lam_one : lam 1 = {1} := by
  have h : pseq 1 = [1] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide

theorem lam_three : lam 3 = {2} := by
  have h : pseq 3 = [1, 1] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide

theorem lam_nine : lam 9 = {1, 1} := by
  have h : pseq 9 = [2] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide

theorem lam_ten : lam 10 = {1, 1} := by
  have h : pseq 10 = [2] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide

theorem fM_one : fM 1 = {2} := by simp [fM]
theorem fM_two : fM 2 = {1, 1} := by simp [fM]
theorem fM_four : fM 4 = {2, 1, 1} := by simp [fM]

theorem two_ones : ({1, 1} : Multiset ℕ) = Multiset.replicate 2 1 := rfl

theorem bind_rep (n a : ℕ) (f : ℕ → Multiset ℕ) : (Multiset.replicate n a).bind f = n • f a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ, Multiset.cons_bind, ih, succ_nsmul, add_comm]

theorem UU_isPart (a b : ℕ) : IsPart (UU a b) := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx <;>
    · rw [Multiset.eq_of_mem_replicate hx]; norm_num

/-- One step M on $U^\ast$: $(a, b) \to (2b + 1, a - 1)$. -/
theorem stepM_U (X0 a b : ℕ) (ha : 1 ≤ a) (hab : ¬ (a = 1 ∧ b = 0)) :
    lamEdge X0 (UU a b) (UU (2 * b + 1) (a - 1)) := by
  have hne : UU (a - 1) b ≠ 0 := by
    intro h
    have := congrArg Multiset.card h
    simp [UU] at this; omega
  have e := stepM X0 (UU (a - 1) b) (UU_isPart _ _) hne
  have e1 : {1} + UU (a - 1) b = UU a b := by unfold UU; msext6
  have e2 : {1} + (UU (a - 1) b).bind fM = UU (2 * b + 1) (a - 1) := by
    unfold UU; rw [Multiset.add_bind, bind_rep, bind_rep, fM_one, fM_two]; msext6
  rwa [e1, e2] at e

/-- A combined step M followed by a step M: $(a, b) \to (2a - 3, 2b + 1)$ ($a \ge 3$). -/
theorem merge2_U (X0 a b : ℕ) (ha : 3 ≤ a) :
    Relation.ReflTransGen (lamEdge X0) (UU a b) (UU (2 * a - 3) (2 * b + 1)) := by
  have hc : 2 ≤ (UU (a - 1) b).count 1 := by
    unfold UU; simp [Multiset.count_replicate]; omega
  have e := stepM_merge X0 (UU (a - 1) b) (UU_isPart _ _) hc
  have e1 : {1} + UU (a - 1) b = UU a b := by unfold UU; msext6
  have e2 : UU (a - 1) b - {1, 1} = UU (a - 3) b := by
    unfold UU; ext c
    simp only [Multiset.count_sub, Multiset.insert_eq_cons, Multiset.count_add,
      Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]
    split_ifs <;> omega
  rw [e1, e2] at e
  set τ : Multiset ℕ := {4} + (UU (a - 3) b).bind fM with hτ
  have e3 : {1} + {4} + (UU (a - 3) b).bind fM = {1} + τ := by rw [hτ, add_assoc]
  rw [e3] at e
  have hτP : IsPart τ := by
    rw [hτ]; unfold UU; rw [Multiset.add_bind, bind_rep, bind_rep, fM_one, fM_two]
    intro x hx
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_nsmul,
      Multiset.insert_eq_cons, Multiset.mem_cons] at hx
    omega
  have hτ0 : τ ≠ 0 := by rw [hτ]; simp
  have e' := stepM X0 τ hτP hτ0
  have e4 : {1} + τ.bind fM = UU (2 * a - 3) (2 * b + 1) := by
    have ei : (UU (a - 3) b).bind fM = replicate (a - 3) 2 + replicate (b * 2) 1 := by
      unfold UU
      rw [Multiset.add_bind, bind_rep, bind_rep, fM_one, fM_two, Multiset.nsmul_singleton, two_ones,
        Multiset.nsmul_replicate]
    rw [hτ, ei, Multiset.add_bind, Multiset.add_bind, Multiset.singleton_bind,
      bind_rep, bind_rep]; simp only [fM_one, fM_two, fM_four]
    unfold UU; msext6
  rw [e4] at e'
  exact Relation.ReflTransGen.head e (Relation.ReflTransGen.single e')

theorem pow4_ge (m : ℕ) : 3 * m + 1 ≤ 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [pow_succ]; omega

/-- The catalyst edge ($m > X_0$): $(1^m) \uplus \lambda(h) \to \lambda(3h + 1)$. -/
theorem catEdge (X0 h m : ℕ) (hm : X0 < m) :
    lamEdge X0 (Multiset.replicate m 1 + lam h) (lam (3 * h + 1)) := by
  obtain ⟨-, h2, h3⟩ := catalyst h m (by omega)
  refine ⟨_, ?_, h2, h3⟩
  have := pow4_ge m
  have : m ≤ (4 ^ m - 1) / 3 := by omega
  omega

theorem zip3 (Gs cs : List ℕ) :
    3 * (List.zipWith (fun g c => 2 ^ g * c.1) Gs (cs.map (fun c => (c, 3 * c)))).sum =
      (List.zipWith (fun g c => 2 ^ g * c.2) Gs (cs.map (fun c => (c, 3 * c)))).sum := by
  induction cs generalizing Gs with
  | nil => simp
  | cons c cs ih =>
    cases Gs with
    | nil => simp
    | cons g Gs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
      rw [mul_add, ih Gs]; ring

/-- In a separated configuration, $h$ and $3h + 1$ are split simultaneously. -/
theorem sepT (a0 : ℕ) (cs : List ℕ) :
    ∃ h, lam h = lam a0 + (cs.map lam).sum ∧
      lam (3 * h + 1) = lam (3 * a0 + 1) + (cs.map (fun c => lam (3 * c))).sum := by
  obtain ⟨Gs, -, -, h1, h2⟩ := sep_pairs a0 (3 * a0 + 1) (cs.map (fun c => (c, 3 * c))) 0
  refine ⟨a0 + (List.zipWith (fun g c => 2 ^ g * c.1) Gs (cs.map (fun c => (c, 3 * c)))).sum,
    ?_, ?_⟩
  · rw [h1, List.map_map]; rfl
  · have e : 3 * (a0 + (List.zipWith (fun g c => 2 ^ g * c.1) Gs
        (cs.map (fun c => (c, 3 * c)))).sum) + 1 = 3 * a0 + 1 +
        (List.zipWith (fun g c => 2 ^ g * c.2) Gs (cs.map (fun c => (c, 3 * c)))).sum := by
      rw [← zip3]; ring
    rw [e, h2, List.map_map]; rfl

/-- Proposition `H3.r66` (i): if $m > X_0$ and $A \ge 1$, there is an edge $(m + B, \lfloor A/2 \rfloor) \to (A, B)$. -/
theorem edge_i (X0 m A B : ℕ) (hm : X0 < m) (hA : 1 ≤ A) :
    lamEdge X0 (UU (m + B) (A / 2)) (UU A B) := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' A
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨h, h1, h2⟩ := sepT 3 (List.replicate k' 3 ++ List.replicate B 1)
    have e := catEdge X0 h m hm
    have eS : Multiset.replicate m 1 + lam h = UU (m + B) (A / 2) := by
      rw [h1]
      simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        lam_three, lam_one]
      rw [show A / 2 = k' + 1 by omega]; unfold UU; msext6
    have eT : lam (3 * h + 1) = UU A B := by
      rw [h2]
      simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        Nat.reduceMul, Nat.reduceAdd, lam_nine, lam_ten, lam_three]
      unfold UU; msext6
    rwa [eS, eT] at e
  · obtain ⟨h, h1, h2⟩ := sepT 0 (List.replicate k 3 ++ List.replicate B 1)
    have e := catEdge X0 h m hm
    have eS : Multiset.replicate m 1 + lam h = UU (m + B) (A / 2) := by
      rw [h1]
      simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        lam_three, lam_one, lam_zero]
      rw [show A / 2 = k by omega]; unfold UU; msext6
    have eT : lam (3 * h + 1) = UU A B := by
      rw [h2]
      simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        Nat.reduceMul, mul_zero, zero_add, lam_nine, lam_one, lam_three]
      unfold UU; msext6
    rwa [eS, eT] at e

/-- Proposition `H3.r66` (ii): two steps. -/
theorem two_step (X0 a b A B : ℕ) (h1 : X0 + A / 2 < a) (h2 : X0 + B < 2 * b) (hA : 1 ≤ A) :
    Relation.ReflTransGen (lamEdge X0) (UU a b) (UU A B) := by
  have e1 := edge_i X0 (a - A / 2) (2 * b) (A / 2) (by omega) (by omega)
  rw [show a - A / 2 + A / 2 = a by omega, show 2 * b / 2 = b by omega] at e1
  have e2 := edge_i X0 (2 * b - B) A B (by omega) hA
  rw [show 2 * b - B + B = 2 * b by omega] at e2
  exact Relation.ReflTransGen.head e1 (Relation.ReflTransGen.single e2)

/-- Second half of proposition `H3.r66` (iii): stretch both coordinates by applying step M twice at a time. -/
theorem grow (X0 : ℕ) : ∀ n a b, 2 ≤ a → 1 ≤ b → ∃ a' b', n ≤ a' ∧ n ≤ b' ∧ 2 ≤ a' ∧ 1 ≤ b' ∧
    Relation.ReflTransGen (lamEdge X0) (UU a b) (UU a' b') := by
  intro n
  induction n with
  | zero => intro a b ha hb; exact ⟨a, b, by omega, by omega, ha, hb, Relation.ReflTransGen.refl⟩
  | succ n ih =>
    intro a b ha hb
    obtain ⟨a', b', h1, h2, h3, h4, hR⟩ := ih a b ha hb
    have e1 := stepM_U X0 a' b' (by omega) (by omega)
    have e2 := stepM_U X0 (2 * b' + 1) (a' - 1) (by omega) (by omega)
    refine ⟨2 * (a' - 1) + 1, 2 * b' + 1 - 1, by omega, by omega, by omega, by omega, ?_⟩
    exact hR.trans (Relation.ReflTransGen.head e1 (Relation.ReflTransGen.single e2))

/-- First half of proposition `H3.r66` (iii): to a class with $a \ge 2$ and $b \ge 1$. -/
theorem to_good (X0 a b : ℕ) (ha : 1 ≤ a) (hab : ¬ (a = 1 ∧ b = 0)) :
    ∃ a' b', 2 ≤ a' ∧ 1 ≤ b' ∧ Relation.ReflTransGen (lamEdge X0) (UU a b) (UU a' b') := by
  by_cases hb : 1 ≤ b
  · by_cases ha2 : 2 ≤ a
    · exact ⟨a, b, ha2, hb, Relation.ReflTransGen.refl⟩
    · have ha1 : a = 1 := by omega
      subst ha1
      have e1 := stepM_U X0 1 b le_rfl hab
      have e2 := merge2_U X0 (2 * b + 1) (1 - 1) (by omega)
      exact ⟨_, _, by omega, by omega, Relation.ReflTransGen.head e1 e2⟩
  · have hb0 : b = 0 := by omega
    subst hb0
    by_cases ha3 : 3 ≤ a
    · exact ⟨_, _, by omega, by omega, merge2_U X0 a 0 ha3⟩
    · have ha2 : a = 2 := by omega
      subst ha2
      have e1 := stepM_U X0 2 0 (by omega) (by omega)
      have e2 := stepM_U X0 (2 * 0 + 1) (2 - 1) (by omega) (by omega)
      have e3 := merge2_U X0 (2 * (2 - 1) + 1) (2 * 0 + 1 - 1) (by omega)
      exact ⟨_, _, by omega, by omega,
        Relation.ReflTransGen.head e1 (Relation.ReflTransGen.head e2 e3)⟩

end Collatz.Buchi.R3.H3.UG6

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi

/-- `U_G6`: **proposition `H3.r66`** ($U^\ast$ lies in one strongly connected component). -/
theorem r66 (X0 : ℕ) (hX : 1 ≤ X0) (π π' : Multiset ℕ) (h : inU π) (h' : inU π') :
    Relation.ReflTransGen (lamEdge X0) π π' := by
  obtain ⟨a, b, ha, hab, rfl⟩ := h
  obtain ⟨A, B, hA, -, rfl⟩ := h'
  obtain ⟨a1, b1, h1, h2, hR1⟩ := UG6.to_good X0 a b ha hab
  obtain ⟨a2, b2, h3, h4, -, -, hR2⟩ := UG6.grow X0 (X0 + A + B + 1) a1 b1 h1 h2
  have hR3 := UG6.two_step X0 a2 b2 A B (by omega) (by omega) hA
  exact hR1.trans (hR2.trans hR3)

end Collatz.Buchi.R3.H3
