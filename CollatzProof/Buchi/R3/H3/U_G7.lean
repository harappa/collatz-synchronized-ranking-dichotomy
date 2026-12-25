import CollatzProof.Buchi.R3.H3.Defs
import CollatzProof.Buchi.R3.H3.U_L1
import CollatzProof.Buchi.R3.H3.U_L2
import CollatzProof.Buchi.R3.H3.U_K
import CollatzProof.Buchi.R3.H3.U_P

/-!
# Implementation `U_G7` of `R3/H3`

The lemmas are proved without `sorry`. It uses lemmas of the modules `U_L1`, `U_L2`, `U_K`, and `U_P`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H3.UG7`. Source: the proof of theorem `H3.r6g` in the written proof.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3.UG7

open Collatz.Buchi Collatz.Buchi.R3.H3 Multiset

/-- Close an equation of multisets by comparing counts. -/
macro "msext7" : tactic => `(tactic| (ext c; simp only [Multiset.insert_eq_cons, Multiset.count_add,
  Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]; try (split_ifs <;> omega)))

/-- The sum of the parts that are at least 3 (the measure for step M). -/
def nu (τ : Multiset ℕ) : ℕ := (τ.map (fun a => if 3 ≤ a then a else 0)).sum

theorem nu_add (s t : Multiset ℕ) : nu (s + t) = nu s + nu t := by
  simp [nu, Multiset.map_add, Multiset.sum_add]

theorem nu_cons (a : ℕ) (s : Multiset ℕ) : nu (a ::ₘ s) = (if 3 ≤ a then a else 0) + nu s := by
  simp [nu]

theorem nu_fM (a : ℕ) (ha : 0 < a) :
    nu (fM a) + (if 3 ≤ a then 1 else 0) ≤ (if 3 ≤ a then a else 0) := by
  unfold fM
  by_cases h1 : a = 1
  · subst h1; simp [nu]
  by_cases h2 : a = 2
  · subst h2; simp [nu]
  have h3 : 3 ≤ a := by omega
  simp only [h1, h2, h3, if_false, if_true, Multiset.insert_eq_cons, nu_cons]
  simp [nu]
  split_ifs <;> omega

/-- The number of parts that are at least 3. -/
def cnt (τ : Multiset ℕ) : ℕ := (τ.map (fun a => if 3 ≤ a then 1 else 0)).sum

theorem cnt_cons (a : ℕ) (s : Multiset ℕ) : cnt (a ::ₘ s) = (if 3 ≤ a then 1 else 0) + cnt s := by
  simp [cnt]

theorem cnt_pos (τ : Multiset ℕ) (h : ∃ a ∈ τ, 3 ≤ a) : 0 < cnt τ := by
  obtain ⟨a, ha, h3⟩ := h
  rw [← Multiset.cons_erase ha, cnt_cons, if_pos h3]; omega

theorem nu_bind (τ : Multiset ℕ) (hτ : IsPart τ) :
    nu (τ.bind fM) + cnt τ ≤ nu τ := by
  induction τ using Multiset.induction_on with
  | empty => simp [nu, cnt]
  | cons a s ih =>
    have ha : 0 < a := hτ a (Multiset.mem_cons_self a s)
    have hs : IsPart s := fun b hb => hτ b (Multiset.mem_cons_of_mem hb)
    have h1 := ih hs
    have h2 := nu_fM a ha
    rw [Multiset.cons_bind, nu_add, nu_cons, cnt_cons]
    by_cases h3 : 3 ≤ a
    · simp only [if_pos h3] at h2 ⊢; omega
    · simp only [if_neg h3] at h2 ⊢; omega

theorem fM_isPart (a : ℕ) (ha : 0 < a) : IsPart (fM a) := by
  intro b hb
  unfold fM at hb
  split_ifs at hb with h1 h2
  · simp at hb; omega
  · simp at hb; omega
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb; omega

theorem bind_isPart (τ : Multiset ℕ) (hτ : IsPart τ) : IsPart (τ.bind fM) := by
  intro b hb
  obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.mp hb
  exact fM_isPart a (hτ a ha) b hb

theorem fM_ne_zero (a : ℕ) : fM a ≠ 0 := by
  unfold fM; split_ifs <;> simp

theorem bind_ne_zero (τ : Multiset ℕ) (hτ : τ ≠ 0) : τ.bind fM ≠ 0 := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hτ
  rw [← Multiset.cons_erase ha, Multiset.cons_bind]
  intro h
  exact fM_ne_zero a (add_eq_zero.mp h).1

/-- The shape of a multiset whose parts are only 1 and 2. -/
theorem eq_of_P12 (s : Multiset ℕ) (h : ∀ x ∈ s, x = 1 ∨ x = 2) :
    s = Multiset.replicate (s.count 1) 1 + Multiset.replicate (s.count 2) 2 := by
  ext c
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases h1 : c = 1
  · subst h1; simp
  by_cases h2 : c = 2
  · subst h2; simp
  have : c ∉ s := fun hc => by rcases h c hc with h' | h' <;> contradiction
  rw [Multiset.count_eq_zero_of_notMem this]
  simp [Ne.symm h1, Ne.symm h2]

theorem inU_of_P12 (s : Multiset ℕ) (h : ∀ x ∈ s, x = 1 ∨ x = 2) (h1 : 1 ≤ s.count 1)
    (h2 : 2 ≤ Multiset.card s) : inU s := by
  have hs := eq_of_P12 s h
  refine ⟨s.count 1, s.count 2, h1, ?_, hs⟩
  rintro ⟨ha, hb⟩
  have := congrArg Multiset.card hs
  rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at this
  omega

theorem reach_U (X0 : ℕ) : ∀ n (τ : Multiset ℕ), nu τ = n → IsPart τ → τ ≠ 0 →
    ∃ π', inU π' ∧ Relation.ReflTransGen (lamEdge X0) ({1} + τ) π' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro τ hn hτ hne
    by_cases h3 : ∃ a ∈ τ, 3 ≤ a
    · have hb := nu_bind τ hτ
      have hpos := cnt_pos τ h3
      obtain ⟨π', hU, hR⟩ := ih (nu (τ.bind fM)) (by omega) (τ.bind fM) rfl
        (bind_isPart τ hτ) (bind_ne_zero τ hne)
      exact ⟨π', hU, Relation.ReflTransGen.head (stepM X0 τ hτ hne) hR⟩
    · push Not at h3
      refine ⟨{1} + τ, ?_, Relation.ReflTransGen.refl⟩
      apply inU_of_P12
      · intro x hx
        rw [Multiset.mem_add, Multiset.mem_singleton] at hx
        rcases hx with hx | hx
        · left; exact hx
        · have := hτ x hx; have := h3 x hx; omega
      · simp
      · rw [Multiset.card_add, Multiset.card_singleton]
        have := Multiset.card_pos.mpr hne
        omega

end Collatz.Buchi.R3.H3.UG7

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi Multiset

/-- `U_G7`: **proposition `H3.r67`** (every class of $C(X_0)$ can reach $U^\ast$). -/
theorem r67 (X0 : ℕ) (hX : 1 ≤ X0) (π : Multiset ℕ) (h : inC X0 π) :
    ∃ π', inU π' ∧ Relation.ReflTransGen (lamEdge X0) π π' := by
  obtain ⟨hP, ⟨a, ha, hodd⟩, hS⟩ := h
  suffices hs : ∃ τ, IsPart τ ∧ τ ≠ 0 ∧ Relation.ReflTransGen (lamEdge X0) π ({1} + τ) by
    obtain ⟨τ, h1, h2, h3⟩ := hs
    obtain ⟨π', hU, hR⟩ := UG7.reach_U X0 _ τ rfl h1 h2
    exact ⟨π', hU, h3.trans hR⟩
  by_cases h1 : 1 ∈ π
  · have hπ : {1} + π.erase 1 = π := by rw [Multiset.singleton_add, Multiset.cons_erase h1]
    refine ⟨π.erase 1, fun b hb => hP b (Multiset.mem_of_mem_erase hb), ?_, ?_⟩
    · intro h0
      apply hS
      refine ⟨1, ?_, odd_one, by simpa using hX⟩
      rw [← hπ, h0, add_zero]
    · rw [hπ]
  · have ha1 : a ≠ 1 := fun h' => h1 (h' ▸ ha)
    have ha0 : 0 < a := hP a ha
    have ha3 : 3 ≤ a := by obtain ⟨t, rfl⟩ := hodd; omega
    by_cases hc : Multiset.card π = 1
    · obtain ⟨μ, rfl⟩ := Multiset.card_eq_one.mp hc
      rw [Multiset.mem_singleton] at ha
      subst ha
      have hX' : X0 < 2 ^ a - 1 := by
        by_contra hle
        exact hS ⟨a, rfl, hodd, by omega⟩
      refine ⟨{a - 1}, ?_, by simp, ?_⟩
      · intro b hb; rw [Multiset.mem_singleton] at hb; omega
      · apply Relation.ReflTransGen.single
        refine ⟨2 ^ a - 1, hX', lam_mersenne a (by omega), ?_⟩
        have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        have hodd' : (2 ^ a - 1) % 2 = 1 := by
          have : 2 ^ a = 2 * 2 ^ (a - 1) := by
            rw [← pow_succ']; congr 1; omega
          omega
        have hT : 3 * (2 ^ a - 1) + 1 = 2 * T (2 ^ a - 1) := by
          unfold T; rw [if_neg (by omega)]; omega
        rw [← lam_two_mul, ← hT, lam_three_mersenne_succ a (by omega)]
        msext7
    · have hβ : π.erase a ≠ 0 := by
        intro h0
        apply hc
        rw [← Multiset.cons_erase ha, h0]; rfl
      have hβP : IsPart (π.erase a) := fun b hb => hP b (Multiset.mem_of_mem_erase hb)
      refine ⟨{a - 1} + (π.erase a).bind fM, ?_, by simp, ?_⟩
      · intro b hb
        rcases Multiset.mem_add.mp hb with hb | hb
        · rw [Multiset.mem_singleton] at hb; omega
        · exact UG7.bind_isPart _ hβP b hb
      · apply Relation.ReflTransGen.single
        have e1 : ({a} + π.erase a) = π := by rw [Multiset.singleton_add, Multiset.cons_erase ha]
        have := stepL X0 a (by omega) (π.erase a) hβP hβ
        rw [e1] at this
        convert this using 1
        msext7

end Collatz.Buchi.R3.H3
