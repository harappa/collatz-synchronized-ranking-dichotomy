import CollatzProof.Buchi.R3.H3.Defs
import CollatzProof.Buchi.R3.H3.U_L1
import CollatzProof.Buchi.R3.H3.U_L2
import CollatzProof.Buchi.R3.H3.U_K

/-!
# Implementation of module `U_P` of `R3/H3`: separated configurations and the lemma `edge`; step M, combined step M, step L (from the written proof)

It uses module `U_L1` (`lam_two_mul`, `lam_mersenne`), module `U_L2` (`lam_sep`), and
module `U_K` (`fM_eq`, `lam_three_mersenne_succ`). The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H3.UP`.

Construction of the configuration (a simpler route than the written proof's rule $G_{i+1} \ge 2\max\ell + 4$): for a list of components `c :: cs`, take the first position
$g = B + (\ell(a_0) + s_2(a_0)) + (\ell(b_0) + s_2(b_0))$, build by induction the configuration for the rest with `c.1` and `c.2` as lower parts, and
shift it by $g$. The separation lemma `lam_sep` is used at each step only for the lower parts $a_0$ and $b_0$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3.UP

open Collatz.Buchi Collatz.Buchi.R3.H3

/-- Shifting the positions by `g0` multiplies the sum by `2^g0`. -/
theorem zsum_shift (f : ℕ × ℕ → ℕ) (g0 : ℕ) (Hs : List ℕ) (cs : List (ℕ × ℕ)) :
    (List.zipWith (fun g c => 2 ^ g * f c) (Hs.map (· + g0)) cs).sum =
      2 ^ g0 * (List.zipWith (fun g c => 2 ^ g * f c) Hs cs).sum := by
  induction Hs generalizing cs with
  | nil => simp
  | cons h Hs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih, pow_add]; ring

/-- If every component satisfies `c.2 = 3 c.1`, the second sum is 3 times the first. -/
theorem zsum_three (Gs : List ℕ) (cs : List (ℕ × ℕ)) (hc : ∀ c ∈ cs, c.2 = 3 * c.1) :
    (List.zipWith (fun g c => 2 ^ g * c.2) Gs cs).sum =
      3 * (List.zipWith (fun g c => 2 ^ g * c.1) Gs cs).sum := by
  induction Gs generalizing cs with
  | nil => simp
  | cons g Gs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [ih cs (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')), hc c List.mem_cons_self]; ring

/-- If all positions are at least 1, the sum is even. -/
theorem zsum_even (Gs : List ℕ) (cs : List (ℕ × ℕ)) (hG : ∀ g ∈ Gs, 1 ≤ g) :
    (List.zipWith (fun g c => 2 ^ g * c.1) Gs cs).sum % 2 = 0 := by
  induction Gs generalizing cs with
  | nil => simp
  | cons g Gs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      have h1 := ih cs (fun g' hg' => hG g' (List.mem_cons_of_mem _ hg'))
      obtain ⟨k, hk⟩ : ∃ k, g = k + 1 := ⟨g - 1, by have := hG g List.mem_cons_self; omega⟩
      rw [hk, pow_succ, Nat.add_mod, h1, mul_comm (2 ^ k) 2, mul_assoc, Nat.mul_mod_right]

/-- If all positions are at least `B` and some component has `c.1 ≥ 1`, the sum is at least `2^B`. -/
theorem zsum_ge (B : ℕ) (Gs : List ℕ) (cs : List (ℕ × ℕ)) (hG : ∀ g ∈ Gs, B ≤ g)
    (hl : Gs.length = cs.length) (hpos : ∃ c ∈ cs, 1 ≤ c.1) :
    2 ^ B ≤ (List.zipWith (fun g c => 2 ^ g * c.1) Gs cs).sum := by
  induction Gs generalizing cs with
  | nil =>
    cases cs with
    | nil => simp at hpos
    | cons c cs => simp at hl
  | cons g Gs ih =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      obtain ⟨d, hd, hd1⟩ := hpos
      rcases List.mem_cons.mp hd with rfl | h
      · have : 2 ^ B ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (hG g List.mem_cons_self)
        have : 2 ^ g ≤ 2 ^ g * d.1 := Nat.le_mul_of_pos_right _ hd1
        omega
      · have := ih cs (fun g' hg' => hG g' (List.mem_cons_of_mem _ hg')) hl ⟨d, h, hd1⟩
        omega

/-- The multiset of a sum over a list (a sum of singletons is the original multiset; `bind` is the sum over the list). -/
theorem sum_singleton (l : List ℕ) : (l.map (fun μ => ({μ} : Multiset ℕ))).sum = (l : Multiset ℕ) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, Multiset.singleton_add]; rfl

theorem bind_coe (f : ℕ → Multiset ℕ) (l : List ℕ) : (l : Multiset ℕ).bind f = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [← Multiset.cons_coe, Multiset.cons_bind, ih, List.map_cons, List.sum_cons]

end Collatz.Buchi.R3.H3.UP

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi Collatz.Buchi.R3.H3.UP

/-- P-1: separated configurations (the two sums are split at the same positions). All positions can be taken to be at least `B`. -/
theorem sep_pairs (a0 b0 : ℕ) (cs : List (ℕ × ℕ)) (B : ℕ) :
    ∃ Gs : List ℕ, Gs.length = cs.length ∧ (∀ g ∈ Gs, B ≤ g) ∧
      lam (a0 + (List.zipWith (fun g c => 2 ^ g * c.1) Gs cs).sum) =
        lam a0 + (cs.map (fun c => lam c.1)).sum ∧
      lam (b0 + (List.zipWith (fun g c => 2 ^ g * c.2) Gs cs).sum) =
        lam b0 + (cs.map (fun c => lam c.2)).sum := by
  induction cs generalizing a0 b0 B with
  | nil => exact ⟨[], rfl, by simp, by simp, by simp⟩
  | cons c cs ih =>
    obtain ⟨Hs, hl, -, h1, h2⟩ := ih c.1 c.2 0
    set g := B + ((bitsL a0).length + (bitsL a0).count true) +
      ((bitsL b0).length + (bitsL b0).count true) with hg
    refine ⟨g :: Hs.map (· + g), by simp [hl], ?_, ?_, ?_⟩
    · intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · omega
      · obtain ⟨h, -, rfl⟩ := List.mem_map.mp hg'; omega
    · rw [List.zipWith_cons_cons, List.sum_cons, zsum_shift (fun c => c.1), ← mul_add,
        lam_sep a0 _ g (by omega), h1, List.map_cons, List.sum_cons]
    · rw [List.zipWith_cons_cons, List.sum_cons, zsum_shift (fun c => c.2), ← mul_add,
        lam_sep b0 _ g (by omega), h2, List.map_cons, List.sum_cons]

namespace UP

/-- An edge built from a lower part `a0` (odd) and components (`c.2 = 3 c.1`, with `c.1 ≥ 1` for some). -/
theorem edge (X0 a0 : ℕ) (ha0 : a0 % 2 = 1) (cs : List (ℕ × ℕ)) (hc : ∀ c ∈ cs, c.2 = 3 * c.1)
    (hpos : ∃ c ∈ cs, 1 ≤ c.1) :
    lamEdge X0 (lam a0 + (cs.map (fun c => lam c.1)).sum)
      (lam (3 * a0 + 1) + (cs.map (fun c => lam c.2)).sum) := by
  obtain ⟨Gs, hl, hB, h1, h2⟩ := sep_pairs a0 (3 * a0 + 1) cs (X0 + 1)
  set S := (List.zipWith (fun g c => 2 ^ g * c.1) Gs cs).sum with hS
  have h3 := zsum_three Gs cs hc
  have hev := zsum_even Gs cs (fun g hg => by have := hB g hg; omega)
  have hge := zsum_ge (X0 + 1) Gs cs hB hl hpos
  have hX : X0 < 2 ^ (X0 + 1) := by
    have := Nat.lt_two_pow_self (n := X0 + 1); omega
  refine ⟨a0 + S, by omega, h1, ?_⟩
  have hT : 2 * T (a0 + S) = 3 * a0 + 1 + (List.zipWith (fun g c => 2 ^ g * c.2) Gs cs).sum := by
    unfold T
    have hne : ¬ (a0 + S) % 2 = 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [h3]; omega
  rw [← h2, ← hT, lam_two_mul]

theorem lam_one : lam 1 = {1} := by
  have h : pseq 1 = [1] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide

theorem lam_four : lam 4 = {1} := by
  have h : pseq 4 = [1] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide

theorem lam_five : lam 5 = {1, 1} := by
  have h : pseq 5 = [2] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide

theorem lam_fifteen : lam 15 = {4} := by
  have h : pseq 15 = [1, 1, 1, 1] := by simp [pseq, bitsL, stages, elimStep]
  rw [lam, h]; decide

/-- The components $(B_\mu, 3B_\mu)$ of a list of parts. -/
noncomputable def comps (τ : Multiset ℕ) : List (ℕ × ℕ) := τ.toList.map (fun μ => (2 ^ μ - 1, 3 * (2 ^ μ - 1)))

theorem comps_three (τ : Multiset ℕ) : ∀ c ∈ comps τ, c.2 = 3 * c.1 := by
  intro c hc
  obtain ⟨μ, -, rfl⟩ := List.mem_map.mp hc
  rfl

theorem comps_pos (τ : Multiset ℕ) (hτ : IsPart τ) (hne : τ ≠ 0) : ∃ c ∈ comps τ, 1 ≤ c.1 := by
  obtain ⟨μ, hμ⟩ := Multiset.exists_mem_of_ne_zero hne
  refine ⟨(2 ^ μ - 1, 3 * (2 ^ μ - 1)), List.mem_map.mpr ⟨μ, Multiset.mem_toList.mpr hμ, rfl⟩, ?_⟩
  have h0 := hτ μ hμ
  have : 2 ≤ 2 ^ μ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ μ := Nat.pow_le_pow_right (by norm_num) h0
  simp only; omega

theorem comps_fst (τ : Multiset ℕ) (hτ : IsPart τ) :
    ((comps τ).map (fun c => lam c.1)).sum = τ := by
  unfold comps
  rw [List.map_map]
  have : ∀ μ ∈ τ.toList, ((fun c : ℕ × ℕ => lam c.1) ∘ (fun μ => (2 ^ μ - 1, 3 * (2 ^ μ - 1)))) μ =
      ({μ} : Multiset ℕ) := by
    intro μ hμ
    exact lam_mersenne μ (hτ μ (Multiset.mem_toList.mp hμ))
  rw [List.map_congr_left this, sum_singleton, Multiset.coe_toList]

theorem comps_snd (τ : Multiset ℕ) (hτ : IsPart τ) :
    ((comps τ).map (fun c => lam c.2)).sum = τ.bind fM := by
  unfold comps
  rw [List.map_map]
  have : ∀ μ ∈ τ.toList, ((fun c : ℕ × ℕ => lam c.2) ∘ (fun μ => (2 ^ μ - 1, 3 * (2 ^ μ - 1)))) μ =
      fM μ := by
    intro μ hμ
    exact (fM_eq μ (hτ μ (Multiset.mem_toList.mp hμ))).symm
  rw [List.map_congr_left this]
  conv_rhs => rw [← Multiset.coe_toList τ]
  rw [bind_coe]

end UP

/-- P-2: step M. -/
theorem stepM (X0 : ℕ) (τ : Multiset ℕ) (hτ : IsPart τ) (hne : τ ≠ 0) :
    lamEdge X0 ({1} + τ) ({1} + τ.bind fM) := by
  have h := UP.edge X0 1 rfl (UP.comps τ) (UP.comps_three τ) (UP.comps_pos τ hτ hne)
  rwa [UP.comps_fst τ hτ, UP.comps_snd τ hτ, UP.lam_one, show 3 * 1 + 1 = 4 from rfl,
    UP.lam_four] at h

/-- P-3: combined step M (two 1s into `v = 5`). -/
theorem stepM_merge (X0 : ℕ) (τ : Multiset ℕ) (hτ : IsPart τ) (h2 : 2 ≤ τ.count 1) :
    lamEdge X0 ({1} + τ) ({1} + {4} + (τ - {1, 1}).bind fM) := by
  have hτ' : IsPart (τ - {1, 1}) := fun a ha => hτ a (Multiset.mem_of_le tsub_le_self ha)
  have hle : ({1, 1} : Multiset ℕ) ≤ τ := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a = 1
    · subst ha; simpa using h2
    · simp [ha]
  have h := UP.edge X0 1 rfl ((5, 15) :: UP.comps (τ - {1, 1}))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rfl
      · exact UP.comps_three _ c hc)
    ⟨(5, 15), List.mem_cons_self, by norm_num⟩
  simp only [List.map_cons, List.sum_cons] at h
  rwa [UP.comps_fst _ hτ', UP.comps_snd _ hτ', UP.lam_one, show 3 * 1 + 1 = 4 from rfl,
    UP.lam_four, UP.lam_five, UP.lam_fifteen, add_tsub_cancel_of_le hle, ← add_assoc] at h

/-- P-4: step L (the written proof has odd $a \ge 3$; $a \ge 2$ suffices). -/
theorem stepL (X0 a : ℕ) (ha : 2 ≤ a) (β : Multiset ℕ) (hβ : IsPart β) (hne : β ≠ 0) :
    lamEdge X0 ({a} + β) ({a - 1, 1} + β.bind fM) := by
  have hodd : (2 ^ a - 1) % 2 = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have h := UP.edge X0 (2 ^ a - 1) hodd (UP.comps β) (UP.comps_three β) (UP.comps_pos β hβ hne)
  rwa [UP.comps_fst β hβ, UP.comps_snd β hβ, lam_mersenne a (by omega),
    lam_three_mersenne_succ a ha] at h

end Collatz.Buchi.R3.H3
