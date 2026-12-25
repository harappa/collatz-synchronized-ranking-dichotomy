import CollatzProof.Buchi.R3.H3.Defs
import CollatzProof.Buchi.R3.H3.U_L1

/-!
# Module `U_L2` of `R3/H3`: implementation of the separation lemma `lam_sep` (from the written proof).

The lemmas are proved without `sorry`. It uses `pseq_antitone` and `conjP_addL` of module `U_L1`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H3.UL2`.

The written proof's induction (the word before stage `r` is $\bar u_r 0^{d_r} v_r$ with $d_r \ge n_r$) is written with formulas for one stage of 10-elimination on concatenated words
(`E_append_noT`, `E_append_T`) and well-founded induction on the total number of 1s (`stages_sep`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi

namespace UL2

/-! ## Unfolding one stage of 10-elimination -/

theorem E_nil : elimStep [] = ([], 0) := by simp [elimStep]
theorem E_t : elimStep [true] = ([], 1) := by simp [elimStep]
theorem E_false (t : List Bool) :
    elimStep (false :: t) = (false :: (elimStep t).1, (elimStep t).2) := by simp [elimStep]
theorem E_tt (t : List Bool) :
    elimStep (true :: true :: t) = (true :: (elimStep (true :: t)).1, (elimStep (true :: t)).2) := by
  simp [elimStep]
theorem E_tf (t : List Bool) :
    elimStep (true :: false :: t) = ((elimStep t).1, (elimStep t).2 + 1) := by simp [elimStep]

/-- (a) Whatever follows a word `L` whose last letter is not 1, one stage proceeds separately on the two words. -/
theorem E_append_noT : ∀ (L M : List Bool), L.getLast? ≠ some true →
    elimStep (L ++ M) = ((elimStep L).1 ++ (elimStep M).1, (elimStep L).2 + (elimStep M).2)
  | [], M, _ => by simp [E_nil]
  | [true], _, h => by simp at h
  | [false], M, _ => by simp [E_false, E_nil]
  | true :: false :: t, M, h => by
      have h' : t.getLast? ≠ some true := by
        cases t with
        | nil => simp
        | cons a t => simpa [List.getLast?_cons_cons] using h
      rw [List.cons_append, List.cons_append, E_tf, E_tf, E_append_noT t M h']
      simp only [Prod.mk.injEq, true_and]; omega
  | true :: true :: t, M, h => by
      have h' : (true :: t).getLast? ≠ some true := by simpa [List.getLast?_cons_cons] using h
      have ih := E_append_noT (true :: t) M h'
      rw [List.cons_append, List.cons_append, E_tt, E_tt, ← List.cons_append, ih]
      simp
  | false :: b :: t, M, h => by
      have h' : (b :: t).getLast? ≠ some true := by simpa [List.getLast?_cons_cons] using h
      have ih := E_append_noT (b :: t) M h'
      rw [List.cons_append, E_false, E_false, ih]
      simp
termination_by L => L.length

/-- (b) If there is a 0 directly above a word `L` whose last letter is 1, that 1 pairs with the 0, as when `L` is viewed alone (pairing with a background 0).
The remaining word `M` proceeds separately. -/
theorem E_append_T : ∀ (L M : List Bool), L.getLast? = some true →
    elimStep (L ++ false :: M) =
      ((elimStep L).1 ++ (elimStep M).1, (elimStep L).2 + (elimStep M).2)
  | [], _, h => by simp at h
  | [true], M, _ => by simp [E_tf, E_t]; omega
  | [false], _, h => by simp at h
  | true :: false :: t, M, h => by
      have h' : t.getLast? = some true := by
        cases t with
        | nil => simp at h
        | cons a t => simpa [List.getLast?_cons_cons] using h
      rw [List.cons_append, List.cons_append, E_tf, E_tf, E_append_T t M h']
      simp only [Prod.mk.injEq, true_and]; omega
  | true :: true :: t, M, h => by
      have h' : (true :: t).getLast? = some true := by simpa [List.getLast?_cons_cons] using h
      have ih := E_append_T (true :: t) M h'
      rw [List.cons_append, List.cons_append, E_tt, E_tt, ← List.cons_append, ih]
      simp
  | false :: b :: t, M, h => by
      have h' : (b :: t).getLast? = some true := by simpa [List.getLast?_cons_cons] using h
      have ih := E_append_T (b :: t) M h'
      rw [List.cons_append, E_false, E_false, ih]
      simp
termination_by L => L.length

theorem E_rep_append (d : ℕ) (M : List Bool) :
    elimStep (List.replicate d false ++ M) =
      (List.replicate d false ++ (elimStep M).1, (elimStep M).2) := by
  induction d with
  | zero => simp
  | succ d ih => rw [List.replicate_succ, List.cons_append, E_false, ih]; simp

/-! ## Unfolding `stages` -/

theorem stages_mem (l : List Bool) (h : true ∈ l) :
    stages l = (elimStep l).2 :: stages (elimStep l).1 := by
  rw [stages.eq_1]; simp [h]

theorem stages_not (l : List Bool) (h : true ∉ l) : stages l = [] := by
  rw [stages.eq_1]; simp [h]

theorem stages_false (l : List Bool) : stages (false :: l) = stages l := by
  by_cases h : true ∈ l
  · have h' : true ∈ false :: l := List.mem_cons_of_mem _ h
    rw [stages_mem _ h', stages_mem _ h, E_false]
    simp only
    rw [stages_false (elimStep l).1]
  · have h' : true ∉ false :: l := by simp [h]
    rw [stages_not _ h', stages_not _ h]
termination_by l.count true
decreasing_by
  have := elimStep_count l
  have := elimStep_pos l h
  omega

theorem stages_zeros_append (Z M : List Bool) (hZ : true ∉ Z) : stages (Z ++ M) = stages M := by
  induction Z with
  | nil => rfl
  | cons b Z ih =>
    have hb : b = false := by
      cases b with
      | false => rfl
      | true => simp at hZ
    subst hb
    rw [List.cons_append, stages_false]
    exact ih (fun h => hZ (List.mem_cons_of_mem _ h))

theorem addL_nil_right (p : List ℕ) : addL p [] = p := by
  cases p <;> simp [addL]

/-! ## The core of the separation lemma `lam_sep` (form for words) -/

/-- If the word before stage `r` is `A ++ 0^d ++ M` (with at most `d` 1s in `A`), the stage sequence is the pointwise sum. -/
theorem stages_sep (A M : List Bool) (d : ℕ) (hd : A.count true ≤ d) :
    stages (A ++ List.replicate d false ++ M) = addL (stages A) (stages M) := by
  by_cases hA : true ∈ A
  · have hcA : 0 < A.count true := List.count_pos_iff.mpr hA
    have hpA := elimStep_pos A hA
    have hcntA := elimStep_count A
    have hcntM := elimStep_count M
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have key : ∃ d'', (elimStep A).1.count true ≤ d'' ∧
        elimStep (A ++ List.replicate (d' + 1) false ++ M) =
          ((elimStep A).1 ++ List.replicate d'' false ++ (elimStep M).1,
            (elimStep A).2 + (elimStep M).2) := by
      by_cases hl : A.getLast? = some true
      · refine ⟨d', by omega, ?_⟩
        rw [List.replicate_succ, List.append_assoc, List.cons_append, E_append_T A _ hl,
          E_rep_append]
        simp
      · refine ⟨d' + 1, by omega, ?_⟩
        rw [List.append_assoc, E_append_noT A _ hl, E_rep_append]
        simp
    obtain ⟨d'', hd'', hE⟩ := key
    have hW : true ∈ A ++ List.replicate (d' + 1) false ++ M := by simp [hA]
    rw [stages_mem _ hW, hE, stages_mem A hA]
    simp only
    rw [stages_sep (elimStep A).1 (elimStep M).1 d'' hd'']
    by_cases hM : true ∈ M
    · rw [stages_mem M hM]; simp [addL]
    · have h0 : M.count true = 0 := List.count_eq_zero.mpr hM
      have hpM : (elimStep M).2 = 0 := by omega
      have hM' : true ∉ (elimStep M).1 := by
        rw [← List.count_eq_zero]; omega
      rw [stages_not M hM, stages_not _ hM', hpM, addL_nil_right, addL_nil_right, Nat.add_zero]
  · have hZ : true ∉ A ++ List.replicate d false := by simp [hA]
    rw [stages_zeros_append _ _ hZ, stages_not A hA]
    rfl
termination_by A.count true + M.count true
decreasing_by
  have := elimStep_count M
  omega

theorem bitsL_sep (u v G : ℕ) (hv : 0 < v) (hG : (bitsL u).length ≤ G) :
    bitsL (u + 2 ^ G * v) = bitsL u ++ List.replicate (G - (bitsL u).length) false ++ bitsL v := by
  have hlen : (bitsL u).length = (Nat.digits 2 u).length := by simp [bitsL]
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (k := G - (bitsL u).length)
    (n := u) (m := v) (by norm_num) hv
  have hG' : (Nat.digits 2 u).length + (G - (bitsL u).length) = G := by omega
  rw [hG'] at h
  unfold bitsL
  rw [← h]
  simp [List.map_append, List.map_replicate, hlen]

end UL2

open UL2

/-- L2-0: the core of `lam_sep` (pointwise sum of stage sequences). -/
theorem pseq_sep (u v G : ℕ) (hG : (bitsL u).length + (bitsL u).count true ≤ G) :
    pseq (u + 2 ^ G * v) = addL (pseq u) (pseq v) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · have h0 : pseq 0 = [] := by
      unfold pseq; apply stages_not; simp [bitsL]
    rw [Nat.mul_zero, Nat.add_zero, h0, addL_nil_right]
  · unfold pseq
    rw [bitsL_sep u v G hv (by omega)]
    exact stages_sep _ _ _ (by omega)

/-- L2-1: **the separation lemma**. If $G \ge \ell(u) + s_2(u)$, then $\lambda(u + 2^G v) = \lambda(u) \uplus \lambda(v)$. -/
theorem lam_sep (u v G : ℕ) (hG : (bitsL u).length + (bitsL u).count true ≤ G) :
    lam (u + 2 ^ G * v) = lam u + lam v := by
  unfold lam
  rw [pseq_sep u v G hG]
  exact conjP_addL _ _ (pseq_antitone u) (pseq_antitone v)

end Collatz.Buchi.R3.H3
