/-
Implementation module `U_SPL` (cutting out digits; step 3 (2)(3) of the written proof; a common part also used for `F8a.topband`).
-/
import CollatzProof.Buchi.R3.F3.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.F3

open Collatz.Buchi Collatz.Buchi.R3.F22a

theorem digits_sp {k i j n : ℕ} (hk : 2 ≤ k) (hij : i ≤ j) (hj : j < ell k n) :
    Nat.digits k (sp k i j n) = (Nat.digits k n).take i ++ (Nat.digits k n).drop j := by
  have hj' : j < (Nat.digits k n).length := hj
  have hn : n ≠ 0 := by
    intro h0; rw [h0, Nat.digits_zero] at hj'; simp at hj'
  have hlt : ∀ l ∈ Nat.digits k n, l < k := fun l hl => Nat.digits_lt_base (by omega) hl
  have hne : (Nat.digits k n).drop j ≠ [] := by
    intro h; rw [List.drop_eq_nil_iff] at h; omega
  have hval : Nat.ofDigits k ((Nat.digits k n).take i ++ (Nat.digits k n).drop j) = sp k i j n := by
    rw [Nat.ofDigits_append, ← Nat.self_mod_pow_eq_ofDigits_take i n hk,
      ← Nat.self_div_pow_eq_ofDigits_drop j n hk]
    have : ((Nat.digits k n).take i).length = i := by rw [List.length_take]; omega
    rw [this]; unfold sp; ring
  rw [← hval]
  apply Nat.digits_ofDigits k (by omega)
  · intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact hlt l (List.mem_of_mem_take h)
    · exact hlt l (List.mem_of_mem_drop h)
  · intro h
    rw [List.getLast_append_of_ne_nil h hne, List.getLast_drop]
    exact Nat.getLast_digit_ne_zero k hn

theorem ell_sp {k i j n : ℕ} (hk : 2 ≤ k) (hij : i ≤ j) (hj : j < ell k n) :
    ell k (sp k i j n) + (j - i) = ell k n := by
  have h := digits_sp hk hij hj
  have hj' : j < (Nat.digits k n).length := hj
  show (Nat.digits k (sp k i j n)).length + (j - i) = (Nat.digits k n).length
  rw [h, List.length_append, List.length_take, List.length_drop]
  omega

theorem sp_pos {k i j n : ℕ} (hk : 2 ≤ k) (hij : i ≤ j) (hj : j < ell k n) : 0 < sp k i j n := by
  have h := ell_sp hk hij hj
  rcases Nat.eq_zero_or_pos (sp k i j n) with h0 | h0
  · have hj' : j < (Nat.digits k n).length := hj
    rw [h0] at h; unfold ell at h; simp at h; omega
  · exact h0

theorem encG_splice {u v : List ℕ} {i j : ℕ} (hij : i ≤ j) (hu : j ≤ u.length) (hv : j ≤ v.length) :
    ∃ w1 w2 w3, encG u v = w1 ++ w2 ++ w3 ∧ w1.length = i ∧ w2.length = j - i ∧
      encG (u.take i ++ u.drop j) (v.take i ++ v.drop j) = w1 ++ w3 := by
  have hdec : ∀ l : List ℕ, j ≤ l.length → ∃ l1 l2 l3 : List ℕ, l = l1 ++ l2 ++ l3 ∧ l1.length = i ∧
      l2.length = j - i ∧ l.take i = l1 ∧ l.drop j = l3 := by
    intro l hl
    refine ⟨l.take i, (l.drop i).take (j - i), l.drop j, ?_, by simp; omega, by simp; omega, rfl, rfl⟩
    have e : l.drop j = (l.drop i).drop (j - i) := by rw [List.drop_drop]; congr 1; omega
    rw [e, List.append_assoc, List.take_append_drop, List.take_append_drop]
  obtain ⟨u1, u2, u3, hu0, hu1, hu2, hut, hud⟩ := hdec u hu
  obtain ⟨v1, v2, v3, hv0, hv1, hv2, hvt, hvd⟩ := hdec v hv
  rw [hut, hud, hvt, hvd, hu0, hv0]
  refine ⟨List.zip (u1.map some) (v1.map some), List.zip (u2.map some) (v2.map some),
    List.zip (u3.map some ++ List.replicate (max (u1 ++ u2 ++ u3).length (v1 ++ v2 ++ v3).length -
        (u1 ++ u2 ++ u3).length) none)
      (v3.map some ++ List.replicate (max (u1 ++ u2 ++ u3).length (v1 ++ v2 ++ v3).length -
        (v1 ++ v2 ++ v3).length) none), ?_, ?_, ?_, ?_⟩
  · unfold encG
    simp only [List.map_append, List.append_assoc]
    rw [List.zip_append (by simp [hu1, hv1]), List.zip_append (by simp [hu2, hv2])]
  · simp [hu1, hv1]
  · simp [hu2, hv2]
  · unfold encG
    simp only [List.map_append, List.append_assoc]
    rw [List.zip_append (by simp [hu1, hv1])]
    have e1 : max (u1 ++ u3).length (v1 ++ v3).length - (u1 ++ u3).length =
        max (u1 ++ u2 ++ u3).length (v1 ++ v2 ++ v3).length - (u1 ++ u2 ++ u3).length := by
      simp only [List.length_append]; omega
    have e2 : max (u1 ++ u3).length (v1 ++ v3).length - (v1 ++ v3).length =
        max (u1 ++ u2 ++ u3).length (v1 ++ v2 ++ v3).length - (v1 ++ v2 ++ v3).length := by
      simp only [List.length_append]; omega
    rw [e1, e2]
    simp only [List.append_assoc]

theorem accepts_splice {α σ : Type*} (A : DFA α σ) {w1 w2 w3 : List α}
    (h : A.evalFrom A.start w1 = A.evalFrom A.start (w1 ++ w2)) :
    w1 ++ w3 ∈ A.accepts ↔ w1 ++ w2 ++ w3 ∈ A.accepts := by
  rw [DFA.mem_accepts, DFA.mem_accepts]
  unfold DFA.eval
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append A _ (w1 ++ w2), h]

end Collatz.Buchi.R3.F3
