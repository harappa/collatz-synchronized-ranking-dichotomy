/-
An implementation of module `U_P3Sb`.
-/
import CollatzProof.Buchi.R3.Z01b.Defs
import CollatzProof.Buchi.R3.Z01b.U_P3T
import CollatzProof.Buchi.R3.Z01b.U_EXP
import CollatzProof.Buchi.R3.Z01b.U_RUNS
import CollatzProof.Buchi.R3.Z01b.U_DMC
import CollatzProof.Buchi.R3.Z01.U_Runs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-! ## Module `U_P3Sb` -/

namespace UP3Sb

lemma evSign_pos (a b : ℤ) (k : ℕ) (hk : |a| < k) (h : 0 < evSign a b) : 0 < a + k * b := by
  have ha1 : -|a| ≤ a := neg_abs_le a
  unfold evSign at h
  by_cases hb : b = 0
  · subst hb
    rw [if_neg (by simp : ¬ ((0 : ℤ) ≠ 0))] at h
    by_cases ha : 0 < a
    · simpa using ha
    · rw [if_neg ha] at h
      split_ifs at h <;> omega
  · rw [if_pos (show b ≠ 0 from hb)] at h
    by_cases hb' : 0 < b
    · have : (k : ℤ) ≤ k * b := by nlinarith
      linarith
    · rw [if_neg hb'] at h; omega

lemma evSign_zero (a b : ℤ) (h : evSign a b = 0) : a = 0 ∧ b = 0 := by
  unfold evSign at h
  split_ifs at h with h1 h2 h3 h4
  all_goals first | (exfalso; omega) | exact ⟨by omega, by omega⟩

lemma length_le_numOf (w : List Bool) (h : w.getLast? = some true) : w.length ≤ numOf w := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    rcases w with _ | ⟨d, w⟩
    · simp at h; subst h; decide
    · have h' : (d :: w).getLast? = some true := by
        rw [List.getLast?_cons_cons] at h; exact h
      have ih' := ih h'
      show (d :: w).length + 1 ≤ Nat.bit b (numOf (d :: w))
      rw [Nat.bit_val]
      have : 1 ≤ (d :: w).length := by simp
      omega

lemma eq_of_len_eq (x y : RunVal Unit) (h : x.len = y.len) : x = y :=
  Prod.ext (Subsingleton.elim (α := Unit) _ _) h

lemma val1_len (x : RunVal Unit) : val1 x.len = x := eq_of_len_eq _ _ rfl

/-- If the number of length `ℓ` increases, the numbers of longer values (up to 3) do not change, and `M` has no value of length at least 4, then `N ≤ M` fails in the length order. -/
lemma not_dmle (N M : Multiset (RunVal Unit)) (l : ℕ) (hl : M.count (val1 l) < N.count (val1 l))
    (heq : ∀ l', l < l' → l' ≤ 3 → N.count (val1 l') = M.count (val1 l'))
    (h3 : ∀ x, x ∈ M → x.len ≤ 3) : ¬ @DMle _ (lenPre Unit) N M := by
  intro hle
  obtain ⟨x, hlx, hx⟩ := (@dmle_iff_count (RunVal Unit) (lenPre Unit) _ N M).mp hle (val1 l) hl
  have hlx' : l < x.len := hlx
  have hxM : x ∈ M := Multiset.count_pos.mp (by omega)
  have h := heq x.len hlx' (h3 x hxM)
  rw [val1_len] at h
  omega

end UP3Sb

open UP3Sb in
/-- If a witness passes, then $F(Tm) \not\le_{\mathrm{mul}} F(m)$ (in the length order) for arbitrarily large $m$. -/
theorem stageOK_sound (c : ℕ) (x y z : List Bool) (h : stageOK c x y z = true) (X0 : ℕ) :
    ∃ m, X0 < m ∧ ¬ @DMle _ (lenPre Unit) (F (codeOf c).toL false (T m)) (F (codeOf c).toL false m) := by
  unfold stageOK at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hr3, hy⟩, hz⟩, hP, hev⟩ := h
  set P := (prun c pstart x).1 with hPdef
  set a : W3 := (prun c pstart x).2 + (prun c P z).2 + pfin c (prun c P z).1 with hadef
  set b : W3 := (prun c P y).2 with hbdef
  -- repetition of the cycle
  have hrep : ∀ k : ℕ, prun c P (List.flatten (List.replicate k y)) =
      (P, ((k : ℤ) * b.1, (k : ℤ) * b.2.1, (k : ℤ) * b.2.2)) := by
    intro k
    induction k with
    | zero => simp [prun]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, prun_append, hP, ih]
      refine Prod.ext rfl ?_
      simp only [Prod.mk_add_mk, hbdef]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  -- a large k
  set K : ℕ := X0 + a.1.natAbs + a.2.1.natAbs + a.2.2.natAbs + 1 with hK
  set w := x ++ List.flatten (List.replicate K y) ++ z with hw
  have hzne : z ≠ [] := by intro h0; rw [h0] at hz; simp at hz
  have hwl : w.getLast? = some true := by
    rw [hw, List.getLast?_append_of_ne_nil _ hzne]; exact hz
  set m := numOf w with hm
  have hbits : Nat.bits m = w := bits_numOf w hwl
  have hlen : K ≤ w.length := by
    have hy1 : 1 ≤ y.length := List.length_pos_iff.mpr hy
    have : (List.flatten (List.replicate K y)).length = K * y.length := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate]
    rw [hw, List.length_append, List.length_append, this]
    nlinarith
  have hmX : X0 < m := by
    have := length_le_numOf w hwl
    omega
  have hm1 : 1 ≤ m := by omega
  refine ⟨m, hmX, ?_⟩
  -- computation of the weight
  have htot : ptotal c (Nat.bits m) =
      (a.1 + (K : ℤ) * b.1, a.2.1 + (K : ℤ) * b.2.1, a.2.2 + (K : ℤ) * b.2.2) := by
    rw [hbits, hw]
    unfold ptotal
    rw [prun_append, prun_append, ← hPdef, hrep]
    simp only [hadef, Prod.fst_add, Prod.snd_add]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  have heq := (ptotal_eq c hr3 m hm1).symm.trans htot
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg (fun p : W3 => p.2.1) heq
  have e3 := congrArg (fun p : W3 => p.2.2) heq
  simp only at e1 e2 e3
  set N := F (codeOf c).toL false (T m)
  set M := F (codeOf c).toL false m
  have h3 : ∀ v, v ∈ M → v.len ≤ 3 := by
    intro v hv
    have := runsLe3_sound c hr3 m
    rw [lam_eq_sup] at this
    exact (Multiset.le_sup (Multiset.mem_map_of_mem _ hv)).trans this
  have hk1 : |a.1| < (K : ℤ) := by rw [Int.abs_eq_natAbs]; omega
  have hk2 : |a.2.1| < (K : ℤ) := by rw [Int.abs_eq_natAbs]; omega
  have hk3 : |a.2.2| < (K : ℤ) := by rw [Int.abs_eq_natAbs]; omega
  simp only [evPos, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hev
  rcases hev with hs3 | ⟨hs3, hs2 | ⟨hs2, hs1⟩⟩
  · have := evSign_pos _ _ K hk3 hs3
    exact not_dmle N M 3 (by omega) (fun l' h1 h2 => by omega) h3
  · obtain ⟨ha3, hb3⟩ := evSign_zero _ _ hs3
    have := evSign_pos _ _ K hk2 hs2
    refine not_dmle N M 2 (by omega) (fun l' h1 h2 => ?_) h3
    obtain rfl : l' = 3 := by omega
    rw [ha3, hb3] at e3; omega
  · obtain ⟨ha3, hb3⟩ := evSign_zero _ _ hs3
    obtain ⟨ha2, hb2⟩ := evSign_zero _ _ hs2
    have := evSign_pos _ _ K hk1 hs1
    refine not_dmle N M 1 (by omega) (fun l' h1 h2 => ?_) h3
    rcases (show l' = 2 ∨ l' = 3 by omega) with rfl | rfl
    · rw [ha2, hb2] at e2; omega
    · rw [ha3, hb3] at e3; omega

end Collatz.Buchi.R3.Z01b
