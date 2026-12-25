/-
The infinite side of the breakdown in `Z01b.pw3_split_stmt` (namespace `InfCert`). Soundness of the checks of word certificates `(c, x, y, z)`,
`a2OK` ((A), $U = \{2\}$) and `bOK` ($(\mathrm B_1)$), and of the existing `stageOK` ((A) in the bounded case, $U = V$)
(pumping `pump_gen`: the weight of the number of `x y^K z` is linear in `K`); with the kernel check of all rows of the table (`InfTab.lean`)
(`certA2_ok`, `certB_ok`, `certAU_ok`) this gives that the set is infinite for the code of each row (`certA2_inf`, `certB_inf`, `certAU_inf`).
Written proof: items 1 and 2 of theorem `Z01b.pw3_*`, and the $\Leftarrow$ direction of the cycle criterion there (words that go round a cycle of positive weight).
Not generated (written by hand). The table is `InfTab.lean` (generated).
-/
import CollatzProof.Buchi.R3.F48a.InfTab

set_option autoImplicit false
set_option Elab.async false

namespace Collatz.Buchi.R3.F48a

open Collatz.Buchi Collatz.Buchi.R3.Z01 Collatz.Buchi.R3.Z01b

namespace InfCert

attribute [local instance] lenPre

open UP3Sb

lemma restr2_dmle (N M : Multiset (RunVal Unit)) (h : DMle (restr {val1 2} N) (restr {val1 2} M)) :
    N.count (val1 2) ≤ M.count (val1 2) := by
  by_contra hlt
  push Not at hlt
  have h2N := (count_restr {val1 2} N (val1 2)).1 rfl
  have h2M := (count_restr {val1 2} M (val1 2)).1 rfl
  obtain ⟨x, hx, hcx⟩ := (dmle_iff_count _ _).mp h (val1 2) (by rw [h2N, h2M]; exact hlt)
  by_cases hxU : x ∈ ({val1 2} : Set (RunVal Unit))
  · rw [Set.mem_singleton_iff.mp hxU] at hx
    exact lt_irrefl _ hx
  · rw [(count_restr {val1 2} M x).2 hxU] at hcx
    omega

lemma restr2_eq (N M : Multiset (RunVal Unit)) (h : N.count (val1 2) = M.count (val1 2)) :
    restr {val1 2} N = restr {val1 2} M := by
  ext x
  by_cases hxU : x ∈ ({val1 2} : Set (RunVal Unit))
  · rw [(count_restr _ N x).1 hxU, (count_restr _ M x).1 hxU, Set.mem_singleton_iff.mp hxU, h]
  · rw [(count_restr _ N x).2 hxU, (count_restr _ M x).2 hxU]

lemma restr_univ (N : Multiset (RunVal Unit)) : restr Set.univ N = N := by
  unfold restr
  convert Multiset.filter_eq_self.mpr (fun x _ => Set.mem_univ x)

/-- The weight of a word certificate outside the cycle (`x`, `z` and the final processing). -/
def aW (c : ℕ) (x z : List Bool) : W3 :=
  (prun c pstart x).2 + (prun c (prun c pstart x).1 z).2 + pfin c (prun c (prun c pstart x).1 z).1

/-- The weight of the cycle of a word certificate. -/
def bW (c : ℕ) (x y : List Bool) : W3 := (prun c (prun c pstart x).1 y).2

/-- Pumping (the general form of the first half of `stageOK_sound`): the number `m` of the word `x y^K z`, and its weight. -/
theorem pump_gen (c : ℕ) (x y z : List Bool) (hy : y ≠ []) (hz : z.getLast? = some true)
    (hP : (prun c (prun c pstart x).1 y).1 = (prun c pstart x).1) (X0 : ℕ) :
    ∃ m K : ℕ, X0 < m ∧ X0 < K ∧ ptotal c (Nat.bits m) =
      ((aW c x z).1 + (K : ℤ) * (bW c x y).1, (aW c x z).2.1 + (K : ℤ) * (bW c x y).2.1,
        (aW c x z).2.2 + (K : ℤ) * (bW c x y).2.2) := by
  set P := (prun c pstart x).1 with hPdef
  have hrep : ∀ k : ℕ, prun c P (List.flatten (List.replicate k y)) =
      (P, ((k : ℤ) * (bW c x y).1, (k : ℤ) * (bW c x y).2.1, (k : ℤ) * (bW c x y).2.2)) := by
    intro k
    induction k with
    | zero => simp [prun]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, prun_append, hP, ih]
      refine Prod.ext rfl ?_
      simp only [bW, ← hPdef]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  set K : ℕ := X0 + 1 with hK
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
  refine ⟨m, K, hmX, by omega, ?_⟩
  rw [hbits, hw]
  unfold ptotal
  rw [prun_append, prun_append, ← hPdef, hrep]
  simp only [aW, ← hPdef, Prod.fst_add, Prod.snd_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- Word certificate for (A) with U = {2}: the length-2 component of the weights outside the cycle and of the cycle is positive for large `K`. -/
def a2OK (c : ℕ) (x y z : List Bool) : Bool :=
  runsLe3 c && y != [] && z.getLast? == some true &&
    ((prun c (prun c pstart x).1 y).1 == (prun c pstart x).1 &&
      decide (0 < evSign (aW c x z).2.1 (bW c x y).2.1))

/-- Word certificate for $(\mathrm B_1)$: the length-2 component vanishes, and the length-1 component is positive for large `K`. -/
def bOK (c : ℕ) (x y z : List Bool) : Bool :=
  runsLe3 c && y != [] && z.getLast? == some true &&
    ((prun c (prun c pstart x).1 y).1 == (prun c pstart x).1 &&
      (evSign (aW c x z).2.1 (bW c x y).2.1 == 0 && decide (0 < evSign (aW c x z).1 (bW c x y).1)))

theorem a2OK_sound (c : ℕ) (x y z : List Bool) (h : a2OK c x y z = true) :
    (setA (codeOf c).toL {val1 2}).Infinite := by
  unfold a2OK at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr3, hy⟩, hz⟩, hP, hev⟩ := h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨X0, hX0⟩
  obtain ⟨m, K, hm, hK, htot⟩ := pump_gen c x y z hy hz hP (X0 + (aW c x z).2.1.natAbs)
  have hm1 : 1 ≤ m := by omega
  have heq := (ptotal_eq c hr3 m hm1).symm.trans htot
  have e2 := congrArg (fun p : W3 => p.2.1) heq
  simp only at e2
  have hk : |(aW c x z).2.1| < (K : ℤ) := by rw [Int.abs_eq_natAbs]; omega
  have hpos := evSign_pos _ _ K hk hev
  have hmem : m ∈ setA (codeOf c).toL {val1 2} := by
    refine ⟨hm1, fun h' => ?_⟩
    have := restr2_dmle _ _ h'
    omega
  have := hX0 hmem
  omega

theorem bOK_sound (c : ℕ) (x y z : List Bool) (h : bOK c x y z = true) :
    (setB (codeOf c).toL {val1 2} (val1 1)).Infinite := by
  unfold bOK at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr3, hy⟩, hz⟩, hP, hs2, hev⟩ := h
  obtain ⟨ha2, hb2⟩ := evSign_zero _ _ hs2
  apply Set.infinite_of_not_bddAbove
  rintro ⟨X0, hX0⟩
  obtain ⟨m, K, hm, hK, htot⟩ := pump_gen c x y z hy hz hP (X0 + (aW c x z).1.natAbs)
  have hm1 : 1 ≤ m := by omega
  have heq := (ptotal_eq c hr3 m hm1).symm.trans htot
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg (fun p : W3 => p.2.1) heq
  simp only at e1 e2
  rw [ha2, hb2] at e2
  have hk : |(aW c x z).1| < (K : ℤ) := by rw [Int.abs_eq_natAbs]; omega
  have hpos := evSign_pos _ _ K hk hev
  have hmem : m ∈ setB (codeOf c).toL {val1 2} (val1 1) :=
    ⟨hm1, restr2_eq _ _ (by omega), by omega⟩
  have := hX0 hmem
  omega

theorem stageOK_inf (c : ℕ) (x y z : List Bool) (h : stageOK c x y z = true) :
    (setA (codeOf c).toL Set.univ).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨X0, hX0⟩
  obtain ⟨m, hm, hnot⟩ := stageOK_sound c x y z h X0
  have hmem : m ∈ setA (codeOf c).toL Set.univ := ⟨by omega, by rwa [restr_univ, restr_univ]⟩
  have := hX0 hmem
  omega

/-- The certificate passes on every row of the table (kernel evaluation). -/
theorem certA2_ok : certA2.all (fun r => a2OK r.1 r.2.1 r.2.2.1 r.2.2.2) = true := by decide +kernel
theorem certB_ok : certB.all (fun r => bOK r.1 r.2.1 r.2.2.1 r.2.2.2) = true := by decide +kernel
theorem certAU_ok : certAU.all (fun r => stageOK r.1 r.2.1 r.2.2.1 r.2.2.2) = true := by decide +kernel

theorem certA2_inf : ∀ r ∈ certA2, (setA (codeOf r.1).toL {val1 2}).Infinite := fun r hr =>
  a2OK_sound _ _ _ _ (List.all_eq_true.mp certA2_ok r hr)
theorem certB_inf : ∀ r ∈ certB, (setB (codeOf r.1).toL {val1 2} (val1 1)).Infinite := fun r hr =>
  bOK_sound _ _ _ _ (List.all_eq_true.mp certB_ok r hr)
theorem certAU_inf : ∀ r ∈ certAU, (setA (codeOf r.1).toL Set.univ).Infinite := fun r hr =>
  stageOK_inf _ _ _ _ (List.all_eq_true.mp certAU_ok r hr)

end InfCert

end Collatz.Buchi.R3.F48a
