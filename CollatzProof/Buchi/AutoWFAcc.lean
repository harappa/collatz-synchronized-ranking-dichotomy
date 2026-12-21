import CollatzProof.Buchi.Order
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import CollatzProof.Buchi.AutoWFEven
import CollatzProof.Buchi.AutoWF2eX0

/-!
# Auxiliary lemmas for the theorem on return maps (placed before the fixed statements)

Written with AI assistance and checked by the Lean kernel. The statements in the namespace `Collatz.Buchi.AutoWFAcc` at the end of this file were fixed
before the proofs were written and have not been changed (the SHA-256 of the file that fixed them begins with `a1d010285c0b99bf`).

The written proof is in the accompanying paper. The proofs here are copies of those in `AutoWF2e.lean` (`key`, `long_orbit`,
`exc_step`, `autoWF_pow2`), `AutoWFOdd.lean` (`autoWF_odd`) and `AutoWFEven.lean` (`autoWF_even`), with the descent hypothesis changed from
"`T n ≺ n` for `n > 2`" to "`T_D n ≺ n` for `n ∈ D`, `n > 2`" (`T_D` is the return map to `D`). The family lemmas `family_bound` and `family_even`,
the pumping lemmas `pump_top_val` and `pump_pad_val`, and the covering lemma `cover` are used unchanged.

1. Restrict the relation to `D × D` (`restrict_recognized`: the product `interH` with the automaton `dDFA` that tracks `D` modulo `2^c`). Since the
   automaton checks `D × D`, the pumped families stay in `D`.
2. Chain (`chain`): call `s` a `D`-time of `z` if `T^[s] z ∈ D`. If `z ∈ D`, `s ≥ 1` is a `D`-time of `z`, and all earlier points are above 2, then `T^[s] z ≺ z`.
3. From `D`-points to all points (`excT`): if the excursion is at most `C` at the `D`-points above 2, it is at most `C + 2` at every point of the `T`-orbit.
   From a time `i` to the **next** `D`-point the values are only halved (`D` contains every odd number), so the bound within one return (item 4) is not needed here.
4. EXC for returns (`exc_step_acc`) and the case `G = ∅` (every down-set finite; `exc_of_fin_acc`): the points between `D`-points are bounded by the bound
   within one return (`bound_from_gap`: from a `D`-point `v`, the values up to the next `D`-point are at most `2 v + 1`).
5. The constants are those of the main text (`C* = 2 k^(2N+2) + K_M`, `M_N = k^N (k^(N+1) + 1)`, `N` the number of states). In the case `G = ∅` the constant is `2 k^(N+1) + 2`.
-/

namespace Collatz.Buchi.AutoWFAccAux

open Collatz.Buchi AutoWF AutoWF2e

/-- The body of `IsReturn` (the same formula as the fixed definition). -/
def IsRet (D : Set ℕ) (n j : ℕ) : Prop :=
  1 ≤ j ∧ T^[j] n ∈ D ∧ ∀ i, 1 ≤ i → i < j → T^[i] n ∉ D

/-! ### Outside `D`, the map halves -/

section dyn

variable {D : Set ℕ}

lemma two_mul_T_of_notD (hodd : ∀ n, n % 2 = 1 → n ∈ D) {v : ℕ} (hv : v ∉ D) : 2 * T v = v := by
  have h0 : v % 2 = 0 := by
    by_contra h
    exact hv (hodd v (by omega))
  unfold T
  split_ifs
  omega

lemma T_le_two_mul_add_one (v : ℕ) : T v ≤ 2 * v + 1 := by
  unfold T; split_ifs <;> omega

lemma T_zero : T 0 = 0 := by unfold T; simp

lemma iter_T_zero (i : ℕ) : T^[i] 0 = 0 := Function.iterate_fixed T_zero i

/-- While the orbit passes only through points outside `D`, the value does not increase. -/
lemma iter_le_of_notD (hodd : ∀ n, n % 2 = 1 → n ∈ D) (w s : ℕ)
    (h : ∀ m < s, T^[m] w ∉ D) : ∀ m ≤ s, T^[m] w ≤ w := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 := two_mul_T_of_notD hodd (h m (by omega))
    have h2 := ih (by omega)
    omega

/-- Bounded climb within one return: from a point `w` of `D`, the values up to the next entry into `D` are at most `2 w + 1`. -/
lemma iter_le_after (hodd : ∀ n, n % 2 = 1 → n ∈ D) (w s : ℕ)
    (h : ∀ m, 1 ≤ m → m < s → T^[m] w ∉ D) : T^[s] w ≤ 2 * w + 1 := by
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · subst h0; simp; omega
  · have e : T^[s] w = T^[s - 1] (T w) := by
      rw [← Function.iterate_succ_apply]; congr 1; omega
    rw [e]
    have h1 := iter_le_of_notD hodd (T w) (s - 1) (fun m hm => by
      have := h (m + 1) (by omega) (by omega)
      rwa [Function.iterate_succ_apply] at this) (s - 1) le_rfl
    have h2 := T_le_two_mul_add_one w
    omega

lemma iter_two_pow_mul (j : ℕ) : ∀ r o, T^[j] (2 ^ (j + r) * o) = 2 ^ r * o := by
  induction j with
  | zero => intro r o; simp
  | succ j ih =>
    intro r o
    rw [Function.iterate_succ_apply]
    have e : 2 ^ (j + 1 + r) * o = 2 * (2 ^ (j + r) * o) := by ring
    have hT : T (2 ^ (j + 1 + r) * o) = 2 ^ (j + r) * o := by
      rw [e]; unfold T; split_ifs <;> omega
    rw [hT, ih]

/-- The orbit of a positive number reaches an odd number, and hence enters `D`. -/
lemma exists_D (hodd : ∀ n, n % 2 = 1 → n ∈ D) (w : ℕ) (hw : 1 ≤ w) : ∃ s, T^[s] w ∈ D := by
  obtain ⟨a, o, hoodd, he⟩ := Nat.exists_eq_two_pow_mul_odd (show w ≠ 0 by omega)
  refine ⟨a, ?_⟩
  have := iter_two_pow_mul a 0 o
  rw [Nat.add_zero, pow_zero, one_mul, ← he] at this
  rw [this]
  exact hodd o (Nat.odd_iff.mp hoodd)

/-- Existence of a return time. -/
lemma exists_return (hodd : ∀ n, n % 2 = 1 → n ∈ D) (n : ℕ) (hn : 1 ≤ n) : ∃ j, IsRet D n j := by
  classical
  have hT : 1 ≤ T n := by unfold T; split_ifs <;> omega
  obtain ⟨s, hs⟩ := exists_D hodd (T n) hT
  have hex : ∃ j, 1 ≤ j ∧ T^[j] n ∈ D :=
    ⟨s + 1, by omega, by rw [Function.iterate_succ_apply]; exact hs⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi1 hi2 hiD => ?_⟩
  exact Nat.find_min hex hi2 ⟨hi1, hiD⟩

lemma isRet_unique {n j j' : ℕ} (h : IsRet D n j) (h' : IsRet D n j') : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd h.2.1 (h'.2.2 j h.1 hlt)
  · exact heq
  · exact absurd h'.2.1 (h.2.2 j' h'.1 hgt)

/-- Since `{0, 1, 2}` is closed under `T`, if a later point is above 2, then so are all earlier points. -/
lemma gt_two_of_later {z s : ℕ} (h : 2 < T^[s] z) : ∀ m ≤ s, 2 < T^[m] z := by
  intro m hm
  by_contra hle
  have hle' : T^[m] z ≤ 2 := Nat.le_of_not_lt hle
  have := iter_small _ hle' (s - m)
  rw [← Function.iterate_add_apply, show s - m + m = s by omega] at this
  omega

/-- The last `D`-time: if `z ∈ D`, there is a last `D`-time `s ≤ i`, and no point at a time in `(s, i]` lies in `D`. -/
lemma lastD (z i : ℕ) (hz : z ∈ D) :
    ∃ s ≤ i, T^[s] z ∈ D ∧ ∀ m, s < m → m ≤ i → T^[m] z ∉ D := by
  classical
  refine ⟨Nat.findGreatest (fun s => T^[s] z ∈ D) i, Nat.findGreatest_le i,
    Nat.findGreatest_spec (P := fun s => T^[s] z ∈ D) (Nat.zero_le i) (by simpa using hz), ?_⟩
  intro m h1 h2
  exact Nat.findGreatest_is_greatest (P := fun s => T^[s] z ∈ D) h1 h2

/-- If no point at a time strictly between `s` and `i` lies in `D`, then `T^[i] z ≤ 2 T^[s] z + 1`. -/
lemma bound_from_gap (hodd : ∀ n, n % 2 = 1 → n ∈ D) (z s i : ℕ) (hsi : s ≤ i)
    (hgap : ∀ m, s < m → m < i → T^[m] z ∉ D) : T^[i] z ≤ 2 * T^[s] z + 1 := by
  have e : T^[i] z = T^[i - s] (T^[s] z) := by
    rw [← Function.iterate_add_apply]; congr 1; omega
  rw [e]
  apply iter_le_after hodd
  intro m hm1 hm2 hmD
  rw [← Function.iterate_add_apply] at hmD
  exact hgap (m + s) (by omega) (by omega) hmD

end dyn

/-! ### From the descent hypothesis: transitivity chains and boundedness of orbits -/

section chain

variable {D : Set ℕ} {R : ℕ → ℕ → Prop}

/-- Chain (the version of `rel_iter_chain` for `D`-times): if `z ∈ D`, `s ≥ 1` is a `D`-time of `z`, and all points before time `s` are above 2, then `T^[s] z ≺ z`. -/
lemma chain (hodd : ∀ n, n % 2 = 1 → n ∈ D) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) :
    ∀ s z, z ∈ D → 1 ≤ s → T^[s] z ∈ D → (∀ m < s, 2 < T^[m] z) → R (T^[s] z) z := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro z hz hs hsD hgt
  have hz2 : 2 < z := by simpa using hgt 0 (by omega)
  obtain ⟨j, hj1, hjD, hjmin⟩ := exists_return hodd z (by omega)
  have hjs : j ≤ s := by
    by_contra hlt
    exact hjmin s hs (by omega) hsD
  have hR := hdesc z hz hz2 j ⟨hj1, hjD, hjmin⟩
  rcases Nat.eq_or_lt_of_le hjs with heq | hlt
  · subst heq; exact hR
  · have e : T^[s] z = T^[s - j] (T^[j] z) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    have h1 := ih (s - j) (by omega) (T^[j] z) hjD (by omega) (by rw [← e]; exact hsD)
      (fun m hm => by
        rw [← Function.iterate_add_apply]
        exact hgt (m + j) (by omega))
    rw [← e] at h1
    exact htrans _ _ _ h1 hR

lemma chain' (hodd : ∀ n, n % 2 = 1 → n ∈ D) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n)
    {s z : ℕ} (hz : z ∈ D) (hs : 1 ≤ s) (hsD : T^[s] z ∈ D) (h2 : 2 < T^[s] z) :
    R (T^[s] z) z :=
  chain hodd htrans hdesc s z hz hs hsD (fun m hm => gt_two_of_later h2 m hm.le)

/-- Every orbit reaches a value at most 2 (by well-foundedness and the descent along the return map). -/
lemma orbit_hits (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hwf : WellFounded R)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) :
    ∀ z, ∃ j, T^[j] z ≤ 2 := by
  have hD : ∀ w, w ∈ D → ∃ j, T^[j] w ≤ 2 := by
    intro w
    refine WellFounded.induction hwf (C := fun w => w ∈ D → ∃ j, T^[j] w ≤ 2) w ?_
    intro w ih hw
    by_cases h2 : w ≤ 2
    · exact ⟨0, h2⟩
    · obtain ⟨j, hj⟩ := exists_return hodd w (by omega)
      obtain ⟨j', hj'⟩ := ih _ (hdesc w hw (by omega) j hj) hj.2.1
      exact ⟨j' + j, by rw [Function.iterate_add_apply]; exact hj'⟩
  intro z
  rcases Nat.eq_zero_or_pos z with h0 | hpos
  · exact ⟨0, by simp [h0]⟩
  · obtain ⟨s, hs⟩ := exists_D hodd z hpos
    obtain ⟨j, hj⟩ := hD _ hs
    exact ⟨j + s, by rw [Function.iterate_add_apply]; exact hj⟩

lemma orbit_bdd_of_hits (hhit : ∀ z, ∃ j, T^[j] z ≤ 2) : ∀ z, ∃ B, ∀ m, T^[m] z ≤ B := by
  intro z
  obtain ⟨j, hj⟩ := hhit z
  refine ⟨(Finset.range (j + 1)).sup (fun i => T^[i] z) + 2, fun m => ?_⟩
  by_cases hm : m ≤ j
  · have : T^[m] z ≤ (Finset.range (j + 1)).sup (fun i => T^[i] z) :=
      Finset.le_sup (f := fun i => T^[i] z) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    omega
  · have := iter_small _ hj (m - j)
    rw [← Function.iterate_add_apply, show m - j + j = m by omega] at this
    omega

/-- From `D`-points to all points: if the excursion is at most `C` at every `D`-point of `z` above 2, then the excursion is
at most `C + 2` at every point of the `T`-orbit of `z` (up to the next point in `D` the values are only halved). -/
lemma excT (hodd : ∀ n, n % 2 = 1 → n ∈ D) (C z : ℕ)
    (h : ∀ s, T^[s] z ∈ D → 2 < T^[s] z → ∀ i, T^[i] (T^[s] z) ≤ C * (T^[s] z + 1)) :
    ∀ J i, T^[i] (T^[J] z) ≤ (C + 2) * (T^[J] z + 1) := by
  classical
  intro J i
  rcases Nat.eq_zero_or_pos (T^[J] z) with h0 | hpos
  · rw [h0, iter_T_zero]; exact Nat.zero_le _
  · have hex := exists_D hodd (T^[J] z) hpos
    have hsD : T^[Nat.find hex] (T^[J] z) ∈ D := Nat.find_spec hex
    have hmin : ∀ m < Nat.find hex, T^[m] (T^[J] z) ∉ D := fun m hm => Nat.find_min hex hm
    have hle := iter_le_of_notD hodd (T^[J] z) (Nat.find hex) hmin
    by_cases his : i ≤ Nat.find hex
    · have h1 := hle i his
      have h2 : T^[J] z ≤ (C + 2) * (T^[J] z + 1) := by nlinarith
      omega
    · have ei : T^[i] (T^[J] z) = T^[i - Nat.find hex] (T^[Nat.find hex] (T^[J] z)) := by
        rw [← Function.iterate_add_apply T (i - Nat.find hex) (Nat.find hex)]; congr 1; omega
      have hu : T^[Nat.find hex] (T^[J] z) = T^[Nat.find hex + J] z := by
        rw [Function.iterate_add_apply]
      have hule := hle (Nat.find hex) le_rfl
      rw [ei]
      by_cases hu2 : T^[Nat.find hex] (T^[J] z) ≤ 2
      · have := iter_small _ hu2 (i - Nat.find hex)
        have h2 : 2 ≤ (C + 2) * (T^[J] z + 1) := by nlinarith
        omega
      · push Not at hu2
        rw [hu] at hu2 hsD hule ⊢
        have h1 := h _ hsD hu2 (i - Nat.find hex)
        have h2 : C * (T^[Nat.find hex + J] z + 1) ≤ (C + 2) * (T^[J] z + 1) := by
          have : T^[Nat.find hex + J] z + 1 ≤ T^[J] z + 1 := by omega
          calc C * (T^[Nat.find hex + J] z + 1) ≤ C * (T^[J] z + 1) := Nat.mul_le_mul_left _ this
            _ ≤ (C + 2) * (T^[J] z + 1) := Nat.mul_le_mul_right _ (by omega)
        omega

end chain

/-! ### An automaton that recognizes `D × D`, and the restriction of the relation -/

/-- The triple of residues modulo `2^c`. -/
def mk3 (c P A B : ℕ) : Fin (2 ^ c) × Fin (2 ^ c) × Fin (2 ^ c) :=
  (⟨P % 2 ^ c, Nat.mod_lt _ (by positivity)⟩, ⟨A % 2 ^ c, Nat.mod_lt _ (by positivity)⟩,
    ⟨B % 2 ^ c, Nat.mod_lt _ (by positivity)⟩)

lemma mk3_congr {c P A B P' A' B' : ℕ} (hP : P ≡ P' [MOD 2 ^ c]) (hA : A ≡ A' [MOD 2 ^ c])
    (hB : B ≡ B' [MOD 2 ^ c]) : mk3 c P A B = mk3 c P' A' B' := by
  unfold mk3
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨Fin.ext hP, Fin.ext hA, Fin.ext hB⟩

/-- The automaton that reads from the least significant digit and tracks `k^i`, `y` and `x` modulo `2^c`. -/
def dDFA (k c : ℕ) (D : Set ℕ) : DFA (ℕ × ℕ) (Fin (2 ^ c) × Fin (2 ^ c) × Fin (2 ^ c)) where
  step s d := mk3 c (s.1.val * k) (s.2.1.val + s.1.val * d.1) (s.2.2.val + s.1.val * d.2)
  start := mk3 c 1 0 0
  accept := {s | s.2.1.val ∈ D ∧ s.2.2.val ∈ D}

lemma dDFA_step (k c : ℕ) (D : Set ℕ) (P A B : ℕ) (d : ℕ × ℕ) :
    (dDFA k c D).step (mk3 c P A B) d = mk3 c (P * k) (A + P * d.1) (B + P * d.2) := by
  show mk3 c ((P % 2 ^ c) * k) ((A % 2 ^ c) + (P % 2 ^ c) * d.1) ((B % 2 ^ c) + (P % 2 ^ c) * d.2) = _
  apply mk3_congr
  · exact (Nat.mod_modEq P _).mul_right k
  · exact (Nat.mod_modEq A _).add ((Nat.mod_modEq P _).mul_right _)
  · exact (Nat.mod_modEq B _).add ((Nat.mod_modEq P _).mul_right _)

lemma dDFA_evalFrom (k c : ℕ) (D : Set ℕ) : ∀ (w : List (ℕ × ℕ)) (P A B : ℕ),
    (dDFA k c D).evalFrom (mk3 c P A B) w =
      mk3 c (P * k ^ w.length) (A + P * Nat.ofDigits k (w.map Prod.fst))
        (B + P * Nat.ofDigits k (w.map Prod.snd)) := by
  intro w
  induction w with
  | nil => intro P A B; simp [DFA.evalFrom_nil]
  | cons d w ih =>
    intro P A B
    rw [DFA.evalFrom_cons, dDFA_step, ih]
    congr 1
    · simp [pow_succ]; ring
    · simp [Nat.ofDigits_cons]; ring
    · simp [Nat.ofDigits_cons]; ring

lemma dDFA_accepts (k c : ℕ) (D : Set ℕ) (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (y x : ℕ) :
    encPair k y x ∈ (dDFA k c D).accepts ↔ y ∈ D ∧ x ∈ D := by
  rw [DFA.mem_accepts]
  unfold DFA.eval
  rw [show (dDFA k c D).start = mk3 c 1 0 0 from rfl, dDFA_evalFrom, map_fst_encPair,
    map_snd_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_append_replicate_zero,
    Nat.ofDigits_digits, Nat.ofDigits_digits]
  show ((0 + 1 * y) % 2 ^ c) ∈ D ∧ ((0 + 1 * x) % 2 ^ c) ∈ D ↔ y ∈ D ∧ x ∈ D
  rw [zero_add, one_mul, zero_add, one_mul, ← hper, ← hper]

/-- The product of two automata (also for state types in different universes). -/
def interH {α σ1 σ2 : Type*} (M1 : DFA α σ1) (M2 : DFA α σ2) : DFA α (σ1 × σ2) where
  step s a := (M1.step s.1 a, M2.step s.2 a)
  start := (M1.start, M2.start)
  accept := {s | s.1 ∈ M1.accept ∧ s.2 ∈ M2.accept}

lemma interH_evalFrom {α σ1 σ2 : Type*} (M1 : DFA α σ1) (M2 : DFA α σ2) :
    ∀ (w : List α) (s1 : σ1) (s2 : σ2),
      (interH M1 M2).evalFrom (s1, s2) w = (M1.evalFrom s1 w, M2.evalFrom s2 w) := by
  intro w
  induction w with
  | nil => intro s1 s2; rfl
  | cons a w ih => intro s1 s2; rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons]; exact ih _ _

lemma interH_accepts {α σ1 σ2 : Type*} (M1 : DFA α σ1) (M2 : DFA α σ2) (w : List α) :
    w ∈ (interH M1 M2).accepts ↔ w ∈ M1.accepts ∧ w ∈ M2.accepts := by
  rw [DFA.mem_accepts, DFA.mem_accepts, DFA.mem_accepts]
  unfold DFA.eval
  rw [show (interH M1 M2).start = (M1.start, M2.start) from rfl, interH_evalFrom]
  rfl

/-- Restricting the relation to `D × D` keeps it automatic. -/
lemma restrict_recognized {τ : Type*} {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) :
    RelRecognizedBy k (fun y x => R y x ∧ y ∈ D ∧ x ∈ D) (interH N (dDFA k c D)) := by
  intro y x
  rw [interH_accepts, hN y x, dDFA_accepts k c D hper]


/-! ### Bases `2^e`: key lemma, orbits of long elements, excursion bound (versions for returns to `D`) -/

section pow2

variable {D : Set ℕ}

/-- **Key lemma (version for returns to `D`)** (a copy of `key`; the only change is how the excursion bound `hB` for the orbits of the points of the family is obtained: by `excT`, from `D`-points to all points). -/
theorem key_acc {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n)
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1))) <
      (2 ^ e) ^ Fintype.card τ := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨f, l, p, P, Bv, Cv, hp1, hpc, hl, hCv, hacc, hf1, hval, hlow⟩ :=
    pump_top_val hk N ((hN y x).mpr hy) hlen
  have hfR : ∀ t, R (f t) x := fun t => (hN (f t) x).mp (hacc t)
  have hpow : ∀ n, (2 ^ e) ^ n = 2 ^ (e * n) := fun n => by rw [← pow_mul]
  have hep : 1 ≤ e * p := Nat.mul_pos he hp1
  have hkp : 2 ≤ (2 ^ e) ^ p := by
    rw [hpow]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (e * p) := Nat.pow_le_pow_right (by norm_num) hep
  obtain ⟨bN, hbN⟩ : ∃ bN, (2 ^ e) ^ p - 1 = bN := ⟨_, rfl⟩
  rw [hbN] at hval
  have hbN1 : bN + 1 = (2 ^ e) ^ p := by omega
  have hbodd : bN % 2 = 1 := by
    have : (2 ^ e) ^ p % 2 = 0 := by
      rw [hpow]
      obtain ⟨j, hj⟩ : ∃ j, e * p = j + 1 := ⟨e * p - 1, by omega⟩
      rw [hj, pow_succ]; simp
    omega
  have hbz : (bN : ℤ) % 2 = 1 := by omega
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, Bv + bN * Cv = β₀ := ⟨_, rfl⟩
  rw [hβ₀] at hval
  have hβ : 0 < β₀ := by
    rw [← hβ₀]
    have : 1 ≤ bN := by omega
    have : 1 ≤ bN * Cv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  set a : ℤ := (bN : ℤ) * P - 2 ^ (e * l) * Bv with ha
  have hfam : ∀ t, (bN : ℤ) * (f t : ℤ) = a + 2 ^ (e * l + e * p * t) * (β₀ : ℤ) := by
    intro t
    have h1 := hval t
    rw [hpow, hpow] at h1
    have h2 : ((bN * f t + 2 ^ (e * l) * Bv : ℕ) : ℤ) =
        ((bN * P + 2 ^ (e * (l + p * t)) * β₀ : ℕ) : ℤ) := by rw [h1]
    push_cast at h2
    rw [ha, show e * l + e * p * t = e * (l + p * t) by ring]
    linarith
  have hlow' : ∀ t, 2 ^ (e * l + e * p * t) ≤ f t := by
    intro t
    have := hlow t
    rwa [hpow, show e * (l + p * t) = e * l + e * p * t by ring] at this
  -- step 3: every point of the `T`-orbits of the points of the family has excursion at most `C + 2`
  have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ (C + 2) * (T^[J] (f t) + 1) := by
    intro t J _
    refine excT hodd C (f t) ?_ J
    intro s hsD hs2
    apply hx
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0; exact hfR t
    · exact htrans _ _ _ (chain' hodd htrans hdesc (hRD _ _ (hfR t)).1 hpos hsD hs2) (hfR t)
  obtain ⟨Q, hQ3, hQle⟩ :=
    family_bound (C + 2) bN hbodd a β₀ hβ (e * l) (e * p) hep f hfam hlow' hB
  have hqy : ∀ m, m ≤ e * l + e * p * 1 → Drift2.q (f 1 : ℤ) 1 m = Drift2.q a bN m := by
    intro m hm
    rw [← Drift2.q_mul (bN : ℤ) hbz (f 1) m, hfam 1]
    exact Drift2.q_agree _ hbz _ _ _ _ hm
  rw [hf1] at hqy
  have hm : e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) ≤ e * l + e * p * 1 := by
    have h1 : (Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1) ≤ l := by omega
    have h2 := Nat.mul_le_mul_left e h1
    omega
  rw [hqy _ hm]
  calc 3 ^ Drift2.q a bN (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)))
      ≤ 3 ^ Q := Nat.pow_le_pow_right (by norm_num) (hQle _)
    _ ≤ bN := hQ3
    _ < (2 ^ e) ^ p := by omega
    _ ≤ (2 ^ e) ^ Fintype.card τ := Nat.pow_le_pow_right (by omega) hpc

/-- Bound on the orbits of long elements (a copy of `long_orbit`, with `key` replaced by `key_acc`). -/
theorem long_orbit_acc {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n)
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    ∀ m, T^[m] y ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) + KM := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hkey := key_acc he hN htrans hodd hRD hdesc C x hx y hy hlen
  obtain ⟨L0, hL0⟩ : ∃ L0, e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1)) = L0 :=
    ⟨_, rfl⟩
  rw [hL0] at hkey
  obtain ⟨Q, hQ⟩ : ∃ Q, Drift2.q (y : ℤ) 1 L0 = Q := ⟨_, rfl⟩
  rw [hQ] at hkey
  have hm_le : ∀ m, m ≤ L0 → 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := by
    intro m hm
    have hid := Drift2.identity (y : ℤ) 1 (by norm_num) m
    rw [Drift2.num_nat] at hid
    have hS := Drift2.S_le (y : ℤ) 1 m
    have h3 : 3 ^ Drift2.q (y : ℤ) 1 m ≤ 3 ^ Q := by
      rw [← hQ]; exact Nat.pow_le_pow_right (by norm_num) (Drift2.q_mono _ _ hm)
    have heq : 2 ^ m * T^[m] y = 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m := by
      have : ((2 ^ m * T^[m] y : ℕ) : ℤ) =
          ((3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    rw [heq]
    calc 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m
        ≤ 3 ^ Drift2.q (y : ℤ) 1 m * y + 3 ^ Drift2.q (y : ℤ) 1 m * 2 ^ m := by omega
      _ = 3 ^ Drift2.q (y : ℤ) 1 m * (y + 2 ^ m) := by ring
      _ ≤ 3 ^ Q * (y + 2 ^ m) := Nat.mul_le_mul_right _ h3
  intro m
  by_cases hm : m ≤ L0
  · have h1 := hm_le m hm
    have h2 : y + 2 ^ m ≤ 2 ^ m * (y + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      nlinarith
    have h3 : 2 ^ m * T^[m] y ≤ 2 ^ m * (3 ^ Q * (y + 1)) := by
      calc 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := h1
        _ ≤ 3 ^ Q * (2 ^ m * (y + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ m * (3 ^ Q * (y + 1)) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    have h5 : 3 ^ Q * (y + 1) ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    omega
  · have h1 := hm_le L0 le_rfl
    have hy_lt : y < 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
      have h := Nat.lt_base_pow_length_digits (b := 2 ^ e) (m := y) (by omega)
      have : (2 ^ e) ^ (Nat.digits (2 ^ e) y).length = 2 ^ L0 * (2 ^ e) ^ (Fintype.card τ + 1) := by
        rw [← hL0, pow_mul, ← pow_add]; congr 1; omega
      omega
    have h2 : 3 ^ Q * (y + 2 ^ L0) < 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by
      have : y + 2 ^ L0 < 2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) := by
        rw [mul_add, mul_one]; omega
      calc 3 ^ Q * (y + 2 ^ L0) < 3 ^ Q * (2 ^ L0 * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) :=
            Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1)) := by ring
    have h3 : T^[L0] y < 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
    have h4 : 3 ^ Q * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) ≤
        (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    have := hKM (T^[L0] y) (by omega) (m - L0)
    rw [← Function.iterate_add_apply, show m - L0 + L0 = m by omega] at this
    omega

/-- **EXC (version for returns to `D`)** (a copy of `exc_step`, adapted to `D`-points): if `x ∈ D` and every element of the down-set of `x` has excursion
at most `C* = 2 k^(2|τ|+2) + K_M`, then so does `x`. Only `D`-points are tested for length; the points between `D`-points are
bounded by `bound_from_gap` (the bound within one return). -/
theorem exc_step_acc {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (x : ℕ) (hxD : x ∈ D)
    (hx : ∀ z, R z x → ∀ i,
      T^[i] z ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (z + 1)) :
    ∀ i, T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) := by
  classical
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hshort : ∀ j, (Nat.digits (2 ^ e) (T^[j] x)).length ≤
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 →
      T^[j] x < (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) := by
    intro j hj
    exact lt_of_len_le hk (by omega)
  have hkx : 2 ^ e * x + 1 ≤ 2 ^ e * (x + 1) := by nlinarith
  have hkpow : (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1) ≤
      (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
    have h2 : (2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)
        ≤ (2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * (x + 1)) := Nat.mul_le_mul_left _ hkx
      _ = ((2 ^ e) ^ (Fintype.card τ + 1) * 2 ^ e) * (x + 1) := by ring
      _ ≤ (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := Nat.mul_le_mul_right _ h2
  have hKMx : KM ≤ KM * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hc : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨N.start⟩
  intro i
  by_cases hex : ∃ j, j ≤ i ∧ T^[j] x ∈ D ∧
      (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 < (Nat.digits (2 ^ e) (T^[j] x)).length
  · obtain ⟨hj0i, hj0D, hj0long⟩ := Nat.find_spec hex
    obtain ⟨j0, hj0⟩ : ∃ j0, Nat.find hex = j0 := ⟨_, rfl⟩
    rw [hj0] at hj0i hj0D hj0long
    have hmin : ∀ j < j0, T^[j] x ∈ D → (Nat.digits (2 ^ e) (T^[j] x)).length ≤
        (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 := by
      intro j hj hjD
      have := Nat.find_min hex (hj0 ▸ hj)
      by_contra hcon
      exact this ⟨by omega, hjD, by omega⟩
    have hj0pos : 1 ≤ j0 := by
      by_contra h
      have h0 : j0 = 0 := by omega
      rw [h0, Function.iterate_zero_apply] at hj0long
      omega
    have hlong3 : 3 ≤ (Nat.digits (2 ^ e) (T^[j0] x)).length := by omega
    have hgt3 : 2 < T^[j0] x := by
      have hne : T^[j0] x ≠ 0 := by
        intro h0; rw [h0] at hlong3; simp at hlong3
      have h1 := Nat.base_pow_length_digits_le (2 ^ e) (T^[j0] x) (by omega) hne
      have h2 : (2 ^ e) ^ 3 ≤ (2 ^ e) ^ (Nat.digits (2 ^ e) (T^[j0] x)).length :=
        Nat.pow_le_pow_right (by omega) hlong3
      have h3 : (2 ^ e) ^ 3 = 2 ^ e * (2 ^ e * 2 ^ e) := by ring
      have h4 : 4 ≤ 2 ^ e * 2 ^ e := by nlinarith
      have h5 : 2 ^ e * (2 ^ e * 2 ^ e) ≤ 2 ^ e * T^[j0] x := by omega
      have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
      omega
    have hrel : R (T^[j0] x) x := chain' hodd htrans hdesc hxD hj0pos hj0D hgt3
    -- the preceding `D`-point is short
    obtain ⟨s, hs, hsD, hgap⟩ := lastD x (j0 - 1) hxD
    have hstep : T^[j0] x ≤ 2 * T^[s] x + 1 :=
      bound_from_gap hodd x s j0 (by omega) (fun m h1 h2 => hgap m h1 (by omega))
    have hprev := hshort s (hmin s (by omega) hsD)
    have hlo := long_orbit_acc he hN htrans hodd hRD hdesc _ x hx KM hKM (T^[j0] x) hrel
      (by omega) (i - j0)
    rw [← Function.iterate_add_apply, show i - j0 + j0 = i by omega] at hlo
    have hy1 : T^[j0] x + 1 ≤ 2 * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)) := by omega
    have hfin : (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) ≤
        2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
      calc (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1)
          ≤ (2 ^ e) ^ Fintype.card τ * (2 * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1))) :=
            Nat.mul_le_mul_left _ hy1
        _ = 2 * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * x + 1)) := by ring
        _ ≤ 2 * ((2 ^ e) ^ (2 * Fintype.card τ + 1) * (2 ^ e * (x + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkx)
        _ = 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by ring
    calc T^[i] x ≤ (2 ^ e) ^ Fintype.card τ * (T^[j0] x + 1) + KM := hlo
      _ ≤ 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) + KM * (x + 1) := by omega
      _ = (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) := by ring
  · -- no long `D`-point at a time up to `i`: bound from the last `D`-point by the bound within one return
    obtain ⟨s, hs, hsD, hgap⟩ := lastD x i hxD
    have h0 : T^[i] x ≤ 2 * T^[s] x + 1 :=
      bound_from_gap hodd x s i hs (fun m h1 h2 => hgap m h1 (by omega))
    have h1 := hshort s (by
      by_contra hcon
      exact hex ⟨s, hs, hsD, by omega⟩)
    have h2 : 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) ≤
        (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * ((2 ^ e) ^ (Fintype.card τ + 1) * (2 ^ e * x + 1)) ≤
        2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) * (x + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hkpow
    omega

/-- **Core of the proof for bases `2^e`** (the form with `R` restricted to `D × D`). -/
theorem core_pow2 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) : False := by
  have hbdd := orbit_bdd_of_hits (orbit_hits hodd hwf hdesc)
  obtain ⟨KM, hKM⟩ := AutoWF2eX0.orbit_bdd_upto_of hbdd
    ((2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1))
  have hall : ∀ x, x ∈ D → ∀ i,
      T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) := by
    intro x
    refine WellFounded.induction hwf
      (C := fun x => x ∈ D → ∀ i,
        T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1)) x ?_
    intro x ih hxD
    exact exc_step_acc he hN htrans hodd hRD hdesc KM hKM x hxD
      (fun z hz => ih z hz (hRD z x hz).1)
  generalize hCs : 2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM = Cs at hall
  obtain ⟨a, ha, hbig⟩ := exists_three_pow_gt Cs
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hmD : 2 ^ a - 1 ∈ D := by
    apply hodd
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h := hall (2 ^ a - 1) hmD a
  rw [T_iter_mersenne a a le_rfl] at h
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

end pow2


/-! ### Odd bases, and even bases that are not powers of 2 -/

section notpow2

variable {D : Set ℕ}

/-- A point `z ∈ D` with a finite down-set has excursion at most `2 k^|τ| k + 2` (the `D`-points above 2 are `≺ z` by the chain, so their numbers of digits are bounded;
between `D`-points, the bound within one return applies). -/
lemma exc_of_fin_acc {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n)
    {z : ℕ} (hzD : z ∈ D) (hfin : {y | R y z}.Finite) :
    ∀ i, T^[i] z ≤ (2 * k ^ Fintype.card τ * k + 2) * (z + 1) := by
  intro i
  obtain ⟨s, hs, hsD, hgap⟩ := lastD z i hzD
  have h0 : T^[i] z ≤ 2 * T^[s] z + 1 :=
    bound_from_gap hodd z s i hs (fun m h1 h2 => hgap m h1 (by omega))
  have hkc : 1 ≤ k ^ Fintype.card τ := Nat.one_le_pow _ _ (by omega)
  have hv : T^[s] z ≤ k ^ Fintype.card τ * (k * z + 1) ∨ T^[i] z ≤ 2 := by
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · left
      subst hs0
      simp only [Function.iterate_zero, id_eq]
      have : z ≤ k * z + 1 := by nlinarith
      calc z ≤ k * z + 1 := this
        _ ≤ k ^ Fintype.card τ * (k * z + 1) := Nat.le_mul_of_pos_left _ hkc
    · by_cases h2 : T^[s] z ≤ 2
      · right
        have := iter_small _ h2 (i - s)
        rwa [← Function.iterate_add_apply, show i - s + s = i by omega] at this
      · left
        have hrel := chain' hodd htrans hdesc hzD hspos hsD (by omega)
        exact (lt_of_len_le hk (len_le_of_rel_fin hk hN hfin hrel)).le
  rcases hv with hv | hv
  · have h1 : 2 * (k ^ Fintype.card τ * (k * z + 1)) + 1 ≤
        (2 * k ^ Fintype.card τ * k + 2) * (z + 1) := by
      have : k ^ Fintype.card τ ≤ k ^ Fintype.card τ * k := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    omega
  · have : 2 ≤ (2 * k ^ Fintype.card τ * k + 2) * (z + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    omega

/-- If every down-set is finite, a contradiction (the climb of `2^a - 1`; used in place of `lemmaB_order`). -/
lemma contra_allfin {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n)
    (hG : ∀ x, {y | R y x}.Finite) : False := by
  obtain ⟨a, ha, hbig⟩ := exists_three_pow_gt (2 * k ^ Fintype.card τ * k + 2)
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hmD : 2 ^ a - 1 ∈ D := by
    apply hodd
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h := exc_of_fin_acc hk hN htrans hodd hdesc hmD (hG _) a
  rw [T_iter_mersenne a a le_rfl] at h
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

/-- **Core of the proof for odd bases** (a copy of `autoWF_odd`; the form with `R` restricted to `D × D`). -/
theorem core_odd {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hoddk : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) : False := by
  have hk : 2 ≤ k := by omega
  by_cases hG : ∀ x, {y | R y x}.Finite
  · exact contra_allfin hk hN htrans hodd hdesc hG
  · push Not at hG
    obtain ⟨x0, hx0G, hmin⟩ := hwf.has_min {x | ¬ {y | R y x}.Finite} hG
    have hbelow : ∀ y, R y x0 → {w | R w y}.Finite := by
      intro y hy
      by_contra h
      exact hmin y h hy
    have hinf : {y | R y x0}.Infinite := hx0G
    -- an element of the down-set with many digits
    obtain ⟨y, hy, hybig⟩ :=
      hinf.exists_gt (k ^ ((Nat.digits k x0).length + Fintype.card τ))
    have hylen : (Nat.digits k x0).length + Fintype.card τ < (Nat.digits k y).length := by
      by_contra h
      push Not at h
      have h1 := Nat.lt_base_pow_length_digits (b := k) (m := y) (by omega)
      have h2 := Nat.pow_le_pow_right (n := k) (by omega) h
      omega
    -- pumping with the value formula (the family stays in `D`, since the automaton checks `D × D`)
    obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := pump_pad_val hk N ((hN y x0).mpr hy) hylen
    have hfR : ∀ t, R (f t) x0 := fun t => (hN (f t) x0).mp (hf t)
    -- restrict to even t: f (2 s) = f 0 + γ gs u s
    set u := k ^ (2 * p) with hu
    set γ := β * (1 + k ^ p) with hγ
    have hz : ∀ s, f (2 * s) = f 0 + γ * gs u s := by
      intro s
      induction s with
      | zero => simp [gs]
      | succ s ih =>
        have h2 : 2 * (s + 1) = (2 * s + 1) + 1 := by ring
        rw [h2, hrec, hrec, ih, gs]
        have e1 : k ^ (p * (2 * s)) = u ^ s := by rw [hu, ← pow_mul]; congr 1; ring
        have e2 : k ^ (p * (2 * s + 1)) = k ^ p * u ^ s := by
          rw [hu, ← pow_mul, ← pow_add]; congr 1; ring
        rw [e1, e2, hγ]; ring
    have hu4 : u % 4 = 1 := by
      have hkp : k ^ p % 2 = 1 := by rw [Nat.pow_mod, hoddk]; simp
      obtain ⟨j, hj⟩ : ∃ j, k ^ p = 2 * j + 1 := ⟨k ^ p / 2, by omega⟩
      have : u = 4 * (j * j + j) + 1 := by rw [hu, pow_mul', hj]; ring
      omega
    -- γ = 2^ρ γ'
    have hγ0 : γ ≠ 0 := by
      rw [hγ]; exact Nat.mul_ne_zero (by omega) (by positivity)
    obtain ⟨ρ, γ', hγ'odd, hγeq⟩ := Nat.exists_eq_two_pow_mul_odd hγ0
    have hγ'1 : γ' % 2 = 1 := Nat.odd_iff.mp hγ'odd
    obtain ⟨e, he⟩ := T_iter_add ρ (f 0)
    -- length K of the climb
    set C0 := 2 * k ^ Fintype.card τ * k + 2 with hC0
    obtain ⟨K, hK2, hKbig⟩ := exists_three_pow_gt (C0 * 2 ^ ρ)
    -- by the 2-adic covering, a point that is -1 mod 2^K after ρ steps
    have ha : (3 ^ e * γ') % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hγ'1]; simp
    obtain ⟨s, -, q, hq⟩ := cover u hu4 (3 ^ e * γ') (T^[ρ] (f 0) + 1) ha K 0
    set z := f (2 * s) with hzdef
    have hzR : R z x0 := hfR _
    have hzfin := hbelow z hzR
    have hzD : z ∈ D := (hRD z x0 hzR).1
    have hzval : z = f 0 + 2 ^ ρ * (γ' * gs u s) := by
      rw [hzdef, hz, hγeq]; ring
    have hTρ : T^[ρ] z = T^[ρ] (f 0) + 3 ^ e * (γ' * gs u s) := by
      rw [hzval, he]
    have hm : T^[ρ] z + 1 = 2 ^ K * q := by
      rw [hTρ, ← hq]; ring
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at hm; simp at hm
      · exact h0
    have hTρ' : T^[ρ] z = 2 ^ K * q - 1 := by omega
    have hTK : T^[K + ρ] z = 3 ^ K * q - 1 := by
      rw [Function.iterate_add_apply, hTρ', T_iter_mersenne_mul K q hq1 K le_rfl]
      simp
    -- excursion bound for `z`, whose down-set is finite
    have hval := exc_of_fin_acc hk hN htrans hodd hdesc hzD hzfin (K + ρ)
    rw [hTK, ← hC0] at hval
    have hzle := le_two_pow_T_iter ρ z
    have hz1 : z + 1 ≤ 2 ^ ρ * (2 ^ K * q) := by
      have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
      calc z + 1 ≤ 2 ^ ρ * T^[ρ] z + 2 ^ ρ := by omega
        _ = 2 ^ ρ * (T^[ρ] z + 1) := by ring
        _ = 2 ^ ρ * (2 ^ K * q) := by rw [hm]
    have hb1 : C0 * (z + 1) ≤ C0 * 2 ^ ρ * 2 ^ K * q := by
      calc C0 * (z + 1) ≤ C0 * (2 ^ ρ * (2 ^ K * q)) := Nat.mul_le_mul_left _ hz1
        _ = C0 * 2 ^ ρ * 2 ^ K * q := by ring
    have hb2 : C0 * 2 ^ ρ * 2 ^ K * q < (3 ^ K - 1) * q :=
      Nat.mul_lt_mul_of_pos_right hKbig (by omega)
    have hb3 : (3 ^ K - 1) * q = 3 ^ K * q - q := by rw [Nat.sub_mul, one_mul]
    omega

/-- **Core of the proof for even bases that are not powers of 2** (a copy of `autoWF_even`; the form with `R` restricted to `D × D`). -/
theorem core_even {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) : False := by
  by_cases hG : ∀ x, {y | R y x}.Finite
  · exact contra_allfin hk hN htrans hodd hdesc hG
  · push Not at hG
    obtain ⟨x0, hx0G, hmin⟩ := hwf.has_min {x | ¬ {y | R y x}.Finite} hG
    have hbelow : ∀ y, R y x0 → {w | R w y}.Finite := by
      intro y hy
      by_contra h
      exact hmin y h hy
    have hinf : {y | R y x0}.Infinite := hx0G
    -- an element of the down-set with many digits
    obtain ⟨y, hy, hybig⟩ :=
      hinf.exists_gt (k ^ ((Nat.digits k x0).length + Fintype.card τ))
    have hylen : (Nat.digits k x0).length + Fintype.card τ < (Nat.digits k y).length := by
      by_contra h
      push Not at h
      have h1 := Nat.lt_base_pow_length_digits (b := k) (m := y) (by omega)
      have h2 := Nat.pow_le_pow_right (n := k) (by omega) h
      omega
    -- pumping with the value formula
    obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := pump_pad_val hk N ((hN y x0).mpr hy) hylen
    have hfR : ∀ t, R (f t) x0 := fun t => (hN (f t) x0).mp (hf t)
    set c := Fintype.card τ with hc
    -- every point of the `T`-orbits of the points of the family has excursion at most `(2 k^c k + 2) + 2` (`c` the number of states; from `D`-points to all points, `excT`)
    have hB : ∀ t J, (∀ m < J, 2 < T^[m] (f (t + 1))) →
        ∀ i, T^[i] (T^[J] (f (t + 1))) ≤
          ((2 * k ^ c * k + 2) + 2) * (T^[J] (f (t + 1)) + 1) := by
      intro t J _
      have hfin0 := hbelow _ (hfR (t + 1))
      have hfD := (hRD _ _ (hfR (t + 1))).1
      refine excT hodd (2 * k ^ c * k + 2) (f (t + 1)) ?_ J
      intro s hsD hs2
      apply exc_of_fin_acc hk hN htrans hodd hdesc hsD
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · subst h0; exact hfin0
      · have hrel := chain' hodd htrans hdesc hfD hpos hsD hs2
        exact hfin0.subset (fun w hw => htrans _ _ _ hw hrel)
    -- decomposition of the base: k = 2^a k'
    obtain ⟨ea, k', hk'odd, hkeq⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
    have hk'1 : k' % 2 = 1 := Nat.odd_iff.mp hk'odd
    have hea : 1 ≤ ea := by
      by_contra h0
      have : ea = 0 := by omega
      rw [this, pow_zero, one_mul] at hkeq
      omega
    have hk'3 : 3 ≤ k' := by
      by_contra hlt
      have : k' = 1 := by omega
      exact hnp ⟨ea, by rw [hkeq, this, mul_one]⟩
    -- b = k^p - 1 is odd
    have hkp2 : 2 ≤ k ^ p := by
      calc 2 ≤ k := hk
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ p := Nat.pow_le_pow_right (by omega) hp
    have hkpev : k ^ p % 2 = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
      rw [hj, pow_succ, Nat.mul_mod, hev]; simp
    obtain ⟨b, hb⟩ : ∃ b, k ^ p - 1 = b := ⟨_, rfl⟩
    have hbodd : b % 2 = 1 := by omega
    have hbz : (b : ℤ) = (k : ℤ) ^ p - 1 := by
      rw [← hb]; push_cast [show 1 ≤ k ^ p by omega]; ring
    -- linear formula for the values: b f t = b f 0 + β (k^(p t) - 1)
    have hlin : ∀ t, (b : ℤ) * (f t : ℤ) = b * f 0 + β * ((k : ℤ) ^ (p * t) - 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [hrec]
        push_cast
        rw [mul_add, ih, hbz, show p * (t + 1) = p * t + p by ring, pow_add]
        ring
    set h := ea * p with hh
    have hh1 : 1 ≤ h := Nat.mul_pos hea hp
    set w := k' ^ p with hw
    have hw3 : 3 ≤ w := by
      calc 3 ≤ k' := hk'3
        _ = k' ^ 1 := (pow_one k').symm
        _ ≤ k' ^ p := Nat.pow_le_pow_right (by omega) hp
    have hwodd : w % 2 = 1 := by rw [hw, Nat.pow_mod, hk'1]; simp
    have hkpow : ∀ n, (k : ℤ) ^ (p * n) = 2 ^ (h * n) * (w : ℤ) ^ n := by
      intro n
      rw [hkeq, hh, hw]
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
    have hfam : ∀ t, (b : ℤ) * (f (t + 1) : ℤ) =
        ((b : ℤ) * f 0 - β) + 2 ^ (h * t) * (((β * 2 ^ h * w : ℕ) : ℤ) * (w : ℤ) ^ t) := by
      intro t
      rw [hlin, hkpow]
      push_cast
      rw [show h * (t + 1) = h * t + h by ring, pow_add, pow_succ]
      ring
    have hlow : ∀ t, 2 ^ (h * t) ≤ f (t + 1) := by
      intro t
      rw [hrec]
      have h1 : k ^ (p * t) = 2 ^ (h * t) * w ^ t := by
        have := hkpow t
        exact_mod_cast this
      have h2 : 1 ≤ w ^ t := Nat.one_le_pow _ _ (by omega)
      have h3 : 2 ^ (h * t) ≤ k ^ (p * t) := by rw [h1]; exact Nat.le_mul_of_pos_right _ h2
      have h4 : k ^ (p * t) ≤ β * k ^ (p * t) := Nat.le_mul_of_pos_left _ hβ
      omega
    exact AutoWFEven.family_even ((2 * k ^ c * k + 2) + 2) b hbodd ((b : ℤ) * f 0 - β)
      (β * 2 ^ h * w) w (by positivity) hw3 hwodd h hh1 (fun t => f (t + 1)) hfam hlow hB

end notpow2


/-! ### Restricting the relation to `D × D` and passing it to the core arguments -/

section main

variable {D : Set ℕ}

/-- The form for bases `2^e`. -/
theorem acc_pow2 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n := by
  intro hdesc
  exact core_pow2 he (restrict_recognized hN hper)
    (fun _ _ _ h1 h2 => ⟨htrans _ _ _ h1.1 h2.1, h1.2.1, h2.2.2⟩)
    (Subrelation.wf (fun h => h.1) hwf) hodd (fun _ _ h => h.2)
    (fun n hn h2 j hj => ⟨hdesc n hn h2 j hj, hj.2.1, hn⟩)

/-- The form for odd bases. -/
theorem acc_odd {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hoddk : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n := by
  intro hdesc
  exact core_odd hk3 hoddk (restrict_recognized hN hper)
    (fun _ _ _ h1 h2 => ⟨htrans _ _ _ h1.1 h2.1, h1.2.1, h2.2.2⟩)
    (Subrelation.wf (fun h => h.1) hwf) hodd (fun _ _ h => h.2)
    (fun n hn h2 j hj => ⟨hdesc n hn h2 j hj, hj.2.1, hn⟩)

/-- The form for even bases that are not powers of 2. -/
theorem acc_even {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n := by
  intro hdesc
  exact core_even hk hev hnp (restrict_recognized hN hper)
    (fun _ _ _ h1 h2 => ⟨htrans _ _ _ h1.1 h2.1, h1.2.1, h2.2.2⟩)
    (Subrelation.wf (fun h => h.1) hwf) hodd (fun _ _ h => h.2)
    (fun n hn h2 j hj => ⟨hdesc n hn h2 j hj, hj.2.1, hn⟩)

/-- The form for every base (the same case split as in `autoWF_all`). -/
theorem acc_all {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n := by
  by_cases hoddk : k % 2 = 1
  · exact acc_odd (by omega) hoddk hN htrans hwf hper hodd
  · by_cases hp : ∃ e, k = 2 ^ e
    · obtain ⟨e, rfl⟩ := hp
      have he : 1 ≤ e := by
        by_contra h0
        have : e = 0 := by omega
        rw [this, pow_zero] at hk
        omega
      exact acc_pow2 he hN htrans hwf hper hodd
    · exact acc_even hk (by omega) hp hN htrans hwf hper hodd

end main

/-! ### The Syracuse map: the return map for `D` = the set of odd numbers -/

/-- For odd `n`, `ν₂(3n+1)` is a return time, and the value there is the value of the Syracuse map. -/
lemma syr_isRet (n : ℕ) (hn : n % 2 = 1) :
    IsRet {m | m % 2 = 1} n (padicValNat 2 (3 * n + 1)) ∧
      T^[padicValNat 2 (3 * n + 1)] n = (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1) := by
  obtain ⟨a, o, hoodd, hm⟩ := Nat.exists_eq_two_pow_mul_odd (show 3 * n + 1 ≠ 0 by omega)
  have ho1 : o % 2 = 1 := Nat.odd_iff.mp hoodd
  have ha1 : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this, pow_zero, one_mul] at hm
    omega
  have hv : padicValNat 2 (3 * n + 1) = a := by
    rw [hm, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
  rw [hv]
  have hpow : ∀ r, 1 ≤ r → 2 ^ r = 2 * 2 ^ (r - 1) := by
    intro r hr; rw [← pow_succ']; congr 1; omega
  have hTn : T n = 2 ^ (a - 1) * o := by
    rw [hpow a ha1, mul_assoc] at hm
    unfold T
    split_ifs <;> omega
  have hiter : ∀ i, 1 ≤ i → i ≤ a → T^[i] n = 2 ^ (a - i) * o := by
    intro i hi1 hia
    have e : T^[i] n = T^[i - 1] (T n) := by
      rw [← Function.iterate_succ_apply]; congr 1; omega
    rw [e, hTn]
    have := iter_two_pow_mul (i - 1) (a - i) o
    rwa [show i - 1 + (a - i) = a - 1 by omega] at this
  refine ⟨⟨ha1, ?_, ?_⟩, ?_⟩
  · show T^[a] n % 2 = 1
    rw [hiter a ha1 le_rfl, Nat.sub_self, pow_zero, one_mul]
    exact ho1
  · intro i hi1 hia hmem
    have h1 : T^[i] n % 2 = 1 := hmem
    rw [hiter i hi1 hia.le, hpow (a - i) (by omega), mul_assoc] at h1
    omega
  · rw [hiter a ha1 le_rfl, hm, Nat.sub_self, pow_zero, one_mul,
      Nat.mul_div_cancel_left _ (by positivity)]

/-- Descent along the Syracuse map gives descent along the return map for `D` = the set of odd numbers. -/
lemma syr_desc {R : ℕ → ℕ → Prop}
    (hsyr : ∀ n, n % 2 = 1 → 3 ≤ n → R ((3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)) n) :
    ∀ n, n ∈ {m : ℕ | m % 2 = 1} → 2 < n → ∀ j, IsRet {m : ℕ | m % 2 = 1} n j → R (T^[j] n) n := by
  intro n hn h2 j hj
  have hn' : n % 2 = 1 := hn
  obtain ⟨hr, heq⟩ := syr_isRet n hn'
  rw [isRet_unique hj hr, heq]
  exact hsyr n hn' (by omega)

end Collatz.Buchi.AutoWFAccAux

/-!
# Fixed statements: return maps to `D`, and the Syracuse map

The definitions and the statements of the theorems in this section were fixed before the proofs were written and have not been changed (only the proofs were filled in).

* `D`: a set that contains every odd number and is a union of residue classes modulo `2^c`.
* `IsReturn D n j`: `j` is the first time at which the `T`-orbit of `n` enters `D` (`j ≥ 1`).
  `T_D(n) := T^[j] n` is the return map. The number `j` of waiting steps is not bounded.
* `syr`: the Syracuse map `U(n) = (3n+1)/2^{ν₂(3n+1)}`. On odd `n` it agrees with the return map for `D` = the set of odd numbers.
-/

namespace Collatz.Buchi.AutoWFAcc

open Collatz.Buchi

/-- `j` is the first time at which the `T`-orbit of `n` enters `D` (`j ≥ 1`). -/
def IsReturn (D : Set ℕ) (n j : ℕ) : Prop :=
  1 ≤ j ∧ T^[j] n ∈ D ∧ ∀ i, 1 ≤ i → i < j → T^[i] n ∉ D

/-- The Syracuse map. -/
def syr (n : ℕ) : ℕ := (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

/-- **Theorem B = Theorem 6.4 (return maps, every base)**: let `D` be a union of residue classes modulo `2^c` that contains every odd number. There is no
transitive well-founded relation `R`, automatic in base `k ≥ 2`, such that `R (T_D n) n` for all `n ∈ D` with `n > 2`. -/
theorem autoWF_acc {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsReturn D n j → R (T^[j] n) n := by
  exact AutoWFAccAux.acc_all hk hN htrans hwf hper hodd

/-- **Corollary 6.5 (the Syracuse map, every base)**: there is no transitive well-founded relation `R`, automatic in base `k ≥ 2`, such that
`R (syr n) n` for all odd `n ≥ 3`. -/
theorem autoWF_syr {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, n % 2 = 1 → 3 ≤ n → R (syr n) n := by
  intro hsyr
  exact AutoWFAccAux.acc_all hk hN htrans hwf (D := {m | m % 2 = 1}) (c := 1)
    (fun n => by simp) (fun _ hn => hn) (AutoWFAccAux.syr_desc hsyr)

/-- Form for a restricted class of bases (kept as a record in case the form for every base had not been completed in time): `k = 2^e`. -/
theorem autoWF_acc_pow2 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsReturn D n j → R (T^[j] n) n := by
  exact AutoWFAccAux.acc_pow2 he hN htrans hwf hper hodd

/-- Form for a restricted class of bases: odd bases `k ≥ 3`. -/
theorem autoWF_acc_odd {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hodd_k : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsReturn D n j → R (T^[j] n) n := by
  exact AutoWFAccAux.acc_odd hk3 hodd_k hN htrans hwf hper hodd

end Collatz.Buchi.AutoWFAcc
