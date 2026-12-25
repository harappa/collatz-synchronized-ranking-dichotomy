/-
Implementation of the module `U_Lam` (no markers of unproved parts).
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.Z01.ULam` (of the auxiliary lemmas of the module `U_Runs`,
the one needed (`shift`) is placed here again).

"If $\rho \notin \Lambda$, the runs are shorter than $B$" in the corresponding lemma of the written proof follows, as in the written proof, from the eventual periodicity of the orbit of the pairs
(value of $\sigma$, state): apply the pigeonhole principle to the states at positions that are multiples of the period $P$ of the orbit of $\sigma$, show that the output sequence is
periodic with period $P'$ from position $a'$ on, and show that a segment of length at least $a' + P'$ implies $\rho \in \Lambda$.
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_Runs
import CollatzProof.Buchi.R3.Z01.U_Q2

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace ULam

variable {Q : Type u} {Γ : Type v}

/-- Reading the word `w` from position `K` of an infinite input: the correspondence of states and outputs (the same as `URuns.shift` of the module `U_Runs`). -/
lemma shift (M : LTrans Q Γ) (s : ℕ → Bool) (w : List Bool) : ∀ K,
    (∀ j (h : j < w.length), s (K + j) = w[j]) →
    stState M s (K + w.length) = M.runFrom (stState M s K) w ∧
      ∀ j, j < w.length → (M.outFrom (stState M s K) w)[j]? = some (stOut M s (K + j)) := by
  induction w with
  | nil =>
    intro K _
    exact ⟨by simp [LTrans.runFrom], fun j hj => by simp at hj⟩
  | cons b w ih =>
    intro K hs
    have hb : s K = b := by
      have := hs 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at this
      exact this
    have hs' : ∀ j (h : j < w.length), s (K + 1 + j) = w[j] := by
      intro j h
      have := hs (j + 1) (by simp; omega)
      rw [show K + 1 + j = K + (j + 1) by omega]
      simpa using this
    obtain ⟨h1, h2⟩ := ih (K + 1) hs'
    have hst : stState M s (K + 1) = M.step (stState M s K) b := by
      simp [stState, hb]
    refine ⟨?_, ?_⟩
    · rw [show K + (b :: w).length = K + 1 + w.length by simp; omega, h1, hst]
      rfl
    · intro j hj
      rcases j with _ | j
      · simp [LTrans.outFrom, stOut, hb]
      · simp only [LTrans.outFrom, List.getElem?_cons_succ]
        rw [← hst, h2 j (by simpa using hj)]
        congr 2
        omega

/-- For a sequence periodic with period `P`, from a constant segment of length `P` on, it is constant forever. -/
lemma const_of_periodic {f : ℕ → Option Γ} {a P : ℕ} (hP : 0 < P)
    (hper : ∀ i, a ≤ i → f (i + P) = f i) {c : ℕ} {γ : Γ} (hc : a ≤ c)
    (hblk : ∀ j, c ≤ j → j < c + P → f j = some γ) : ∀ i, c ≤ i → f i = some γ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases h : i < c + P
    · exact hblk i hi h
    · have e : i = (i - P) + P := by omega
      rw [e, hper (i - P) (by omega)]
      exact ih (i - P) (by omega) (by omega)

/-- The output of the run at a rational point is eventually periodic (pigeonhole on pairs of the value of $\sigma$ and the state). -/
lemma eventually_periodic_out [Fintype Q] (M : LTrans Q Γ) {z : ℚ} (hz : OddDen z) :
    ∃ a P, 0 < P ∧ ∀ i, a ≤ i → stOut M (dig z) (i + P) = stOut M (dig z) i := by
  obtain ⟨a, P, hP, hper⟩ := sig_eventually_periodic hz
  have hdig : ∀ i, a ≤ i → dig z (i + P) = dig z i := by
    intro i hi
    have e : sig^[i + P] z = sig^[i] z := by
      rw [show i + P = (i - a) + (a + P) by omega, Function.iterate_add_apply, hper,
        ← Function.iterate_add_apply]
      congr 1
      omega
    simp only [dig, e]
  have hdigm : ∀ t i, a ≤ i → dig z (i + t * P) = dig z i := by
    intro t
    induction t with
    | zero => intro i _; simp
    | succ t ih =>
      intro i hi
      rw [show i + (t + 1) * P = (i + t * P) + P by ring, hdig _ (by omega), ih i hi]
  obtain ⟨j1, j2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (Fintype.card Q + 1) => stState M (dig z) (a + j.val * P)) (by simp)
  obtain ⟨i1, i2, hlt, hst⟩ : ∃ i1 i2 : ℕ, i1 < i2 ∧
      stState M (dig z) (a + i1 * P) = stState M (dig z) (a + i2 * P) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨j1.val, j2.val, h, heq⟩
    · exact ⟨j2.val, j1.val, h, heq.symm⟩
  have hmul : i1 * P < i2 * P := Nat.mul_lt_mul_of_pos_right hlt hP
  refine ⟨a + i1 * P, i2 * P - i1 * P, by omega, ?_⟩
  have hdigP : ∀ i, a ≤ i → dig z (i + (i2 * P - i1 * P)) = dig z i := by
    intro i hi
    rw [← Nat.sub_mul]
    exact hdigm _ i hi
  have hstP : ∀ t, stState M (dig z) (a + i1 * P + t + (i2 * P - i1 * P)) =
      stState M (dig z) (a + i1 * P + t) := by
    intro t
    induction t with
    | zero =>
      rw [show a + i1 * P + 0 + (i2 * P - i1 * P) = a + i2 * P by omega, Nat.add_zero, hst]
    | succ t ih =>
      rw [show a + i1 * P + (t + 1) + (i2 * P - i1 * P) =
        (a + i1 * P + t + (i2 * P - i1 * P)) + 1 by omega,
        show a + i1 * P + (t + 1) = (a + i1 * P + t) + 1 by omega]
      simp only [stState]
      rw [ih, hdigP _ (by omega)]
  intro i hi
  obtain ⟨t, rfl⟩ : ∃ t, i = a + i1 * P + t := ⟨i - (a + i1 * P), by omega⟩
  simp only [stOut]
  rw [hstP t, hdigP _ (by omega)]

end ULam

/-! ## Module `U_Lam` (from the bottom): the lemmas `inLam_back`, `inLam_nonempty`, `inLam_chain` of the written proof -/

section Lam
variable {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ]

/-- The corresponding lemma of the written proof (`inLam_back`). -/
theorem inLam_back (M : LTrans Q Γ) {X0 : ℕ} (hM : MonLam M false X0) {z : ℚ} (hz : OddDen z)
    (hT : InLam M (TQ z)) : InLam M z := by
  by_contra hnot
  obtain ⟨a, P, hP, hper⟩ := ULam.eventually_periodic_out M hz
  -- if ρ ∉ Λ, segments of the same counted letter are shorter than a + P
  have hshort : ∀ c L (γ : Γ), (∀ j, c ≤ j → j < c + L → stOut M (dig z) j = some γ) →
      L < a + P := by
    intro c L γ hblk
    by_contra hL
    apply hnot
    exact ⟨c + a, γ, ULam.const_of_periodic hP hper (by omega)
      (fun j h1 h2 => hblk j (by omega) (by omega))⟩
  obtain ⟨e, γ, he⟩ := hT
  set K := a + P + e + X0 + 2 with hKdef
  set nK := trunc z K + 2 ^ K with hnKdef
  have hK1 : 1 ≤ K := by omega
  have htr := trunc_lt z K
  -- λ(n_K) ≤ a + P
  have hw : outWord M false nK = M.outFrom M.start (digWord z K) ++
      M.outFrom (M.runFrom M.start (digWord z K)) [true] := by
    simp only [outWord, wordOf, Bool.false_eq_true, ite_false]
    rw [hnKdef, bits_trunc_add, outFrom_append]
  have hlen : (M.outFrom M.start (digWord z K)).length = K := by
    rw [outFrom_length]; simp only [digWord, List.length_ofFn]
  have hlenw : (outWord M false nK).length = K + 1 := by
    rw [hw, List.length_append, hlen, outFrom_length]
    rfl
  have hpos : ∀ i, i < K → (outWord M false nK)[i]? = some (stOut M (dig z) i) := by
    intro i hi
    rw [hw, List.getElem?_append_left (by omega)]
    exact outFrom_stream M (dig z) K i hi
  have hlamn : lam M false nK ≤ a + P := by
    rcases (lam_ge_iff (outWord M false nK) (lam M false nK)).mp le_rfl with h | ⟨c, γ', hc, hblk⟩
    · omega
    · by_contra hgt
      have := hshort c (lam M false nK - 1) γ' (fun j h1 h2 => by
        have h3 := hblk j h1 (by omega)
        rw [hpos j (by omega)] at h3
        simpa using h3)
      omega
  -- λ(T n_K) ≥ K - 1 - e
  have hmod : nK % 2 ^ K = trunc z K := by
    rw [hnKdef, Nat.add_mod_right, Nat.mod_eq_of_lt htr]
  have hTmod := trunc_T hz hK1 hmod
  have hTge : 2 ^ (K - 1) ≤ T nK := by
    have h2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hK1]
    have : 2 ^ K ≤ nK := by omega
    unfold T
    split_ifs <;> omega
  have htake := bits_take_of_mod (TQ z) hTge hTmod
  have hw2 : outWord M false (T nK) = M.outFrom M.start (digWord (TQ z) (K - 1)) ++
      M.outFrom (M.runFrom M.start (digWord (TQ z) (K - 1))) ((Nat.bits (T nK)).drop (K - 1)) := by
    simp only [outWord, wordOf, Bool.false_eq_true, ite_false]
    conv_lhs => rw [← List.take_append_drop (K - 1) (Nat.bits (T nK))]
    rw [outFrom_append, htake]
  have hlen2 : (M.outFrom M.start (digWord (TQ z) (K - 1))).length = K - 1 := by
    rw [outFrom_length]; simp only [digWord, List.length_ofFn]
  have hlamT : K - 1 - e ≤ lam M false (T nK) := by
    refine (lam_ge_iff (outWord M false (T nK)) (K - 1 - e)).mpr (Or.inr ⟨e, γ, ?_, ?_⟩)
    · rw [hw2, List.length_append, hlen2]
      omega
    · intro i h1 h2
      have hs := outFrom_stream M (dig (TQ z)) (K - 1) i (by omega)
      rw [hw2, List.getElem?_append_left (by omega),
        show digWord (TQ z) (K - 1) = List.ofFn (fun j : Fin (K - 1) => dig (TQ z) j) from rfl,
        hs, he i h1]
  -- contradicts (MON) with J = 1
  have hX : X0 < nK := by
    have := Nat.lt_two_pow_self (n := K)
    omega
  have hmon := hM nK 1 hX le_rfl (fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using hX)
  rw [Function.iterate_one] at hmon
  omega

/-- The corresponding lemma of the written proof (`inLam_nonempty`). -/
theorem inLam_nonempty (M : LTrans Q Γ) (hU : RunsUnbounded M false) :
    ∃ z, OddDen z ∧ InLam M z := by
  obtain ⟨n, hn⟩ := hU (Fintype.card Q)
  rcases (lam_ge_iff (outWord M false n) (Fintype.card Q + 1)).mp hn with h | ⟨a, γ, ha, hblk⟩
  · omega
  set w := Nat.bits n with hwdef
  -- the infinite input obtained by extending the word by 0
  set s : ℕ → Bool := fun j => w.getD j false with hsdef
  have hsw : ∀ j (h : j < w.length), s (0 + j) = w[j] := by
    intro j h
    simp [hsdef, List.getD_eq_getElem?_getD, h]
  have hout := (ULam.shift M s w 0 hsw).2
  have hlenw : (outWord M false n).length = w.length := by
    simp only [outWord, wordOf, Bool.false_eq_true, ite_false]
    rw [outFrom_length]
  have hconst : ∀ j, a ≤ j → j < a + (Fintype.card Q + 1) → stOut M s j = some γ := by
    intro j h1 h2
    have h3 := hout j (by omega)
    have h4 := hblk j h1 h2
    simp only [outWord, wordOf, Bool.false_eq_true, ite_false, ← hwdef] at h4
    rw [show stState M s 0 = M.start from rfl, Nat.zero_add] at h3
    rw [h3] at h4
    simpa using h4
  -- pigeonhole: the states at positions a, …, a + |Q|
  obtain ⟨j1, j2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (Fintype.card Q + 1) => stState M s (a + j.val)) (by simp)
  obtain ⟨i, j, hij, hjle, hst⟩ : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card Q ∧
      stState M s (a + i) = stState M s (a + j) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨j1.val, j2.val, h, by omega, heq⟩
    · exact ⟨j2.val, j1.val, h, by omega, heq.symm⟩
  set x := List.ofFn (fun k : Fin (a + i) => s k) with hxdef
  set y := List.ofFn (fun k : Fin (j - i) => s (a + i + k)) with hydef
  have hxlen : x.length = a + i := by simp [hxdef]
  have hylen : y.length = j - i := by simp [hydef]
  have hx := ULam.shift M s x 0 (by intro k hk; simp [hxdef])
  have hy := ULam.shift M s y (a + i) (by intro k hk; simp [hydef])
  set p := M.runFrom M.start x with hpdef
  have hp : stState M s (a + i) = p := by
    have := hx.1
    rw [Nat.zero_add, hxlen] at this
    exact this
  have hyy : M.runFrom p y = p := by
    have := hy.1
    rw [hp, hylen, show a + i + (j - i) = a + j by omega, ← hst, hp] at this
    exact this.symm
  have hyout : ∀ r, r < y.length → (M.outFrom p y)[r]? = some (some γ) := by
    intro r hr
    have := hy.2 r hr
    rw [hp] at this
    rw [this, hconst _ (by omega) (by omega)]
  have hyne : y ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [hylen, List.length_nil] at this
    omega
  have hypos : 0 < y.length := by omega
  obtain ⟨z, hz, hdig⟩ := exists_pump x y hyne
  refine ⟨z, hz, x.length, γ, ?_⟩
  have hd : dig z = pumpS x y := funext hdig
  rw [hd]
  -- the run on the pumped stream
  have hpx : ∀ k (hk : k < x.length), pumpS x y (0 + k) = x[k] := by
    intro k hk
    simp [pumpS, hk]
  have hpy : ∀ t k (hk : k < y.length), pumpS x y (x.length + t * y.length + k) = y[k] := by
    intro t k hk
    have h1 : ¬ (x.length + t * y.length + k < x.length) := by omega
    have h2 : (x.length + t * y.length + k - x.length) % y.length = k := by
      rw [show x.length + t * y.length + k - x.length = k + y.length * t by ring_nf; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    simp only [pumpS, h1, dite_false, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some]
  have hst0 : stState M (pumpS x y) x.length = p := by
    have := (ULam.shift M (pumpS x y) x 0 hpx).1
    rw [Nat.zero_add] at this
    exact this
  have hstt : ∀ t, stState M (pumpS x y) (x.length + t * y.length) = p := by
    intro t
    induction t with
    | zero => simpa using hst0
    | succ t ih =>
      have := (ULam.shift M (pumpS x y) y (x.length + t * y.length) (hpy t)).1
      rw [ih, hyy] at this
      rw [show x.length + (t + 1) * y.length = x.length + t * y.length + y.length by ring]
      exact this
  intro i0 hi0
  have hq := Nat.div_add_mod (i0 - x.length) y.length
  have hr : (i0 - x.length) % y.length < y.length := Nat.mod_lt _ hypos
  have := (ULam.shift M (pumpS x y) y (x.length + ((i0 - x.length) / y.length) * y.length)
    (hpy _)).2 _ hr
  rw [hstt, hyout _ hr] at this
  have e : x.length + (i0 - x.length) / y.length * y.length + (i0 - x.length) % y.length = i0 := by
    rw [add_assoc, Nat.div_add_mod', Nat.add_sub_cancel' hi0]
  rw [e] at this
  exact (Option.some.inj this).symm

/-- The corresponding lemma of the written proof (`inLam_chain`). -/
theorem inLam_chain (M : LTrans Q Γ) {X0 : ℕ} (hM : MonLam M false X0) {x0 : ℚ} (hx : OddDen x0)
    (h0 : InLam M x0) :
    ∃ x1 : ℚ, OddDen x1 ∧ x1.den = x0.den ∧ ¬ (3 : ℤ) ∣ x1.num + x1.den ∧
      ∀ μ, InLam M (gQ^[μ] x1) ∧ (gQ^[μ] x1).den = 3 ^ μ * x1.den := by
  have hgen : ∀ x1 : ℚ, OddDen x1 → InLam M x1 → ¬ (3 : ℤ) ∣ x1.num + x1.den →
      ∀ μ, InLam M (gQ^[μ] x1) ∧ (gQ^[μ] x1).den = 3 ^ μ * x1.den := by
    intro x1 hx1 hl1 h3 μ
    refine ⟨?_, gQ_iter_den hx1 h3 μ⟩
    have : ∀ μ, OddDen (gQ^[μ] x1) ∧ InLam M (gQ^[μ] x1) := by
      intro μ
      induction μ with
      | zero => exact ⟨hx1, hl1⟩
      | succ μ ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨oddDen_gQ ih.1, inLam_back M hM (oddDen_gQ ih.1) ?_⟩
        rw [TQ_gQ ih.1]
        exact ih.2
    exact (this μ).2
  rcases choose_x1 hx with h3 | h3
  · exact ⟨x0, hx, rfl, h3, hgen x0 hx h0 h3⟩
  · have hx2 : OddDen (2 * x0) := oddDen_two_mul hx
    have hl2 : InLam M (2 * x0) := by
      refine inLam_back M hM hx2 ?_
      rw [TQ_two_mul hx]
      exact h0
    exact ⟨2 * x0, hx2, den_two_mul hx, h3, hgen _ hx2 hl2 h3⟩

end Lam

end Collatz.Buchi.R3.Z01
