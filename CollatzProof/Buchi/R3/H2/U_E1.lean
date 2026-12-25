import CollatzProof.Buchi.R3.H2.Defs
import CollatzProof.Buchi.R3.F7.U10

/-!
# Implementation of module `U_E1`: the remark [The hypotheses]

Internal lemmas are in `Collatz.Buchi.R3.H2.UE1`.

The lemma `encPair_cons` of the upstream `U_A1` is not used; a lemma `UE1.encPair_cons` of the same form is proved here (to keep the axioms of this
file the standard three; the names do not clash when combined).

* `phi45DFA_spec`: strip the first letter of `encPair 2 n m`, strong induction on `n + m`. The invariant of state 0 is
  "`m = Φ(n)` on the rest", that of state 1 is "`m = 0` on the rest", and state 2 is the dead state.
  `Φ(n) = 2 Φ(⌊n/2⌋)` (odd), `Φ(n) = 1` (even).
* `rem45a`, `rem45b`: the abstraction graph is only the loop `1 → 1`, and all coefficients are 1 (neutral). That (a) does not hold is
  the Lean form `norank_of_neutral` of Proposition `prop:dicho-neutral-norank`.
* `rem45c`: the map is `R3.F7.gh`. Halting is `R3.F7.rel_i`; that (c) and (a) do not hold is `u10_not_condC`, `u10_not_condA`.
  For odd `n = 2q - 1`, `g(n) + 1 = 3q`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho Collatz.Buchi.R3.F34

universe u

namespace UE1

/-! ## The first letter of the pair word -/

lemma padTo_digits_succ {k : ℕ} (hk : 2 ≤ k) (L y : ℕ) :
    padTo (L + 1) (Nat.digits k y) = (y % k) :: padTo L (Nat.digits k (y / k)) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [padTo, List.replicate_succ]
  · rw [Nat.digits_def' (by omega) hy]
    simp only [padTo, List.length_cons, List.cons_append]
    congr 3
    omega

lemma len_digits {k : ℕ} (hk : 2 ≤ k) {y : ℕ} (hy : y ≠ 0) :
    (Nat.digits k y).length = (Nat.digits k (y / k)).length + 1 := by
  rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hy)]
  rfl

/-- Strip the first letter of the pair word (the same form as `encPair_cons` of `U_A1`). -/
lemma encPair_cons {k : ℕ} (hk : 2 ≤ k) (y x : ℕ) (h : y ≠ 0 ∨ x ≠ 0) :
    encPair k y x = (y % k, x % k) :: encPair k (y / k) (x / k) := by
  have hL : max (Nat.digits k y).length (Nat.digits k x).length =
      max (Nat.digits k (y / k)).length (Nat.digits k (x / k)).length + 1 := by
    rcases h with hy | hx
    · rw [len_digits hk hy]
      by_cases hx : x = 0
      · subst hx; simp
      · rw [len_digits hk hx]; omega
    · rw [len_digits hk hx]
      by_cases hy : y = 0
      · subst hy; simp
      · rw [len_digits hk hy]; omega
  unfold encPair
  rw [hL, padTo_digits_succ hk, padTo_digits_succ hk, List.zip_cons_cons]

lemma encPair_zero_zero (k : ℕ) : encPair k 0 0 = [] := by
  simp [encPair, padTo]

/-! ## $\Phi(n) = 2^{\nu_2(n+1)}$ -/

lemma phi45_odd {n : ℕ} (hn : n % 2 = 1) : phi45 n = 2 * phi45 (n / 2) := by
  unfold phi45
  have e : n + 1 = 2 * (n / 2 + 1) := by omega
  rw [e, padicValNat.mul (by norm_num) (by omega), padicValNat_self, pow_add, pow_one]

lemma phi45_even {n : ℕ} (hn : n % 2 = 0) : phi45 n = 1 := by
  unfold phi45
  rw [padicValNat.eq_zero_of_not_dvd (by omega), pow_zero]

lemma phi45_pos (n : ℕ) : 1 ≤ phi45 n := Nat.one_le_two_pow

/-! ## The machine -/

lemma dead (w : List (ℕ × ℕ)) : phi45DFA.evalFrom 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [DFA.evalFrom_cons]
    have : phi45DFA.step 2 p = 2 := by simp [phi45DFA]
    rw [this, ih]

lemma run : ∀ s n m : ℕ, n + m < s →
    (phi45DFA.evalFrom 0 (encPair 2 n m) = 1 ↔ m = phi45 n) ∧
      (phi45DFA.evalFrom 1 (encPair 2 n m) = 1 ↔ m = 0) := by
  intro s
  induction s with
  | zero => intro n m h; omega
  | succ s ih =>
    intro n m hs
    by_cases h0 : n = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := h0
      rw [encPair_zero_zero]
      simp [DFA.evalFrom_nil, phi45_even (n := 0) rfl]
    · have hne : n ≠ 0 ∨ m ≠ 0 := by tauto
      rw [encPair_cons le_rfl n m hne, DFA.evalFrom_cons, DFA.evalFrom_cons]
      have ihh := ih (n / 2) (m / 2) (by omega)
      have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hn2 with hn | hn <;> rcases hm2 with hm | hm <;> rw [hn, hm]
      · -- (0,0)
        have e0 : phi45DFA.step 0 (0, 0) = 2 := by decide
        have e1 : phi45DFA.step 1 (0, 0) = 1 := by decide
        rw [e0, e1, dead, phi45_even hn]
        refine ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩, ?_⟩
        rw [ihh.2]; omega
      · -- (0,1)
        have e0 : phi45DFA.step 0 (0, 1) = 1 := by decide
        have e1 : phi45DFA.step 1 (0, 1) = 2 := by decide
        rw [e0, e1, dead, ihh.2, phi45_even hn]
        refine ⟨by omega, ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
      · -- (1,0)
        have e0 : phi45DFA.step 0 (1, 0) = 0 := by decide
        have e1 : phi45DFA.step 1 (1, 0) = 1 := by decide
        rw [e0, e1, ihh.1, ihh.2, phi45_odd hn]
        omega
      · -- (1,1)
        have e0 : phi45DFA.step 0 (1, 1) = 2 := by decide
        have e1 : phi45DFA.step 1 (1, 1) = 2 := by decide
        rw [e0, e1, dead, phi45_odd hn]
        exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
          ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩

/-! ## The maps `g45a`, `g45b` -/

lemma a_br_cls (x : ℕ) :
    g45a.br (g45a.cls x) = if x % 2 = 1 then some ⟨1, 2, 1⟩ else none := rfl

lemma b_br_cls (x : ℕ) :
    g45b.br (g45b.cls x) = if x % 2 = 1 then some ⟨1, 0, 1⟩ else none := rfl

lemma a_activeClass_iff (x : ℕ) : g45a.ActiveClass (g45a.cls x) ↔ x % 2 = 1 := by
  unfold FMap.ActiveClass
  rw [a_br_cls]
  split_ifs with h <;> simp [h]

lemma b_activeClass_iff (x : ℕ) : g45b.ActiveClass (g45b.cls x) ↔ x % 2 = 1 := by
  unfold FMap.ActiveClass
  rw [b_br_cls]
  split_ifs with h <;> simp [h]

lemma a_step_odd {x : ℕ} (hx : x % 2 = 1) : g45a.step x = x + 2 := by
  unfold FMap.step
  rw [a_br_cls]
  simp only [hx, ↓reduceIte]
  omega

lemma b_step (x : ℕ) : g45b.step x = x := by
  unfold FMap.step
  rw [b_br_cls]
  by_cases hx : x % 2 = 1
  · simp only [hx, ↓reduceIte]; omega
  · simp only [hx, ↓reduceIte]

lemma a_activeClass (s : Fin 2) : g45a.ActiveClass s ↔ (s : ℕ) = 1 := by
  fin_cases s <;> simp [FMap.ActiveClass, g45a]

lemma b_activeClass (s : Fin 2) : g45b.ActiveClass s ↔ (s : ℕ) = 1 := by
  fin_cases s <;> simp [FMap.ActiveClass, g45b]

lemma a_edge (s t : Fin 2) : g45a.Edge s t ↔ ((s : ℕ) = 1 ∧ (t : ℕ) = 1) := by
  fin_cases s <;> fin_cases t <;> simp [FMap.Edge, FMap.ActiveClass, g45a, Int.ModEq]

lemma b_edge (s t : Fin 2) : g45b.Edge s t ↔ ((s : ℕ) = 1 ∧ (t : ℕ) = 1) := by
  fin_cases s <;> fin_cases t <;> simp [FMap.Edge, FMap.ActiveClass, g45b, Int.ModEq]

lemma a_closedWalk : g45a.ClosedWalk 1 (fun _ => 1) :=
  ⟨le_rfl, rfl, fun _ _ => (a_edge 1 1).2 ⟨rfl, rfl⟩⟩

lemma b_closedWalk : g45b.ClosedWalk 1 (fun _ => 1) :=
  ⟨le_rfl, rfl, fun _ _ => (b_edge 1 1).2 ⟨rfl, rfl⟩⟩

lemma a_coefA (s : Fin 2) : g45a.coefA s = 1 := by fin_cases s <;> simp [FMap.coefA, g45a]
lemma a_coefD (s : Fin 2) : g45a.coefD s = 1 := by fin_cases s <;> simp [FMap.coefD, g45a]
lemma b_coefA (s : Fin 2) : g45b.coefA s = 1 := by fin_cases s <;> simp [FMap.coefA, g45b]
lemma b_coefD (s : Fin 2) : g45b.coefD s = 1 := by fin_cases s <;> simp [FMap.coefD, g45b]

lemma a_prodA (L : ℕ) (p : ℕ → Fin 2) : g45a.prodA L p = 1 := by simp [FMap.prodA, a_coefA]
lemma a_prodD (L : ℕ) (p : ℕ → Fin 2) : g45a.prodD L p = 1 := by simp [FMap.prodD, a_coefD]
lemma b_prodA (L : ℕ) (p : ℕ → Fin 2) : g45b.prodA L p = 1 := by simp [FMap.prodA, b_coefA]
lemma b_prodD (L : ℕ) (p : ℕ → Fin 2) : g45b.prodD L p = 1 := by simp [FMap.prodD, b_coefD]

lemma a_not_noNeutral : ¬ g45a.NoNeutral := fun h =>
  h 1 _ a_closedWalk (by rw [a_prodA, a_prodD])

lemma b_not_noNeutral : ¬ g45b.NoNeutral := fun h =>
  h 1 _ b_closedWalk (by rw [b_prodA, b_prodD])

lemma a_iter_odd (x : ℕ) (hx : x % 2 = 1) : ∀ i, g45a.step^[i] x % 2 = 1 := by
  intro i
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [Function.iterate_succ_apply', a_step_odd ih]; omega

lemma a_iter_one (j : ℕ) : g45a.step^[j] 1 = 2 * j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, a_step_odd (by omega)]
    ring

end UE1

open UE1 in
theorem phi45DFA_spec : GraphRecognizedBy 2 phi45 phi45DFA := by
  intro n m
  rw [DFA.mem_accepts]
  show phi45DFA.evalFrom 0 (encPair 2 n m) ∈ ({1} : Set (Fin 3)) ↔ _
  rw [Set.mem_singleton_iff]
  exact (run (n + m + 1) n m (by omega)).1

open UE1 in
theorem rem45a : rem45a_stmt := by
  refine ⟨a_activeClass, a_edge, a_closedWalk, by rw [a_prodA, a_prodD], a_not_noNeutral,
    fun L p _ => by rw [a_prodA, a_prodD], ?_, a_iter_one, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    have := hC 1 C le_rfl (fun i _ => ⟨by rw [a_iter_one]; omega,
      (a_activeClass_iff _).2 (by rw [a_iter_one]; omega)⟩)
    rw [a_iter_one] at this
    omega
  · rintro x hx ⟨j, -, hj⟩
    rw [a_br_cls] at hj
    simp only [a_iter_odd x hx j, ↓reduceIte] at hj
    cases hj
  · rintro ⟨k, -, Φ, -, -, F, hdesc⟩
    exact FMap.norank_of_neutral g45a a_not_noNeutral ⟨Φ, F, hdesc⟩

open UE1 in
theorem rem45b : rem45b_stmt := by
  refine ⟨b_activeClass, b_edge, b_closedWalk, by rw [b_prodA, b_prodD], b_not_noNeutral, ?_,
    fun L p _ => by rw [b_prodA, b_prodD], ?_, ?_, ?_⟩
  · refine ⟨1, fun n j _ _ => ?_⟩
    rw [Function.iterate_fixed (b_step n)]
    omega
  · intro Φ n _
    rw [b_step]
    exact lt_irrefl _
  · rintro x hx ⟨j, -, hj⟩
    rw [Function.iterate_fixed (b_step x), b_br_cls] at hj
    simp only [hx, ↓reduceIte] at hj
    cases hj
  · rintro ⟨k, -, Φ, -, -, F, hdesc⟩
    exact FMap.norank_of_neutral g45b b_not_noNeutral ⟨Φ, F, hdesc⟩

namespace UE1

lemma gh_step_succ {n : ℕ} (hn : n % 2 = 1) : R3.F7.gh.step n + 1 = 3 * (n / 2 + 1) := by
  rw [R3.F7.u10_step_odd hn]; omega

lemma gh_val {n : ℕ} (hn : n % 2 = 1) :
    padicValNat 2 (R3.F7.gh.step n + 1) = padicValNat 2 (n / 2 + 1) ∧
      padicValNat 2 (n + 1) = padicValNat 2 (n / 2 + 1) + 1 := by
  constructor
  · rw [gh_step_succ hn, padicValNat.mul (by norm_num) (by omega),
      padicValNat.eq_zero_of_not_dvd (by norm_num), zero_add]
  · have e : n + 1 = 2 * (n / 2 + 1) := by omega
    rw [e, padicValNat.mul (by norm_num) (by omega), padicValNat_self]
    ring

lemma gh_phi {n : ℕ} (hn : n % 2 = 1) : phi45 (R3.F7.gh.step n) = phi45 n / 2 := by
  unfold phi45
  rw [(gh_val hn).1, (gh_val hn).2, pow_succ, Nat.mul_div_cancel _ (by norm_num)]

end UE1

open UE1 in
theorem rem45c : rem45c_stmt := by
  refine ⟨R3.F7.rel_i, fun n hn => ?_, fun n hn => gh_phi hn,
    ⟨Fin 3, inferInstance, phi45DFA, phi45DFA_spec⟩, R3.F7.u10_not_condC, ⟨∅, fun n hn _ => ?_⟩,
    R3.F7.u10_not_condA⟩
  · rw [(gh_val hn).1, (gh_val hn).2]; rfl
  · have hodd : n % 2 = 1 := (R3.F7.u10_activeClass_iff n).1 hn.2
    rw [gh_phi hodd]
    exact Nat.div_lt_self (phi45_pos n) (by norm_num)

end Collatz.Buchi.R3.H2
