import CollatzProof.Buchi.R3.Paper2

/-!
# `J9` (b): dropping "transitivity of incomparability" from F5 gives a false statement (a counterexample not assuming the conjecture)

`IsStrictWeak (R i)` in `H2.F5_stmt` is the conjunction of (1) transitivity and (2) transitivity of incomparability.
Only (2) is dropped (the components are automatic, transitive and well-founded), and the every-base claim is refuted in base 2.

Counterexample ($m = 4$, base 2, least-significant-digit alignment): colour $c(x) = (x \bmod 2, \text{parity of the length of the last run of equal digits})$
(the parity of $\nu_2(x)$ for even $x$, of $\nu_2(x+1)$ for odd $x$) is a proper colouring for $T$: $c(T x) \ne c(x)$ for $x \ge 1$. The component
$R_i := \{(T x, x) : x > 2,\ c(x) = i\}$ is transitive and well-founded since no pairs can be chained (there is no chain of length 2). It is automatic (the
product of $R_T$ with a 6-state machine reading the colour). The lexicographic product gives $T(n) \prec n$ ($n > 2$): with $i = c(n)$, $R_i(Tn, n)$ holds; for
$j < i$, $R_j(Tn, n)$ fails since the colour differs, and $R_j(n, Tn)$ fails since $T$ has no 2-cycle.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.J9

open Collatz.Buchi Collatz.Buchi.R3

/-! ## Small lemmas on the 2-adic valuation -/

lemma v2_two_mul' (k : ℕ) (hk : k ≠ 0) : padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
  rw [padicValNat.mul (by norm_num) hk, padicValNat_self]
  ring

lemma v2_odd' (n : ℕ) (hn : n % 2 = 1) : padicValNat 2 n = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

lemma v2_three_mul' (k : ℕ) (hk : k ≠ 0) : padicValNat 2 (3 * k) = padicValNat 2 k := by
  rw [padicValNat.mul (by norm_num) hk, padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide),
    zero_add]

/-! ## Colours -/

/-- The parity of the length of the final run ($\nu_2(x)$ for even $x$, $\nu_2(x+1)$ for odd $x$). -/
def par (x : ℕ) : Bool :=
  if x % 2 = 0 then decide (padicValNat 2 x % 2 = 1) else decide (padicValNat 2 (x + 1) % 2 = 1)

/-- The code of a colour (4 colours). -/
def code (b p : Bool) : Fin 4 := ⟨2 * (if b then 1 else 0) + (if p then 1 else 0), by
  cases b <;> cases p <;> simp⟩

lemma code_inj {b p b' p' : Bool} (h : code b p = code b' p') : b = b' ∧ p = p' := by
  cases b <;> cases p <;> cases b' <;> cases p' <;> simp [code] at h ⊢

/-- The colour. -/
def colIdx (x : ℕ) : Fin 4 := code (decide (x % 2 = 1)) (par x)

/-- **A proper colouring**: $c(T x) \ne c(x)$ for $x \ge 1$. -/
theorem col_proper (x : ℕ) (hx : 1 ≤ x) : colIdx (T x) ≠ colIdx x := by
  intro h
  obtain ⟨hb, hp⟩ := code_inj h
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · -- Even: `x = 2u`, `T x = u`
    obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u := ⟨x / 2, by omega⟩
    have hu : u ≠ 0 := by omega
    have hT : T (2 * u) = u := by simp [T]
    rw [hT] at hb hp
    rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
    · simp only [par, hu0, show 2 * u % 2 = 0 by omega, ↓reduceIte, v2_two_mul' u hu] at hp
      by_cases hv : padicValNat 2 u % 2 = 1
      · simp [hv] at hp; omega
      · simp [hv] at hp; omega
    · simp [hu1, show 2 * u % 2 = 0 by omega] at hb
  · rcases (show x % 4 = 1 ∨ x % 4 = 3 by omega) with h41 | h43
    · have hT : T x = (3 * x + 1) / 2 := by simp [T, h1]
      rw [hT] at hb
      have : (3 * x + 1) / 2 % 2 = 0 := by omega
      simp [this, h1] at hb
    · -- `x = 2u + 1`, `u` odd, `T x = 3u + 2`
      obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u + 1 := ⟨x / 2, by omega⟩
      have hT : T (2 * u + 1) = 3 * u + 2 := by simp [T]; omega
      rw [hT] at hp
      have hodd : (3 * u + 2) % 2 = 1 := by omega
      have e1 : 3 * u + 2 + 1 = 3 * (u + 1) := by ring
      have e2 : 2 * u + 1 + 1 = 2 * (u + 1) := by ring
      simp only [par, hodd, show (2 * u + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte, e1, e2,
        v2_three_mul' (u + 1) (by omega), v2_two_mul' (u + 1) (by omega)] at hp
      by_cases hv : padicValNat 2 (u + 1) % 2 = 1
      · simp [hv] at hp; omega
      · simp [hv] at hp; omega

/-! ## The machine reading the colour (from the low end; the `y` side is not read) -/

/-- States: `none` is the start; `some (b, p, r)` is "least significant digit `b`, parity `p` of the run length, whether the run is still going on `r`". -/
def stepX : Option (Bool × Bool × Bool) → ℕ → Option (Bool × Bool × Bool)
  | none, d => some (decide (d = 1), true, true)
  | some (b, p, r), d => if r = true ∧ decide (d = 1) = b then some (b, !p, true) else some (b, p, false)

lemma frozen (b p : Bool) : ∀ l : List ℕ, l.foldl stepX (some (b, p, false)) = some (b, p, false) := by
  intro l
  induction l with
  | nil => rfl
  | cons d l ih => simp [List.foldl, stepX, ih]

lemma digits_pos' (z : ℕ) (hz : 0 < z) : Nat.digits 2 z = z % 2 :: Nat.digits 2 (z / 2) :=
  Nat.digits_def' (by norm_num) hz

/-- The case where the run is a run of `0`s. -/
lemma runA : ∀ z : ℕ, 0 < z → ∀ (j : ℕ) (p : Bool), ∃ r,
    (Nat.digits 2 z ++ List.replicate j 0).foldl stepX (some (false, p, true)) =
      some (false, Bool.xor p (decide (padicValNat 2 z % 2 = 1)), r) := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro hz j p
    rw [digits_pos' z hz, List.cons_append, List.foldl_cons]
    rcases Nat.mod_two_eq_zero_or_one z with h0 | h1
    · obtain ⟨u, rfl⟩ : ∃ u, z = 2 * u := ⟨z / 2, by omega⟩
      have hu : 0 < u := by omega
      rw [h0]
      have hs : stepX (some (false, p, true)) 0 = some (false, !p, true) := by simp [stepX]
      rw [hs, show 2 * u / 2 = u by omega]
      obtain ⟨r, hr⟩ := ih u (by omega) hu j (!p)
      refine ⟨r, ?_⟩
      rw [hr, v2_two_mul' u (by omega)]
      congr 2
      by_cases hv : padicValNat 2 u % 2 = 1
      · have : ¬ (padicValNat 2 u + 1) % 2 = 1 := by omega
        simp [hv, this]
      · have : (padicValNat 2 u + 1) % 2 = 1 := by omega
        simp [hv, this]
    · rw [h1]
      have hs : stepX (some (false, p, true)) 1 = some (false, p, false) := by simp [stepX]
      rw [hs, frozen, v2_odd' z h1]
      exact ⟨false, by simp⟩

/-- The case where the run is a run of `1`s. -/
lemma runB : ∀ z : ℕ, ∀ (j : ℕ) (p : Bool), ∃ r,
    (Nat.digits 2 z ++ List.replicate j 0).foldl stepX (some (true, p, true)) =
      some (true, Bool.xor p (decide (padicValNat 2 (z + 1) % 2 = 1)), r) := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro j p
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp only [Nat.digits_zero, List.nil_append, zero_add, padicValNat_one_right]
      rcases j with _ | j
      · exact ⟨true, by simp⟩
      · rw [List.replicate_succ, List.foldl_cons]
        have hs : stepX (some (true, p, true)) 0 = some (true, p, false) := by simp [stepX]
        rw [hs, frozen]
        exact ⟨false, by simp⟩
    · rw [digits_pos' z hz, List.cons_append, List.foldl_cons]
      rcases Nat.mod_two_eq_zero_or_one z with h0 | h1
      · rw [h0]
        have hs : stepX (some (true, p, true)) 0 = some (true, p, false) := by simp [stepX]
        rw [hs, frozen, v2_odd' (z + 1) (by omega)]
        exact ⟨false, by simp⟩
      · obtain ⟨u, rfl⟩ : ∃ u, z = 2 * u + 1 := ⟨z / 2, by omega⟩
        rw [h1]
        have hs : stepX (some (true, p, true)) 1 = some (true, !p, true) := by simp [stepX]
        rw [hs, show (2 * u + 1) / 2 = u by omega]
        obtain ⟨r, hr⟩ := ih u (by omega) j (!p)
        refine ⟨r, ?_⟩
        rw [hr, show 2 * u + 1 + 1 = 2 * (u + 1) by ring, v2_two_mul' (u + 1) (by omega)]
        congr 2
        by_cases hv : padicValNat 2 (u + 1) % 2 = 1
        · have : ¬ (padicValNat 2 (u + 1) + 1) % 2 = 1 := by omega
          simp [hv, this]
        · have : (padicValNat 2 (u + 1) + 1) % 2 = 1 := by omega
          simp [hv, this]

/-- From the start: for `x > 0`, the machine reads the least significant digit and the parity of the run. -/
lemma runX (x : ℕ) (hx : 0 < x) (j : ℕ) : ∃ r,
    (Nat.digits 2 x ++ List.replicate j 0).foldl stepX none = some (decide (x % 2 = 1), par x, r) := by
  rw [digits_pos' x hx, List.cons_append, List.foldl_cons]
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u := ⟨x / 2, by omega⟩
    rw [h0, show 2 * u / 2 = u by omega]
    have hs : stepX none 0 = some (false, true, true) := by simp [stepX]
    rw [hs]
    obtain ⟨r, hr⟩ := runA u (by omega) j true
    refine ⟨r, ?_⟩
    rw [hr]
    simp only [par, h0, ↓reduceIte, v2_two_mul' u (by omega)]
    by_cases hv : padicValNat 2 u % 2 = 1
    · have : ¬ (padicValNat 2 u + 1) % 2 = 1 := by omega
      simp [hv, this]
    · have : (padicValNat 2 u + 1) % 2 = 1 := by omega
      simp [hv, this]
  · obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u + 1 := ⟨x / 2, by omega⟩
    rw [h1, show (2 * u + 1) / 2 = u by omega]
    have hs : stepX none 1 = some (true, true, true) := by simp [stepX]
    rw [hs]
    obtain ⟨r, hr⟩ := runB u j true
    refine ⟨r, ?_⟩
    rw [hr]
    simp only [par, h1, one_ne_zero, ↓reduceIte, show 2 * u + 1 + 1 = 2 * (u + 1) by ring,
      v2_two_mul' (u + 1) (by omega)]
    by_cases hv : padicValNat 2 (u + 1) % 2 = 1
    · have : ¬ (padicValNat 2 (u + 1) + 1) % 2 = 1 := by omega
      simp [hv, this]
    · have : (padicValNat 2 (u + 1) + 1) % 2 = 1 := by omega
      simp [hv, this]

/-- The machine accepting the colour `i` (it reads only the `x` side of the letters `(digit of y, digit of x)`). -/
def colDFA (i : Fin 4) : DFA (ℕ × ℕ) (Option (Bool × Bool × Bool)) where
  step q a := stepX q a.2
  start := none
  accept := {q | ∃ b p r, q = some (b, p, r) ∧ code b p = i}

lemma colDFA_iff (i : Fin 4) (y x : ℕ) (hx : 0 < x) :
    encPair 2 y x ∈ (colDFA i).accepts ↔ colIdx x = i := by
  rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom]
  have e : List.foldl (colDFA i).step (colDFA i).start (encPair 2 y x) =
      ((encPair 2 y x).map Prod.snd).foldl stepX none := by
    rw [List.foldl_map]; rfl
  rw [e, map_snd_encPair]
  obtain ⟨r, hr⟩ := runX x hx (max (Nat.digits 2 y).length (Nat.digits 2 x).length - (Nat.digits 2 x).length)
  rw [hr]
  constructor
  · rintro ⟨b, p, r', heq, hc⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, -⟩ := heq
    exact hc
  · intro hc
    exact ⟨_, _, _, rfl, hc⟩

/-! ## The components and the counterexample -/

/-- The component `R_i`: `y = T x`, `x > 2`, colour `c(x) = i` (the colour is acceptance by the machine; for `x > 0` the same as `colIdx x = i`). -/
def Rc (i : Fin 4) (y x : ℕ) : Prop := F34.RT y x ∧ encPair 2 y x ∈ (colDFA i).accepts

lemma Rc_iff (i : Fin 4) (y x : ℕ) : Rc i y x ↔ (2 < x ∧ y = T x ∧ colIdx x = i) := by
  constructor
  · rintro ⟨⟨hx, hy⟩, hc⟩
    exact ⟨hx, hy, (colDFA_iff i y x (by omega)).mp hc⟩
  · rintro ⟨hx, hy, hc⟩
    exact ⟨⟨hx, hy⟩, (colDFA_iff i y x (by omega)).mpr hc⟩

lemma Rc_rec (i : Fin 4) : F34.l4_Rec 2 (Rc i) := by
  have h1 := F34.orderRecLow 2 le_rfl
  have h2 : F34.l4_Rec 2 (fun y x => encPair 2 y x ∈ (colDFA i).accepts) :=
    ⟨_, inferInstance, colDFA i, fun _ _ => Iff.rfl⟩
  exact F34.l4_rec_and h1 h2

/-- There is no chain of length 2. -/
lemma Rc_no_chain (i : Fin 4) {x y z : ℕ} (h1 : Rc i x y) (h2 : Rc i y z) : False := by
  rw [Rc_iff] at h1 h2
  obtain ⟨hy, rfl, hcy⟩ := h1
  obtain ⟨hz, rfl, hcz⟩ := h2
  exact col_proper z (by omega) (hcy.trans hcz.symm)

lemma Rc_trans (i : Fin 4) : ∀ x y z, Rc i x y → Rc i y z → Rc i x z :=
  fun _ _ _ h1 h2 => (Rc_no_chain i h1 h2).elim

lemma Rc_wf (i : Fin 4) : WellFounded (Rc i) := by
  constructor
  intro x
  constructor
  intro y hy
  constructor
  intro w hw
  exact (Rc_no_chain i hw hy).elim

/-- `T` has no 2-cycle with `x > 2`. -/
lemma no_two_cycle (n : ℕ) (hn : 2 < n) : T (T n) ≠ n := by
  unfold T
  split_ifs <;> omega

/-- The form of F5 with only "transitivity of incomparability" dropped (the components are automatic, transitive and well-founded). -/
def F5_noIncomp_stmt : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → ∀ R : Fin m → ℕ → ℕ → Prop,
    (∀ i, F34.l4_Rec k (R i)) → (∀ i, ∀ x y z, R i x y → R i y z → R i x z) →
    (∀ i, WellFounded (R i)) →
      ¬ ∀ n : ℕ, 2 < n → H2.lexProd R (T n) n

/-- The descent of the counterexample: in the lexicographic product, `T n ≺ n` for every `n > 2`. -/
theorem lex_desc (n : ℕ) (hn : 2 < n) : H2.lexProd Rc (T n) n := by
  refine ⟨colIdx n, (Rc_iff _ _ _).mpr ⟨hn, rfl, rfl⟩, ?_⟩
  intro j hj
  constructor
  · intro h
    have := ((Rc_iff _ _ _).mp h).2.2
    rw [this] at hj
    exact lt_irrefl _ hj
  · intro h
    obtain ⟨hTn, heq, -⟩ := (Rc_iff _ _ _).mp h
    exact no_two_cycle n hn heq.symm

theorem not_F5_noIncomp : ¬ F5_noIncomp_stmt :=
  fun h => h 2 4 le_rfl Rc Rc_rec Rc_trans Rc_wf lex_desc

/-- The component is not a strict weak order (transitivity of incomparability fails): the hypothesis of `F5_stmt` is not satisfied. -/
theorem Rc_not_strictWeak : ¬ H2.IsStrictWeak (Rc (colIdx 3)) := by
  rintro ⟨-, h⟩
  -- `5 ~ 100` and `100 ~ 3`, but `Rc (colIdx 3) 5 3`
  have h3 : Rc (colIdx 3) 5 3 := (Rc_iff _ _ _).mpr ⟨by norm_num, by decide, rfl⟩
  have key := h 5 100 3
  have n1 : ¬ Rc (colIdx 3) 5 100 := fun h' => by
    have := ((Rc_iff _ _ _).mp h').2.1; simp [T] at this
  have n2 : ¬ Rc (colIdx 3) 100 5 := fun h' => by
    have := ((Rc_iff _ _ _).mp h').2.1; simp [T] at this
  have n3 : ¬ Rc (colIdx 3) 100 3 := fun h' => by
    have := ((Rc_iff _ _ _).mp h').2.1; simp [T] at this
  have n4 : ¬ Rc (colIdx 3) 3 100 := fun h' => by
    have := ((Rc_iff _ _ _).mp h').2.1; simp [T] at this
  exact (key n1 n2 n3 n4).1 h3

end Collatz.Buchi.R3.J9

#print axioms Collatz.Buchi.R3.J9.not_F5_noIncomp
#print axioms Collatz.Buchi.R3.J9.col_proper
#print axioms Collatz.Buchi.R3.J9.Rc_not_strictWeak
