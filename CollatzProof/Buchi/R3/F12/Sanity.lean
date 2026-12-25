import CollatzProof.Buchi.R3.F12.F2
import CollatzProof.Buchi.R3.F12.F1C
import CollatzProof.Buchi.R3.F34.Order

/-!
# Checks of the main-theorem statements in `F12/Statements.lean`

Targets: `thm2sharp_stmt`, `cor2sharp_stmt`, `thm3k_stmt`, `cor3k_disj_stmt`,
`cor3k_auto_stmt`, `cor3k_each_stmt`, `cor3k_Mfull_stmt`, `cor3k_Mfull_each_stmt` in `Statements.lean`.

1. Nonvacuity: concrete examples satisfying the hypotheses simultaneously (`nv_*`). The conclusion does not follow from the remaining hypotheses alone:
   negations of the statements with one hypothesis removed (`*_no<hypothesis>`).
2. Controls: the statements `*_for f` with the map `f` as a parameter, `*_stmt ↔ *_for T` (unfolding definitions),
   and `¬ *_for half` for the map `half n = n / 2`, which has a rank (the relation is `<`).
3. A hypothesis whose removal does not change the conclusion: the step bound `1 ≤ K` (`*_noK`; monotone in the step bound).

The theorems in this file are only for checking; the statements (`Statements.lean`) are not changed.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12.Sanity

open Collatz.Buchi Collatz.Buchi.R3.F12

universe u

/-! ## 0. Common tools -/

/-- The first time the orbit reaches 1 (0 if it never does). -/
noncomputable def rho (x : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, T^[i] x = 1 then Nat.find h else 0

lemma rho_eq {x : ℕ} (h : ∃ i, T^[i] x = 1) : rho x = Nat.find h := by
  classical
  unfold rho
  split_ifs
  rfl

/-- From a point that reaches 1, taking $t \ge 1$ steps without passing through 1 strictly decreases the arrival time. -/
lemma rho_lt {x t : ℕ} (h : ∃ i, T^[i] x = 1) (ht : 1 ≤ t) (hne : ∀ j, j < t → T^[j] x ≠ 1) :
    rho (T^[t] x) < rho x := by
  classical
  have hrt : t ≤ Nat.find h := by
    by_contra hc
    exact hne _ (by omega) (Nat.find_spec h)
  have hreach : T^[Nat.find h - t] (T^[t] x) = 1 := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrt]
    exact Nat.find_spec h
  have h' : ∃ i, T^[i] (T^[t] x) = 1 := ⟨_, hreach⟩
  rw [rho_eq h, rho_eq h']
  have := Nat.find_min' h' hreach
  omega

/-- The relation of pairs $(x, T^tx)$ of good points (eligible pairs with $B = 2$, $K = 1$). Not automatic (this is not proved), but well-founded. -/
def Eel (y x : ℕ) : Prop := ∃ t, Eligible 2 1 x t ∧ y = T^[t] x

lemma Eel_rho {y x : ℕ} (h : Eel y x) : rho y < rho x := by
  obtain ⟨t, ⟨ht, hg⟩, rfl⟩ := h
  have hx : Good 2 x := by simpa using hg 0 (Nat.zero_le _)
  obtain ⟨i, -, hi⟩ := hx.1.2
  refine rho_lt ⟨i, hi⟩ ht fun j hj => ?_
  have := (hg j (by omega)).2
  omega

lemma Eel_wf : WellFounded Eel :=
  Subrelation.wf (fun {_ _} h => Eel_rho h) (InvImage.wf rho wellFounded_lt)

/-- There is no sequence that descends along a well-founded relation at every pair $i < j$. -/
lemma no_chain {r : ℕ → ℕ → Prop} (hwf : WellFounded r) (a : ℕ → ℕ)
    (h : ∀ i j, i < j → r (a j) (a i)) : False := by
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (Set.range a) ⟨a 0, 0, rfl⟩
  exact hmin (a (n + 1)) ⟨n + 1, rfl⟩ (h n (n + 1) (Nat.lt_succ_self n))

lemma notPowTwo_three : NotPowTwo 3 :=
  notPowTwo_of_prime_dvd (by norm_num) Nat.prime_three (by norm_num) dvd_rfl

lemma good_exists (B : ℕ) : Good B (2 ^ B) := good_two_pow Nat.lt_two_pow_self

lemma eligible_mono {B K K' x t : ℕ} (hKK : K ≤ K') (h : Eligible B K' x t) : Eligible B K x t :=
  ⟨le_trans hKK h.1, h.2⟩

/-- The machine accepting all pairs (`allDFA` in `Statements.lean`) recognizes `True`. -/
lemma all_rec (k : ℕ) : RelRecognizedBy k (fun _ _ => True) allDFA := by
  intro y x
  simp [DFA.mem_accepts, allDFA]

/-- A machine recognizing the empty relation. -/
def noneDFA : DFA (ℕ × ℕ) Unit where
  step _ _ := ()
  start := ()
  accept := ∅

lemma none_rec (k : ℕ) : RelRecognizedBy k (fun _ _ => False) noneDFA := by
  intro y x
  simp [DFA.mem_accepts, noneDFA]

lemma lt_rec1 {k : ℕ} (hk : 2 ≤ k) : RelRecognizedBy k (fun y x => ∃ _ : Fin 1, y < x) ltDFA :=
  fun y x => (lt_relRecognized hk y x).trans ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

lemma all_rec1 (k : ℕ) : RelRecognizedBy k (fun _ _ => ∃ _ : Fin 1, True) allDFA :=
  fun y x => (all_rec k y x).trans ⟨fun h => ⟨0, h⟩, fun _ => trivial⟩

/-! ## 1. Nonvacuity -/

/-- An example satisfying the hypotheses of `thm2sharp_stmt` and `cor2sharp_stmt` simultaneously: base 3, the order `<` (automatic, transitive, irreflexive). -/
theorem nv_thm2sharp :
    NotPowTwo 3 ∧ RelRecognizedBy 3 (· < ·) ltDFA ∧ (∀ x y z : ℕ, x < y → y < z → x < z) ∧
      (∀ x : ℕ, ¬ x < x) :=
  ⟨notPowTwo_three, lt_relRecognized (by norm_num), fun _ _ _ => lt_trans, fun x => lt_irrefl x⟩

/-- Non-well-founded examples also satisfy the hypotheses (so "well-foundedness is not assumed" is genuinely broad): the relation in which `y` is below `x`
when `x < y` (the reversed order) is automatic in every base $k \ge 2$, transitive and irreflexive, and is not well-founded. -/
theorem nv_thm2sharp_nonWF {k : ℕ} (hk : 2 ≤ k) :
    (∃ (σ : Type) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ), RelRecognizedBy k (fun y x => x < y) N) ∧
      (∀ x y z : ℕ, y < x → z < y → z < x) ∧ (∀ x : ℕ, ¬ x < x) ∧
      ¬ WellFounded (fun y x : ℕ => x < y) := by
  refine ⟨?_, fun _ _ _ h1 h2 => lt_trans h2 h1, fun x => lt_irrefl x, fun hwf => ?_⟩
  · have hlt : F34.l4_Rec k (· < ·) := ⟨Fin 2, inferInstance, ltDFA, lt_relRecognized hk⟩
    refine F34.l4_rec_congr (fun y x => ?_)
      (F34.l4_rec_and (F34.l4_rec_not hlt) (F34.l4_rec_not (F34.l4_rec_lin hk 1 1 0 0)))
    simp only [one_mul, add_zero]
    omega
  · obtain ⟨m, -, hm⟩ := hwf.has_min Set.univ ⟨0, Set.mem_univ _⟩
    exact hm (m + 1) (Set.mem_univ _) (Nat.lt_succ_self m)

/-- Hypotheses of `thm3k_stmt` and `cor3k_disj_stmt` met at once: base 3, `R = True` (the machine accepting all pairs), well-founded `W₁ = <`.
Eligible paths exist for every $B, K$ (`eligible_two_pow`), so "every eligible pair lies in `R`" is a nonvacuous constraint. -/
theorem nv_thm3k (B K : ℕ) :
    NotPowTwo 3 ∧ RelRecognizedBy 3 (fun _ _ => True) allDFA ∧
      (∀ x t, Eligible B K x t → True) ∧ Eligible B K (2 ^ (B + K)) K ∧
      (∀ _ : Fin 1, WellFounded (fun y x : ℕ => y < x)) :=
  ⟨notPowTwo_three, all_rec 3, fun _ _ _ => trivial, eligible_two_pow B K, fun _ => wellFounded_lt⟩

/-- All hypotheses of `cor3k_auto_stmt`, `cor3k_each_stmt`, `cor3k_Mfull_stmt`, `cor3k_Mfull_each_stmt`: base 3, $m = 1$, $W_1 = <$ (well-founded, automatic), machines `ltDFA`. -/
theorem nv_cor3k :
    NotPowTwo 3 ∧ (∀ _ : Fin 1, WellFounded (fun y x : ℕ => y < x)) ∧
      RelRecognizedBy 3 (fun y x => ∃ _ : Fin 1, y < x) ltDFA ∧
      (∀ _ : Fin 1, RelRecognizedBy 3 (fun y x : ℕ => y < x) ltDFA) :=
  ⟨notPowTwo_three, fun _ => wellFounded_lt, lt_rec1 (by norm_num),
    fun _ => lt_relRecognized (by norm_num)⟩

/-! ### 1b. Negations of the statements with one hypothesis removed (the conclusion does not follow from the remaining hypotheses) -/

/-- `thm2sharp_stmt` with transitivity removed. -/
def thm2sharp_noTrans : Prop :=
  ∀ {τ : Type} [Fintype τ] {k : ℕ}, NotPowTwo k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → (∀ x, ¬ R x x) →
      ∀ B K : ℕ, 1 ≤ K → ∃ x, Good B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (T^[j] x) x

/-- The counterexample is $R_T = \{(T(n), n) \mid n > 2\}$ (automatic in every base $k \ge 2$, `F34.orderRecLow`; irreflexive). -/
theorem not_thm2sharp_noTrans : ¬ thm2sharp_noTrans := by
  intro h
  obtain ⟨σ, hσ, N, hN⟩ := F34.orderRecLow 3 (by norm_num)
  have hirr : ∀ x, ¬ F34.RT x x := by
    rintro x ⟨hx, hxT⟩
    unfold T at hxT
    split_ifs at hxT <;> omega
  obtain ⟨x, hx, hj⟩ := h notPowTwo_three hN hirr 2 1 le_rfl
  exact hj 1 le_rfl le_rfl ⟨hx.2, rfl⟩

/-- `thm2sharp_stmt` with irreflexivity removed. -/
def thm2sharp_noIrrefl : Prop :=
  ∀ {τ : Type} [Fintype τ] {k : ℕ}, NotPowTwo k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) →
      ∀ B K : ℕ, 1 ≤ K → ∃ x, Good B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (T^[j] x) x

/-- The counterexample is the full relation. -/
theorem not_thm2sharp_noIrrefl : ¬ thm2sharp_noIrrefl := by
  intro h
  obtain ⟨x, -, hj⟩ := h notPowTwo_three (all_rec 3) (fun _ _ _ _ _ => trivial) 0 1 le_rfl
  exact hj 1 le_rfl le_rfl trivial

/-- `thm2sharp_stmt` with automaticity removed. -/
def thm2sharp_noAuto : Prop :=
  ∀ {k : ℕ}, NotPowTwo k → ∀ {R : ℕ → ℕ → Prop},
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B K : ℕ, 1 ≤ K → ∃ x, Good B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (T^[j] x) x

/-- The counterexample is the order by the time to reach 1, `rho y < rho x` (transitive, irreflexive; every good $x$ for $B = 1$ descends under $T$). -/
theorem not_thm2sharp_noAuto : ¬ thm2sharp_noAuto := by
  intro h
  obtain ⟨x, hx, hj⟩ := h notPowTwo_three (R := fun y x => rho y < rho x)
    (fun _ _ _ h1 h2 => lt_trans h1 h2) (fun x => lt_irrefl _) 1 1 le_rfl
  obtain ⟨⟨-, i, -, hi⟩, hx1⟩ := hx
  refine hj 1 le_rfl le_rfl (rho_lt ⟨i, hi⟩ le_rfl fun j hj => ?_)
  have : j = 0 := by omega
  subst this
  simp only [Function.iterate_zero_apply]
  omega

/-- The hypothesis `1 ≤ K` on the step bound can be dropped (for $K = 0$ the conclusion reduces to "a good number exists"). -/
theorem thm2sharp_noK :
    ∀ {τ : Type u} [Fintype τ] {k : ℕ}, NotPowTwo k →
      ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
        (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
        ∀ B K : ℕ, ∃ x, Good B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (T^[j] x) x := by
  intro τ _ k hk R N hN htrans hirr B K
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨2 ^ B, good_exists B, fun j h1 h2 => absurd h1 (by omega)⟩
  · exact thm2sharp hk hN htrans hirr B K hK

/-- `cor2sharp_stmt` with transitivity removed. The counterexample is $R_T$ ($B = 2$). -/
theorem not_cor2sharp_noTrans :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, NotPowTwo k →
      ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → (∀ x, ¬ R x x) →
        ∀ B : ℕ, ¬ ∀ n, B < n → R (T n) n := by
  intro h
  obtain ⟨σ, hσ, N, hN⟩ := F34.orderRecLow 3 (by norm_num)
  have hirr : ∀ x, ¬ F34.RT x x := by
    rintro x ⟨hx, hxT⟩
    unfold T at hxT
    split_ifs at hxT <;> omega
  exact h notPowTwo_three hN hirr 2 fun n hn => ⟨hn, rfl⟩

/-- `cor2sharp_stmt` with irreflexivity removed. The counterexample is the full relation. -/
theorem not_cor2sharp_noIrrefl :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, NotPowTwo k →
      ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
        (∀ x y z, R x y → R y z → R x z) →
        ∀ B : ℕ, ¬ ∀ n, B < n → R (T n) n := by
  intro h
  exact h notPowTwo_three (all_rec 3) (fun _ _ _ _ _ => trivial) 0 fun _ _ => trivial

/-- `thm3k_stmt` with "eligible pairs lie in `R`" removed. The counterexample is the empty relation. -/
theorem not_thm3k_noElig :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
      ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
        ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, Good B (a i)) ∧ ∀ i j, i < j → R (a j) (a i) := by
  intro h
  obtain ⟨a, -, -, ha⟩ := h notPowTwo_three 0 1 le_rfl (none_rec 3)
  exact ha 0 1 one_pos

/-- `thm3k_stmt` with automaticity removed. The counterexample is the relation `Eel` of eligible pairs ($B = 2$, $K = 1$; well-founded). -/
theorem not_thm3k_noAuto :
    ¬ ∀ {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K → ∀ {R : ℕ → ℕ → Prop},
        (∀ x t, Eligible B K x t → R (T^[t] x) x) →
        ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, Good B (a i)) ∧ ∀ i j, i < j → R (a j) (a i) := by
  intro h
  obtain ⟨a, -, -, ha⟩ := h notPowTwo_three 2 1 le_rfl (R := Eel) fun x t he => ⟨t, he, rfl⟩
  exact no_chain Eel_wf a ha

/-- The hypothesis `1 ≤ K` on the step bound can be dropped (the hypothesis "eligible pairs lie in `R`" is monotone in $K$). -/
theorem thm3k_noK :
    ∀ {τ : Type u} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ,
      ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
        (∀ x t, Eligible B K x t → R (T^[t] x) x) →
        ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, Good B (a i)) ∧ ∀ i j, i < j → R (a j) (a i) := by
  intro τ _ k hk B K R N hN helig
  exact thm3k hk B (max K 1) (le_max_right _ _) hN fun x t he =>
    helig x t (eligible_mono (le_max_left _ _) he)

/-- The first half of the corollary (`cor3k_disj_stmt`) with well-foundedness removed. The counterexample is `R = W₁ = True`. -/
theorem not_cor3k_disj_noWF :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
      ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
        (∀ x t, Eligible B K x t → R (T^[t] x) x) →
        ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), ¬ ∀ y x, R y x → ∃ l, W l y x := by
  intro h
  exact h notPowTwo_three 0 1 le_rfl (all_rec 3) (fun _ _ _ => trivial) 1 (fun _ _ _ => True)
    fun _ _ _ => ⟨0, trivial⟩

/-- `cor3k_disj_stmt` with "eligible pairs lie in `R`" removed. The counterexample is the empty relation ($m = 0$). -/
theorem not_cor3k_disj_noElig :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ _B K : ℕ, 1 ≤ K →
      ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
        ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
          ¬ ∀ y x, R y x → ∃ l, W l y x := by
  intro h
  exact h notPowTwo_three 0 1 le_rfl (none_rec 3) 0 (fun l => l.elim0) (fun l => l.elim0)
    fun _ _ hf => hf.elim

/-- `cor3k_disj_stmt` with the automaticity of `R` removed. The counterexample is `R = W₁ = Eel` ($B = 2$, $K = 1$). -/
theorem not_cor3k_disj_noAuto :
    ¬ ∀ {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K → ∀ {R : ℕ → ℕ → Prop},
        (∀ x t, Eligible B K x t → R (T^[t] x) x) →
        ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
          ¬ ∀ y x, R y x → ∃ l, W l y x := by
  intro h
  exact h notPowTwo_three 2 1 le_rfl (R := Eel) (fun x t he => ⟨t, he, rfl⟩) 1 (fun _ => Eel)
    (fun _ => Eel_wf) fun _ _ hr => ⟨0, hr⟩

/-- `cor3k_auto_stmt` (the union is automatic) with well-foundedness removed. The counterexample is `W₁ = True` (the machine accepting all pairs). -/
theorem not_cor3k_auto_noWF :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop),
        ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
          ¬ ∀ x t, Eligible B K x t → ∃ l, W l (T^[t] x) x := by
  intro h
  exact h notPowTwo_three 0 1 le_rfl 1 (fun _ _ _ => True) (all_rec1 3) fun _ _ _ => ⟨0, trivial⟩

/-- `cor3k_auto_stmt` with the automaticity of the union removed. The counterexample is `W₁ = Eel` ($B = 2$, $K = 1$). -/
theorem not_cor3k_auto_noAuto :
    ¬ ∀ {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
        ¬ ∀ x t, Eligible B K x t → ∃ l, W l (T^[t] x) x := by
  intro h
  exact h notPowTwo_three 2 1 le_rfl 1 (fun _ => Eel) (fun _ => Eel_wf)
    fun x t he => ⟨0, t, he, rfl⟩

/-- `cor3k_each_stmt` (each $W_l$ is automatic) with well-foundedness removed. -/
theorem not_cor3k_each_noWF :
    ¬ ∀ {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop),
        ∀ {τ : Fin m → Type} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
          (∀ l, RelRecognizedBy k (W l) (N l)) →
          ¬ ∀ x t, Eligible B K x t → ∃ l, W l (T^[t] x) x := by
  intro h
  exact h notPowTwo_three 0 1 le_rfl 1 (fun _ _ _ => True) (τ := fun _ => Unit) (fun _ => allDFA)
    (fun _ => all_rec 3) fun _ _ _ => ⟨0, trivial⟩

/-- The hypothesis `1 ≤ K` on the step bound can also be dropped in the second half of the corollary (`cor3k_auto_stmt`). -/
theorem cor3k_auto_noK :
    ∀ {τ : Type u} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ,
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
        ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
          ¬ ∀ x t, Eligible B K x t → ∃ l, W l (T^[t] x) x := by
  intro τ _ k hk B K m W hW N hN hall
  exact cor3k_auto_of_disj (cor3k_disj_of_thm3k thm3k) hk B (max K 1) (le_max_right _ _) m W hW hN fun x t he =>
    hall x t (eligible_mono (le_max_left _ _) he)

/-- The $M_{\mathrm{full}}$ form (`cor3k_Mfull_stmt`) with well-foundedness removed. The counterexample is `W₁ = True`. -/
theorem not_cor3k_Mfull_noWF :
    ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, NotPowTwo k →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop),
        ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
          ¬ ∀ y x, Mfull y x → ∃ l, W l y x := by
  intro h
  exact h notPowTwo_three 1 (fun _ _ _ => True) (all_rec1 3) fun _ _ _ => ⟨0, trivial⟩

/-- The $M_{\mathrm{full}}$ form with the automaticity of the union removed is false under the Collatz conjecture (`W₁ = Mfull` is well-founded).
This is not shown without the hypothesis `F34.CollatzConj`, which is used to obtain the well-foundedness of $M_{\mathrm{full}}$. -/
theorem not_cor3k_Mfull_noAuto_of_conj (hc : F34.CollatzConj) :
    ¬ ∀ {k : ℕ}, NotPowTwo k →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
        ¬ ∀ y x, Mfull y x → ∃ l, W l y x := by
  intro h
  have hwf : WellFounded Mfull := F34.l4_wf (F34.l4_hits_of_conj hc) fun y x ⟨m, hm, hy, h3⟩ =>
    ⟨by have := h3 0 (by omega); simp at this; omega, m, hm, hy⟩
  exact h notPowTwo_three 1 (fun _ => Mfull) (fun _ => hwf) fun _ _ hr => ⟨0, hr⟩

/-- The $M_{\mathrm{full}}$ form with each $W_l$ automatic (`cor3k_Mfull_each_stmt`) with well-foundedness removed. The counterexample is `W₁ = True`. -/
theorem not_cor3k_Mfull_each_noWF :
    ¬ ∀ {k : ℕ}, NotPowTwo k →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop),
        ∀ {τ : Fin m → Type} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
          (∀ l, RelRecognizedBy k (W l) (N l)) →
          ¬ ∀ y x, Mfull y x → ∃ l, W l y x := by
  intro h
  exact h notPowTwo_three 1 (fun _ _ _ => True) (τ := fun _ => Unit) (fun _ => allDFA)
    (fun _ => all_rec 3) fun _ _ _ => ⟨0, trivial⟩

/-- The hypothesis `1 ≤ K` on the step bound can also be dropped in the first half of the corollary (`cor3k_disj_stmt`). -/
theorem cor3k_disj_noK :
    ∀ {τ : Type u} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ,
      ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
        (∀ x t, Eligible B K x t → R (T^[t] x) x) →
        ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
          ¬ ∀ y x, R y x → ∃ l, W l y x := by
  intro τ _ k hk B K R N hN helig
  exact cor3k_disj_of_thm3k thm3k hk B (max K 1) (le_max_right _ _) hN fun x t he =>
    helig x t (eligible_mono (le_max_left _ _) he)

/-- `cor2sharp_stmt` with automaticity removed is also false under the Collatz conjecture (`rho y < rho x`, $B = 1$). This is not shown without the hypothesis
`F34.CollatzConj`, which is used to show $T(n) \prec n$ for $n > 1$ for the relation `rho y < rho x`. -/
theorem not_cor2sharp_noAuto_of_conj (hc : F34.CollatzConj) :
    ¬ ∀ {k : ℕ}, NotPowTwo k → ∀ {R : ℕ → ℕ → Prop},
        (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
        ∀ B : ℕ, ¬ ∀ n, B < n → R (T n) n := by
  intro h
  refine h notPowTwo_three (R := fun y x => rho y < rho x) (fun _ _ _ h1 h2 => lt_trans h1 h2)
    (fun x => lt_irrefl _) 1 fun n hn => ?_
  obtain ⟨i, hi⟩ := hc n (by omega)
  refine rho_lt (t := 1) ⟨i, hi⟩ le_rfl fun j hj => ?_
  have : j = 0 := by omega
  subst this
  simp only [Function.iterate_zero_apply]
  omega

/-- The $M_{\mathrm{full}}$ form with each $W_l$ automatic, with automaticity removed, is also false under the Collatz conjecture. -/
theorem not_cor3k_Mfull_each_noAuto_of_conj (hc : F34.CollatzConj) :
    ¬ ∀ {k : ℕ}, NotPowTwo k →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
        ¬ ∀ y x, Mfull y x → ∃ l, W l y x :=
  not_cor3k_Mfull_noAuto_of_conj hc

/-! ## 2. Controls: statements with the map as a parameter -/

/-- The version of `Fast` for a map `f`. -/
def FastF (f : ℕ → ℕ) (x : ℕ) : Prop := 1 ≤ x ∧ ∃ i, i ≤ 2 * ell x ∧ f^[i] x = 1
def GoodF (f : ℕ → ℕ) (B x : ℕ) : Prop := FastF f x ∧ B < x
def EligibleF (f : ℕ → ℕ) (B K x t : ℕ) : Prop := K ≤ t ∧ ∀ i, i ≤ t → GoodF f B (f^[i] x)
def MfullF (f : ℕ → ℕ) (y x : ℕ) : Prop := ∃ m, 1 ≤ m ∧ y = f^[m] x ∧ ∀ i, i < m → 3 ≤ f^[i] x

def thm2sharp_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, NotPowTwo k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B K : ℕ, 1 ≤ K → ∃ x, GoodF f B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (f^[j] x) x

def cor2sharp_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, NotPowTwo k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B : ℕ, ¬ ∀ n, B < n → R (f n) n

def thm3k_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, EligibleF f B K x t → R (f^[t] x) x) →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, GoodF f B (a i)) ∧ ∀ i j, i < j → R (a j) (a i)

def cor3k_disj_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, EligibleF f B K x t → R (f^[t] x) x) →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
        ¬ ∀ y x, R y x → ∃ l, W l y x

def cor3k_auto_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ x t, EligibleF f B K x t → ∃ l, W l (f^[t] x) x

def cor3k_each_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {k : ℕ}, NotPowTwo k → ∀ B K : ℕ, 1 ≤ K →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {τ : Fin m → Type w} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
        (∀ l, RelRecognizedBy k (W l) (N l)) →
        ¬ ∀ x t, EligibleF f B K x t → ∃ l, W l (f^[t] x) x

def cor3k_Mfull_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, NotPowTwo k →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ y x, MfullF f y x → ∃ l, W l y x

def cor3k_Mfull_each_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {k : ℕ}, NotPowTwo k →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {τ : Fin m → Type w} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
        (∀ l, RelRecognizedBy k (W l) (N l)) →
        ¬ ∀ y x, MfullF f y x → ∃ l, W l y x

/-! ### 2a. Each statement is exactly the version for the map `T` (unfolding definitions only) -/

theorem thm2sharp_iff : thm2sharp_stmt.{u} ↔ thm2sharp_for.{u} T := Iff.rfl
theorem cor2sharp_iff : cor2sharp_stmt.{u} ↔ cor2sharp_for.{u} T := Iff.rfl
theorem thm3k_iff : thm3k_stmt.{u} ↔ thm3k_for.{u} T := Iff.rfl
theorem cor3k_disj_iff : cor3k_disj_stmt.{u} ↔ cor3k_disj_for.{u} T := Iff.rfl
theorem cor3k_auto_iff : cor3k_auto_stmt.{u} ↔ cor3k_auto_for.{u} T := Iff.rfl
theorem cor3k_each_iff : cor3k_each_stmt.{u} ↔ cor3k_each_for.{u} T := Iff.rfl
theorem cor3k_Mfull_iff : cor3k_Mfull_stmt.{u} ↔ cor3k_Mfull_for.{u} T := Iff.rfl
theorem cor3k_Mfull_each_iff : cor3k_Mfull_each_stmt.{u} ↔ cor3k_Mfull_each_for.{u} T := Iff.rfl

/-! ### 2b. For the map $n \mapsto \lfloor n/2\rfloor$, which has a rank, every statement is false -/

/-- A map with a rank. -/
def half (n : ℕ) : ℕ := n / 2

lemma half_iter_lt {x : ℕ} (hx : 1 ≤ x) : ∀ m, 1 ≤ m → half^[m] x < x := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp only [Function.iterate_zero_apply, half]; omega
    · have h1 := ih hm'
      have h2 : half (half^[m] x) ≤ half^[m] x := Nat.div_le_self _ _
      omega

/-- Good numbers exist under `half` as well ($2^n$, $n > B$), so the control is not vacuous. -/
lemma goodF_half_two_pow {B n : ℕ} (hn : B < 2 ^ n) : GoodF half B (2 ^ n) := by
  refine ⟨⟨Nat.one_le_two_pow, n, ?_, ?_⟩, hn⟩
  · unfold ell; rw [log_two_pow]; omega
  · have : ∀ i, i ≤ n → half^[i] (2 ^ n) = 2 ^ (n - i) := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        unfold half
        rw [show n - i = (n - (i + 1)) + 1 by omega, pow_succ]
        simp
    rw [this n le_rfl, Nat.sub_self, pow_zero]

lemma eligF_half_lt {B K x t : ℕ} (hK : 1 ≤ K) (h : EligibleF half B K x t) : half^[t] x < x :=
  half_iter_lt (by simpa using (h.2 0 (Nat.zero_le _)).1.1) t (le_trans hK h.1)

theorem not_thm2sharp_half : ¬ thm2sharp_for.{0} half := by
  intro h
  obtain ⟨x, hx, hj⟩ := h notPowTwo_three (lt_relRecognized (by norm_num))
    (fun _ _ _ => lt_trans) (fun x => lt_irrefl x) 0 1 le_rfl
  exact hj 1 le_rfl le_rfl (half_iter_lt hx.1.1 1 le_rfl)

theorem not_cor2sharp_half : ¬ cor2sharp_for.{0} half := by
  intro h
  exact h notPowTwo_three (lt_relRecognized (by norm_num)) (fun _ _ _ => lt_trans)
    (fun x => lt_irrefl x) 0 fun n hn => by unfold half; omega

theorem not_thm3k_half : ¬ thm3k_for.{0} half := by
  intro h
  obtain ⟨a, ha, -, hc⟩ := h notPowTwo_three 0 1 le_rfl (lt_relRecognized (by norm_num))
    fun x t he => eligF_half_lt le_rfl he
  exact absurd (hc 0 1 one_pos) (not_lt.mpr (ha one_pos).le)

theorem not_cor3k_disj_half : ¬ cor3k_disj_for.{0} half := by
  intro h
  exact h notPowTwo_three 0 1 le_rfl (lt_relRecognized (by norm_num))
    (fun x t he => eligF_half_lt le_rfl he) 1 (fun _ y x => y < x) (fun _ => wellFounded_lt)
    fun _ _ hr => ⟨0, hr⟩

theorem not_cor3k_auto_half : ¬ cor3k_auto_for.{0} half := by
  intro h
  exact h notPowTwo_three 0 1 le_rfl 1 (fun _ y x => y < x) (fun _ => wellFounded_lt)
    (lt_rec1 (by norm_num)) fun x t he => ⟨0, eligF_half_lt le_rfl he⟩

theorem not_cor3k_each_half : ¬ cor3k_each_for.{0} half := by
  intro h
  exact h notPowTwo_three 0 1 le_rfl 1 (fun _ y x => y < x) (fun _ => wellFounded_lt)
    (τ := fun _ => Fin 2) (fun _ => ltDFA) (fun _ => lt_relRecognized (by norm_num))
    fun x t he => ⟨0, eligF_half_lt le_rfl he⟩

lemma mfullF_half_lt {y x : ℕ} (h : MfullF half y x) : y < x := by
  obtain ⟨m, hm, rfl, h3⟩ := h
  exact half_iter_lt (by have := h3 0 (by omega); simp at this; omega) m hm

theorem not_cor3k_Mfull_half : ¬ cor3k_Mfull_for.{0} half := by
  intro h
  exact h notPowTwo_three 1 (fun _ y x => y < x) (fun _ => wellFounded_lt)
    (lt_rec1 (by norm_num)) fun _ _ hr => ⟨0, mfullF_half_lt hr⟩

theorem not_cor3k_Mfull_each_half : ¬ cor3k_Mfull_each_for.{0} half := by
  intro h
  exact h notPowTwo_three 1 (fun _ y x => y < x) (fun _ => wellFounded_lt)
    (τ := fun _ => Fin 2) (fun _ => ltDFA) (fun _ => lt_relRecognized (by norm_num))
    fun _ _ hr => ⟨0, mfullF_half_lt hr⟩

/-! ## 3. For bases $2^e$ the tool used by the proof (irrationality of $\log_k 2$) fails -/

/-- In base 4, $\log_4 2 = 1/2$ is rational (the hypothesis `NotPowTwo` of `irr_logb_two` cannot be dropped). -/
theorem logb_four_two_not_irrational : ¬ Irrational (Real.logb 4 2) := by
  have hl : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have h : Real.logb 4 2 = ((1 / 2 : ℚ) : ℝ) := by
    rw [Real.logb, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    field_simp
  rw [h]
  exact fun hi => hi ⟨1 / 2, rfl⟩

end Collatz.Buchi.R3.F12.Sanity
