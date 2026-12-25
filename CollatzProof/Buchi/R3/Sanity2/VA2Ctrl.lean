import CollatzProof.Buchi.R3.Paper2
import CollatzProof.Buchi.R3.F12.Sanity

/-! # Statement checks: controls with the map replaced by ⌊n/2⌋

The declarations are in the namespace `Collatz.Buchi.R3.Sanity2.VA2C`.

These are finite checks and counterexamples, not proofs of the main theorems. -/

/-!
Controls: the statements `*_for f` take the map `T` as a parameter `f`, and are shown false for `f = ⌊n/2⌋` (`F12.Sanity.half`).
Each `*_for T` agrees by definition with the statement of the main theorem (`Iff.rfl`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Sanity2.VA2C

universe u

open Collatz.Buchi Collatz.Buchi.R3
open Collatz.Buchi.R3.F12.Sanity (half half_iter_lt GoodF EligibleF MfullF goodF_half_two_pow eligF_half_lt mfullF_half_lt lt_rec1)

/-! ## H5: the theorem `H5.cnt_stmt` -/

def FailsTestF (f : ℕ → ℕ) (k B : ℕ) (R : ℕ → ℕ → Prop) (n z : ℕ) : Prop :=
  k ^ (n - 1) ≤ z ∧ z < k ^ n ∧ (∀ t, t ≤ n → B < f^[t] z) ∧ ∀ t, 1 ≤ t → t ≤ n → ¬ R (f^[t] z) z

noncomputable def FCountF (f : ℕ → ℕ) (k B : ℕ) (R : ℕ → ℕ → Prop) (n : ℕ) : ℕ :=
  Set.ncard {z | FailsTestF f k B R n z}

def cnt_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → Even k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, ∃ C d T0 : ℕ, ∀ Ts : ℕ, T0 ≤ Ts → ∃ n, Ts ≤ n ∧ n ≤ Ts + C ∧
        (k / 2) ^ n * n.choose (H5.kn n) ≤ n ^ d * FCountF f k B R n

theorem cnt_iff : H5.cnt_stmt.{u} ↔ cnt_for.{u} T := Iff.rfl

lemma fcount_half_zero (n : ℕ) : FCountF half 2 0 (· < ·) n = 0 := by
  unfold FCountF
  convert Set.ncard_empty ℕ
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, -, h4⟩
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at h1 h2; omega
    · exact h
  have hz : 1 ≤ z := le_trans (Nat.one_le_two_pow) h1
  exact h4 1 le_rfl hn (half_iter_lt hz 1 le_rfl)

theorem not_cnt_half : ¬ cnt_for.{0} half := by
  intro h
  obtain ⟨C, d, T0, hT⟩ := h (τ := Fin 2) (k := 2) le_rfl even_two (lt_relRecognized le_rfl)
    (fun _ _ _ => lt_trans) wellFounded_lt 0
  obtain ⟨n, -, -, hn⟩ := hT T0 le_rfl
  rw [fcount_half_zero, mul_zero] at hn
  have : 0 < (2 / 2) ^ n * n.choose (H5.kn n) :=
    Nat.mul_pos (by norm_num) (Nat.choose_pos (H5.kn_le n))
  omega

/-! ## H7: controls for the base-$2^e$ forms (`PowTwoBase`). The forms for every base $k \ge 2$ are false by this and monotonicity. -/

def thm2sharp_pow2_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, H7.PowTwoBase k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B K : ℕ, 1 ≤ K → ∃ x, GoodF f B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (f^[j] x) x

def cor2sharp_pow2_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, H7.PowTwoBase k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B : ℕ, ¬ ∀ n, B < n → R (f n) n

def thm3k_pow2_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, H7.PowTwoBase k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, EligibleF f B K x t → R (f^[t] x) x) →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, GoodF f B (a i)) ∧ ∀ i j, i < j → R (a j) (a i)

def cor3k_disj_pow2_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, H7.PowTwoBase k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, EligibleF f B K x t → R (f^[t] x) x) →
      ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
        ¬ ∀ y x, R y x → ∃ l, W l y x

def cor3k_auto_pow2_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, H7.PowTwoBase k → ∀ B K : ℕ, 1 ≤ K →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ x t, EligibleF f B K x t → ∃ l, W l (f^[t] x) x

def cor3k_each_pow2_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {k : ℕ}, H7.PowTwoBase k → ∀ B K : ℕ, 1 ≤ K →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {τ : Fin m → Type w} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
        (∀ l, RelRecognizedBy k (W l) (N l)) →
        ¬ ∀ x t, EligibleF f B K x t → ∃ l, W l (f^[t] x) x

def cor3k_Mfull_pow2_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, H7.PowTwoBase k →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k (fun y x => ∃ l, W l y x) N →
        ¬ ∀ y x, MfullF f y x → ∃ l, W l y x

def cor3k_Mfull_each_pow2_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {k : ℕ}, H7.PowTwoBase k →
    ∀ (m : ℕ) (W : Fin m → ℕ → ℕ → Prop), (∀ l, WellFounded (W l)) →
      ∀ {τ : Fin m → Type w} [∀ l, Fintype (τ l)] (N : ∀ l, DFA (ℕ × ℕ) (τ l)),
        (∀ l, RelRecognizedBy k (W l) (N l)) →
        ¬ ∀ y x, MfullF f y x → ∃ l, W l y x

-- The statements are exactly the versions for the map `T` (`Good` and the others agree by definition for `f = T`)
theorem thm2sharp_pow2_iff : H7.thm2sharp_pow2_stmt.{u} ↔ thm2sharp_pow2_for.{u} T := Iff.rfl
theorem cor2sharp_pow2_iff : H7.cor2sharp_pow2_stmt.{u} ↔ cor2sharp_pow2_for.{u} T := Iff.rfl
theorem thm3k_pow2_iff : H7.thm3k_pow2_stmt.{u} ↔ thm3k_pow2_for.{u} T := Iff.rfl
theorem cor3k_disj_pow2_iff : H7.cor3k_disj_pow2_stmt.{u} ↔ cor3k_disj_pow2_for.{u} T := Iff.rfl
theorem cor3k_auto_pow2_iff : H7.cor3k_auto_pow2_stmt.{u} ↔ cor3k_auto_pow2_for.{u} T := Iff.rfl
theorem cor3k_each_pow2_iff : H7.cor3k_each_pow2_stmt.{u} ↔ cor3k_each_pow2_for.{u} T := Iff.rfl
theorem cor3k_Mfull_pow2_iff : H7.cor3k_Mfull_pow2_stmt.{u} ↔ cor3k_Mfull_pow2_for.{u} T := Iff.rfl
theorem cor3k_Mfull_each_pow2_iff :
    H7.cor3k_Mfull_each_pow2_stmt.{u} ↔ cor3k_Mfull_each_pow2_for.{u} T := Iff.rfl

lemma pt2 : H7.PowTwoBase 2 := ⟨1, le_rfl, rfl⟩

theorem not_thm2sharp_pow2_half : ¬ thm2sharp_pow2_for.{0} half := by
  intro h
  obtain ⟨x, hx, hj⟩ := h pt2 (lt_relRecognized le_rfl) (fun _ _ _ => lt_trans) (fun x => lt_irrefl x) 0 1 le_rfl
  exact hj 1 le_rfl le_rfl (half_iter_lt hx.1.1 1 le_rfl)

theorem not_cor2sharp_pow2_half : ¬ cor2sharp_pow2_for.{0} half := by
  intro h
  exact h pt2 (lt_relRecognized le_rfl) (fun _ _ _ => lt_trans) (fun x => lt_irrefl x) 0
    fun n hn => by unfold half; omega

theorem not_thm3k_pow2_half : ¬ thm3k_pow2_for.{0} half := by
  intro h
  obtain ⟨a, ha, -, hc⟩ := h pt2 0 1 le_rfl (lt_relRecognized le_rfl) fun x t he => eligF_half_lt le_rfl he
  exact absurd (hc 0 1 one_pos) (not_lt.mpr (ha one_pos).le)

theorem not_cor3k_disj_pow2_half : ¬ cor3k_disj_pow2_for.{0} half := by
  intro h
  exact h pt2 0 1 le_rfl (lt_relRecognized le_rfl) (fun x t he => eligF_half_lt le_rfl he) 1
    (fun _ y x => y < x) (fun _ => wellFounded_lt) fun _ _ hr => ⟨0, hr⟩

theorem not_cor3k_auto_pow2_half : ¬ cor3k_auto_pow2_for.{0} half := by
  intro h
  exact h pt2 0 1 le_rfl 1 (fun _ y x => y < x) (fun _ => wellFounded_lt) (lt_rec1 le_rfl)
    fun x t he => ⟨0, eligF_half_lt le_rfl he⟩

theorem not_cor3k_each_pow2_half : ¬ cor3k_each_pow2_for.{0} half := by
  intro h
  exact h pt2 0 1 le_rfl 1 (fun _ y x => y < x) (fun _ => wellFounded_lt) (τ := fun _ => Fin 2)
    (fun _ => ltDFA) (fun _ => lt_relRecognized le_rfl) fun x t he => ⟨0, eligF_half_lt le_rfl he⟩

theorem not_cor3k_Mfull_pow2_half : ¬ cor3k_Mfull_pow2_for.{0} half := by
  intro h
  exact h pt2 1 (fun _ y x => y < x) (fun _ => wellFounded_lt) (lt_rec1 le_rfl)
    fun _ _ hr => ⟨0, mfullF_half_lt hr⟩

theorem not_cor3k_Mfull_each_pow2_half : ¬ cor3k_Mfull_each_pow2_for.{0} half := by
  intro h
  exact h pt2 1 (fun _ y x => y < x) (fun _ => wellFounded_lt) (τ := fun _ => Fin 2)
    (fun _ => ltDFA) (fun _ => lt_relRecognized le_rfl) fun _ _ hr => ⟨0, mfullF_half_lt hr⟩

-- Control for the forms for every base $k \ge 2$: base 2 satisfies `2 ≤ k`, so the every-base form implies the base-2^e form
def thm2sharp_all_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → (∀ x, ¬ R x x) →
      ∀ B K : ℕ, 1 ≤ K → ∃ x, GoodF f B x ∧ ∀ j, 1 ≤ j → j ≤ K → ¬ R (f^[j] x) x
theorem thm2sharp_all_iff : H7.thm2sharp_all_stmt.{u} ↔ thm2sharp_all_for.{u} T := Iff.rfl
theorem not_thm2sharp_all_half : ¬ thm2sharp_all_for.{0} half := fun h =>
  not_thm2sharp_pow2_half fun hk => h hk.two_le

def thm3k_all_for.{w} (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type w} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ B K : ℕ, 1 ≤ K →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x t, EligibleF f B K x t → R (f^[t] x) x) →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, GoodF f B (a i)) ∧ ∀ i j, i < j → R (a j) (a i)
theorem thm3k_all_iff : H7.thm3k_all_stmt.{u} ↔ thm3k_all_for.{u} T := Iff.rfl
theorem not_thm3k_all_half : ¬ thm3k_all_for.{0} half := fun h =>
  not_thm3k_pow2_half fun hk => h hk.two_le

/-! ## H8 -/

def HDBF (f : ℕ → ℕ) (D : Set ℕ) (R : ℕ → ℕ → Prop) (B : ℕ) : Prop :=
  ∀ z s, z ∈ D → 1 ≤ s → f^[s] z ∈ D → (∀ i, i ≤ s → B < f^[i] z) → R (f^[s] z) z

def DescRetBF (f : ℕ → ℕ) (D : Set ℕ) (R : ℕ → ℕ → Prop) (B : ℕ) : Prop :=
  ∀ n, n ∈ D → B < n → ∀ j, F56.Sanity.IsReturnF f D n j → R (f^[j] n) n

def guardHit_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ∀ (B c d0 : ℕ), d0 < 2 ^ c →
        ∃ x t, 1 ≤ t ∧ (∀ i, i ≤ t → B < f^[i] x) ∧ f^[t] x % 2 ^ c = d0 ∧ ¬ R (f^[t] x) x

def evenGuard_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, d0 < 2 ^ c → F56.ContainsClass D c d0 → ∀ B, ¬ HDBF f D R B

def thm1Pow2_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, 1 ≤ c → d0 < 2 ^ c → F56.ContainsClass D c d0 → ¬ F56.Sanity.HDF f D R

def thm2Pow2_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, 1 ≤ c → F56.ClassUnion D c → D.Nonempty → F56.Sanity.TypeT012F f D c →
        ¬ F56.Sanity.HDF f D R

def q4entPow2_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, F56.ClassUnion D c → D.Nonempty → ∀ B, ¬ DescRetBF f D R B

def q4evenPow2_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, (∀ n, n % 2 = 0 → n ∈ D) → ¬ F56.Sanity.DescRetF f D R

theorem guardHit_iff : H8.guardHit_stmt.{u} ↔ guardHit_for.{u} T := Iff.rfl
theorem evenGuard_iff : H8.evenGuard_stmt.{u} ↔ evenGuard_for.{u} T := Iff.rfl
theorem thm1Pow2_iff : H8.thm1Pow2_stmt.{u} ↔ thm1Pow2_for.{u} T := Iff.rfl
theorem q4entPow2_iff : H8.q4entPow2_stmt.{u} ↔ q4entPow2_for.{u} T := Iff.rfl
theorem q4evenPow2_iff : H8.q4evenPow2_stmt.{u} ↔ q4evenPow2_for.{u} T := Iff.rfl

theorem not_guardHit_half : ¬ guardHit_for.{0} half := by
  intro h
  obtain ⟨x, t, ht, hB, -, hn⟩ := h (τ := Fin 2) (k := 2) le_rfl rfl (lt_relRecognized le_rfl)
    wellFounded_lt 0 0 0 (by norm_num)
  have hx : 0 < x := by simpa using hB 0 (Nat.zero_le _)
  exact hn (half_iter_lt hx t ht)

theorem not_evenGuard_half : ¬ evenGuard_for.{0} half := by
  intro h
  refine h (τ := Fin 2) (k := 2) le_rfl rfl (lt_relRecognized le_rfl) wellFounded_lt (D := Set.univ)
    (c := 0) (d0 := 0) (by norm_num) (F56.Sanity.containsClass_univ 0 0) 0 ?_
  intro z s _ hs _ hB
  have hz : 0 < z := by simpa using hB 0 (Nat.zero_le _)
  exact half_iter_lt hz s hs

lemma half_eq : half = (· / 2) := rfl

theorem not_thm1Pow2_half : ¬ thm1Pow2_for.{0} half := fun h =>
  h (τ := Fin 2) (e := 1) le_rfl (lt_relRecognized (by norm_num)) (fun _ _ _ => lt_trans) wellFounded_lt
    (D := Set.univ) (c := 1) (d0 := 0) le_rfl (by norm_num) (F56.Sanity.containsClass_univ 1 0)
    (F56.Sanity.HDF_half _)

theorem not_thm2Pow2_half : ¬ thm2Pow2_for.{0} half := fun h =>
  h (τ := Fin 2) (e := 1) le_rfl (lt_relRecognized (by norm_num)) (fun _ _ _ => lt_trans) wellFounded_lt
    (D := Set.univ) (c := 1) le_rfl (F56.Sanity.classUnion_univ 1) ⟨0, trivial⟩
    (Or.inl (F56.Sanity.typeT1F_univ _ 1)) (F56.Sanity.HDF_half _)

theorem not_q4evenPow2_half : ¬ q4evenPow2_for.{0} half := fun h =>
  h (τ := Fin 2) (e := 1) le_rfl (lt_relRecognized (by norm_num)) (fun _ _ _ => lt_trans) wellFounded_lt
    (D := Set.univ) (fun _ _ => trivial) (F56.Sanity.DescRetF_univ F56.Sanity.half_desc)

theorem not_q4entPow2_half : ¬ q4entPow2_for.{0} half := by
  intro h
  refine h (τ := Fin 2) (e := 1) le_rfl (lt_relRecognized (by norm_num)) (fun _ _ _ => lt_trans)
    wellFounded_lt (D := Set.univ) (c := 0) (F56.Sanity.classUnion_univ 0) ⟨0, trivial⟩ 0 ?_
  intro n _ hn j hj
  exact half_iter_lt hn j hj.1

/-! ## Wide: each wide form contains the original form, so it is false by the controls for the original forms (`F34.Sanity`, `F56.Sanity`) -/

def accSegW_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ}, (∀ n, n % 2 = 1 → n ∈ D) → ¬ F34.Sanity.SegD_for f D R
theorem accSegW_iff : Wide.accSeg_stmt.{0} ↔ accSegW_for T := Iff.rfl
theorem not_accSegW_half : ¬ accSegW_for F34.Sanity.half := fun h =>
  F34.Sanity.not_accSeg_half fun hk _ _ hN hwf _ _ _ hodd => h hk hN hwf hodd

def windowChW_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ B r, ¬ F34.Sanity.Ch_for f R B r
theorem windowChW_iff : Wide.windowCh_stmt.{0} ↔ windowChW_for T := Iff.rfl
theorem not_windowChW_half : ¬ windowChW_for F34.Sanity.half := fun h =>
  F34.Sanity.not_windowCh_half fun hk _ _ hN hwf B r _ => h hk hN hwf B r

def windowChExistsW_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ},
      RelRecognizedBy k R N → WellFounded R → ∀ B r,
        ∃ z J, r ≤ J ∧ (∀ m, m ≤ J → B < f^[m] z) ∧ ∀ s, s ≤ J → J < s + r → ¬ R (f^[s] z) z
theorem windowChExistsW_iff : Wide.windowChExists_stmt.{0} ↔ windowChExistsW_for T := Iff.rfl
theorem not_windowChExistsW_half : ¬ windowChExistsW_for F34.Sanity.half := fun h =>
  F34.Sanity.not_windowChExists_half fun hk _ _ hN hwf B r _ => h hk hN hwf B r

def thm0W_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, F56.ClassUnion D c → F56.Sanity.TypeT0F f D c → ¬ F56.Sanity.HDF f D R
theorem not_thm0W_half : ¬ thm0W_for (· / 2) := fun h =>
  F56.Sanity.thm0_contrast fun hk _ _ hN ht hwf _ _ _ hper _ h0 => h hk hN ht hwf hper h0

def thm1W_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {k : ℕ}, 3 ≤ k → k % 2 = 1 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, F56.ContainsClass D c d0 → ¬ F56.Sanity.HDF f D R
theorem thm1W_iff : Wide.thm1_stmt.{0} ↔ thm1W_for T := Iff.rfl
theorem not_thm1W_half : ¬ thm1W_for (· / 2) := fun h =>
  F56.Sanity.thm1_contrast fun hk ho _ _ hN ht hwf _ _ _ _ _ hD => h hk ho hN ht hwf hD

def thm2W_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {k e k' : ℕ}, 1 ≤ e → 3 ≤ k' → k' % 2 = 1 → k = 2 ^ e * k' →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, F56.ClassUnion D c → D.Nonempty → F56.Sanity.TypeT012F f D c →
        ¬ F56.Sanity.HDF f D R
theorem not_thm2W_half : ¬ thm2W_for (· / 2) := fun h =>
  F56.Sanity.thm2_contrast fun he hk' ho hkk _ _ hN ht hwf _ _ _ hper hne hT =>
    h he hk' ho hkk hN ht hwf hper hne hT

def thm3W_for (f : ℕ → ℕ) : Prop :=
  ∀ {τ : Type} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, F56.ClassUnion D c → D.Nonempty → F56.Sanity.TypeT1F f D c →
        ¬ F56.Sanity.HDF f D R
theorem not_thm3W_half : ¬ thm3W_for (· / 2) := fun h =>
  F56.Sanity.thm3_contrast fun he _ _ hN ht hwf _ _ _ hper hne h1 => h he hN ht hwf hper hne h1

def wtopW_for (f : ℕ → ℕ) : Prop :=
  ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ (B r : ℕ), ∃ x, (∀ i, i ≤ r → B < f^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (f^[d] x) x
theorem wtopW_iff : Wide.wtop_stmt.{0} ↔ wtopW_for T := Iff.rfl
theorem not_wtopW_half : ¬ wtopW_for (· / 2) := fun h =>
  F56.Sanity.wtop_contrast fun hk _ _ hA ht hwf B r _ => h hk hA ht hwf B r

end Collatz.Buchi.R3.Sanity2.VA2C
