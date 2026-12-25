/-
Module `U_TW1` of `R3/F22a`: the proof (a minimal element has an exclusion).
-/
import CollatzProof.Buchi.R3.F22a.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.F22a

open Collatz.Buchi

universe u

namespace UTW1

/-- The low digits of `(y+1)k^m - 1` are `m` copies of `k-1`, and above them are the digits of `y`. -/
lemma digits_pump {k : ℕ} (hk : 2 ≤ k) (y m : ℕ) :
    Nat.digits k ((y + 1) * k ^ m - 1) = List.replicate m (k - 1) ++ Nat.digits k y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hP : 1 ≤ (y + 1) * k ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1 : (y + 1) * k ^ (m + 1) - 1 = (k - 1) + k * ((y + 1) * k ^ m - 1) := by
      rw [show (y + 1) * k ^ (m + 1) = k * ((y + 1) * k ^ m) by ring]
      set P := (y + 1) * k ^ m
      have e : k * P = k * (P - 1) + k := by
        rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right k hP)]
      omega
    rw [h1, Nat.digits_add k (by omega) _ _ (by omega) (Or.inl (by omega)), ih, List.replicate_succ,
      List.cons_append]

lemma digUp_pump {k : ℕ} (hk : 2 ≤ k) (y m : ℕ) :
    TopShort.digUp k ((y + 1) * k ^ m - 1) = TopShort.digUp k y ++ List.replicate m (k - 1) := by
  unfold TopShort.digUp
  rw [digits_pump hk, List.reverse_append, List.reverse_replicate]

lemma zip_append_eq {α γ : Type*} {a : List α} {c : List γ} (b : List α) (d : List γ)
    (h : a.length = c.length) : List.zip (a ++ b) (c ++ d) = List.zip a c ++ List.zip b d :=
  List.zip_append h

lemma zip_replicate_some_none (m d : ℕ) :
    List.zip ((List.replicate m d).map some) (List.replicate m (none : Option ℕ)) =
      List.replicate m (some d, none) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ]

end UTW1

open UTW1

/-- Appending `m` copies of `(k-1, □)` to the end of the leading-digit-aligned word is the same as appending `m` digits `k - 1` below `y`. -/
theorem encTop_pump {k : ℕ} (hk : 2 ≤ k) {y x : ℕ} (hxy : ell k x ≤ ell k y) (m : ℕ) :
    TopShort.encTop k ((y + 1) * k ^ m - 1) x =
      TopShort.encTop k y x ++ List.replicate m (some (k - 1), none) := by
  have hlx : (TopShort.digUp k x).length = ell k x := by simp [TopShort.digUp, ell]
  have hly : (TopShort.digUp k y).length = ell k y := by simp [TopShort.digUp, ell]
  unfold TopShort.encTop
  rw [digUp_pump hk]
  simp only [List.length_append, List.length_replicate, hlx, hly]
  have e1 : max (ell k y + m) (ell k x) = ell k y + m := by omega
  have e2 : max (ell k y) (ell k x) = ell k y := by omega
  rw [e1, e2, Nat.sub_self, Nat.sub_self, show ell k y + m - ell k x = (ell k y - ell k x) + m by omega]
  simp only [List.replicate_zero, List.append_nil, List.map_append, List.replicate_add,
    ← List.append_assoc]
  rw [zip_append_eq _ _ (by simp [hlx, hly]; omega), zip_replicate_some_none]

/-- Pumping a power of one letter in a DFA: after reading `card σ` copies of `c`, adding more copies of `c` in a multiple of a length `l ∈ [1, card σ]`
does not change the state reached. -/
theorem evalFrom_replicate_pump {α σ : Type*} [Fintype σ] (A : DFA α σ) (s : σ) (c : α) :
    ∃ l, 1 ≤ l ∧ l ≤ Fintype.card σ ∧ ∀ n,
      A.evalFrom s (List.replicate (Fintype.card σ + n * l) c) =
        A.evalFrom s (List.replicate (Fintype.card σ) c) := by
  classical
  set g : ℕ → σ := fun i => A.evalFrom s (List.replicate i c) with hg
  have gadd : ∀ a b, g (a + b) = A.evalFrom (g a) (List.replicate b c) := by
    intro a b; simp only [hg, List.replicate_add, DFA.evalFrom_of_append]
  have key : ∀ i j, i < j → j ≤ Fintype.card σ → g i = g j →
      ∃ l, 1 ≤ l ∧ l ≤ Fintype.card σ ∧ ∀ n,
        g (Fintype.card σ + n * l) = g (Fintype.card σ) := by
    intro i j hij hj hgij
    refine ⟨j - i, by omega, by omega, ?_⟩
    have hper : ∀ n, g (i + n * (j - i)) = g i := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show i + (n + 1) * (j - i) = (i + n * (j - i)) + (j - i) by ring, gadd, ih, ← gadd,
          show i + (j - i) = j by omega, hgij]
    intro n
    rw [show Fintype.card σ + n * (j - i) = (i + n * (j - i)) + (Fintype.card σ - i) by omega, gadd,
      hper, ← gadd, show i + (Fintype.card σ - i) = Fintype.card σ by omega]
  let f : Fin (Fintype.card σ + 1) → σ := fun i => g i
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h (by omega) hf
  · exact key j i h (by omega) hf.symm

/-- **Written proof of `F22a.tw`, first step**: by well-foundedness, $\mathcal E_W$ has a minimal element, and it has an exclusion ($q$ = `card σ`). -/
theorem exists_excl {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : AutoOn (TopShort.encTop k) R A) (hw : WFPos R) (W : ℕ) :
    ∃ x ∈ EW k W, Excl k (Fintype.card σ) R x := by
  have hkW : 1 ≤ k ^ W := Nat.one_le_pow _ _ (by omega)
  have hne : (EW k W).Nonempty := ⟨2 * k ^ W - 1, by omega, ⟨2, by omega⟩⟩
  obtain ⟨x, hxE, hmin⟩ := hw.has_min (EW k W) hne
  refine ⟨x, hxE, ?_⟩
  intro y hy hlen hdvd hR
  obtain ⟨Y, hY⟩ := hdvd
  have hY1 : 1 ≤ Y := by
    rcases Nat.eq_zero_or_pos Y with h0 | h0
    · rw [h0] at hY; omega
    · exact h0
  -- `y = (y₀ + 1) k^q - 1`
  set q := Fintype.card σ
  have hq1 : 1 ≤ q := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have hyform : y = (Y - 1 + 1) * k ^ q - 1 := by
    rw [Nat.sub_add_cancel hY1, mul_comm]; omega
  have hlen0 : ell k x ≤ ell k (Y - 1) := by
    have : ell k y = q + ell k (Y - 1) := by
      unfold ell; rw [hyform, digits_pump hk, List.length_append, List.length_replicate]
    omega
  -- pumping
  obtain ⟨l, hl1, -, hpump⟩ := evalFrom_replicate_pump A (A.evalFrom A.start (TopShort.encTop k (Y - 1) x))
    (some (k - 1), none)
  have hWl : W ≤ W * l := Nat.le_mul_of_pos_right W hl1
  set yn := (Y - 1 + 1) * k ^ (q + W * l) - 1 with hyn
  have hkq : 1 ≤ k ^ (q + W * l) := Nat.one_le_pow _ _ (by omega)
  have hynpos : 0 < yn := by
    have : 2 ≤ k ^ (q + W * l) := by
      calc 2 ≤ k := hk
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ (q + W * l) := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ≤ (Y - 1 + 1) * k ^ (q + W * l) := by nlinarith
    omega
  have hacc_y : TopShort.encTop k y x ∈ A.accepts := (hA y x hy hxE.1).mpr hR
  have hacc_yn : TopShort.encTop k yn x ∈ A.accepts := by
    rw [hyform, encTop_pump hk hlen0] at hacc_y
    rw [hyn, encTop_pump hk hlen0]
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hacc_y ⊢
    rw [hpump W]; exact hacc_y
  have hRn : R yn x := (hA yn x hynpos hxE.1).mp hacc_yn
  have hynE : yn ∈ EW k W := by
    refine ⟨hynpos, ?_⟩
    have h1 : yn + 1 = (Y - 1 + 1) * k ^ (q + W * l) := by rw [hyn]; omega
    rw [h1]
    exact Dvd.dvd.mul_left (pow_dvd_pow k (by omega)) _
  exact hmin yn hynE ⟨hynpos, hxE.1, hRn⟩

end Collatz.Buchi.R3.F22a
