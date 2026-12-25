/-
Implementation of module `U_Main` of `R3/Y2U` (theorem `Y2U.y2u`).


Source: in the written proof, first long points, and the constants, the excursion step lemma, and the main body of the proof of theorem `Y2U.y2u`
(with $\mathcal E_D \subseteq \prec$).

Outline:
* `firstLong_*`: facts on first long points (the time is at least 1, $y + 1 \le 2D(x+1)$, $y \prec x$ if $D \ge 3$, extraction by `Nat.find`).
  `firstLong_rel` uses `AutoWF2e.iter_small` ($\{0,1,2\}$ is closed under $T$) and `AutoWF.rel_iter_chain`.
* `rs_orbit_bound`: `goodAut` (module `U_GAut`) and `len_add_of_far`.
* `y2u`: the constants $M$, $K_M$ (`AutoWF2e.orbit_bdd_upto`), $E$, $C^* = 2DE + D + K_M$ (the written proof takes $M$ and $E$ as maxima over the bases that are powers of 2;
  here the maxima are over all `l`, which only enlarges the bound). By well-founded induction, `Exc C* x` for every `x` (the excursion step lemma:
  case A by first long points, the covering hypothesis, and `rs_orbit_bound`; case B by $T^i(x) < D(x+1)$).
  The end is a copy of the end of `autoWF_pow2` (`AutoWF2e.lean`) (`exists_three_pow_gt`, `T_iter_mersenne`).
-/
import CollatzProof.Buchi.R3.Y2U.Statements
import CollatzProof.Buchi.R3.Y2U.U_GAut

set_option autoImplicit false

namespace Collatz.Buchi.R3.Y2U

open Collatz.Buchi

universe u

/-- The time of the first long point is at least 1 (`D ≥ 1`). -/
theorem firstLong_pos {D y x : ℕ} (hD : 1 ≤ D) (h : FirstLong D y x) :
    ∃ j, 1 ≤ j ∧ y = T^[j] x ∧ D * (x + 1) ≤ T^[j] x ∧ ∀ i, i < j → T^[i] x < D * (x + 1) := by
  obtain ⟨j, hy, hlong, hmin⟩ := h
  refine ⟨j, ?_, hy, hlong, hmin⟩
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    rw [Function.iterate_zero_apply] at hlong
    have : 1 * (x + 1) ≤ D * (x + 1) := Nat.mul_le_mul_right _ hD
    omega
  · exact h0

/-- Case A of the proof of theorem `Y2U.y2u`: $y + 1 \le 2D(x+1)$ (from $T(n) \le 2n$; in fact $< \tfrac32 D(x+1)$). -/
theorem firstLong_succ_le {D y x : ℕ} (hD : 1 ≤ D) (h : FirstLong D y x) :
    y + 1 ≤ 2 * D * (x + 1) := by
  obtain ⟨j, hj, hy, -, hmin⟩ := firstLong_pos hD h
  have hprev := hmin (j - 1) (by omega)
  have hstep : T^[j] x = T (T^[j - 1] x) := by
    rw [← Function.iterate_succ_apply' T (j - 1) x]; congr 1; omega
  have hP : 1 ≤ D * (x + 1) := by
    have : 1 * 1 ≤ D * (x + 1) := Nat.mul_le_mul hD (by omega)
    omega
  have h2 : 2 * D * (x + 1) = 2 * (D * (x + 1)) := by ring
  rw [h2, hy, hstep]
  generalize D * (x + 1) = P at hprev hP ⊢
  generalize T^[j - 1] x = n at hprev
  unfold T
  split_ifs <;> omega

/-- $\mathcal E_D \subseteq \prec$ (`D ≥ 3`; transitivity and every-step descent; part (a) of the chain lemma of the accompanying paper). -/
theorem firstLong_rel {D y x : ℕ} (hD : 3 ≤ D) {R : ℕ → ℕ → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    (h : FirstLong D y x) : R y x := by
  obtain ⟨j, hj, hy, hlong, -⟩ := firstLong_pos (by omega) h
  have h3 : 3 ≤ T^[j] x := by
    have : 3 * 1 ≤ D * (x + 1) := Nat.mul_le_mul hD (by omega)
    omega
  have hgt : ∀ i, i < j → 2 < T^[i] x := by
    intro i hi
    by_contra hle
    push Not at hle
    have hsm := AutoWF2e.iter_small (T^[i] x) hle (j - i)
    rw [← Function.iterate_add_apply, show j - i + i = j by omega] at hsm
    omega
  rw [hy]
  exact AutoWF.rel_iter_chain htrans hdesc x j hgt j hj le_rfl

/-- Extraction in case A: if there is a long point at or before `i`, the time of the first long point is `j0 ≤ i`. -/
theorem firstLong_of_exists {D x i : ℕ} (h : ∃ j, j ≤ i ∧ D * (x + 1) ≤ T^[j] x) :
    ∃ j0, j0 ≤ i ∧ FirstLong D (T^[j0] x) x := by
  obtain ⟨j, hji, hj⟩ := h
  have hex : ∃ j, D * (x + 1) ≤ T^[j] x := ⟨j, hj⟩
  refine ⟨Nat.find hex, le_trans (Nat.find_min' hex hj) hji, Nat.find hex, rfl,
    Nat.find_spec hex, fun i hi => ?_⟩
  have := Nat.find_min hex hi
  omega

/-- The bound in case A (cases (A2), (Ao), (Ae) of the paper combined by `goodAut` and the length fact).
A bound independent of `C`. -/
theorem rs_orbit_bound {ι : Type} {τ : ι → Type u} [∀ l, Fintype (τ l)] {k : ι → ℕ}
    (hk : ∀ l, 2 ≤ k l) {RS : ι → ℕ → ℕ → Prop} {N : ∀ l, DFA (ℕ × ℕ) (τ l)}
    (hN : ∀ l, RelRecognizedBy (k l) (RS l) (N l)) {R : ℕ → ℕ → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    (hsub : ∀ l y x, RS l y x → R y x) (D : ℕ) (hD : ∀ l, k l ^ (Fintype.card (τ l) + 2) ≤ D)
    (KM : ℕ) (hKM : ∀ l z, z ≤ k l ^ Fintype.card (τ l) * (k l ^ (Fintype.card (τ l) + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (C x y : ℕ) (hx : ∀ z, R z x → Exc C z) (l : ι) (hyx : RS l y x) (hfar : D * (x + 1) ≤ y) :
    ∀ m, T^[m] y ≤ k l ^ Fintype.card (τ l) * (y + 1) + KM :=
  goodAut (hk l) (N l) htrans hdesc KM (hKM l) C x
    (fun z hz => hsub l z x ((hN l z x).mp hz)) hx y ((hN l y x).mpr hyx)
    (len_add_of_far (hk l) (Fintype.card (τ l)) D x y (hD l) hfar)

/-- **Theorem `Y2U.y2u`**. The statement is `y2u_stmt` in `Statements.lean`. -/
theorem y2u : y2u_stmt.{u} := by
  intro ι _ τ _ k hk RS N hN R htrans hwf hdesc hsub D hD hcov
  classical
  -- constants (`M` and `E` are maxima over all `l`)
  obtain ⟨KM, hKM⟩ := AutoWF2e.orbit_bdd_upto hwf hdesc
    (Finset.univ.sup fun l => k l ^ Fintype.card (τ l) * (k l ^ (Fintype.card (τ l) + 1) + 1))
  have hKM' : ∀ l z, z ≤ k l ^ Fintype.card (τ l) * (k l ^ (Fintype.card (τ l) + 1) + 1) →
      ∀ m, T^[m] z ≤ KM := fun l z hz m =>
    hKM z (le_trans hz (Finset.le_sup
      (f := fun l => k l ^ Fintype.card (τ l) * (k l ^ (Fintype.card (τ l) + 1) + 1))
      (Finset.mem_univ l))) m
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun l => k l ^ Fintype.card (τ l) := ⟨_, rfl⟩
  have hEl : ∀ l, k l ^ Fintype.card (τ l) ≤ E := fun l => by
    rw [hE]; exact Finset.le_sup (f := fun l => k l ^ Fintype.card (τ l)) (Finset.mem_univ l)
  obtain ⟨Cs, hCs⟩ : ∃ Cs, Cs = 2 * D * E + D + KM := ⟨_, rfl⟩
  -- the excursion step lemma and well-founded induction
  have hall : ∀ x, Exc Cs x := by
    intro x
    refine WellFounded.induction hwf (C := fun x => Exc Cs x) x ?_
    intro x ih i
    have hKMx : KM ≤ KM * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
    by_cases hA : ∃ j, j ≤ i ∧ D * (x + 1) ≤ T^[j] x
    · -- case A: the first long point `y = T^[j0] x`
      obtain ⟨j0, hj0i, hfl⟩ := firstLong_of_exists hA
      obtain ⟨l, hl⟩ := hcov _ _ hfl
      have hD1 : 1 ≤ D := by
        have h0 : 0 < k l ^ (Fintype.card (τ l) + 2) := pow_pos (by have := hk l; omega) _
        have := hD l
        omega
      have hfar : D * (x + 1) ≤ T^[j0] x := by
        obtain ⟨j, hj, hlong, hmin⟩ := hfl
        rw [hj]; exact hlong
      have hb := rs_orbit_bound hk hN htrans hdesc hsub D hD KM hKM' Cs x (T^[j0] x) ih l hl
        hfar (i - j0)
      rw [← Function.iterate_add_apply, show i - j0 + j0 = i by omega] at hb
      have hy := firstLong_succ_le hD1 hfl
      have h1 : k l ^ Fintype.card (τ l) * (T^[j0] x + 1) ≤ E * (2 * D * (x + 1)) :=
        Nat.mul_le_mul (hEl l) hy
      have h2 : E * (2 * D * (x + 1)) = (2 * D * E) * (x + 1) := by ring
      have h3 : (2 * D * E) * (x + 1) + KM * (x + 1) ≤ Cs * (x + 1) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      show T^[i] x ≤ Cs * (x + 1)
      omega
    · -- case B: all points at or before `i` are less than `D (x+1)`
      push Not at hA
      have h1 := hA i le_rfl
      have h2 : D * (x + 1) ≤ Cs * (x + 1) := Nat.mul_le_mul_right _ (by omega)
      show T^[i] x ≤ Cs * (x + 1)
      omega
  -- the end: the climb of `2^a - 1` (a copy of the end of `autoWF_pow2`)
  obtain ⟨a, -, hbig⟩ := exists_three_pow_gt Cs
  have h : T^[a] (2 ^ a - 1) ≤ Cs * (2 ^ a - 1 + 1) := hall (2 ^ a - 1) a
  rw [T_iter_mersenne a a le_rfl] at h
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

end Collatz.Buchi.R3.Y2U
