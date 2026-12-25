/-
Module `U_U10` of R5A.
The point at the start of `r5I_stmt` (in place of Birkhoff in the written proof):
Pliss's lemma (`pliss`) and König's lemma on the tree of residue classes (`koenig_point`). Mathlib has
`exists_seq_forall_proj_of_forall_finite` (`Mathlib/Order/KonigLemma.lean`), but that module is not in the
import closure of this file, so the lemma is shown directly without changing the imports (induction: a "class that extends indefinitely" has a child that also
extends indefinitely, and there are finitely many children; the same argument as König in the written proof). The lemmas of `U_U0` and `U_U1` are used.
-/
import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.F7.Main
import CollatzProof.Buchi.R3.R5A.U_U0
import CollatzProof.Buchi.R3.R5A.U_U1
import CollatzProof.Buchi.R3.R5A.U_U2
import CollatzProof.Buchi.R3.R5A.U_U3
import CollatzProof.Buchi.R3.R5A.U_U4
import CollatzProof.Buchi.R3.R5A.U_U5
import CollatzProof.Buchi.R3.R5A.U_U6
import CollatzProof.Buchi.R3.R5A.U_U7
import CollatzProof.Buchi.R3.R5A.U_U8
import CollatzProof.Buchi.R3.R5A.U_U9

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU10

variable {p K M' : ℕ} (G : P2Map p K M')

/-- Slopes are nonnegative. -/
lemma slope_nonneg (s : Fin (p ^ K * M')) : 0 ≤ G.slope s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- With the sum of slopes $B := \sum_s A_s/d_s$, $\lambda_i(u) \le B^i$. -/
lemma lam_le_pow (u i : ℕ) : G.lam u i ≤ (∑ s : Fin (p ^ K * M'), G.slope s) ^ i := by
  unfold P2Map.lam
  calc ∏ l ∈ Finset.range i, G.slope (G.cls (G.step^[l] u))
        ≤ ∏ _l ∈ Finset.range i, ∑ s : Fin (p ^ K * M'), G.slope s :=
          Finset.prod_le_prod₀ (fun _ _ => slope_nonneg G _)
            (fun _ _ => Finset.single_le_sum (fun s _ => slope_nonneg G s) (Finset.mem_univ _))
    _ = (∑ s : Fin (p ^ K * M'), G.slope s) ^ i := by rw [Finset.prod_const, Finset.card_range]

/-- $\lambda_0 = 1$. -/
lemma lam_zero (u : ℕ) : G.lam u 0 = 1 := by simp [P2Map.lam]

/-- Lower a property of finite depth from depth $i + k$ to $i$. -/
lemma mono_add (P : ℕ → ℕ → Prop) (hmono : ∀ n y, P (n + 1) y → P n y) :
    ∀ i k y, P (i + k) y → P i y := by
  intro i k
  induction k with
  | zero => intro y hy; simpa using hy
  | succ k ih => intro y hy; exact ih y (hmono (i + k) y (by simpa [Nat.add_assoc] using hy))

/-- The class $c$ at level $n$ (modulo $Q^n$) **extends indefinitely**: for every $m \ge n$, the class $c$ has a positive representative satisfying $P\,m$. -/
def Good (Q : ℕ) (P : ℕ → ℕ → Prop) (n c : ℕ) : Prop :=
  ∀ m, n ≤ m → ∃ y, 1 ≤ y ∧ y % Q ^ n = c ∧ P m y

/-- A class that extends indefinitely has a child that extends indefinitely (a class modulo $Q^{n+1}$ that reduces to $c$ modulo $Q^n$; there are at most $Q^{n+1}$ children). -/
lemma good_child (Q : ℕ) (hQ : 0 < Q) (P : ℕ → ℕ → Prop) (hmono : ∀ n y, P (n + 1) y → P n y)
    (n c : ℕ) (hc : Good Q P n c) : ∃ c', c' % Q ^ n = c ∧ Good Q P (n + 1) c' := by
  by_contra hcon
  push Not at hcon
  have hbad : ∀ c', ∃ m, c' % Q ^ n = c →
      n + 1 ≤ m ∧ ∀ y, 1 ≤ y → y % Q ^ (n + 1) = c' → ¬ P m y := by
    intro c'
    by_cases h : c' % Q ^ n = c
    · have h' := hcon c' h
      unfold Good at h'
      push Not at h'
      obtain ⟨m, hm, hm'⟩ := h'
      exact ⟨m, fun _ => ⟨hm, hm'⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mf hmf using hbad
  obtain ⟨y, hy1, hyc, hyP⟩ :=
    hc ((Finset.range (Q ^ (n + 1))).sup mf ⊔ (n + 1)) (le_trans (Nat.le_succ n) le_sup_right)
  have hc'lt : y % Q ^ (n + 1) < Q ^ (n + 1) := Nat.mod_lt _ (pow_pos hQ _)
  have hc'c : y % Q ^ (n + 1) % Q ^ n = c := by
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow Q (Nat.le_succ n))]
    exact hyc
  obtain ⟨-, hm2⟩ := hmf (y % Q ^ (n + 1)) hc'c
  have hle : mf (y % Q ^ (n + 1)) ≤ (Finset.range (Q ^ (n + 1))).sup mf ⊔ (n + 1) :=
    le_trans (Finset.le_sup (f := mf) (Finset.mem_range.mpr hc'lt)) le_sup_left
  exact hm2 y hy1 rfl (mono_add P hmono (mf (y % Q ^ (n + 1)))
    ((Finset.range (Q ^ (n + 1))).sup mf ⊔ (n + 1) - mf (y % Q ^ (n + 1))) y
    (by rwa [Nat.add_sub_cancel' hle]))

end UU10

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U10` The point for `r5I_stmt` (Pliss and König) -/

lemma pliss (r r' : ℚ) (hr' : 1 < r') (hrr : r' < r) (h : ∀ L, r ^ L ≤ G.LamMax L) (n : ℕ) :
    ∃ y, 1 ≤ y ∧ ∀ i ≤ n, r' ^ i ≤ G.lam y i := by
  set B : ℚ := ∑ s : Fin (p ^ K * M'), G.slope s with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun s _ => UU10.slope_nonneg G s
  have hr'pos : 0 < r' := by linarith
  set C : ℚ := max 1 (B / r') with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hBC : B ≤ r' * C := by
    have h' : B / r' ≤ C := le_max_right _ _
    rw [div_le_iff₀ hr'pos, mul_comm] at h'
    exact h'
  have hq : 1 < r / r' := (one_lt_div hr'pos).mpr hrr
  -- an $L$ with $C^n < (r/r')^L$
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (C ^ n) hq
  -- an $x$ with $\lambda_L(x) = \Lambda_L \ge r^L$
  obtain ⟨x, hx1, -, hxL⟩ := (G.lamMax_spec L).2
  have hxr : r ^ L ≤ G.lam x L := hxL ▸ h L
  -- $j_0$: where $\lambda_j(x)/r'^j$ ($j \le L$) is smallest
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image (Finset.range (L + 1))
    (fun j => G.lam x j / r' ^ j) ⟨0, by simp⟩
  have hj0L : j0 ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj0)
  have hf0 : G.lam x j0 / r' ^ j0 ≤ 1 := by
    have h0 := hmin 0 (by simp)
    simp only [UU10.lam_zero G x, pow_zero, div_one] at h0
    exact h0
  have h1 : G.lam x j0 ≤ r' ^ j0 := (div_le_one (pow_pos hr'pos _)).mp hf0
  -- $L - j_0 \ge n$
  have hjn : j0 + n ≤ L := by
    by_contra hcon
    have hlt : L - j0 ≤ n := by omega
    have hsplit : G.lam x L = G.lam x j0 * G.lam (G.step^[j0] x) (L - j0) := by
      have := G.lam_add x j0 (L - j0)
      rwa [Nat.add_sub_cancel' hj0L] at this
    have h2 : G.lam (G.step^[j0] x) (L - j0) ≤ B ^ (L - j0) := UU10.lam_le_pow G _ _
    have h3 : G.lam x L ≤ r' ^ L * C ^ n := by
      calc G.lam x L = G.lam x j0 * G.lam (G.step^[j0] x) (L - j0) := hsplit
        _ ≤ r' ^ j0 * B ^ (L - j0) :=
          mul_le_mul h1 h2 (G.lam_pos _ _).le (pow_nonneg hr'pos.le _)
        _ ≤ r' ^ j0 * (r' * C) ^ (L - j0) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hBC _) (pow_nonneg hr'pos.le _)
        _ = r' ^ L * C ^ (L - j0) := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj0L]
        _ ≤ r' ^ L * C ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC1 hlt) (pow_nonneg hr'pos.le _)
    have h4 : (r / r') ^ L ≤ C ^ n := by
      rw [div_pow, div_le_iff₀ (pow_pos hr'pos _)]
      linarith [mul_comm (C ^ n) (r' ^ L)]
    linarith
  -- $y := g^{j_0}(x)$
  refine ⟨G.step^[j0] x, G.iterate_pos x hx1 j0, fun i hi => ?_⟩
  have hmem : j0 + i ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
  have hle := hmin (j0 + i) hmem
  rw [G.lam_add x j0 i, pow_add] at hle
  have hp0 : 0 < r' ^ j0 := pow_pos hr'pos _
  have hpi : 0 < r' ^ i := pow_pos hr'pos _
  have hc : 0 < G.lam x j0 / r' ^ j0 := div_pos (G.lam_pos _ _) hp0
  have hle' : G.lam x j0 / r' ^ j0 * 1 ≤
      G.lam x j0 / r' ^ j0 * (G.lam (G.step^[j0] x) i / r' ^ i) := by
    rw [mul_one, ← mul_div_mul_comm]
    exact hle
  have h5 := le_of_mul_le_mul_left hle' hc
  exact (one_le_div hpi).mp h5

/- `include G in`: without it, `G` would not occur in the type, so the modulus $(p^KM')^n$ could be 0 and the type would be false
($p = 0, K = 1, M' = 0$, $P\,n\,y :\iff n \le y$). -/
include G in
set_option linter.unusedVariables false in
/-- König (tree of residue classes): if the property at each level is a property of classes modulo $M^n$ and is preserved when the level is lowered, there is a coherent sequence of points.
(The implementation does not use `hcong`: it takes the witnesses of the classes that extend indefinitely at each level directly as the sequence of points. Hence only the
unused-variable warning is switched off for this lemma. The type is kept unchanged.) -/
lemma koenig_point (P : ℕ → ℕ → Prop)
    (hcong : ∀ n y y', 1 ≤ y → 1 ≤ y' → Nat.ModEq ((p ^ K * M') ^ n) y y' → (P n y ↔ P n y'))
    (hmono : ∀ n y, P (n + 1) y → P n y) (hex : ∀ n, ∃ y, 1 ≤ y ∧ P n y) :
    ∃ ys : ℕ → ℕ, (∀ n, 1 ≤ ys n ∧ P n (ys n)) ∧ ∀ n, Nat.ModEq ((p ^ K * M') ^ n) (ys (n + 1)) (ys n) := by
  have hM : 0 < p ^ K * M' := G.M_pos
  -- the root (the class 0 at level 0) extends indefinitely
  have good0 : UU10.Good (p ^ K * M') P 0 0 := by
    intro m _
    obtain ⟨y, hy1, hy⟩ := hex m
    exact ⟨y, hy1, by rw [pow_zero, Nat.mod_one], hy⟩
  -- a class that extends indefinitely has a child that extends indefinitely (choose, and make a sequence)
  choose nxt hnxt1 hnxt2 using UU10.good_child (p ^ K * M') hM P hmono
  let seq : (n : ℕ) → {c : ℕ // UU10.Good (p ^ K * M') P n c} := fun n =>
    Nat.rec (motive := fun n => {c : ℕ // UU10.Good (p ^ K * M') P n c}) ⟨0, good0⟩
      (fun n s => ⟨nxt n s.1 s.2, hnxt2 n s.1 s.2⟩) n
  have hseq : ∀ n, (seq (n + 1)).1 % (p ^ K * M') ^ n = (seq n).1 :=
    fun n => hnxt1 n (seq n).1 (seq n).2
  -- the sequence of points: positive representatives, satisfying $P\,n$, of the classes at level $n$
  have hw : ∀ n, ∃ y, 1 ≤ y ∧ y % (p ^ K * M') ^ n = (seq n).1 ∧ P n y :=
    fun n => (seq n).2 n le_rfl
  choose ys hys1 hysc hysP using hw
  refine ⟨ys, fun n => ⟨hys1 n, hysP n⟩, fun n => ?_⟩
  unfold Nat.ModEq
  rw [hysc n, ← hseq n, ← hysc (n + 1), Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ n))]

end P2Map

end Collatz.Buchi.R3.R5A
