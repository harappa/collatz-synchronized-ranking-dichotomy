/-
Module `U_U6` of R5A.
Repetition, neutral loops, nonnegative loops (Lemma 3 and (⇐) of Lemma 4 of the written proof, `r5B_1_stmt` and `r5B_2_stmt`,
and the corresponding part of the argument for `r5I_stmt`).

`repeat_word` uses a finite argument: $\iota := \iota_t(z) = E - D$ ($E, D \ge 0$, one of them 0),
$D' := D'_t(z)$, $A' := A'_t(z)$, the modulus of one round $N_0 := p^{K+D}M'D'$. A positive point congruent to $z$ modulo $N_0$ follows the word $W$ (of length $t$) for one round,
and the difference is multiplied by $\lambda_t(z)$ (Lemma 1′). From a point $y$ whose heads of $n+1$ rounds are all congruent to $z$ modulo $N_0$,
build a point for $j+1$ rounds as $y' := y + mY_{0,j}$ ($Y_{s,r} := p^{K+rD+sE}M'A'^sD'^r$, $j = n+1$): after $s$ rounds the difference is $mY_{s,r}$
($s + r = j$); if $r \ge 1$ then $N_0 \mid Y_{s,r}$; $Y_{j,0} = p^KM'\cdot p^{jE}A'^j$, and $p^{jE}A'^j$ is coprime to $p^DD'$, so $m$ can be chosen.
-/
import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.F7.Main
import CollatzProof.Buchi.R3.R5A.U_U0
import CollatzProof.Buchi.R3.R5A.U_U1
import CollatzProof.Buchi.R3.R5A.U_U2
import CollatzProof.Buchi.R3.R5A.U_U3
import CollatzProof.Buchi.R3.R5A.U_U4
import CollatzProof.Buchi.R3.R5A.U_U5

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU6

/-- A linear congruence: if $\gcd(a, b) = 1$ and $b \ge 1$, there is a natural number $m$ with $ma \equiv e \pmod b$. -/
lemma solve_lin (a b : ℕ) (hab : Nat.Coprime a b) (hb : 0 < b) (e : ℤ) :
    ∃ m : ℕ, (b : ℤ) ∣ e - (m : ℤ) * (a : ℤ) := by
  have hg : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
    have := Nat.gcd_eq_gcd_ab a b
    rw [Nat.Coprime.gcd_eq_one hab] at this
    exact_mod_cast this
  have hb' : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  refine ⟨((e * Nat.gcdA a b) % (b : ℤ)).toNat, ?_⟩
  have h1 : ((((e * Nat.gcdA a b) % (b : ℤ)).toNat : ℕ) : ℤ) = (e * Nat.gcdA a b) % (b : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hb'.ne')
  rw [h1, Int.emod_def]
  exact ⟨e * Nat.gcdB a b + ((e * Nat.gcdA a b) / (b : ℤ)) * a, by linear_combination e * hg⟩

variable {p K M' : ℕ}

lemma M'_pos (G : P2Map p K M') : 0 < M' := by have := G.two_le_M'; omega

lemma dq_pos (G : P2Map p K M') (s : Fin (p ^ K * M')) : 0 < G.dq s :=
  Nat.pos_of_dvd_of_pos (G.dq_dvd s) (M'_pos G)

lemma dqProd_pos (G : P2Map p K M') (u l : ℕ) : 0 < G.dqProd u l :=
  Finset.prod_pos fun _ _ => dq_pos G _

lemma coprime_p_dqProd (G : P2Map p K M') (u l : ℕ) : Nat.Coprime p (G.dqProd u l) :=
  Nat.Coprime.prod_right fun _ _ => Nat.Coprime.coprime_dvd_right (G.dq_dvd _) G.copM'

lemma apProd_pos (G : P2Map p K M') (u l : ℕ) : 0 < G.apProd u l := by
  rcases Nat.eq_zero_or_pos (G.apProd u l) with h | h
  · have hc := G.coprime_apProd_dqProd u l
    rw [h, Nat.coprime_zero_left] at hc
    have := G.prime.two_le
    have := Nat.eq_one_of_mul_eq_one_right hc
    omega
  · exact h

/-- If $l \le t$, then $D'_l \mid D'_t$. -/
lemma dqProd_dvd (G : P2Map p K M') (u l t : ℕ) (h : l ≤ t) : G.dqProd u l ∣ G.dqProd u t :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr h)

/-- Two points following the same sequence of classes have equal levels and slopes. -/
lemma lev_lam_congr (G : P2Map p K M') (u v t : ℕ)
    (h : ∀ i < t, G.cls (G.step^[i] u) = G.cls (G.step^[i] v)) :
    G.lev u t = G.lev v t ∧ G.lam u t = G.lam v t := by
  constructor
  · unfold P2Map.lev
    exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]
  · unfold P2Map.lam
    exact Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

lemma nonneg_lev (G : P2Map p K M') (u t : ℕ) (hnn : ∀ l, 1 ≤ l → l ≤ t → 0 ≤ G.lev u l) :
    ∀ l, l ≤ t → 0 ≤ G.lev u l := by
  intro l hl
  rcases Nat.eq_zero_or_pos l with h0 | h0
  · subst h0; simp [P2Map.lev]
  · exact hnn l h0 hl

lemma hmin_of_nonneg (G : P2Map p K M') (u t : ℕ) (hnn : ∀ l, 1 ≤ l → l ≤ t → 0 ≤ G.lev u l) :
    ∀ l, l ≤ t → min 0 (G.lev u t) ≤ G.lev u l :=
  fun l hl => le_trans (min_le_left _ _) (nonneg_lev G u t hnn l hl)

/-- One round: a positive point $w$ congruent to $z$ modulo $N_0 = p^{K+D}M'D'_t(z)$ follows the sequence of classes of $z$ for $t$ steps (classes up to step $t$), and
$g^t(z) - g^t(w) = \lambda_t(z)(z - w)$. -/
lemma round_follow (G : P2Map p K M') (z t D : ℕ) (hz : 1 ≤ z)
    (hminD : ∀ l, l ≤ t → -(D : ℤ) ≤ G.lev z l) (w : ℕ) (hw : 1 ≤ w)
    (hc : Nat.ModEq (p ^ (K + D) * (M' * G.dqProd z t)) z w) :
    (∀ l < t + 1, G.cls (G.step^[l] w) = G.cls (G.step^[l] z)) ∧
    ((G.step^[t] z : ℕ) : ℚ) - ((G.step^[t] w : ℕ) : ℚ) = G.lam z t * ((z : ℚ) - (w : ℚ)) := by
  have h := G.lemma1p D (M' * G.dqProd z t) (t + 1) z w hz hw
    (fun l hl => mul_dvd_mul_left M' (dqProd_dvd G z l t (by omega)))
    (fun l hl => hminD l (by omega)) hc
  exact ⟨h.1, h.2 t (by omega)⟩

/-- Core of `repeat_word`: there is a positive integer $y$ whose heads of $n+1$ rounds $g^{jt}(y)$ ($j \le n$) are all congruent to $z$ modulo $N_0$. -/
lemma repeat_core (G : P2Map p K M') (z t : ℕ) (hz : 1 ≤ z)
    (hcls : G.cls (G.step^[t] z) = G.cls z) (D E : ℕ)
    (hιDE : G.lev z t = (E : ℤ) - (D : ℤ)) (hDE : E = 0 ∨ D = 0)
    (hminD : ∀ l, l ≤ t → -(D : ℤ) ≤ G.lev z l) (n : ℕ) :
    ∃ y, 1 ≤ y ∧ ∀ j < n + 1,
      Nat.ModEq (p ^ (K + D) * (M' * G.dqProd z t)) z (G.step^[j * t] y) := by
  have hDpos : 0 < G.dqProd z t := dqProd_pos G z t
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  have hppos : 0 < p := G.prime.pos
  have hDq : (G.dqProd z t : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  -- difference of two points
  have R1d : ∀ w w', 1 ≤ w → 1 ≤ w' → Nat.ModEq (p ^ (K + D) * (M' * G.dqProd z t)) z w →
      Nat.ModEq (p ^ (K + D) * (M' * G.dqProd z t)) z w' →
      ((G.step^[t] w' : ℕ) : ℚ) - ((G.step^[t] w : ℕ) : ℚ) = G.lam z t * ((w' : ℚ) - (w : ℚ)) := by
    intro w w' hw hw' hc hc'
    have h1 := (round_follow G z t D hz hminD w hw hc).2
    have h2 := (round_follow G z t D hz hminD w' hw' hc').2
    linear_combination h1 - h2
  have hlam : G.lam z t =
      (p : ℚ) ^ E * (G.apProd z t : ℚ) / ((p : ℚ) ^ D * (G.dqProd z t : ℚ)) := by
    rw [G.lam_decomp z t, hιDE, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
    field_simp
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ → ℕ, ∀ s r,
      Y s r = p ^ (K + r * D + s * E) * M' * G.apProd z t ^ s * G.dqProd z t ^ r :=
    ⟨_, fun _ _ => rfl⟩
  have hYstep : ∀ s r, G.lam z t * (Y s (r + 1) : ℚ) = (Y (s + 1) r : ℚ) := by
    intro s r
    rw [hlam, hY, hY]
    push_cast
    field_simp
    ring
  have hYdvd : ∀ s r, p ^ (K + D) * (M' * G.dqProd z t) ∣ Y s (r + 1) := by
    intro s r
    rw [hY]
    exact ⟨p ^ (r * D + s * E) * G.apProd z t ^ s * G.dqProd z t ^ r, by ring⟩
  have hmodY : ∀ (a m s r : ℕ), Nat.ModEq (p ^ (K + D) * (M' * G.dqProd z t)) a (a + m * Y s (r + 1)) :=
    fun a m s r => (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact Dvd.dvd.mul_left (hYdvd s r) m)
  -- coprimality
  have hcA := G.coprime_apProd_dqProd z t
  have hcAp : Nat.Coprime (G.apProd z t) p :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right p _) hcA
  have hcAD : Nat.Coprime (G.apProd z t) (G.dqProd z t) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ p) hcA
  have hcpD := coprime_p_dqProd G z t
  induction n with
  | zero =>
    refine ⟨z, hz, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simp only [zero_mul, Function.iterate_zero, id_eq]
    exact Nat.ModEq.refl _
  | succ n ih =>
    obtain ⟨y, hy, hI⟩ := ih
    have hpos : ∀ i, 1 ≤ G.step^[i] y := G.iterate_pos y hy
    -- the class of the head $c = g^{(n+1)t}(y)$ is the class of $z$
    have hc_cls : G.cls (G.step^[(n + 1) * t] y) = G.cls z := by
      have h := (round_follow G z t D hz hminD _ (hpos _) (hI n (by omega))).1 t (by omega)
      have e1 : G.step^[(n + 1) * t] y = G.step^[t] (G.step^[n * t] y) := by
        rw [← Function.iterate_add_apply]; congr 1; ring
      rw [e1, h, hcls]
    have hMdvd : ((p ^ K * M' : ℕ) : ℤ) ∣ (z : ℤ) - ((G.step^[(n + 1) * t] y : ℕ) : ℤ) := by
      have := congrArg Fin.val hc_cls
      simp only [P2Map.cls] at this
      exact Nat.modEq_iff_dvd.mp this
    obtain ⟨e, he⟩ := hMdvd
    have hcop : Nat.Coprime (p ^ ((n + 1) * E) * G.apProd z t ^ (n + 1)) (p ^ D * G.dqProd z t) := by
      apply Nat.Coprime.mul_left
      · rcases hDE with h0 | h0
        · rw [h0, mul_zero, pow_zero]; exact Nat.coprime_one_left _
        · rw [h0, pow_zero, one_mul]; exact Nat.Coprime.pow_left _ hcpD
      · exact Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hcAp) hcAD)
    obtain ⟨m, hm⟩ := solve_lin _ _ hcop (Nat.mul_pos (pow_pos hppos D) hDpos) e
    refine ⟨y + m * Y 0 (n + 1), by omega, ?_⟩
    -- after $s$ rounds the difference is $mY_{s,r}$
    have hdiff : ∀ s r, s + r = n + 1 →
        ((G.step^[s * t] (y + m * Y 0 (n + 1)) : ℕ) : ℚ) =
          ((G.step^[s * t] y : ℕ) : ℚ) + (m : ℚ) * (Y s r : ℚ) := by
      intro s
      induction s with
      | zero =>
        intro r hr
        obtain rfl : r = n + 1 := by omega
        simp
      | succ s ihs =>
        intro r hr
        have h1 := ihs (r + 1) (by omega)
        have hw := hI s (by omega)
        have h1' : G.step^[s * t] (y + m * Y 0 (n + 1)) = G.step^[s * t] y + m * Y s (r + 1) := by
          exact_mod_cast h1
        have hw' : Nat.ModEq (p ^ (K + D) * (M' * G.dqProd z t)) z
            (G.step^[s * t] (y + m * Y 0 (n + 1))) := by
          rw [h1']; exact hw.trans (hmodY _ m s r)
        have hd := R1d _ _ (hpos _) (G.iterate_pos _ (by omega) _) hw hw'
        have e1 : ∀ x, G.step^[(s + 1) * t] x = G.step^[t] (G.step^[s * t] x) := by
          intro x; rw [← Function.iterate_add_apply]; congr 1; ring
        rw [e1, e1, ← hYstep]
        linear_combination hd + G.lam z t * h1
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · obtain ⟨r, hr⟩ : ∃ r, j + (r + 1) = n + 1 := ⟨n - j, by omega⟩
      have h1 : G.step^[j * t] (y + m * Y 0 (n + 1)) = G.step^[j * t] y + m * Y j (r + 1) := by
        exact_mod_cast hdiff j (r + 1) hr
      rw [h1]
      exact (hI j hlt).trans (hmodY _ m j r)
    · obtain rfl : j = n + 1 := by omega
      have h1 : G.step^[(n + 1) * t] (y + m * Y 0 (n + 1)) =
          G.step^[(n + 1) * t] y + m * Y (n + 1) 0 := by
        exact_mod_cast hdiff (n + 1) 0 (by omega)
      rw [h1]
      apply Nat.modEq_iff_dvd.mpr
      obtain ⟨q, hq⟩ := hm
      refine ⟨-q, ?_⟩
      rw [hY]
      push_cast at he hq ⊢
      linear_combination (-1 : ℤ) * he - ((p : ℤ) ^ K * (M' : ℤ)) * hq

end UU6

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U6` Repetition, neutral loops, nonnegative loops -/

/-- A word that is minimal at the end can be followed by a positive integer for any number of rounds (the common core of Lemma 4, `r5B_2_stmt`, and the argument for `r5I_stmt`). -/
lemma repeat_word (z t : ℕ) (hz : 1 ≤ z) (ht : 1 ≤ t)
    (hcls : G.cls (G.step^[t] z) = G.cls z)
    (hmin : ∀ l, l ≤ t → min 0 (G.lev z t) ≤ G.lev z l) (k : ℕ) :
    ∃ z', 1 ≤ z' ∧ ∀ j < k, ∀ i < t, G.cls (G.step^[j * t + i] z') = G.cls (G.step^[i] z) := by
  have hminD : ∀ l, l ≤ t → -(((-(G.lev z t)).toNat : ℕ) : ℤ) ≤ G.lev z l :=
    fun l hl => by have := hmin l hl; omega
  obtain ⟨y, hy, hI⟩ := UU6.repeat_core G z t hz hcls (-(G.lev z t)).toNat (G.lev z t).toNat
    (by omega) (by omega) hminD k
  refine ⟨y, hy, fun j hj i hi => ?_⟩
  have h := (UU6.round_follow G z t _ hz hminD _ (G.iterate_pos y hy _) (hI j (by omega))).1 i
    (by omega)
  rw [show j * t + i = i + j * t from Nat.add_comm _ _, Function.iterate_add_apply]
  exact h

/-- Following the same sequence of classes, levels add and slopes multiply round by round. -/
lemma follow_lev_lam (z t z' k : ℕ) (hz : 1 ≤ z) (hz' : 1 ≤ z')
    (hf : ∀ j < k, ∀ i < t, G.cls (G.step^[j * t + i] z') = G.cls (G.step^[i] z)) :
    ∀ j ≤ k, G.lev z' (j * t) = j * G.lev z t ∧ G.lam z' (j * t) = G.lam z t ^ j := by
  intro j hj
  induction j with
  | zero => simp [P2Map.lev, P2Map.lam]
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hcl : ∀ i < t, G.cls (G.step^[i] (G.step^[j * t] z')) = G.cls (G.step^[i] z) := by
      intro i hi
      rw [← Function.iterate_add_apply, show i + j * t = j * t + i from Nat.add_comm _ _]
      exact hf j (by omega) i hi
    obtain ⟨h1, h2⟩ := UU6.lev_lam_congr G _ _ t hcl
    rw [show (j + 1) * t = j * t + t by ring, G.lev_add, G.lam_add, ih1, ih2, h1, h2]
    push_cast
    constructor <;> ring

end P2Map

namespace UU6

variable {p K M' : ℕ}

/-- On a neutral loop, $D'_l = 1$ ($l \le t$). From $\lambda_t = p^{\iota_t}A'/D' = 1$, $\iota_t \ge 0$, $\gcd(A', pD') = 1$,
$\gcd(p, D') = 1$. -/
lemma neutral_dq (G : P2Map p K M') (u t : ℕ) (hl : G.NonnegLoopAt u t) (h1 : G.lam u t = 1) :
    ∀ l, l ≤ t → G.dqProd u l = 1 := by
  obtain ⟨ht, hnn, -⟩ := hl
  have hlev : 0 ≤ G.lev u t := hnn t ht le_rfl
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  obtain ⟨e, he⟩ : ∃ e : ℕ, G.lev u t = (e : ℤ) := ⟨(G.lev u t).toNat, by omega⟩
  have hD := dqProd_pos G u t
  have hDq : (G.dqProd u t : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have heq : p ^ e * G.apProd u t = G.dqProd u t := by
    have h := G.lam_decomp u t
    rw [h1, he, zpow_natCast, eq_div_iff hDq, one_mul] at h
    exact_mod_cast h.symm
  have hc := G.coprime_apProd_dqProd u t
  have hA1 : G.apProd u t = 1 :=
    Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ p) hc)
      ⟨p ^ e, by rw [← heq]; ring⟩
  rw [hA1, mul_one] at heq
  have hcp := coprime_p_dqProd G u t
  have he0 : e = 0 := by
    by_contra hne
    rw [← heq] at hcp
    have h2 := Nat.Coprime.coprime_dvd_right (dvd_pow_self p hne) hcp
    rw [Nat.coprime_self] at h2
    exact G.prime.one_lt.ne' h2
  rw [he0, pow_zero] at heq
  intro l hl
  have := dqProd_dvd G u l t hl
  rw [← heq] at this
  exact Nat.dvd_one.mp this

/-- One round of a neutral loop: a positive point $w$ of the class of $u$ follows the sequence of classes of $u$ for $t$ steps, and the difference is multiplied by $\lambda_l(u)$. -/
lemma neutral_round (G : P2Map p K M') (u t : ℕ) (hu : 1 ≤ u) (hl : G.NonnegLoopAt u t)
    (h1 : G.lam u t = 1) (w : ℕ) (hw : 1 ≤ w) (hc : G.cls w = G.cls u) :
    (∀ l < t + 1, G.cls (G.step^[l] w) = G.cls (G.step^[l] u)) ∧
    (∀ l ≤ t + 1, ((G.step^[l] u : ℕ) : ℚ) - ((G.step^[l] w : ℕ) : ℚ) =
      G.lam u l * ((u : ℚ) - (w : ℚ))) := by
  have hdq := neutral_dq G u t hl h1
  obtain ⟨ht, hnn, -⟩ := hl
  apply G.lemma1p 0 M' (t + 1) u w hu hw
  · intro l hl'; rw [hdq l (by omega), mul_one]
  · intro l hl'
    simp only [Nat.cast_zero, neg_zero]
    exact nonneg_lev G u t hnn l (by omega)
  · have := congrArg Fin.val hc
    simp only [P2Map.cls] at this
    simpa [Nat.ModEq] using this.symm

end UU6

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-- Every point of the class of a neutral loop follows the loop forever, and its orbit increases. -/
lemma neutral_follow (u t : ℕ) (hu : 1 ≤ u) (hl : G.NonnegLoopAt u t) (h1 : G.lam u t = 1)
    (u' : ℕ) (hu' : 1 ≤ u') (hc : G.cls u' = G.cls u) (j : ℕ) :
    G.cls (G.step^[j * t] u') = G.cls u ∧ u' ≤ G.step^[j * t] u' + u := by
  have hcl := hl.2.2
  have key : ∀ w, 1 ≤ w → G.cls w = G.cls u → ∀ j : ℕ, G.cls (G.step^[j * t] w) = G.cls u ∧
      ((G.step^[j * t] w : ℕ) : ℚ) = (w : ℚ) + (j : ℚ) * (((G.step^[t] u : ℕ) : ℚ) - (u : ℚ)) := by
    intro w hw hcw j
    induction j with
    | zero => simp [hcw]
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hpos := G.iterate_pos w hw (j * t)
      obtain ⟨r1, r2⟩ := UU6.neutral_round G u t hu hl h1 _ hpos ih1
      have e1 : G.step^[(j + 1) * t] w = G.step^[t] (G.step^[j * t] w) := by
        rw [← Function.iterate_add_apply]; congr 1; ring
      rw [e1]
      refine ⟨by rw [r1 t (by omega), hcl], ?_⟩
      have h3 := r2 t (by omega)
      push_cast
      linear_combination (-1 : ℚ) * h3 - ((u : ℚ) - ((G.step^[j * t] w : ℕ) : ℚ)) * h1 + ih2
  obtain ⟨k1, k2⟩ := key u' hu' hc j
  obtain ⟨-, k3⟩ := key u hu rfl j
  refine ⟨k1, ?_⟩
  have hpos := G.iterate_pos u hu (j * t)
  have : (u' : ℚ) ≤ ((G.step^[j * t] u' : ℕ) : ℚ) + (u : ℚ) := by
    have hp : (1 : ℚ) ≤ ((G.step^[j * t] u : ℕ) : ℚ) := by exact_mod_cast hpos
    rw [k2]; rw [k3] at hp; linarith
  exact_mod_cast this

lemma not_condR_of_neutral (h : G.NeutralLoop) : ¬ G.CondR := by
  rintro ⟨Φ, F, hΦ⟩
  obtain ⟨u, t, hu, hl, h1⟩ := h
  have ht := hl.1
  have hdq := UU6.neutral_dq G u t hl h1
  have hM := G.M_pos
  obtain ⟨B, hB⟩ : ∃ B, B = F.sup id := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = u + p ^ K * M' * (B + 2 * u + 1) := ⟨_, rfl⟩
  have hu'1 : 1 ≤ u' := by omega
  have hcu' : G.cls u' = G.cls u := by
    apply Fin.ext; simp only [P2Map.cls]; rw [hu', Nat.add_mul_mod_self_left]
  have hbig : u + (B + 2 * u + 1) ≤ u' := by
    have : B + 2 * u + 1 ≤ p ^ K * M' * (B + 2 * u + 1) := Nat.le_mul_of_pos_left _ hM
    omega
  -- the orbit always exceeds $B$
  have hfar : ∀ n, B < G.step^[n] u' := by
    intro n
    obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < t ∧ n = j * t + i :=
      ⟨n / t, n % t, Nat.mod_lt _ (by omega), by rw [Nat.mul_comm]; exact (Nat.div_add_mod n t).symm⟩
    obtain ⟨hcw, hw⟩ := G.neutral_follow u t hu hl h1 u' hu'1 hcu' j
    have hwpos : 1 ≤ G.step^[j * t] u' := G.iterate_pos u' hu'1 _
    obtain ⟨-, r2⟩ := UU6.neutral_round G u t hu hl h1 _ hwpos hcw
    have hr := r2 i (by omega)
    have hlam1 : (1 : ℚ) ≤ G.lam u i := by
      rw [G.lam_decomp, hdq i (by omega)]
      have hlev : 0 ≤ G.lev u i := UU6.nonneg_lev G u t hl.2.1 i (by omega)
      have hA := UU6.apProd_pos G u i
      have h1' : (1 : ℚ) ≤ (p : ℚ) ^ G.lev u i :=
        one_le_zpow₀ (by exact_mod_cast G.prime.one_lt.le) hlev
      have h2' : (1 : ℚ) ≤ (G.apProd u i : ℚ) := by exact_mod_cast hA
      simp only [Nat.cast_one, div_one]
      nlinarith
    have hgi : (1 : ℚ) ≤ ((G.step^[i] u : ℕ) : ℚ) := by exact_mod_cast G.iterate_pos u hu i
    have hw2 : B + 2 * u + 1 ≤ G.step^[j * t] u' := by omega
    have hw2' : ((B : ℚ) + 2 * (u : ℚ) + 1) ≤ ((G.step^[j * t] u' : ℕ) : ℚ) := by exact_mod_cast hw2
    have hprod : (1 : ℚ) * (((G.step^[j * t] u' : ℕ) : ℚ) - (u : ℚ)) ≤
        G.lam u i * (((G.step^[j * t] u' : ℕ) : ℚ) - (u : ℚ)) :=
      mul_le_mul_of_nonneg_right hlam1 (by linarith)
    have : (B : ℚ) < ((G.step^[i] (G.step^[j * t] u') : ℕ) : ℚ) := by linarith
    rw [show j * t + i = i + j * t from Nat.add_comm _ _, Function.iterate_add_apply]
    exact_mod_cast this
  have hnotF : ∀ n, G.step^[n] u' ∉ F := by
    intro n hn
    have h1 := Finset.le_sup (f := id) hn
    have h2 := hfar n
    simp only [id_eq] at h1
    omega
  have hdesc : ∀ n, Φ (G.step^[n] u') + n ≤ Φ u' := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hΦ (G.step^[n] u') (G.iterate_pos u' hu'1 n) (hnotF n)
      rw [Function.iterate_succ_apply']
      omega
  have := hdesc (Φ u' + 1)
  omega

lemma not_treeFinite_of_loop (u t : ℕ) (hu : 1 ≤ u) (h : G.NonnegLoopAt u t) : ¬ G.TreeFinite := by
  rintro ⟨S, hS⟩
  obtain ⟨ht, hnn, hcl⟩ := h
  have hmin := UU6.hmin_of_nonneg G u t hnn
  have hnn0 := UU6.nonneg_lev G u t hnn
  obtain ⟨z', hz', hf⟩ := G.repeat_word u t hu ht hcl hmin (S + 1)
  obtain ⟨s, hs1, hsS, hneg⟩ := hS z' hz'
  have hll := G.follow_lev_lam u t z' (S + 1) hu hz' hf
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < t ∧ s = j * t + i :=
    ⟨s / t, s % t, Nat.mod_lt _ (by omega), by rw [Nat.mul_comm]; exact (Nat.div_add_mod s t).symm⟩
  have hj : j < S + 1 := by
    have : j ≤ j * t := Nat.le_mul_of_pos_right j ht
    omega
  rw [G.lev_add, (hll j (by omega)).1] at hneg
  have hcl' : ∀ i' < i, G.cls (G.step^[i'] (G.step^[j * t] z')) = G.cls (G.step^[i'] u) := by
    intro i' hi'
    rw [← Function.iterate_add_apply, show i' + j * t = j * t + i' from Nat.add_comm _ _]
    exact hf j hj i' (by omega)
  rw [(UU6.lev_lam_congr G _ _ i hcl').1] at hneg
  have h1 : 0 ≤ (j : ℤ) * G.lev u t := mul_nonneg (by positivity) (hnn0 t le_rfl)
  have h2 := hnn0 i hi.le
  linarith

lemma growth_of_expLoop (h : G.ExpLoop) :
    ∃ T, 1 ≤ T ∧ ∃ π : ℚ, 1 < π ∧ ∀ k, π ^ k ≤ G.LamMax (k * T) := by
  obtain ⟨u, t, hu, hl, hgt⟩ := h
  obtain ⟨ht, hnn, hcl⟩ := hl
  refine ⟨t, ht, G.lam u t, hgt, fun k => ?_⟩
  obtain ⟨z', hz', hf⟩ := G.repeat_word u t hu ht hcl (UU6.hmin_of_nonneg G u t hnn) k
  have h1 := (G.follow_lev_lam u t z' k hu hz' hf k le_rfl).2
  rw [← h1]
  exact (G.lamMax_spec (k * t)).1 z' hz'

end P2Map

end Collatz.Buchi.R3.R5A
