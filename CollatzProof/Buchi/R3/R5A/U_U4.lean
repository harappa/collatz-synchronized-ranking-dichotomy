/-
Module `U_U4` of R5A: `r5C_2_stmt` and (⇐) of `r5C_1_stmt`.
No gaps are left in the proofs. Written proof: `r5C_2_stmt` ($n' = n + tN_L$, $t \to \infty$) and
(⇐) of `r5C_1_stmt`, in the corrected form (estimated on the positive integers). For the potential, F7's `NDMap.potential` (which does not assume $\gcd$) is applied to
the lift `liftND`. Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.R5A.U4`.
-/
import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.F7.Main
import CollatzProof.Buchi.R3.R5A.U_U0
import CollatzProof.Buchi.R3.R5A.U_U1
import CollatzProof.Buchi.R3.R5A.U_U2
import CollatzProof.Buchi.R3.R5A.U_U3

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace U4

variable {p K M' : ℕ} (G : P2Map p K M')

include G in
/-- The modulus $M = p^KM'$ is at least 2. -/
lemma two_le_M : 2 ≤ p ^ K * M' := by
  have h1 : 1 ≤ p ^ K := Nat.one_le_pow _ _ G.prime.pos
  have h2 := G.two_le_M'
  nlinarith

/-- If $M \mid N$, the class $\bmod M$ of $x \bmod N$ is the class $\bmod M$ of $x$. -/
lemma cls_mod (N : ℕ) (hMN : p ^ K * M' ∣ N) (x : ℕ) : G.cls (x % N) = G.cls x := by
  apply Fin.ext
  show x % N % (p ^ K * M') = x % (p ^ K * M')
  exact Nat.mod_mod_of_dvd x hMN

/-- $\prod_{m<l}d'_{u_m} \mid M'^l$. -/
lemma dqProd_dvd (u l : ℕ) : G.dqProd u l ∣ M' ^ l := by
  unfold P2Map.dqProd
  calc ∏ m ∈ Finset.range l, G.dq (G.cls (G.step^[m] u)) ∣ ∏ _m ∈ Finset.range l, M' :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun m _ => G.dq_dvd _)
    _ = M' ^ l := by rw [Finset.prod_const, Finset.card_range]

/-- The level drops by at most $K$ per step: $\iota_l(u) \ge -lK$. -/
lemma lev_ge (u l : ℕ) : -((l * K : ℕ) : ℤ) ≤ G.lev u l := by
  unfold P2Map.lev
  have h : ∑ _m ∈ Finset.range l, (-(K : ℤ)) ≤ ∑ m ∈ Finset.range l, G.iota (G.cls (G.step^[m] u)) :=
    Finset.sum_le_sum (fun m _ => G.iota_ge _)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  push_cast
  linarith

/-- Recurrence for the product of slopes: $\lambda_{L+1}(x) = \lambda_L(x)\,A_s/d_s$ ($s$ is the class of $g^L(x)$). -/
lemma lam_succ (x L : ℕ) : G.lam x (L + 1) = G.lam x L * G.slope (G.cls (G.step^[L] x)) :=
  Finset.prod_range_succ _ _

end U4

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U4` `r5C_2_stmt` and (⇐) of `r5C_1_stmt` -/

lemma iterate_shift (n L t : ℕ) (hn : 1 ≤ n) :
    ((G.step^[L] (n + t * (p ^ K * M') ^ L) : ℕ) : ℚ) =
      ((G.step^[L] n : ℕ) : ℚ) + G.lam n L * (t : ℚ) * (((p ^ K * M') ^ L : ℕ) : ℚ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [P2Map.lam]
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hmod : p ^ (K + L' * K) * M' ^ (L' + 1) = (p ^ K * M') ^ (L' + 1) := by
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  have hc : Nat.ModEq (p ^ (K + L' * K) * M' ^ (L' + 1)) n (n + t * (p ^ K * M') ^ (L' + 1)) := by
    rw [hmod]
    exact (Nat.add_mul_mod_self_right n t _).symm
  have hQ : ∀ l < L' + 1, M' * G.dqProd n l ∣ M' ^ (L' + 1) := by
    intro l hl
    calc M' * G.dqProd n l ∣ M' * M' ^ l := Nat.mul_dvd_mul_left _ (U4.dqProd_dvd G n l)
      _ = M' ^ (l + 1) := by ring
      _ ∣ M' ^ (L' + 1) := pow_dvd_pow _ hl
  have hNp : ∀ l < L' + 1, -((L' * K : ℕ) : ℤ) ≤ G.lev n l := by
    intro l hl
    have h1 := U4.lev_ge G n l
    have h2 : l * K ≤ L' * K := Nat.mul_le_mul_right _ (by omega)
    have h3 : ((l * K : ℕ) : ℤ) ≤ ((L' * K : ℕ) : ℤ) := by exact_mod_cast h2
    linarith
  have hn' : 1 ≤ n + t * (p ^ K * M') ^ (L' + 1) := by omega
  obtain ⟨-, hdiff⟩ := G.lemma1p (L' * K) (M' ^ (L' + 1)) (L' + 1) n _ hn hn' hQ hNp hc
  have h := hdiff (L' + 1) le_rfl
  rw [Nat.cast_add, Nat.cast_mul] at h
  linear_combination -h

lemma lamMax_le_of_bound (C : ℕ) (h : ∀ n j, 1 ≤ n → G.step^[j] n ≤ C * n + C) (L : ℕ) :
    G.LamMax L ≤ C := by
  obtain ⟨-, x, hx1, -, hxeq⟩ := G.lamMax_spec L
  rw [← hxeq]
  by_contra hlt'
  have hlt : (C : ℚ) < G.lam x L := not_le.mp hlt'
  have hX1 : (1 : ℚ) ≤ (((p ^ K * M') ^ L : ℕ) : ℚ) := by
    have : 1 ≤ (p ^ K * M') ^ L := Nat.one_le_pow _ _ (by have := U4.two_le_M G; omega)
    exact_mod_cast this
  have hpos : (0 : ℚ) < G.lam x L - C := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt (((C : ℚ) * x + C) / (G.lam x L - C))
  have h1 := G.iterate_shift x L t hx1
  have h2 := h (x + t * (p ^ K * M') ^ L) L (by omega)
  have h2' : ((G.step^[L] (x + t * (p ^ K * M') ^ L) : ℕ) : ℚ) ≤
      (C : ℚ) * ((x : ℚ) + (t : ℚ) * (((p ^ K * M') ^ L : ℕ) : ℚ)) + C := by
    have : ((G.step^[L] (x + t * (p ^ K * M') ^ L) : ℕ) : ℚ) ≤
        (((C * (x + t * (p ^ K * M') ^ L) + C) : ℕ) : ℚ) := by exact_mod_cast h2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul] at this
    exact this
  rw [h1] at h2'
  have h3 : ((C : ℚ) * x + C) < t * (G.lam x L - C) := by
    rw [div_lt_iff₀ hpos] at ht
    linarith
  have h4 : (0 : ℚ) ≤ ((G.step^[L] x : ℕ) : ℚ) := Nat.cast_nonneg _
  have h5 : (0 : ℚ) ≤ (G.lam x L - C) * (t : ℚ) * ((((p ^ K * M') ^ L : ℕ) : ℚ) - 1) :=
    mul_nonneg (mul_nonneg hpos.le (Nat.cast_nonneg t)) (by linarith)
  generalize (((p ^ K * M') ^ L : ℕ) : ℚ) = X at h2' hX1 h5
  generalize ((G.step^[L] x : ℕ) : ℚ) = S at h2' h4
  generalize G.lam x L = lam at h2' h3 h5 hpos
  nlinarith

/-- The potential for (FG) (F7's `NDMap.potential` applied to the lift). -/
lemma potential_fine (N : ℕ) (h : G.FG N) :
    ∃ hN : ℕ → ℕ, (∀ s, s < N → 1 ≤ hN s) ∧
      ∀ s t, G.FineEdge N s t → (G.br (G.cls s)).A * hN t < (G.br (G.cls s)).d * hN s := by
  have hN0 : 0 < N ∧ p ^ K * M' ∣ N := ⟨h.1, h.2.1⟩
  obtain ⟨hE, hNe⟩ := (G.FG_iff N hN0).mp h
  obtain ⟨w, hw1, hw⟩ := (G.liftND N hN0).potential hE hNe
  refine ⟨fun r => if hr : r < N then w ⟨r, hr⟩ else 1, ?_, ?_⟩
  · intro s hs
    show 1 ≤ (if hr : s < N then w ⟨s, hr⟩ else 1)
    rw [dite_eq_left hs]
    exact hw1 _
  · intro s t hst
    obtain ⟨x, hx, hxs, hxt⟩ := hst
    have hs : s < N := by rw [← hxs]; exact Nat.mod_lt _ hN0.1
    have ht : t < N := by rw [← hxt]; exact Nat.mod_lt _ hN0.1
    have hE' := (G.fineEdge_iff N hN0 ⟨s, hs⟩ ⟨t, ht⟩).mp ⟨x, hx, hxs, hxt⟩
    have hlt := hw _ _ _ hE'
    show (G.br (G.cls s)).A * (if hr : t < N then w ⟨t, hr⟩ else 1) <
      (G.br (G.cls s)).d * (if hr : s < N then w ⟨s, hr⟩ else 1)
    rw [dite_eq_left hs, dite_eq_left ht]
    exact hlt

lemma gam_lt_one_of_FG (N : ℕ) (h : G.FG N) : G.gam < 1 := by
  have hN0 : 0 < N := h.1
  have hMN : p ^ K * M' ∣ N := h.2.1
  obtain ⟨w, hw1, hw⟩ := G.potential_fine N h
  set H : ℕ := (Finset.range N).sup w with hH
  have hwH : ∀ s, s < N → w s ≤ H := fun s hs => Finset.le_sup (f := w) (Finset.mem_range.mpr hs)
  have hH1 : 1 ≤ H := le_trans (hw1 0 hN0) (hwH 0 hN0)
  have hNH : (1 : ℚ) ≤ (N : ℚ) * (H : ℚ) := by
    have : 1 ≤ N * H := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact_mod_cast this
  set ρ : ℚ := 1 - 1 / ((N : ℚ) * H) with hρ
  have hinv0 : 0 < 1 / ((N : ℚ) * H) := by positivity
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, sub_nonneg, div_le_one (by linarith)]
    exact hNH
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  -- estimate of one step: $\frac{A_s}{d_s} w(t) \le \rho\, w(s)$
  have hstep : ∀ y, 1 ≤ y →
      G.slope (G.cls y) * (w (G.step y % N) : ℚ) ≤ ρ * (w (y % N) : ℚ) := by
    intro y hy
    have hfe : G.FineEdge N (y % N) (G.step y % N) := ⟨y, hy, rfl, rfl⟩
    have h1 := hw _ _ hfe
    rw [U4.cls_mod G N hMN] at h1
    have hd1 : 1 ≤ (G.br (G.cls y)).d := (G.F2 _).1
    have hdN : (G.br (G.cls y)).d ≤ N := Nat.le_of_dvd hN0 (dvd_trans (G.F2 _).2 hMN)
    have hws : w (y % N) ≤ H := hwH _ (Nat.mod_lt _ hN0)
    have hprod : w (y % N) * (G.br (G.cls y)).d ≤ N * H := by
      calc w (y % N) * (G.br (G.cls y)).d ≤ H * N := Nat.mul_le_mul hws hdN
        _ = N * H := by ring
    unfold P2Map.slope
    generalize (G.br (G.cls y)).A = A at h1
    generalize (G.br (G.cls y)).d = d at h1 hd1 hdN hprod
    generalize w (G.step y % N) = wt at h1
    generalize w (y % N) = ws at h1 hws hprod
    have h1' : (A : ℚ) * wt + 1 ≤ (d : ℚ) * ws := by exact_mod_cast h1
    have hprod' : (ws : ℚ) * d ≤ (N : ℚ) * H := by exact_mod_cast hprod
    have hdq : (0 : ℚ) < d := by exact_mod_cast hd1
    rw [div_mul_eq_mul_div, div_le_iff₀ hdq]
    have hq : (ws : ℚ) * d / ((N : ℚ) * H) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hprod'
    have e : ρ * (ws : ℚ) * d = (ws : ℚ) * d - (ws : ℚ) * d / ((N : ℚ) * H) := by
      rw [hρ]; ring
    rw [e]
    have : (d : ℚ) * ws = (ws : ℚ) * d := by ring
    linarith
  -- multiply along the orbit
  have hiter : ∀ x, 1 ≤ x → ∀ L,
      G.lam x L * (w (G.step^[L] x % N) : ℚ) ≤ ρ ^ L * (w (x % N) : ℚ) := by
    intro x hx L
    induction L with
    | zero => simp [P2Map.lam]
    | succ L ih =>
      rw [U4.lam_succ G x L, Function.iterate_succ_apply']
      have hs := hstep _ (G.iterate_pos x hx L)
      have hl := G.lam_pos x L
      calc G.lam x L * G.slope (G.cls (G.step^[L] x)) * (w (G.step (G.step^[L] x) % N) : ℚ)
          = G.lam x L * (G.slope (G.cls (G.step^[L] x)) * (w (G.step (G.step^[L] x) % N) : ℚ)) := by
            ring
        _ ≤ G.lam x L * (ρ * (w (G.step^[L] x % N) : ℚ)) := mul_le_mul_of_nonneg_left hs hl.le
        _ = ρ * (G.lam x L * (w (G.step^[L] x % N) : ℚ)) := by ring
        _ ≤ ρ * (ρ ^ L * (w (x % N) : ℚ)) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (L + 1) * (w (x % N) : ℚ) := by ring
  have hbound : ∀ x, 1 ≤ x → ∀ L, G.lam x L ≤ ρ ^ L * (H : ℚ) := by
    intro x hx L
    have h1 := hiter x hx L
    have hl := G.lam_pos x L
    have hw1' : (1 : ℚ) ≤ (w (G.step^[L] x % N) : ℚ) := by exact_mod_cast hw1 _ (Nat.mod_lt _ hN0)
    have hwH' : (w (x % N) : ℚ) ≤ (H : ℚ) := by exact_mod_cast hwH _ (Nat.mod_lt _ hN0)
    have hρL : 0 ≤ ρ ^ L := pow_nonneg hρ0 L
    calc G.lam x L ≤ G.lam x L * (w (G.step^[L] x % N) : ℚ) := le_mul_of_one_le_right hl.le hw1'
      _ ≤ ρ ^ L * (w (x % N) : ℚ) := h1
      _ ≤ ρ ^ L * (H : ℚ) := mul_le_mul_of_nonneg_left hwH' hρL
  have hHq : (0 : ℚ) < 1 / (H : ℚ) := by
    have : (0 : ℚ) < H := by exact_mod_cast hH1
    positivity
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hHq hρ1
  apply (G.gam_lt_one_iff).mpr
  refine ⟨L + 1, by omega, ?_⟩
  obtain ⟨-, x, hx, -, hxeq⟩ := G.lamMax_spec (L + 1)
  rw [← hxeq]
  have hHpos : (0 : ℚ) < H := by exact_mod_cast hH1
  calc G.lam x (L + 1) ≤ ρ ^ (L + 1) * (H : ℚ) := hbound x hx (L + 1)
    _ ≤ ρ ^ L * (H : ℚ) := by
        apply mul_le_mul_of_nonneg_right _ hHpos.le
        exact pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
    _ < 1 := by
        rw [lt_div_iff₀ hHpos] at hL
        linarith

end P2Map

end Collatz.Buchi.R3.R5A
