/-
Module `U_U5` of R5A.
(⇒) of `r5C_1_stmt`: if $\Lambda_{L_0} < 1$, then (FG) holds modulo $M^{L_0+1}$
(the real number $r = \Lambda_{L_0}^{1/L_0}$ of the written proof is replaced by the rational $r = 1 - (1 - \Lambda_{L_0})/L_0$ (Bernoulli)).
Uses the lemmas of `U_U0` and `U_U1`.
-/
import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.F7.Main
import CollatzProof.Buchi.R3.R5A.U_U0
import CollatzProof.Buchi.R3.R5A.U_U1
import CollatzProof.Buchi.R3.R5A.U_U2
import CollatzProof.Buchi.R3.R5A.U_U3
import CollatzProof.Buchi.R3.R5A.U_U4

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U5` (⇒) of `r5C_1_stmt` -/

/-- Bernoulli's inequality: $r = 1 - (1 - \Lambda)/L$ satisfies $0 < r < 1$ and $\Lambda \le r^L$. (`G` does not occur in the type, so
`G` is not taken as an argument. The claim is about $\Lambda$ and $L$ only, and is true independently of `G`.) -/
lemma bernoulli_rat (Λ : ℚ) (hΛ0 : 0 < Λ) (hΛ1 : Λ < 1) (L : ℕ) (hL : 1 ≤ L) :
    let r : ℚ := 1 - (1 - Λ) / L
    0 < r ∧ r < 1 ∧ Λ ≤ r ^ L := by
  intro r
  have hLq : (1 : ℚ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℚ) < L := by linarith
  have h1 : 0 < (1 - Λ) / L := div_pos (by linarith) hLpos
  have h2 : (1 - Λ) / L ≤ 1 - Λ := div_le_self (by linarith) hLq
  have hr : r = 1 + -((1 - Λ) / L) := by simp only [r]; ring
  refine ⟨by rw [hr]; linarith, by rw [hr]; linarith, ?_⟩
  have hb := one_add_mul_le_pow (a := -((1 - Λ) / (L : ℚ))) (by linarith) L
  have hm : (L : ℚ) * (-((1 - Λ) / L)) = -(1 - Λ) := by field_simp
  rw [hr]
  linarith [hb, hm]

/-- $H(x) = \max_{0 \le i < L_0}\lambda_i(x)r^{-i}$. -/
def Hfun (L0 : ℕ) (r : ℚ) (x : ℕ) : ℚ :=
  (Finset.range (L0 + 1)).sup' ⟨0, by simp⟩ (fun i => if i < L0 then G.lam x i / r ^ i else 1)

lemma Hfun_congr (L0 : ℕ) (r : ℚ) (x x' : ℕ) (hx : 1 ≤ x) (hx' : 1 ≤ x')
    (hc : Nat.ModEq ((p ^ K * M') ^ L0) x x') : G.Hfun L0 r x = G.Hfun L0 r x' := by
  unfold Hfun
  refine Finset.sup'_congr _ rfl fun i _ => ?_
  split_ifs with hi
  · rw [(G.lam_congr i x x' hx hx' (hc.of_dvd (pow_dvd_pow _ hi.le))).1]
  · rfl

lemma Hfun_ge_one (L0 : ℕ) (r : ℚ) (x : ℕ) : 1 ≤ G.Hfun L0 r x := by
  unfold Hfun
  refine Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.lt_succ_self L0)) ?_
  simp

end P2Map

namespace UU5

variable {p K M' : ℕ} (G : P2Map p K M')

/-- The terms with $i < L_0$ are at most $H$. -/
lemma term_le (L0 : ℕ) (r : ℚ) (x i : ℕ) (hi : i < L0) : G.lam x i / r ^ i ≤ G.Hfun L0 r x := by
  unfold P2Map.Hfun
  refine Finset.le_sup'_of_le _ (Finset.mem_range.mpr (by omega : i < L0 + 1)) ?_
  simp [hi]

/-- Slopes are nonnegative. -/
lemma slope_nonneg (s : Fin (p ^ K * M')) : 0 ≤ G.slope s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- $\lambda_1(x) = A_s/d_s$ ($s = x \bmod M$). -/
lemma lam_one (x : ℕ) : G.lam x 1 = G.slope (G.cls x) := by
  simp [P2Map.lam]

/-- $\lambda_{i+1}(x) = \lambda_1(x)\lambda_i(g(x))$. -/
lemma lam_succ (x i : ℕ) : G.lam x (i + 1) = G.slope (G.cls x) * G.lam (G.step x) i := by
  rw [add_comm, G.lam_add x 1 i, lam_one G x, Function.iterate_one]

/-- For $1 \le j \le L_0$, $\lambda_j(x)r^{-j}$ is at most $H(x)$ (for $j = L_0$, from $\Lambda_{L_0} \le r^{L_0}$). -/
lemma key_le (L0 : ℕ) (r : ℚ) (hr : 0 < r) (hΛ : G.LamMax L0 ≤ r ^ L0) (x : ℕ) (hx : 1 ≤ x)
    (j : ℕ) (hj : j ≤ L0) : G.lam x j / r ^ j ≤ G.Hfun L0 r x := by
  rcases lt_or_eq_of_le hj with h | h
  · exact term_le G L0 r x j h
  · subst h
    have h1 : G.lam x j ≤ r ^ j := le_trans ((G.lamMax_spec j).1 x hx) hΛ
    have h2 : G.lam x j / r ^ j ≤ 1 := (div_le_one (pow_pos hr j)).mpr h1
    exact le_trans h2 (G.Hfun_ge_one j r x)

end UU5

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

lemma Hfun_step (L0 : ℕ) (hL0 : 1 ≤ L0) (r : ℚ) (hr : 0 < r) (hΛ : G.LamMax L0 ≤ r ^ L0)
    (x : ℕ) (hx : 1 ≤ x) : G.Hfun L0 r (G.step x) * G.slope (G.cls x) ≤ r * G.Hfun L0 r x := by
  have hr0 : r ≠ 0 := hr.ne'
  obtain ⟨i, hi, hval⟩ := Finset.exists_mem_eq_sup' (⟨0, by simp⟩ : (Finset.range (L0 + 1)).Nonempty)
    (fun i => if i < L0 then G.lam (G.step x) i / r ^ i else 1)
  have hH : G.Hfun L0 r (G.step x) = (if i < L0 then G.lam (G.step x) i / r ^ i else 1) := hval
  rw [hH]
  split_ifs with hiL
  · -- $i < L_0$: term × slope $= \lambda_{i+1}(x)r^{-i} = r\cdot\lambda_{i+1}(x)r^{-(i+1)}$
    have hk := UU5.key_le G L0 r hr hΛ x hx (i + 1) (by omega)
    calc G.lam (G.step x) i / r ^ i * G.slope (G.cls x) = r * (G.lam x (i + 1) / r ^ (i + 1)) := by
          rw [UU5.lam_succ G x i, pow_succ]; field_simp
      _ ≤ r * G.Hfun L0 r x := mul_le_mul_of_nonneg_left hk hr.le
  · -- the term 1 for $i = L_0$: $1 \cdot \lambda_1(x) = r\cdot\lambda_1(x)r^{-1}$
    have hk := UU5.key_le G L0 r hr hΛ x hx 1 hL0
    calc (1 : ℚ) * G.slope (G.cls x) = r * (G.lam x 1 / r ^ 1) := by
          rw [UU5.lam_one G x, pow_one]; field_simp
      _ ≤ r * G.Hfun L0 r x := mul_le_mul_of_nonneg_left hk hr.le

lemma step_congr_mul (L0 x x' : ℕ) (hx : 1 ≤ x) (hx' : 1 ≤ x')
    (hc : Nat.ModEq ((p ^ K * M') ^ (L0 + 1)) x x') :
    Nat.ModEq ((p ^ K * M') ^ L0) (G.step x) (G.step x') := by
  have hcls : G.cls x' = G.cls x := by
    have h : Nat.ModEq (p ^ K * M') x x' := hc.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero L0))
    exact Fin.ext h.symm
  obtain ⟨e1, -⟩ := G.step_spec x hx
  obtain ⟨e2, -⟩ := G.step_spec x' hx'
  rw [hcls] at e2
  obtain ⟨e, he⟩ := (G.F2 (G.cls x)).2
  have hd1 : 1 ≤ (G.br (G.cls x)).d := (G.F2 (G.cls x)).1
  have hd0 : ((G.br (G.cls x)).d : ℤ) ≠ 0 := by exact_mod_cast (by omega : (G.br (G.cls x)).d ≠ 0)
  have hMZ : (p : ℤ) ^ K * (M' : ℤ) = ((G.br (G.cls x)).d : ℤ) * (e : ℤ) := by exact_mod_cast he
  have key : ((G.br (G.cls x)).d : ℤ) * ((G.step x' : ℤ) - (G.step x : ℤ)) =
      ((G.br (G.cls x)).A : ℤ) * ((x' : ℤ) - (x : ℤ)) := by
    linear_combination e2 - e1
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp hc
  rw [Nat.modEq_iff_dvd]
  refine ⟨((G.br (G.cls x)).A : ℤ) * (e : ℤ) * k, ?_⟩
  apply mul_left_cancel₀ hd0
  push_cast at hk ⊢
  linear_combination key + ((G.br (G.cls x)).A : ℤ) * hk +
    ((G.br (G.cls x)).A : ℤ) * k * ((p : ℤ) ^ K * (M' : ℤ)) ^ L0 * hMZ

lemma FG_of_lamMax_lt_one (L0 : ℕ) (hL0 : 1 ≤ L0) (h : G.LamMax L0 < 1) :
    G.FG ((p ^ K * M') ^ (L0 + 1)) := by
  have hM : 0 < p ^ K * M' := G.M_pos
  have hN : 0 < (p ^ K * M') ^ (L0 + 1) := pow_pos hM _
  obtain ⟨hr0, hr1, hrΛ⟩ := bernoulli_rat (G.LamMax L0) (G.lamMax_pos L0) h L0 hL0
  set r : ℚ := 1 - (1 - G.LamMax L0) / (L0 : ℚ) with hr
  refine ⟨hN, dvd_pow_self _ (Nat.succ_ne_zero L0), ?_⟩
  intro L q hL hq hedge
  set N := (p ^ K * M') ^ (L0 + 1) with hNdef
  -- $a(s) := H(s + N)$ ($H$ at the positive representative of the class $s \bmod N$)
  set a : ℕ → ℚ := fun s => G.Hfun L0 r (s + N) with ha_def
  have ha : ∀ x, 1 ≤ x → G.Hfun L0 r x = a (x % N) := by
    intro x hx
    refine G.Hfun_congr L0 r x (x % N + N) hx (by omega) ?_
    have hmod : Nat.ModEq N x (x % N + N) := by
      unfold Nat.ModEq
      rw [Nat.add_mod_right, Nat.mod_mod]
    exact hmod.of_dvd (pow_dvd_pow _ (Nat.le_succ L0))
  have ha1 : ∀ s, 1 ≤ a s := fun s => G.Hfun_ge_one L0 r (s + N)
  -- the edge inequality $a(t)A_s/d_s \le r\,a(s)$
  have hstep : ∀ i < L, a (q (i + 1)) * G.slope (G.cls (q i)) ≤ r * a (q i) := by
    intro i hi
    obtain ⟨x, hx, hxs, hxt⟩ := hedge i hi
    have hgx : 1 ≤ G.step x := (G.step_spec x hx).2
    have hcls : G.cls x = G.cls (q i) := by
      apply Fin.ext
      change x % (p ^ K * M') = q i % (p ^ K * M')
      rw [← hxs, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (Nat.succ_ne_zero L0))]
    have hs := G.Hfun_step L0 hL0 r hr0 hrΛ x hx
    rw [ha (G.step x) hgx, hxt, ha x hx, hxs, hcls] at hs
    exact hs
  -- multiply along the closed walk
  have hprod : (∏ i ∈ Finset.range L, a (q (i + 1))) * (∏ i ∈ Finset.range L, G.slope (G.cls (q i)))
      ≤ r ^ L * ∏ i ∈ Finset.range L, a (q i) := by
    rw [← Finset.prod_mul_distrib]
    have hrw : r ^ L * ∏ i ∈ Finset.range L, a (q i) = ∏ i ∈ Finset.range L, (r * a (q i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hrw]
    exact Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (by linarith [ha1 (q (i + 1))]) (UU5.slope_nonneg G _))
      (fun i hi => hstep i (Finset.mem_range.mp hi))
  have hcyc : ∏ i ∈ Finset.range L, a (q (i + 1)) = ∏ i ∈ Finset.range L, a (q i) := by
    have h1 := Finset.prod_range_succ (fun i => a (q i)) L
    have h2 := Finset.prod_range_succ' (fun i => a (q i)) L
    rw [hq] at h1
    have h0 : a (q 0) ≠ 0 := by have := ha1 (q 0); positivity
    exact mul_right_cancel₀ h0 (h2.symm.trans h1)
  rw [hcyc] at hprod
  have hP : 0 < ∏ i ∈ Finset.range L, a (q i) :=
    Finset.prod_pos fun i _ => by linarith [ha1 (q i)]
  have hS : ∏ i ∈ Finset.range L, G.slope (G.cls (q i)) ≤ r ^ L := by
    refine le_of_mul_le_mul_left ?_ hP
    linarith [mul_comm (r ^ L) (∏ i ∈ Finset.range L, a (q i))]
  have hrL : r ^ L < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hS' : ∏ i ∈ Finset.range L, G.slope (G.cls (q i)) = (G.fA L q : ℚ) / (G.fD L q : ℚ) := by
    unfold P2Map.slope P2Map.fA P2Map.fD
    rw [Finset.prod_div_distrib]
    push_cast
    rfl
  have hD : 0 < G.fD L q := by
    unfold P2Map.fD
    exact Finset.prod_pos fun i _ => by have := (G.F2 (G.cls (q i))).1; omega
  have hDq : (0 : ℚ) < (G.fD L q : ℚ) := by exact_mod_cast hD
  rw [hS'] at hS
  have hlt : (G.fA L q : ℚ) < (G.fD L q : ℚ) := (div_lt_one hDq).mp (lt_of_le_of_lt hS hrL)
  exact_mod_cast hlt

end P2Map

end Collatz.Buchi.R3.R5A
