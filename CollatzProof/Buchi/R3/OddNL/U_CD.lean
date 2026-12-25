/-
Implementation of module `U_CD` (stages 3 and 4 of the proof of `OddNL.coverL`, counting digit transitions). The declarations are
proved without leaving placeholder proofs. The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.OddNL.CD`.

- `frac_of_tr`: for two digits $a = \lfloor Uy/q\rfloor$ and $b = \lfloor U(Uy \bmod q)/q\rfloor$,
  $U^2y = q(Ua + b) + s$ ($0 \le s < q$). If the transition is counted, $1 \le Ua + b \le U^2 - 2$.
- `abs_cos_le_rho`: $\theta = \pi y/q \in [\pi/U^2, \pi - \pi/U^2]$ and the monotonicity of $\cos$.
- `cosF_le_rho_pow`: with $y_i := hU^i \bmod q$, the $(i+1)$-th digit from the top of $D = \lfloor U^{n_0}h/q\rfloor$ is
  $\lfloor Uy_i/q\rfloor$. If the transition $(i+1, i+2)$ is counted, the $i$-th factor is at most $\rho$. Induction peeling off the lowest digit.
- `acnt_pos`: if $A = 0$, all digits are equal and are $0$ or $U - 1$ ($D = 0$ or $D = U^n - 1$).
- `acnt_sum_le`: induction $H_{n+1} \le (1 + Uz)H_n + U\cdot Uz$, $H_1 = 0$ (there are at most $U$ prefixes with $A = 0$).
- `blockPow_le`: $h \mapsto \lfloor U^{n_0}h/q\rfloor$ is injective ($U^{n_0} > q$), with image in $[1, U^{n_0} - 2]$.
-/
import CollatzProof.Buchi.R3.OddNL.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.OddNL

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

namespace CD

/-! ### Values of transitions -/

lemma trU_cases (U a b : ℕ) : trU U a b = 0 ∨ trU U a b = 1 := by
  unfold trU
  split_ifs <;> simp

lemma trU_eq_zero {U a b : ℕ} (h : trU U a b = 0) : a = b ∧ (a = 0 ∨ a = U - 1) := by
  unfold trU at h
  split_ifs at h with hc
  exact hc

lemma trU_le_one (U a b : ℕ) : trU U a b ≤ 1 := by
  rcases trU_cases U a b with h | h <;> omega

/-- For two digits $a, b < U$, if the transition is counted, then $1 \le Ua + b$ and $Ua + b + 2 \le U^2$. -/
lemma digit_pair_bounds {U a b : ℕ} (hU : 2 ≤ U) (ha : a < U) (hb : b < U)
    (htr : trU U a b = 1) : 1 ≤ U * a + b ∧ U * a + b + 2 ≤ U ^ 2 := by
  have hne : ¬ (a = b ∧ (a = 0 ∨ a = U - 1)) := by
    intro hc
    unfold trU at htr
    split_ifs at htr
  have hUU : U ^ 2 = U * U := by ring
  have h1 : U * (a + 1) ≤ U * U := Nat.mul_le_mul_left U (by omega)
  rw [mul_add, mul_one] at h1
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · subst ha0
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      · exact absurd ⟨hb0.symm, Or.inl rfl⟩ hne
      · omega
    · have : U ≤ U * a := Nat.le_mul_of_pos_right U ha0
      omega
  · rw [hUU]
    rcases Nat.lt_or_ge (a + 2) (U + 1) with ha2 | ha2
    · have h2 : U * (a + 2) ≤ U * U := Nat.mul_le_mul_left U (by omega)
      rw [mul_add] at h2
      omega
    · have haU : a = U - 1 := by omega
      have hbU : b ≠ U - 1 := fun hb' => hne ⟨by omega, Or.inr haU⟩
      omega

/-! ### Estimates of cosines -/

lemma rhoU_nonneg' {U : ℕ} (hU : 2 ≤ U) : 0 ≤ rhoU U := by
  unfold rhoU
  apply Real.cos_nonneg_of_mem_Icc
  have hU2 : (4 : ℝ) ≤ (U : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ U := by exact_mod_cast hU
    nlinarith
  have hpos : (0 : ℝ) < (U : ℝ) ^ 2 := by linarith
  constructor
  · have : 0 ≤ Real.pi / (U : ℝ) ^ 2 := div_nonneg Real.pi_pos.le hpos.le
    linarith [Real.pi_pos]
  · rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]

/-! ### Digit arithmetic -/

/-- $\lfloor UX/q\rfloor \bmod U = \lfloor U(X \bmod q)/q\rfloor$ ($q > 0$, $U > 0$). -/
lemma digit_eq {U q : ℕ} (hU : 0 < U) (hq : 0 < q) (X : ℕ) :
    U * X / q % U = U * (X % q) / q := by
  have hX : U * X = q * (U * (X / q)) + U * (X % q) := by
    conv_lhs => rw [← Nat.div_add_mod X q]
    ring
  rw [hX, Nat.mul_add_div hq, Nat.mul_add_mod]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul hq]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt X hq) hU

/-- $\lfloor U^{n+2}h/q\rfloor / U = \lfloor U^{n+1}h/q\rfloor$. -/
lemma div_U_eq {U q : ℕ} (hU : 0 < U) (Y : ℕ) : U * Y / q / U = Y / q := by
  rw [Nat.div_div_eq_div_mul, mul_comm q U, Nat.mul_div_mul_left Y q hU]

/-! ### First and second parts of stage 3: $F \le \rho^A$ -/

lemma cosF_nonneg (U q n h : ℕ) : 0 ≤ cosF U q n h :=
  Finset.prod_nonneg fun _ _ => abs_nonneg _

lemma cosF_succ (U q n h : ℕ) :
    cosF U q (n + 1) h = cosF U q n h * |Real.cos (Real.pi * h * (U : ℝ) ^ n / q)| := by
  unfold cosF
  rw [Finset.prod_range_succ]

lemma cosF_succ_le (U q n h : ℕ) : cosF U q (n + 1) h ≤ cosF U q n h := by
  rw [cosF_succ]
  calc cosF U q n h * |Real.cos (Real.pi * h * (U : ℝ) ^ n / q)| ≤ cosF U q n h * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (cosF_nonneg _ _ _ _)
    _ = cosF U q n h := mul_one _

end CD

/-! ## Module `U_CD` (counting digit transitions, stages 3 and 4 of the proof of `OddNL.coverL`) -/

/-- First part of stage 3: for a counted transition, the fractional part $\varphi = y/q$ lies in $[1/U^2, 1 - 1/U^2]$.
$\xi_i = \lfloor Uy/q\rfloor$, $\xi_{i+1} = \lfloor U(Uy \bmod q)/q\rfloor$. -/
lemma frac_of_tr {U q y : ℕ} (hU : 2 ≤ U) (hq : 0 < q) (hy : y < q)
    (htr : trU U (U * y / q) (U * (U * y % q) / q) = 1) :
    q ≤ U ^ 2 * y ∧ U ^ 2 * y ≤ (U ^ 2 - 1) * q := by
  set a := U * y / q with ha_def
  set t := U * y % q with ht_def
  set b := U * t / q with hb_def
  set s := U * t % q with hs_def
  have hUy : q * a + t = U * y := Nat.div_add_mod (U * y) q
  have hUt : q * b + s = U * t := Nat.div_add_mod (U * t) q
  have htq : t < q := Nat.mod_lt _ hq
  have hsq : s < q := Nat.mod_lt _ hq
  have haU : a < U := by
    rw [ha_def, Nat.div_lt_iff_lt_mul hq]
    exact Nat.mul_lt_mul_of_pos_left hy (by omega)
  have hbU : b < U := by
    rw [hb_def, Nat.div_lt_iff_lt_mul hq]
    exact Nat.mul_lt_mul_of_pos_left htq (by omega)
  obtain ⟨hN1, hN2⟩ := CD.digit_pair_bounds hU haU hbU htr
  set N := U * a + b with hN_def
  have hkey : U ^ 2 * y = q * N + s := by
    have : U ^ 2 * y = U * (U * y) := by ring
    rw [this, ← hUy, mul_add, ← hUt, hN_def]
    ring
  have hqN : q ≤ q * N := Nat.le_mul_of_pos_right q hN1
  have hqN1 : q * (N + 1) ≤ q * (U ^ 2 - 1) := Nat.mul_le_mul_left q (by omega)
  rw [mul_add, mul_one] at hqN1
  rw [hkey, mul_comm (U ^ 2 - 1) q]
  constructor <;> omega

/-- If the fractional part lies in $[1/U^2, 1 - 1/U^2]$, then $\lvert\cos(\pi x/q)\rvert \le \rho$. -/
lemma abs_cos_le_rho {U q x : ℕ} (hU : 2 ≤ U) (hq : 0 < q)
    (h1 : q ≤ U ^ 2 * (x % q)) (h2 : U ^ 2 * (x % q) ≤ (U ^ 2 - 1) * q) :
    |Real.cos (Real.pi * x / q)| ≤ rhoU U := by
  set y := x % q with hy_def
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hU1 : 1 ≤ U ^ 2 := Nat.one_le_pow _ _ (by omega)
  set u : ℝ := (U : ℝ) ^ 2 with hu_def
  have hu : (0 : ℝ) < u := by
    rw [hu_def]
    have : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
    positivity
  have h1R : (q : ℝ) ≤ u * y := by
    rw [hu_def]
    exact_mod_cast h1
  have h2R : u * y ≤ (u - 1) * q := by
    have : ((U ^ 2 - 1 : ℕ) : ℝ) = u - 1 := by
      rw [Nat.cast_sub hU1, hu_def]
      push_cast
      ring
    rw [← this, hu_def]
    exact_mod_cast h2
  -- periodicity: $\pi x/q = \pi y/q + \lfloor x/q\rfloor\pi$
  have hx : Real.pi * (x : ℝ) / q = Real.pi * y / q + ((x / q : ℕ) : ℝ) * Real.pi := by
    have : (x : ℝ) = (y : ℝ) + (q : ℝ) * ((x / q : ℕ) : ℝ) := by
      have := Nat.mod_add_div x q
      rw [hy_def]
      exact_mod_cast this.symm
    rw [this]
    field_simp
  rw [hx, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  set θ := Real.pi * y / q with hθ_def
  have hc0 : 0 ≤ Real.pi / u := div_nonneg Real.pi_pos.le hu.le
  have hlo : Real.pi / u ≤ θ := by
    have key : θ - Real.pi / u = Real.pi * (u * y - q) / (u * q) := by
      rw [hθ_def]
      field_simp
    have : 0 ≤ Real.pi * (u * y - q) / (u * q) :=
      div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by positivity)
    linarith
  have hhi : θ ≤ Real.pi - Real.pi / u := by
    have key : Real.pi - Real.pi / u - θ = Real.pi * ((u - 1) * q - u * y) / (u * q) := by
      rw [hθ_def]
      field_simp
    have : 0 ≤ Real.pi * ((u - 1) * q - u * y) / (u * q) :=
      div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by positivity)
    linarith
  unfold rhoU
  rw [← hu_def]
  rw [abs_le]
  constructor
  · have hc : Real.cos (Real.pi - θ) ≤ Real.cos (Real.pi / u) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hc0 (by linarith) (by linarith)
    rw [Real.cos_pi_sub] at hc
    linarith
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hc0 (by linarith) hlo

namespace CD

/-- The inductive form: $\prod_{i<n}\lvert\cos(\pi hU^i/q)\rvert \le \rho^{A_{n+1}(\lfloor U^{n+1}h/q\rfloor)}$. -/
lemma cosF_le_rho_pow_aux {U q : ℕ} (hU : 2 ≤ U) (hq : 0 < q) (h : ℕ) :
    ∀ n, cosF U q n h ≤ rhoU U ^ Acnt U (n + 1) (U ^ (n + 1) * h / q) := by
  have hU0 : 0 < U := by omega
  have hρ := rhoU_nonneg' hU
  intro n
  induction n with
  | zero => simp [cosF, Acnt]
  | succ n ih =>
    set X := U ^ n * h with hX_def
    have e1 : U ^ (n + 1) * h = U * X := by rw [hX_def]; ring
    have e2 : U ^ (n + 1 + 1) * h = U * (U * X) := by rw [hX_def]; ring
    have hA : Acnt U (n + 1 + 1) (U ^ (n + 1 + 1) * h / q)
        = Acnt U (n + 1) (U ^ (n + 1) * h / q)
          + trU U (U * (X % q) / q) (U * (U * (X % q) % q) / q) := by
      rw [show Acnt U (n + 1 + 1) (U ^ (n + 1 + 1) * h / q)
          = Acnt U (n + 1) (U ^ (n + 1 + 1) * h / q / U)
            + trU U (U ^ (n + 1 + 1) * h / q / U % U) (U ^ (n + 1 + 1) * h / q % U) from rfl]
      rw [e2, div_U_eq hU0, e1, digit_eq hU0 hq, digit_eq hU0 hq, Nat.mul_mod_mod]
    rw [hA, pow_add, cosF_succ]
    have hfac : |Real.cos (Real.pi * h * (U : ℝ) ^ n / q)|
        ≤ rhoU U ^ trU U (U * (X % q) / q) (U * (U * (X % q) % q) / q) := by
      rcases trU_cases U (U * (X % q) / q) (U * (U * (X % q) % q) / q) with h0 | h1
      · rw [h0, pow_zero]
        exact Real.abs_cos_le_one _
      · rw [h1, pow_one]
        obtain ⟨hb1, hb2⟩ := frac_of_tr hU hq (Nat.mod_lt X hq) h1
        have := abs_cos_le_rho (x := X) hU hq hb1 hb2
        have hcast : Real.pi * (h : ℝ) * (U : ℝ) ^ n / q = Real.pi * (X : ℝ) / q := by
          rw [hX_def]
          push_cast
          ring
        rw [hcast]
        exact this
    exact mul_le_mul ih hfac (abs_nonneg _) (pow_nonneg hρ _)

end CD

/-- First conclusion of stage 3: $F(h/q) \le \rho^{A}$ ($A$ is the number of transitions of $D = \lfloor U^{n_0}h/q\rfloor$). -/
lemma cosF_le_rho_pow {U q n0 h : ℕ} (hU : 2 ≤ U) (hq : 0 < q) :
    cosF U q n0 h ≤ rhoU U ^ Acnt U n0 (U ^ n0 * h / q) := by
  cases n0 with
  | zero => simp [cosF, Acnt]
  | succ n => exact (CD.cosF_succ_le U q n h).trans (CD.cosF_le_rho_pow_aux hU hq h n)

namespace CD

/-! ### Second part of stage 3: the lists with $A = 0$ -/

/-- The form $(U(P-1) + (U-1)) \bmod U = U - 1$: if $X + 1 = UP$ ($P \ge 1$), then $X \bmod U = U - 1$. -/
lemma mod_of_succ_eq_mul {U X P : ℕ} (hU : 1 ≤ U) (hP : 1 ≤ P) (h : X + 1 = U * P) :
    X % U = U - 1 := by
  have hX : X = U * (P - 1) + (U - 1) := by
    have : U * P = U * (P - 1) + U := by
      conv_lhs => rw [show P = P - 1 + 1 by omega]
      ring
    omega
  rw [hX, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-- If $A_{n+2}(D) = 0$ and $D < U^{n+2}$, then $D = 0$ or $D + 1 = U^{n+2}$. -/
lemma acnt_zero {U : ℕ} (hU : 2 ≤ U) :
    ∀ n D, D < U ^ (n + 2) → Acnt U (n + 2) D = 0 → D = 0 ∨ D + 1 = U ^ (n + 2) := by
  have hU0 : 0 < U := by omega
  intro n
  induction n with
  | zero =>
    intro D hD hA
    have hA' : trU U (D / U % U) (D % U) = 0 := by
      have : Acnt U 2 D = Acnt U 1 (D / U) + trU U (D / U % U) (D % U) := rfl
      rw [this] at hA
      simpa [Acnt] using hA
    obtain ⟨heq, h0 | h1⟩ := trU_eq_zero hA'
    · have hdiv : D / U < U := by
        rw [Nat.div_lt_iff_lt_mul hU0]
        simpa [pow_two] using hD
      rw [Nat.mod_eq_of_lt hdiv] at heq h0
      left
      have := Nat.div_add_mod D U
      rw [h0, ← heq, h0] at this
      simpa using this.symm
    · have hdiv : D / U < U := by
        rw [Nat.div_lt_iff_lt_mul hU0]
        simpa [pow_two] using hD
      rw [Nat.mod_eq_of_lt hdiv] at heq h1
      right
      have hdm := Nat.div_add_mod D U
      rw [← heq, h1] at hdm
      have e1 : U * (U - 1) = U * U - U := Nat.mul_sub_one U U
      have e2 : U ≤ U * U := Nat.le_mul_self U
      rw [show U ^ (0 + 2) = U * U by ring]
      omega
  | succ n ih =>
    intro D hD hA
    have hsplit : Acnt U (n + 1 + 2) D
        = Acnt U (n + 2) (D / U) + trU U (D / U % U) (D % U) := rfl
    rw [hsplit] at hA
    have hA1 : Acnt U (n + 2) (D / U) = 0 := by omega
    have hA2 : trU U (D / U % U) (D % U) = 0 := by omega
    have hdiv : D / U < U ^ (n + 2) := by
      rw [Nat.div_lt_iff_lt_mul hU0, ← pow_succ]
      exact hD
    obtain ⟨heq, -⟩ := trU_eq_zero hA2
    have hdm := Nat.div_add_mod D U
    rcases ih (D / U) hdiv hA1 with h0 | h1
    · left
      rw [h0, Nat.zero_mod] at heq
      rw [h0, ← heq] at hdm
      simpa using hdm.symm
    · right
      have hP : 1 ≤ U ^ (n + 1) := Nat.one_le_pow _ _ hU0
      have hm : D / U % U = U - 1 := by
        apply mod_of_succ_eq_mul (by omega) hP
        rw [h1, pow_succ, mul_comm]
      rw [hm] at heq
      have e : U ^ (n + 1 + 2) = U * (D / U + 1) := by rw [h1]; ring
      rw [e, mul_add, mul_one]
      omega

end CD

/-- Second part of stage 3: if $r \ne 0$, then $A \ge 1$ (only the constant lists 0 and $U-1$ have $A = 0$). -/
lemma acnt_pos {U n D : ℕ} (hU : 2 ≤ U) (hn : 2 ≤ n) (hD0 : 1 ≤ D) (hD1 : D + 1 < U ^ n) :
    1 ≤ Acnt U n D := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  by_contra hA
  rcases CD.acnt_zero hU k D (by omega) (by omega) with h | h <;> omega

namespace CD

/-! ### Third part of stage 3 and stage 4: induction on sums -/

/-- Split a sum over the range $[0, UN)$ into the upper part $D'$ and the lowest digit $d$. -/
lemma sum_range_mul (U : ℕ) (g : ℕ → ℝ) :
    ∀ N, ∑ D ∈ Finset.range (U * N), g D
      = ∑ D' ∈ Finset.range N, ∑ d ∈ Finset.range U, g (U * D' + d) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Appending a lowest digit: $A_{n+2}(UD' + d) = A_{n+1}(D') + \mathrm{tr}(D' \bmod U, d)$ ($d < U$). -/
lemma acnt_append {U : ℕ} (hU : 0 < U) (n D' d : ℕ) (hd : d < U) :
    Acnt U (n + 2) (U * D' + d) = Acnt U (n + 1) D' + trU U (D' % U) d := by
  have h1 : (U * D' + d) / U = D' := by
    rw [Nat.mul_add_div hU, Nat.div_eq_of_lt hd, add_zero]
  have h2 : (U * D' + d) % U = d := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  show Acnt U (n + 1) ((U * D' + d) / U) + trU U ((U * D' + d) / U % U) ((U * D' + d) % U) = _
  rw [h1, h2]

/-- $\sum_{d<U}z^{\mathrm{tr}(e, d)} \le 1 + Uz$ ($z \ge 0$): the only uncounted $d$ is $d = e$. -/
lemma sum_tr_le (U e : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∑ d ∈ Finset.range U, z ^ trU U e d ≤ 1 + U * z := by
  have hterm : ∀ d, z ^ trU U e d ≤ (if e = d then (1 : ℝ) else 0) + z := by
    intro d
    rcases trU_cases U e d with h0 | h1
    · obtain ⟨hed, -⟩ := trU_eq_zero h0
      rw [h0, pow_zero]
      split_ifs
      linarith
    · rw [h1, pow_one]
      split_ifs <;> linarith
  calc ∑ d ∈ Finset.range U, z ^ trU U e d
      ≤ ∑ d ∈ Finset.range U, ((if e = d then (1 : ℝ) else 0) + z) :=
        Finset.sum_le_sum fun d _ => hterm d
    _ = (if e ∈ Finset.range U then (1 : ℝ) else 0) + U * z := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ 1 + U * z := by
        have : (if e ∈ Finset.range U then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith

/-- There are at most $U$ lists with $A = 0$ ($n \ge 1$). -/
lemma card_zero_le {U : ℕ} (hU : 2 ≤ U) (n : ℕ) :
    ((Finset.range (U ^ (n + 1))).filter (fun D => Acnt U (n + 1) D = 0)).card ≤ U := by
  cases n with
  | zero =>
    calc _ ≤ (Finset.range (U ^ (0 + 1))).card := Finset.card_filter_le _ _
      _ = U := by simp
  | succ k =>
    have hsub : (Finset.range (U ^ (k + 2))).filter (fun D => Acnt U (k + 2) D = 0)
        ⊆ {0, U ^ (k + 2) - 1} := by
      intro D hD
      rw [Finset.mem_filter, Finset.mem_range] at hD
      rcases acnt_zero hU k D hD.1 hD.2 with h | h
      · simp [h]
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right
        omega
    calc _ ≤ ({0, U ^ (k + 2) - 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ ({U ^ (k + 2) - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ U := by rw [Finset.card_singleton]; omega

/-- $H_n := \sum_{D < U^n,\ A(D) \ge 1}z^{A(D)}$ of the written proof. -/
noncomputable def Hsum (U n : ℕ) (z : ℝ) : ℝ :=
  ∑ D ∈ (Finset.range (U ^ n)).filter (fun D => 1 ≤ Acnt U n D), z ^ Acnt U n D

lemma Hsum_one (U : ℕ) (z : ℝ) : Hsum U 1 z = 0 := by
  unfold Hsum
  apply Finset.sum_eq_zero
  intro D hD
  rw [Finset.mem_filter] at hD
  exact absurd hD.2 (by simp [Acnt])

/-- One step of the induction: $H_{n+2} \le (1 + Uz)H_{n+1} + U\cdot Uz$. -/
lemma Hsum_step {U : ℕ} (hU : 2 ≤ U) {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    Hsum U (n + 2) z ≤ (1 + U * z) * Hsum U (n + 1) z + U * (U * z) := by
  have hU0 : 0 < U := by omega
  have hUz : 0 ≤ (U : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) hz
  unfold Hsum
  rw [Finset.sum_filter, Finset.sum_filter, pow_succ', sum_range_mul U _ (U ^ (n + 1))]
  -- the estimate for each $D'$
  have hinner : ∀ D' ∈ Finset.range (U ^ (n + 1)),
      ∑ d ∈ Finset.range U, (if 1 ≤ Acnt U (n + 2) (U * D' + d)
          then z ^ Acnt U (n + 2) (U * D' + d) else 0)
        ≤ (1 + U * z) * (if 1 ≤ Acnt U (n + 1) D' then z ^ Acnt U (n + 1) D' else 0)
          + (if Acnt U (n + 1) D' = 0 then (U : ℝ) * z else 0) := by
    intro D' _
    have happ : ∀ d ∈ Finset.range U,
        Acnt U (n + 2) (U * D' + d) = Acnt U (n + 1) D' + trU U (D' % U) d :=
      fun d hd => acnt_append hU0 n D' d (Finset.mem_range.mp hd)
    rw [Finset.sum_congr rfl fun d hd => by rw [happ d hd]]
    set a := Acnt U (n + 1) D'
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · have e1 : (if 1 ≤ a then z ^ a else 0) = 0 := by simp [ha0]
      have e2 : (if a = 0 then (U : ℝ) * z else 0) = U * z := by simp [ha0]
      rw [e1, e2, mul_zero, zero_add]
      calc ∑ d ∈ Finset.range U, (if 1 ≤ a + trU U (D' % U) d then z ^ (a + trU U (D' % U) d)
              else 0)
          ≤ ∑ _d ∈ Finset.range U, z := by
            refine Finset.sum_le_sum fun d _ => ?_
            split_ifs with h1
            · have : a + trU U (D' % U) d = 1 := by
                have := trU_le_one U (D' % U) d
                omega
              rw [this, pow_one]
            · exact hz
        _ = U * z := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · simp only [show 1 ≤ a by omega, show ¬ (a = 0) by omega, ↓reduceIte, add_zero]
      calc ∑ d ∈ Finset.range U, (if 1 ≤ a + trU U (D' % U) d then z ^ (a + trU U (D' % U) d)
              else 0)
          = ∑ d ∈ Finset.range U, z ^ a * z ^ trU U (D' % U) d := by
            refine Finset.sum_congr rfl fun d _ => ?_
            simp only [show 1 ≤ a + trU U (D' % U) d by omega, ↓reduceIte, pow_add]
        _ = z ^ a * ∑ d ∈ Finset.range U, z ^ trU U (D' % U) d := by rw [Finset.mul_sum]
        _ ≤ z ^ a * (1 + U * z) :=
            mul_le_mul_of_nonneg_left (sum_tr_le U (D' % U) hz) (pow_nonneg hz _)
        _ = (1 + U * z) * z ^ a := mul_comm _ _
  calc _ ≤ ∑ D' ∈ Finset.range (U ^ (n + 1)),
          ((1 + U * z) * (if 1 ≤ Acnt U (n + 1) D' then z ^ Acnt U (n + 1) D' else 0)
            + (if Acnt U (n + 1) D' = 0 then (U : ℝ) * z else 0)) := Finset.sum_le_sum hinner
    _ = (1 + U * z) * ∑ D' ∈ Finset.range (U ^ (n + 1)),
          (if 1 ≤ Acnt U (n + 1) D' then z ^ Acnt U (n + 1) D' else 0)
        + ((Finset.range (U ^ (n + 1))).filter (fun D => Acnt U (n + 1) D = 0)).card
          * ((U : ℝ) * z) := by
        have hcnt : ∑ x ∈ Finset.range (U ^ (n + 1)),
            (if Acnt U (n + 1) x = 0 then (U : ℝ) * z else 0)
            = ((Finset.range (U ^ (n + 1))).filter (fun D => Acnt U (n + 1) D = 0)).card
              * ((U : ℝ) * z) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcnt]
    _ ≤ _ := by
        have hc := card_zero_le hU n
        have hcR : (((Finset.range (U ^ (n + 1))).filter
            (fun D => Acnt U (n + 1) D = 0)).card : ℝ) ≤ U := by exact_mod_cast hc
        nlinarith

end CD

/-- The sum of the third part of stage 3 and of stage 4: $\sum_{D < U^n,\ A(D) \ge 1} z^{A(D)} \le U[(1+Uz)^{n-1} - 1]$ ($z \ge 0$). -/
lemma acnt_sum_le {U : ℕ} (hU : 2 ≤ U) {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    ∑ D ∈ (Finset.range (U ^ n)).filter (fun D => 1 ≤ Acnt U n D), z ^ Acnt U n D
      ≤ (U : ℝ) * ((1 + U * z) ^ (n - 1) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show CD.Hsum U (k + 1) z ≤ _
  rw [Nat.add_sub_cancel]
  have hUz : 0 ≤ (U : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) hz
  induction k with
  | zero => simp [CD.Hsum_one]
  | succ k ih =>
    calc CD.Hsum U (k + 1 + 1) z ≤ (1 + U * z) * CD.Hsum U (k + 1) z + U * (U * z) :=
          CD.Hsum_step hU hz k
      _ ≤ (1 + U * z) * ((U : ℝ) * ((1 + U * z) ^ k - 1)) + U * (U * z) := by
          have := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ 1 + U * z)
          linarith
      _ = (U : ℝ) * ((1 + U * z) ^ (k + 1) - 1) := by ring

/-- All of stages 3 and 4: $\sum_{r \ne 0}F(r/q)^m \le U[(1+U\rho^m)^{n_0-1} - 1]$ ($n_0 \ge 2$, $U^{n_0} > q$). -/
lemma blockPow_le {U q n0 : ℕ} (hU : 3 ≤ U) (hq : 0 < q) (hn0 : 2 ≤ n0) (hqU : q < U ^ n0) (m : ℕ) :
    ∑ h ∈ Finset.Ioo 0 q, cosF U q n0 h ^ m ≤ coverLHS U n0 m := by
  have hU2 : 2 ≤ U := by omega
  have hρ := CD.rhoU_nonneg' hU2
  set P := U ^ n0 with hP_def
  set Dm : ℕ → ℕ := fun h => P * h / q with hDm_def
  -- injective (strictly monotone)
  have hmono : StrictMono Dm := by
    intro h h' hlt
    show P * h / q < P * h' / q
    have h1 : P * (h + 1) ≤ P * h' := Nat.mul_le_mul_left P hlt
    rw [mul_add, mul_one] at h1
    calc P * h / q < P * h / q + 1 := Nat.lt_succ_self _
      _ = (P * h + q) / q := (Nat.add_div_right _ hq).symm
      _ ≤ P * h' / q := Nat.div_le_div_right (by omega)
  -- the image lies in the set with $A \ge 1$
  have himg : (Finset.Ioo 0 q).image Dm
      ⊆ (Finset.range P).filter (fun D => 1 ≤ Acnt U n0 D) := by
    intro D hD
    rw [Finset.mem_image] at hD
    obtain ⟨h, hh, rfl⟩ := hD
    rw [Finset.mem_Ioo] at hh
    have hlo : 1 ≤ Dm h := by
      show 1 ≤ P * h / q
      rw [Nat.le_div_iff_mul_le hq, one_mul]
      calc q ≤ P := hqU.le
        _ = P * 1 := (mul_one P).symm
        _ ≤ P * h := Nat.mul_le_mul_left P hh.1
    have hhi : Dm h + 1 < P := by
      show P * h / q + 1 < P
      have hlt : P * h / q < P - 1 := by
        rw [Nat.div_lt_iff_lt_mul hq]
        have h1 : P * (h + 1) ≤ P * q := Nat.mul_le_mul_left P hh.2
        rw [mul_add, mul_one] at h1
        have h2 : (P - 1) * q = P * q - q := Nat.sub_one_mul P q
        omega
      omega
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, acnt_pos hU2 hn0 hlo hhi⟩
  have hz : 0 ≤ rhoU U ^ m := pow_nonneg hρ m
  calc ∑ h ∈ Finset.Ioo 0 q, cosF U q n0 h ^ m
      ≤ ∑ h ∈ Finset.Ioo 0 q, (rhoU U ^ m) ^ Acnt U n0 (Dm h) := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [← pow_mul, mul_comm m, pow_mul]
        exact pow_le_pow_left₀ (CD.cosF_nonneg _ _ _ _) (cosF_le_rho_pow hU2 hq) m
    _ = ∑ D ∈ (Finset.Ioo 0 q).image Dm, (rhoU U ^ m) ^ Acnt U n0 D :=
        (Finset.sum_image (f := fun D => (rhoU U ^ m) ^ Acnt U n0 D)
          fun x _ y _ hxy => hmono.injective hxy).symm
    _ ≤ ∑ D ∈ (Finset.range P).filter (fun D => 1 ≤ Acnt U n0 D), (rhoU U ^ m) ^ Acnt U n0 D :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun D _ _ => pow_nonneg hz _
    _ ≤ (U : ℝ) * ((1 + U * rhoU U ^ m) ^ (n0 - 1) - 1) := acnt_sum_le hU2 hz (by omega)
    _ = coverLHS U n0 m := rfl

end Collatz.Buchi.R3.OddNL
