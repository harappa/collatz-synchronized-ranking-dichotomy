/-
Implementation of the module `U_CM4` (no markers of unproved parts).
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.Z01.UCM4`.

Differences from step 7 and the window lemma of the written proof (route only; the claims are the same):
* The family of starting points is $n_j = (1^k, u_B, \langle 2^H + j\rangle)$ ($0 \le j < 2^H$, $H = a + e + J$, $a = \lfloor k\log_2 3\rfloor$).
  $k$ is taken to be a multiple of $\varphi(2^{\ell_B})$ so that $3^k \equiv 1 \pmod{2^{\ell_B}}$, and the end points are of the form $(u_B, \langle y_0 + 3^k j\rangle)$.
* The window lemma (uniformity of windows) is counted exactly, by the bijection of multiplication by $3^k$, on blocks where the window fits in the lower $H$ digits, and
  approximately, by comparing the arithmetic progression with step $3^k$ with consecutive integers, on blocks where it does not (error $J w_{\max}(2N/2^e + 1)$).
* Constants: $\varepsilon = g/36$, $72 w_{\max} \le 2^e g$, and $J$ from the ergodic estimate (`lemmaE_bottom`, `lemmaE_all`).
  The mean difference per path is $kg/4$ minus a constant, and a contradiction with the sum is derived by contradiction.
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_CM1
import CollatzProof.Buchi.R3.Z01.U_CM2

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UCM4

/-- The window of length `J` from position `p` (from the bottom). -/
def win (J x p : ℕ) : Fin J → Bool := fun t => x.testBit (p + t)

lemma win_div (J x p : ℕ) : win J x p = win J (x / 2 ^ p) 0 := by
  funext t
  simp only [win, Nat.testBit_div_two_pow, zero_add]
  rw [add_comm]

lemma win_mod (J x p : ℕ) : win J (x % 2 ^ (p + J)) p = win J x p := by
  funext t
  simp only [win, Nat.testBit_mod_two_pow]
  have : p + (t : ℕ) < p + J := by omega
  simp [this]

lemma sum_split (f : ℕ → ℕ) (L : ℕ) : ∀ t : ℕ,
    ∑ x ∈ Finset.range (t * L), f x = ∑ i ∈ Finset.range t, ∑ r ∈ Finset.range L, f (i * L + r)
  | 0 => by simp
  | t + 1 => by
    rw [show (t + 1) * L = t * L + L by ring, Finset.sum_range_add, sum_split f L t,
      Finset.sum_range_succ]

lemma sum_periodic (h : ℕ → ℕ) (L : ℕ) (hp : ∀ j, h (j + L) = h j) (t : ℕ) :
    ∑ j ∈ Finset.range (t * L), h j = t * ∑ j ∈ Finset.range L, h j := by
  have hper : ∀ i r, h (i * L + r) = h r := by
    intro i r
    induction i with
    | zero => simp
    | succ i ih => rw [show (i + 1) * L + r = (i * L + r) + L by ring, hp, ih]
  rw [sum_split h L t]
  simp_rw [hper]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma sum_bij_mod (G : ℕ → ℕ) (u y0 m : ℕ) (hu : Nat.Coprime 2 u) :
    ∑ j ∈ Finset.range (2 ^ m), G ((y0 + u * j) % 2 ^ m) = ∑ y ∈ Finset.range (2 ^ m), G y := by
  set f : ℕ → ℕ := fun j => (y0 + u * j) % 2 ^ m with hf
  have hinj : Set.InjOn f (Finset.range (2 ^ m)) := by
    intro j1 hj1 j2 hj2 he
    simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
    have h1 : y0 + u * j1 ≡ y0 + u * j2 [MOD 2 ^ m] := he
    have h2 := Nat.ModEq.add_left_cancel' y0 h1
    have hc : Nat.gcd (2 ^ m) u = 1 := Nat.Coprime.pow_left m hu
    have h3 := Nat.ModEq.cancel_left_of_coprime hc h2
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at h3
  have himg : (Finset.range (2 ^ m)).image f = Finset.range (2 ^ m) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_image] at hy
      obtain ⟨j, _, rfl⟩ := hy
      simp only [Finset.mem_range, hf]
      exact Nat.mod_lt _ (by positivity)
    · rw [Finset.card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]

lemma sum_win_univ (J : ℕ) (F : (Fin J → Bool) → ℕ) :
    ∑ z ∈ Finset.range (2 ^ J), F (win J z 0) = ∑ v : Fin J → Bool, F v := by
  have hinj : Set.InjOn (fun z => win J z 0) (Finset.range (2 ^ J)) := by
    intro z1 hz1 z2 hz2 he
    simp only [Finset.coe_range, Set.mem_Iio] at hz1 hz2
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < J
    · have := congrFun he ⟨i, hi⟩
      simpa [win] using this
    · have hJi : 2 ^ J ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hz1 hJi),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hz2 hJi)]
  have himg : (Finset.range (2 ^ J)).image (fun z => win J z 0) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Finset.card_range]
  rw [← himg, Finset.sum_image hinj]

lemma sum_win_full (J p : ℕ) (F : (Fin J → Bool) → ℕ) :
    ∑ y ∈ Finset.range (2 ^ (p + J)), F (win J y p) = 2 ^ p * ∑ v : Fin J → Bool, F v := by
  rw [show 2 ^ (p + J) = 2 ^ J * 2 ^ p by rw [pow_add, mul_comm], sum_split _ (2 ^ p) (2 ^ J)]
  have hin : ∀ z r, r < 2 ^ p → win J (z * 2 ^ p + r) p = win J z 0 := by
    intro z r hr
    rw [win_div]
    congr 1
    rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add]
  have : ∀ z ∈ Finset.range (2 ^ J), ∑ r ∈ Finset.range (2 ^ p), F (win J (z * 2 ^ p + r) p) =
      2 ^ p * F (win J z 0) := by
    intro z _
    rw [Finset.sum_congr rfl (fun r hr => by rw [hin z r (Finset.mem_range.mp hr)]),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_win_univ]

/-- Exact uniformity (of the type of part (i) of the window lemma of the written proof): if `u` is odd and `p + J ≤ N`, the windows over `j < 2^N` are exactly uniform. -/
theorem sum_win_exact (J : ℕ) (F : (Fin J → Bool) → ℕ) (u y0 p N : ℕ) (hu : Nat.Coprime 2 u)
    (hN : p + J ≤ N) :
    ∑ j ∈ Finset.range (2 ^ N), F (win J (y0 + u * j) p) = 2 ^ (N - J) * ∑ v : Fin J → Bool, F v := by
  set m := p + J with hm
  have e1 : ∀ j, F (win J (y0 + u * j) p) = F (win J ((y0 + u * j) % 2 ^ m) p) := by
    intro j; rw [hm, win_mod]
  simp_rw [e1]
  have hN' : 2 ^ N = 2 ^ (N - m) * 2 ^ m := by rw [← pow_add]; congr 1; omega
  rw [hN', sum_periodic _ (2 ^ m) _ (2 ^ (N - m))]
  · rw [sum_bij_mod (fun y => F (win J y p)) u y0 m hu, hm, sum_win_full, ← mul_assoc, ← pow_add]
    congr 2
    omega
  · intro j
    show F (win J ((y0 + u * (j + 2 ^ m)) % 2 ^ m) p) = F (win J ((y0 + u * j) % 2 ^ m) p)
    rw [show y0 + u * (j + 2 ^ m) = (y0 + u * j) + u * 2 ^ m by ring, Nat.add_mul_mod_self_right]


/-- A lower bound for the sum of windows over consecutive integers (for the complete periods only). -/
lemma sum_interval_lower (J : ℕ) (F : (Fin J → Bool) → ℕ) (p y0 L : ℕ) :
    (L / 2 ^ (p + J)) * (2 ^ p * ∑ v : Fin J → Bool, F v) ≤
      ∑ x ∈ Finset.range L, F (win J (y0 + x) p) := by
  set Q := 2 ^ (p + J) with hQ
  set t := L / Q with ht
  have htQ : t * Q ≤ L := Nat.div_mul_le_self L Q
  have hin : ∀ i, ∑ r ∈ Finset.range Q, F (win J (y0 + (i * Q + r)) p) =
      2 ^ p * ∑ v : Fin J → Bool, F v := by
    intro i
    have := sum_win_exact J F 1 (y0 + i * Q) p (p + J) (Nat.coprime_one_right 2) le_rfl
    simp only [one_mul, Nat.add_sub_cancel] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro r _
    rw [add_assoc]
  calc t * (2 ^ p * ∑ v : Fin J → Bool, F v)
      = ∑ i ∈ Finset.range t, ∑ r ∈ Finset.range Q, F (win J (y0 + (i * Q + r)) p) := by
        rw [Finset.sum_congr rfl (fun i _ => hin i), Finset.sum_const, Finset.card_range,
          smul_eq_mul]
    _ = ∑ x ∈ Finset.range (t * Q), F (win J (y0 + x) p) :=
        (sum_split (fun x => F (win J (y0 + x) p)) Q t).symm
    _ ≤ ∑ x ∈ Finset.range L, F (win J (y0 + x) p) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr htQ)

/-- Comparing an arithmetic progression with consecutive integers: if `⌊x/2^p⌋` does not change on each interval of step `c`, the windows agree. -/
lemma sum_ap_vs_interval (J : ℕ) (F : (Fin J → Bool) → ℕ) (Fm : ℕ) (hF : ∀ v, F v ≤ Fm)
    (y0 c N p : ℕ) :
    ∑ x ∈ Finset.range (N * c), F (win J (y0 + x) p) ≤
      c * ∑ j ∈ Finset.range N, F (win J (y0 + c * j) p) +
        c * Fm * ((y0 + c * N) / 2 ^ p - y0 / 2 ^ p) := by
  set g : ℕ → ℕ := fun j => (y0 + c * j) / 2 ^ p with hg
  have hmono : Monotone g := by
    intro a b hab
    apply Nat.div_le_div_right
    have := Nat.mul_le_mul_left c hab
    omega
  have hblk : ∀ j, ∑ r ∈ Finset.range c, F (win J (y0 + (j * c + r)) p) ≤
      c * F (win J (y0 + c * j) p) + c * Fm * (g (j + 1) - g j) := by
    intro j
    by_cases hd : g (j + 1) - g j = 0
    · have hr : ∀ r ∈ Finset.range c, F (win J (y0 + (j * c + r)) p) = F (win J (y0 + c * j) p) := by
        intro r hr
        rw [Finset.mem_range] at hr
        have h1 : g j ≤ (y0 + (j * c + r)) / 2 ^ p := by
          apply Nat.div_le_div_right; rw [mul_comm]; omega
        have h2 : (y0 + (j * c + r)) / 2 ^ p ≤ g (j + 1) := by
          apply Nat.div_le_div_right
          have : c * (j + 1) = c * j + c := by ring
          rw [this, mul_comm]; omega
        have h3 : g j ≤ g (j + 1) := hmono (Nat.le_succ j)
        have heq : (y0 + (j * c + r)) / 2 ^ p = (y0 + c * j) / 2 ^ p := by
          show (y0 + (j * c + r)) / 2 ^ p = g j
          omega
        rw [win_div, heq, ← win_div]
      rw [Finset.sum_congr rfl hr, Finset.sum_const, Finset.card_range, smul_eq_mul, hd]
      simp
    · have h1 : ∑ r ∈ Finset.range c, F (win J (y0 + (j * c + r)) p) ≤ c * Fm := by
        calc ∑ r ∈ Finset.range c, F (win J (y0 + (j * c + r)) p)
            ≤ ∑ r ∈ Finset.range c, Fm := Finset.sum_le_sum (fun r _ => hF _)
          _ = c * Fm := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have h2 : c * Fm ≤ c * Fm * (g (j + 1) - g j) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [sum_split _ c N]
  calc ∑ j ∈ Finset.range N, ∑ r ∈ Finset.range c, F (win J (y0 + (j * c + r)) p)
      ≤ ∑ j ∈ Finset.range N, (c * F (win J (y0 + c * j) p) + c * Fm * (g (j + 1) - g j)) :=
        Finset.sum_le_sum (fun j _ => hblk j)
    _ = c * ∑ j ∈ Finset.range N, F (win J (y0 + c * j) p) +
          c * Fm * ∑ j ∈ Finset.range N, (g (j + 1) - g j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = c * ∑ j ∈ Finset.range N, F (win J (y0 + c * j) p) +
          c * Fm * ((y0 + c * N) / 2 ^ p - y0 / 2 ^ p) := by
        rw [Finset.sum_range_tsub hmono]
        simp [hg]

/-- `⌊(a+b)/d⌋ - ⌊a/d⌋ ≤ ⌊b/d⌋ + 1`. -/
lemma div_add_sub_le (a b d : ℕ) (hd : 0 < d) : (a + b) / d - a / d ≤ b / d + 1 := by
  rw [Nat.add_div hd]
  generalize a / d = A
  generalize b / d = B
  split_ifs <;> omega

/-- Approximate uniformity (of the type of part (ii) of the window lemma of the written proof): if the step `c` is at most `2^{p-e}` and the range of values `cN` is at least `2^{p+J+e}`,
the average over windows is within `Fm (2N/2^e + 1)` of the uniform average (from below). -/
theorem sum_win_approx (J : ℕ) (F : (Fin J → Bool) → ℕ) (Fm : ℕ) (hF : ∀ v, F v ≤ Fm)
    (y0 c N p e : ℕ) (hc : 1 ≤ c) (h1 : c * 2 ^ e ≤ 2 ^ p) (h2 : 2 ^ (p + J) * 2 ^ e ≤ c * N) :
    (N : ℝ) * (((∑ v : Fin J → Bool, F v : ℕ) : ℝ) / 2 ^ J) - Fm * (2 * N / 2 ^ e + 1) ≤
      ((∑ j ∈ Finset.range N, F (win J (y0 + c * j) p) : ℕ) : ℝ) := by
  set S := ∑ v : Fin J → Bool, F v with hSdef
  set SA := ∑ j ∈ Finset.range N, F (win J (y0 + c * j) p) with hSAdef
  have hS : S ≤ 2 ^ J * Fm := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin J → Bool)) F Fm (fun v _ => hF v)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul] at this
    exact this
  set t := (c * N) / 2 ^ (p + J) with ht
  set q2 := (c * N) / 2 ^ p with hq2
  have hA1 := sum_interval_lower J F p y0 (c * N)
  have hA2 := sum_ap_vs_interval J F Fm hF y0 c N p
  have hA3 : (y0 + c * N) / 2 ^ p - y0 / 2 ^ p ≤ q2 + 1 := by
    rw [hq2]; exact div_add_sub_le y0 (c * N) (2 ^ p) (by positivity)
  rw [mul_comm N c] at hA2
  have ha : t * (2 ^ p * S) ≤ c * SA + c * Fm * (q2 + 1) :=
    le_trans hA1 (le_trans hA2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hA3) _))
  have hb : c * N < (t + 1) * 2 ^ (p + J) := by
    have := Nat.lt_div_mul_add (a := c * N) (b := 2 ^ (p + J)) (by positivity)
    rw [← ht] at this; linarith
  have hcc : q2 * 2 ^ p ≤ c * N := Nat.div_mul_le_self _ _
  -- to the reals
  have ra : (t : ℝ) * (2 ^ p * S) ≤ c * SA + c * Fm * (q2 + 1) := by exact_mod_cast ha
  have rb : (c : ℝ) * N ≤ (t + 1) * (2 ^ p * 2 ^ J) := by
    have : (c * N : ℕ) ≤ (t + 1) * 2 ^ (p + J) := hb.le
    rw [pow_add] at this; exact_mod_cast this
  have rcc : (q2 : ℝ) * 2 ^ p ≤ c * N := by exact_mod_cast hcc
  have rd : (S : ℝ) ≤ 2 ^ J * Fm := by exact_mod_cast hS
  have re : (c : ℝ) * 2 ^ e ≤ 2 ^ p := by exact_mod_cast h1
  have rf : (2 : ℝ) ^ p * 2 ^ J * 2 ^ e ≤ c * N := by
    rw [pow_add] at h2; exact_mod_cast h2
  set P : ℝ := 2 ^ p with hP
  set Jp : ℝ := 2 ^ J with hJp
  set E : ℝ := 2 ^ e with hE
  have hP0 : 0 < P := by positivity
  have hJp0 : 0 < Jp := by positivity
  have hE0 : 0 < E := by positivity
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hS0 : (0 : ℝ) ≤ S := by positivity
  have hFm0 : (0 : ℝ) ≤ Fm := by positivity
  have hq0 : (0 : ℝ) ≤ q2 := by positivity
  have p1 := mul_le_mul_of_nonneg_right rb (by positivity : (0 : ℝ) ≤ S * E)
  have p2 := mul_le_mul_of_nonneg_right ra (by positivity : (0 : ℝ) ≤ Jp * E)
  have p3 := mul_le_mul_of_nonneg_right re (by positivity : (0 : ℝ) ≤ q2 * Jp * Fm)
  have p4 := mul_le_mul_of_nonneg_right rcc (by positivity : (0 : ℝ) ≤ Jp * Fm)
  have p5 := mul_le_mul_of_nonneg_right rd (by positivity : (0 : ℝ) ≤ P * Jp * E)
  have p6 := mul_le_mul_of_nonneg_right rf (by positivity : (0 : ℝ) ≤ Jp * Fm)
  have key : (c : ℝ) * (N * S * E) ≤ c * (SA * Jp * E + Fm * Jp * (2 * N + E)) := by
    nlinarith [p1, p2, p3, p4, p5, p6]
  have key2 : (N : ℝ) * S * E ≤ SA * Jp * E + Fm * Jp * (2 * N + E) :=
    le_of_mul_le_mul_left key hc0
  have hrw : (N : ℝ) * (S / Jp) - Fm * (2 * N / E + 1) =
      (N * S * E - Fm * Jp * (2 * N + E)) / (Jp * E) := by
    field_simp
  rw [hrw, div_le_iff₀ (by positivity)]
  linarith


/-! ### Words of numbers -/

/-- The number given by the word `u` (from the bottom) followed by the number `q` (a copy of `UClimb.ofBitsFrom` of the module `U_Climb`). -/
def ofBitsFrom (u : List Bool) (q : ℕ) : ℕ := u.foldr Nat.bit q

lemma ofBitsFrom_eq (u : List Bool) (q : ℕ) :
    ofBitsFrom u q = ofBitsFrom u 0 + 2 ^ u.length * q := by
  induction u with
  | nil => simp [ofBitsFrom]
  | cons b u ih =>
    simp only [ofBitsFrom, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih]
    cases b <;> simp [Nat.bit, pow_succ] <;> ring

lemma ofBitsFrom_lt (u : List Bool) : ofBitsFrom u 0 < 2 ^ u.length := by
  induction u with
  | nil => simp [ofBitsFrom]
  | cons b u ih =>
    simp only [ofBitsFrom, List.foldr_cons, List.length_cons] at ih ⊢
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

lemma bits_ofBitsFrom (u : List Bool) {q : ℕ} (hq : q ≠ 0) :
    Nat.bits (ofBitsFrom u q) = u ++ Nat.bits q := by
  induction u with
  | nil => simp [ofBitsFrom]
  | cons b u ih =>
    have hne : ofBitsFrom u q ≠ 0 := by
      rw [ofBitsFrom_eq]
      have : 0 < 2 ^ u.length * q := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hq)
      omega
    simp only [ofBitsFrom, List.foldr_cons] at ih hne ⊢
    rw [Nat.bits_append_bit _ b (fun h => absurd h hne), ih]
    rfl

lemma ofBitsFrom_replicate (k : ℕ) : ofBitsFrom (List.replicate k true) 0 = 2 ^ k - 1 := by
  induction k with
  | zero => simp [ofBitsFrom]
  | succ k ih =>
    simp only [ofBitsFrom, List.replicate_succ, List.foldr_cons] at ih ⊢
    rw [ih, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp [Nat.bit]
    omega

lemma bits_len_succ {n : ℕ} (hn : n ≠ 0) : (Nat.bits n).length = (Nat.bits (n / 2)).length + 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn2 : n / 2 ≠ 0 := by omega
    have e : n = 2 * (n / 2) := by omega
    have hb : Nat.bits n = false :: Nat.bits (n / 2) := by
      conv_lhs => rw [e]
      exact Nat.bit0_bits _ hn2
    rw [hb]
    simp
  · have e : n = 2 * (n / 2) + 1 := by omega
    have hb : Nat.bits n = true :: Nat.bits (n / 2) := by
      conv_lhs => rw [e]
      exact Nat.bit1_bits _
    rw [hb]
    simp

lemma bits_len_le : ∀ (k n : ℕ), n < 2 ^ k → (Nat.bits n).length ≤ k := by
  intro k
  induction k with
  | zero => intro n hn; simp at hn; subst hn; simp
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · rw [bits_len_succ (by omega)]
      have : n / 2 < 2 ^ k := by rw [pow_succ] at hn; omega
      have := ih (n / 2) this
      omega

lemma bits_len_ge : ∀ (k n : ℕ), 2 ^ k ≤ n → k + 1 ≤ (Nat.bits n).length := by
  intro k
  induction k with
  | zero => intro n hn; rw [bits_len_succ (by simp at hn; omega)]; omega
  | succ k ih =>
    intro n hn
    have hpos : n ≠ 0 := by have := Nat.one_le_two_pow (n := k + 1); omega
    rw [bits_len_succ hpos]
    have : 2 ^ k ≤ n / 2 := by rw [pow_succ] at hn; omega
    have := ih (n / 2) this
    omega

/-- The letter at position `i` of the word is `testBit`. -/
lemma getElem_bits : ∀ (n i : ℕ) (h : i < (Nat.bits n).length), (Nat.bits n)[i] = n.testBit i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at h
    · rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
      · have hn2 : n / 2 ≠ 0 := by omega
        have e : n = 2 * (n / 2) := by omega
        have hb : Nat.bits n = false :: Nat.bits (n / 2) := by
          conv_lhs => rw [e]
          exact Nat.bit0_bits _ hn2
        rw [List.getElem_of_eq hb h]
        cases i with
        | zero => simp [Nat.testBit_zero, h2]
        | succ i =>
          have hi : i < (Nat.bits (n / 2)).length := by
            have := h; rw [hb] at this; simpa using this
          rw [List.getElem_cons_succ, ih (n / 2) (by omega) i hi, Nat.testBit_succ]
      · have e : n = 2 * (n / 2) + 1 := by omega
        have hb : Nat.bits n = true :: Nat.bits (n / 2) := by
          conv_lhs => rw [e]
          exact Nat.bit1_bits _
        rw [List.getElem_of_eq hb h]
        cases i with
        | zero => simp [Nat.testBit_zero, h2]
        | succ i =>
          have hi : i < (Nat.bits (n / 2)).length := by
            have := h; rw [hb] at this; simpa using this
          rw [List.getElem_cons_succ, ih (n / 2) (by omega) i hi, Nat.testBit_succ]

/-- The word of length `L` from position `p`. -/
def seg (x p L : ℕ) : List Bool := List.ofFn (fun t : Fin L => x.testBit (p + t))

lemma seg_add (x p a b : ℕ) : seg x p (a + b) = seg x p a ++ seg x (p + a) b := by
  unfold seg
  rw [List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Fin.natAdd]
  congr 1
  omega

lemma take_bits (n L : ℕ) (hL : L ≤ (Nat.bits n).length) : (Nat.bits n).take L = seg n 0 L := by
  apply List.ext_getElem
  · simp [seg, hL]
  · intro i h1 h2
    rw [List.getElem_take, getElem_bits]
    simp [seg]

/-- $T^i(2^ku - 1) = 3^i2^{k-i}u - 1$ (a copy of `UClimb.T_iter_mul` of the module `U_Climb`). -/
lemma T_iter_mul (k u : ℕ) (hu : 1 ≤ u) :
    ∀ j, j ≤ k → T^[j] (2 ^ k * u - 1) = 3 ^ j * 2 ^ (k - j) * u - 1 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hP : 1 ≤ 3 ^ j * 2 ^ (k - (j + 1)) * u :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsplit : 3 ^ j * 2 ^ (k - j) * u = 2 * (3 ^ j * 2 ^ (k - (j + 1)) * u) := by
      have : k - j = (k - (j + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    have hgoal : 3 ^ (j + 1) * 2 ^ (k - (j + 1)) * u = 3 * (3 ^ j * 2 ^ (k - (j + 1)) * u) := by
      ring
    rw [hsplit, hgoal]
    set P := 3 ^ j * 2 ^ (k - (j + 1)) * u
    unfold T
    split_ifs <;> omega

/-! ### Sums along runs of automata -/

section Aut
variable {P : Type u} (A : WAut P)

lemma wsum_append : ∀ (q : P) (a b : List Bool),
    A.wsum q (a ++ b) = A.wsum q a + A.wsum (A.runFrom q a) b
  | _, [], _ => by simp [WAut.wsum, WAut.runFrom]
  | q, x :: a, b => by
    simp only [List.cons_append, WAut.wsum, WAut.runFrom]
    rw [wsum_append (A.step q x) a b]
    ring

lemma runFrom_append : ∀ (q : P) (a b : List Bool),
    A.runFrom q (a ++ b) = A.runFrom (A.runFrom q a) b
  | _, [], _ => by simp [WAut.runFrom]
  | q, x :: a, b => by
    simp only [List.cons_append, WAut.runFrom]
    exact runFrom_append (A.step q x) a b

lemma runFrom_mem (S : Finset P) (hcl : ∀ s ∈ S, ∀ b, A.step s b ∈ S) :
    ∀ (w : List Bool) (q : P), q ∈ S → A.runFrom q w ∈ S
  | [], _, hq => hq
  | b :: w, q, hq => runFrom_mem S hcl w (A.step q b) (hcl q hq b)

/-- The minimum over `S` (the summand of `avgMin`). -/
def fminS (S : Finset P) (J : ℕ) (v : Fin J → Bool) : ℕ :=
  if h : S.Nonempty then S.inf' h (fun s => A.wsum s (List.ofFn v)) else 0

/-- The maximum over `S` (the summand of `avgMax`). -/
def fmaxS (S : Finset P) (J : ℕ) (v : Fin J → Bool) : ℕ := S.sup (fun s => A.wsum s (List.ofFn v))

lemma fminS_le (S : Finset P) (J : ℕ) (v : Fin J → Bool) {q : P} (hq : q ∈ S) :
    fminS A S J v ≤ A.wsum q (List.ofFn v) := by
  unfold fminS
  split_ifs with h
  · exact Finset.inf'_le _ hq
  · exact absurd ⟨q, hq⟩ h

lemma le_fmaxS (S : Finset P) (J : ℕ) (v : Fin J → Bool) {q : P} (hq : q ∈ S) :
    A.wsum q (List.ofFn v) ≤ fmaxS A S J v :=
  Finset.le_sup (f := fun s => A.wsum s (List.ofFn v)) hq

lemma block_lower (S : Finset P) (hcl : ∀ s ∈ S, ∀ b, A.step s b ∈ S) (J x : ℕ) :
    ∀ (nb p : ℕ) (q : P), q ∈ S →
      ∑ i ∈ Finset.range nb, fminS A S J (win J x (p + i * J)) ≤ A.wsum q (seg x p (nb * J)) := by
  intro nb
  induction nb with
  | zero => intro p q _; simp
  | succ nb ih =>
    intro p q hq
    rw [show (nb + 1) * J = J + nb * J by ring, seg_add, wsum_append, Finset.sum_range_succ']
    have h0 : fminS A S J (win J x p) ≤ A.wsum q (seg x p J) := fminS_le A S J _ hq
    have h1 := ih (p + J) (A.runFrom q (seg x p J)) (runFrom_mem A S hcl _ _ hq)
    have e : ∀ i, p + (i + 1) * J = p + J + i * J := by intro i; ring
    simp only [e, zero_mul, add_zero]
    omega

lemma block_upper (S : Finset P) (hcl : ∀ s ∈ S, ∀ b, A.step s b ∈ S) (J x : ℕ) :
    ∀ (nb p : ℕ) (q : P), q ∈ S →
      A.wsum q (seg x p (nb * J)) ≤ ∑ i ∈ Finset.range nb, fmaxS A S J (win J x (p + i * J)) := by
  intro nb
  induction nb with
  | zero => intro p q _; simp [seg, WAut.wsum]
  | succ nb ih =>
    intro p q hq
    rw [show (nb + 1) * J = J + nb * J by ring, seg_add, wsum_append, Finset.sum_range_succ']
    have h0 : A.wsum q (seg x p J) ≤ fmaxS A S J (win J x p) := le_fmaxS A S J _ hq
    have h1 := ih (p + J) (A.runFrom q (seg x p J)) (runFrom_mem A S hcl _ _ hq)
    have e : ∀ i, p + (i + 1) * J = p + J + i * J := by intro i; ring
    simp only [e, zero_mul, add_zero]
    omega

end Aut

section FinP
variable {P : Type u} [Fintype P] (A : WAut P)

/-- The maximum weight. -/
def wmax : ℕ := Finset.univ.sup (fun x : P × Bool => A.wt x.1 x.2)

lemma wt_le (q : P) (b : Bool) : A.wt q b ≤ wmax A :=
  Finset.le_sup (f := fun x : P × Bool => A.wt x.1 x.2) (Finset.mem_univ (q, b))

lemma wsum_le : ∀ (q : P) (w : List Bool), A.wsum q w ≤ w.length * wmax A
  | _, [] => by simp [WAut.wsum]
  | q, b :: w => by
    simp only [WAut.wsum, List.length_cons]
    have h1 := wt_le A q b
    have h2 := wsum_le (A.step q b) w
    nlinarith

lemma fminS_le_wmax (S : Finset P) (J : ℕ) (v : Fin J → Bool) : fminS A S J v ≤ J * wmax A := by
  by_cases h : S.Nonempty
  · obtain ⟨q, hq⟩ := h
    have := wsum_le A q (List.ofFn v)
    rw [List.length_ofFn] at this
    exact (fminS_le A S J v hq).trans this
  · simp [fminS, h]

end FinP


section FinP2
variable {P : Type u} [Fintype P] (A : WAut P)

omit [Fintype P] in
lemma wsum_take_le (q : P) (l : List Bool) (k : ℕ) : A.wsum q (l.take k) ≤ A.wsum q l := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [wsum_append]
  exact Nat.le_add_right _ _

omit [Fintype P] in
/-- The end-point side of the climb: the entry word `uB` enters the closed `S`, and `2^{nb J} ≤ Y`. -/
lemma W_m_lower (S : Finset P) (hcl : ∀ s ∈ S, ∀ b, A.step s b ∈ S) (uB : List Bool)
    (huB : A.runFrom A.start uB ∈ S) (J nb Y : ℕ) (hY : 2 ^ (nb * J) ≤ Y) :
    ∑ i ∈ Finset.range nb, fminS A S J (win J Y (0 + i * J)) ≤ A.W (ofBitsFrom uB Y) := by
  have hY0 : Y ≠ 0 := by have := Nat.one_le_two_pow (n := nb * J); omega
  unfold WAut.W
  rw [bits_ofBitsFrom uB hY0, wsum_append]
  have hlen := bits_len_ge (nb * J) Y hY
  have h1 := block_lower A S hcl J Y nb 0 _ huB
  rw [← take_bits Y (nb * J) (by omega)] at h1
  have h2 := wsum_take_le A (A.runFrom A.start uB) (Nat.bits Y) (nb * J)
  omega

/-- The starting-point side of the climb: $n = (1^k, u_B, \langle Y\rangle)$, $2^H \le Y < 2^{H+1}$. -/
lemma W_n_upper (R : Finset P) (hcl : ∀ s ∈ R, ∀ b, A.step s b ∈ R) (hst : A.start ∈ R)
    (k : ℕ) (uB : List Bool) (J H nb' Y : ℕ) (hY1 : 2 ^ H ≤ Y) (hY2 : Y < 2 ^ (H + 1))
    (hnb1 : nb' * J ≤ H) (hnb2 : H + 1 - nb' * J ≤ J) :
    A.W (ofBitsFrom (List.replicate k true) (ofBitsFrom uB Y)) ≤
      A.wsum A.start (List.replicate k true) + uB.length * wmax A +
        ∑ i ∈ Finset.range nb', fmaxS A R J (win J Y (0 + i * J)) + J * wmax A := by
  have hY0 : Y ≠ 0 := by have := Nat.one_le_two_pow (n := H); omega
  have hM0 : ofBitsFrom uB Y ≠ 0 := by
    rw [ofBitsFrom_eq]
    have : 0 < 2 ^ uB.length * Y := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hY0)
    omega
  unfold WAut.W
  rw [bits_ofBitsFrom _ hM0, bits_ofBitsFrom _ hY0, wsum_append, wsum_append]
  set s1 := A.runFrom A.start (List.replicate k true) with hs1
  set s2 := A.runFrom s1 uB with hs2def
  have hs2 : s2 ∈ R := runFrom_mem A R hcl _ _ (runFrom_mem A R hcl _ _ hst)
  have hlen : (Nat.bits Y).length = H + 1 :=
    le_antisymm (bits_len_le _ _ hY2) (bits_len_ge _ _ hY1)
  have hfull : Nat.bits Y = seg Y 0 (nb' * J + (H + 1 - nb' * J)) := by
    rw [← take_bits Y _ (by omega), List.take_of_length_le (by omega)]
  rw [hfull, seg_add, wsum_append]
  have h1 := wsum_le A s1 uB
  have h2 := block_upper A R hcl J Y nb' 0 s2 hs2
  have h3 := wsum_le A (A.runFrom s2 (seg Y 0 (nb' * J))) (seg Y (0 + nb' * J) (H + 1 - nb' * J))
  have hl3 : (seg Y (0 + nb' * J) (H + 1 - nb' * J)).length = H + 1 - nb' * J := by simp [seg]
  rw [hl3] at h3
  have h4 : (H + 1 - nb' * J) * wmax A ≤ J * wmax A := Nat.mul_le_mul_right _ hnb2
  omega

omit [Fintype P] in
lemma avgMin_eq (S : Finset P) (J : ℕ) :
    A.avgMin S J = ((∑ v : Fin J → Bool, fminS A S J v : ℕ) : ℝ) / 2 ^ J := by
  unfold WAut.avgMin
  rw [Nat.cast_sum]
  rfl

omit [Fintype P] in
lemma avgMax_eq (S : Finset P) (J : ℕ) :
    A.avgMax S J = ((∑ v : Fin J → Bool, fmaxS A S J v : ℕ) : ℝ) / 2 ^ J := by
  unfold WAut.avgMax
  rw [Nat.cast_sum]
  rfl

end FinP2

/-! ### The point $-1$ -/

lemma oddDen_neg_one : OddDen (-1) := by
  unfold OddDen
  rfl

lemma sig_neg_one : sig (-1) = -1 := by
  unfold sig par
  have : (-1 : ℚ).num = -1 := rfl
  rw [this]
  norm_num

lemma dig_neg_one (i : ℕ) : dig (-1) i = true := by
  unfold dig
  rw [Function.iterate_fixed sig_neg_one]
  have : (-1 : ℚ).num = -1 := rfl
  rw [this]
  decide

lemma wPref_neg_one {P : Type u} (A : WAut P) (k : ℕ) :
    A.wPref (dig (-1)) k = A.wsum A.start (List.replicate k true) := by
  unfold WAut.wPref
  congr 1
  simp only [dig_neg_one]
  exact List.ofFn_const k true

/-- Division by a power of 2 in the reals: if $J \le H$, then $2^H (S / 2^J) = 2^{H-J} S$. -/
lemma two_pow_mul_div (H J : ℕ) (hJH : J ≤ H) (S : ℝ) :
    (2 : ℝ) ^ H * (S / 2 ^ J) = 2 ^ (H - J) * S := by
  rw [show (2 : ℝ) ^ H = 2 ^ (H - J) * 2 ^ J by rw [← pow_add, Nat.sub_add_cancel hJH]]
  field_simp

/-! ### Parts of the climb -/

lemma rep_eq (k M : ℕ) : ofBitsFrom (List.replicate k true) M = 2 ^ k * (M + 1) - 1 := by
  rw [ofBitsFrom_eq, ofBitsFrom_replicate, List.length_replicate]
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [mul_add, mul_one]
  omega

/-- The end point of the climb: $T^k(1^k, u_B, \langle 2^H + j\rangle) = (u_B, \langle y_0 + 3^k j\rangle)$. -/
lemma climb_T (k Q3 H j y0 : ℕ) (uB : List Bool) (hQ3 : 3 ^ k = 2 ^ uB.length * Q3 + 1)
    (hy0 : y0 = Q3 * (ofBitsFrom uB 0 + 1) + 3 ^ k * 2 ^ H) :
    T^[k] (ofBitsFrom (List.replicate k true) (ofBitsFrom uB (2 ^ H + j))) =
      ofBitsFrom uB (y0 + 3 ^ k * j) := by
  have hMp : ofBitsFrom uB (2 ^ H + j) = ofBitsFrom uB 0 + 2 ^ uB.length * (2 ^ H + j) :=
    ofBitsFrom_eq _ _
  rw [rep_eq, T_iter_mul k _ (by omega) k le_rfl, Nat.sub_self, pow_zero, mul_one,
    ofBitsFrom_eq uB (y0 + 3 ^ k * j)]
  have key : 3 ^ k * (ofBitsFrom uB (2 ^ H + j) + 1) =
      ofBitsFrom uB 0 + 2 ^ uB.length * (y0 + 3 ^ k * j) + 1 := by
    rw [hMp, hy0, hQ3]
    ring
  omega

/-- The chain of the climb: if $k > X_0$, every intermediate value exceeds $X_0$. -/
lemma climb_chain (k X0 M : ℕ) (hk : X0 + 1 ≤ k) :
    X0 < ofBitsFrom (List.replicate k true) M ∧
      ∀ i, i < k → X0 < T^[i] (ofBitsFrom (List.replicate k true) M) := by
  rw [rep_eq]
  have hk2 : X0 + 2 ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    omega
  have h2k : 2 ^ k ≤ 2 ^ k * (M + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by omega, ?_⟩
  intro i hi
  rw [T_iter_mul k (M + 1) (by omega) i hi.le]
  have h1 : 2 ^ k ≤ 3 ^ i * 2 ^ (k - i) := by
    calc 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add]; congr 1; omega
      _ ≤ 3 ^ i * 2 ^ (k - i) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) i)
  have h2 : 2 ^ k * (M + 1) ≤ 3 ^ i * 2 ^ (k - i) * (M + 1) := Nat.mul_le_mul_right _ h1
  omega

/-- Properties of $a = \lfloor k\log_2 3\rfloor$ (by integer inequalities only). -/
lemma log_facts (k : ℕ) : ∃ a, 2 ^ a ≤ 3 ^ k ∧ 3 ^ k < 2 ^ (a + 1) ∧ 3 * k ≤ 2 * a + 1 := by
  set a := Nat.log 2 (3 ^ k) with hadef
  have ha1 : 2 ^ a ≤ 3 ^ k := Nat.pow_log_le_self 2 (by positivity)
  have ha2 : 3 ^ k < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨a, ha1, ha2, ?_⟩
  have h1 : 2 ^ (3 * k) ≤ 3 ^ (k * 2) := by
    rw [pow_mul, show k * 2 = 2 * k by ring, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) k
  have h2 : 3 ^ (k * 2) < 2 ^ ((a + 1) * 2) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left ha2 (by norm_num)
  have h3 : 3 * k < (a + 1) * 2 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (h1.trans_lt h2)
  omega

lemma div_mul_facts (X J : ℕ) (hJ : 1 ≤ J) : X / J * J ≤ X ∧ X + 1 ≤ X / J * J + J := by
  have h1 := Nat.div_mul_le_self X J
  have h2 := Nat.lt_div_mul_add (a := X) (b := J) (by omega)
  omega

/-- The error term: if $2^e \le N$, then $Jw(2N/2^e + 1) \le N\cdot 3J(w/2^e)$. -/
lemma err_le (J wm N e : ℕ) (hNe : 2 ^ e ≤ N) :
    ((J * wm : ℕ) : ℝ) * (2 * (N : ℝ) / 2 ^ e + 1) ≤ (N : ℝ) * (3 * (J : ℝ) * ((wm : ℝ) / 2 ^ e)) := by
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hNe' : (2 : ℝ) ^ e ≤ N := by exact_mod_cast hNe
  have hx : (1 : ℝ) ≤ (N : ℝ) / 2 ^ e := by rw [le_div_iff₀ h2e]; linarith
  have e1 : 2 * (N : ℝ) / 2 ^ e = 2 * ((N : ℝ) / 2 ^ e) := by ring
  have e2 : (N : ℝ) * (3 * (J : ℝ) * ((wm : ℝ) / 2 ^ e)) =
      (J : ℝ) * wm * (3 * ((N : ℝ) / 2 ^ e)) := by ring
  rw [e1, e2, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-- The sum over a block on the end-point side ($N = 2^{a+e+J}$, the multiplier $c$ with $2^a \le c < 2^{a+1}$, position $p \le 2a$). -/
lemma block_sum_lower (J : ℕ) (F : (Fin J → Bool) → ℕ) (Fm : ℕ) (hF : ∀ v, F v ≤ Fm)
    (y0 c a e p N : ℕ) (hN : N = 2 ^ (a + e + J)) (hc : Nat.Coprime 2 c)
    (ha1 : 2 ^ a ≤ c) (ha2 : c < 2 ^ (a + 1)) (hp : p ≤ 2 * a) :
    (N : ℝ) * (((∑ v, F v : ℕ) : ℝ) / 2 ^ J) - Fm * (2 * N / 2 ^ e + 1) ≤
      ((∑ j ∈ Finset.range N, F (win J (y0 + c * j) p) : ℕ) : ℝ) := by
  subst hN
  by_cases hex : p + J ≤ a + e + J
  · have herr : (0 : ℝ) ≤ Fm * (2 * ((2 ^ (a + e + J) : ℕ) : ℝ) / 2 ^ e + 1) := by positivity
    have h := sum_win_exact J F c y0 p (a + e + J) hc hex
    rw [h]
    have key : ((2 ^ (a + e + J) : ℕ) : ℝ) * (((∑ v, F v : ℕ) : ℝ) / 2 ^ J) =
        ((2 ^ (a + e + J - J) * ∑ v, F v : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact two_pow_mul_div _ J (by omega) _
    rw [key]
    linarith
  · have h1 : c * 2 ^ e ≤ 2 ^ p := by
      have : 2 ^ (a + 1) * 2 ^ e ≤ 2 ^ p := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have : c * 2 ^ e ≤ 2 ^ (a + 1) * 2 ^ e := Nat.mul_le_mul_right _ ha2.le
      omega
    have h2 : 2 ^ (p + J) * 2 ^ e ≤ c * 2 ^ (a + e + J) := by
      have : 2 ^ (p + J) * 2 ^ e ≤ 2 ^ a * 2 ^ (a + e + J) := by
        rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ a * 2 ^ (a + e + J) ≤ c * 2 ^ (a + e + J) := Nat.mul_le_mul_right _ ha1
      omega
    have hc1 : 1 ≤ c := le_trans Nat.one_le_two_pow ha1
    exact sum_win_approx J F Fm hF y0 c (2 ^ (a + e + J)) p e hc1 h1 h2

/-- The sum over a block on the starting-point side (exact). -/
lemma block_sum_eq (J : ℕ) (F : (Fin J → Bool) → ℕ) (H p N : ℕ) (hN : N = 2 ^ H)
    (hp : p + J ≤ H) :
    ((∑ j ∈ Finset.range N, F (win J (2 ^ H + j) p) : ℕ) : ℝ) =
      N * (((∑ v, F v : ℕ) : ℝ) / 2 ^ J) := by
  subst hN
  have h := sum_win_exact J F 1 (2 ^ H) p H (Nat.coprime_one_right 2) hp
  simp only [one_mul] at h
  rw [h]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact (two_pow_mul_div H J (by omega) _).symm

lemma sum_double_lower (N nb : ℕ) (f : ℕ → ℕ → ℕ) (G : ℕ → ℕ)
    (hG : ∀ j, j < N → ∑ i ∈ Finset.range nb, f i j ≤ G j) (L : ℝ)
    (hL : ∀ i, i < nb → L ≤ ((∑ j ∈ Finset.range N, f i j : ℕ) : ℝ)) :
    (nb : ℝ) * L ≤ ((∑ j ∈ Finset.range N, G j : ℕ) : ℝ) := by
  have h1 : ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range nb, f i j ≤ ∑ j ∈ Finset.range N, G j :=
    Finset.sum_le_sum (fun j hj => hG j (Finset.mem_range.mp hj))
  rw [Finset.sum_comm] at h1
  have h2 : ∑ i ∈ Finset.range nb, L ≤
      ∑ i ∈ Finset.range nb, ((∑ j ∈ Finset.range N, f i j : ℕ) : ℝ) :=
    Finset.sum_le_sum (fun i hi => hL i (Finset.mem_range.mp hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum] at h2
  have h3 := Nat.cast_le (α := ℝ) |>.mpr h1
  linarith

lemma sum_double_upper (N nb K : ℕ) (f : ℕ → ℕ → ℕ) (G : ℕ → ℕ)
    (hG : ∀ j, j < N → G j ≤ K + ∑ i ∈ Finset.range nb, f i j) (U : ℝ)
    (hU : ∀ i, i < nb → ((∑ j ∈ Finset.range N, f i j : ℕ) : ℝ) ≤ U) :
    ((∑ j ∈ Finset.range N, G j : ℕ) : ℝ) ≤ N * K + nb * U := by
  have h1 : ∑ j ∈ Finset.range N, G j ≤
      ∑ j ∈ Finset.range N, (K + ∑ i ∈ Finset.range nb, f i j) :=
    Finset.sum_le_sum (fun j hj => hG j (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_comm] at h1
  have h1' := Nat.cast_le (α := ℝ) |>.mpr h1
  rw [Nat.cast_add, Nat.cast_mul] at h1'
  have h2 : ∑ i ∈ Finset.range nb, ((∑ j ∈ Finset.range N, f i j : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range nb, U :=
    Finset.sum_le_sum (fun i hi => hU i (Finset.mem_range.mp hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum] at h2
  linarith

/-- The real estimate per block ($\varepsilon = g/36$, $72\delta \le g$). -/
lemma bracket (g ε δ aMin aMax w1 C C1 B0 a k nb nb' J e ℓ wm : ℝ)
    (hg : 0 < g) (hε : ε = g / 36) (hδ0 : 0 ≤ δ) (hδg : 72 * δ ≤ g)
    (haMin : J * (g - ε) ≤ aMin) (haMax : aMax ≤ J * (g + ε))
    (hnb0 : 0 ≤ nb) (hnb'0 : 0 ≤ nb') (ha0 : 0 ≤ a)
    (h1 : 2 * a ≤ nb * J) (h2 : nb * J ≤ 2 * a + J) (h3 : nb' * J ≤ a + e + J)
    (ha3 : 3 * k ≤ 2 * a + 1) (hw1 : w1 ≤ k * g + C1)
    (hB0 : B0 = 3 * J * δ + C1 + ℓ * wm + J * wm + (e + J) * (g + ε))
    (hk : B0 + 5 * g / 12 + C < k * g / 4) :
    C < nb * aMin - nb * (3 * J * δ) - w1 - ℓ * wm - J * wm - nb' * aMax := by
  have hge : 0 ≤ g - ε := by rw [hε]; linarith
  have hge' : 0 ≤ g + ε := by rw [hε]; linarith
  have i1 := mul_le_mul_of_nonneg_left haMin hnb0
  have i1' := mul_le_mul_of_nonneg_right h1 hge
  have i2 := mul_le_mul_of_nonneg_right h2 hδ0
  have i3 := mul_le_mul_of_nonneg_left haMax hnb'0
  have i3' := mul_le_mul_of_nonneg_right h3 hge'
  have i5 := mul_le_mul_of_nonneg_left hδg ha0
  have i6 := mul_le_mul_of_nonneg_right ha3 hg.le
  have i7 : a * ε = a * g / 36 := by rw [hε]; ring
  subst hB0
  linarith

lemma final_contra (N nb nb' aMin aMax K C D Em Sm Sn : ℝ) (hN0 : 0 < N) (hnb : 0 ≤ nb)
    (hM : nb * (N * aMin - Em) ≤ Sm) (hNs : Sn ≤ N * K + nb' * (N * aMax))
    (hR : Sm ≤ Sn + N * C) (hE : Em ≤ N * D)
    (hbr : C < nb * aMin - nb * D - K - nb' * aMax) : False := by
  have h1 := mul_le_mul_of_nonneg_left hE hnb
  have h2 := mul_lt_mul_of_pos_left hbr hN0
  linarith

/-- The content of step 7: counting along the family of climbs after the constants are fixed. -/
theorem climb_core {P : Type u} [Fintype P] (A : WAut P) (Sst R : Finset P)
    (hScl : ∀ s ∈ Sst, ∀ b, A.step s b ∈ Sst) (hRcl : ∀ s ∈ R, ∀ b, A.step s b ∈ R)
    (hstR : A.start ∈ R) (uB : List Bool) (huB : A.runFrom A.start uB ∈ Sst)
    (g ε δ C1 : ℝ) (e J k X0 C : ℕ) (hJ : 1 ≤ J)
    (hg : 0 < g) (hε : ε = g / 36) (hδ : δ = (wmax A : ℝ) / 2 ^ e) (hδg : 72 * δ ≤ g)
    (haMin : (J : ℝ) * (g - ε) ≤ A.avgMin Sst J) (haMax : A.avgMax R J ≤ J * (g + ε))
    (hw1 : (A.wsum A.start (List.replicate k true) : ℝ) ≤ k * g + C1)
    (hk1 : X0 + 1 ≤ k) (h3k : 3 ^ k ≡ 1 [MOD 2 ^ uB.length])
    (hkbig : 3 * J * δ + C1 + uB.length * (wmax A : ℝ) + J * (wmax A : ℝ) + (e + J) * (g + ε) +
      5 * g / 12 + C < k * g / 4) :
    ∃ n, X0 < n ∧ (∀ i, i < k → X0 < T^[i] n) ∧ A.W n + C < A.W (T^[k] n) := by
  obtain ⟨a, ha1, ha2, ha3⟩ := log_facts k
  obtain ⟨Q3, hQ3⟩ : ∃ Q3, 3 ^ k = 2 ^ uB.length * Q3 + 1 := by
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨Q3, hQ3⟩ := (Nat.modEq_iff_dvd' h1).mp h3k.symm
    exact ⟨Q3, by omega⟩
  obtain ⟨nb, hnb1, hnb2⟩ : ∃ nb, nb * J ≤ 2 * a + J ∧ 2 * a + 1 ≤ nb * J := by
    obtain ⟨h1, h2⟩ := div_mul_facts (2 * a + J) J hJ
    exact ⟨(2 * a + J) / J, h1, by omega⟩
  obtain ⟨H, hH⟩ : ∃ H, H = a + e + J := ⟨_, rfl⟩
  obtain ⟨nb', hnb'1, hnb'2⟩ : ∃ nb', nb' * J ≤ H ∧ H + 1 - nb' * J ≤ J := by
    obtain ⟨h1, h2⟩ := div_mul_facts H J hJ
    exact ⟨H / J, h1, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ H := ⟨_, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = Q3 * (ofBitsFrom uB 0 + 1) + 3 ^ k * 2 ^ H := ⟨_, rfl⟩
  have hc : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right _ (by norm_num)
  -- pointwise estimate
  have hT : ∀ j, T^[k] (ofBitsFrom (List.replicate k true) (ofBitsFrom uB (2 ^ H + j))) =
      ofBitsFrom uB (y0 + 3 ^ k * j) := fun j => climb_T k Q3 H j y0 uB hQ3 hy0
  have hWm : ∀ j, j < N → ∑ i ∈ Finset.range nb,
      fminS A Sst J (win J (y0 + 3 ^ k * j) (0 + i * J)) ≤ A.W (ofBitsFrom uB (y0 + 3 ^ k * j)) := by
    intro j _
    apply W_m_lower A Sst hScl uB huB J nb
    have h1 : 2 ^ (nb * J) ≤ 2 ^ a * 2 ^ H := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ a * 2 ^ H ≤ 3 ^ k * 2 ^ H := Nat.mul_le_mul_right _ ha1
    omega
  have hWn : ∀ j, j < N →
      A.W (ofBitsFrom (List.replicate k true) (ofBitsFrom uB (2 ^ H + j))) ≤
        (A.wsum A.start (List.replicate k true) + uB.length * wmax A + J * wmax A) +
          ∑ i ∈ Finset.range nb', fmaxS A R J (win J (2 ^ H + j) (0 + i * J)) := by
    intro j hj
    have hY2 : 2 ^ H + j < 2 ^ (H + 1) := by rw [pow_succ]; omega
    have := W_n_upper A R hRcl hstR k uB J H nb' (2 ^ H + j) (Nat.le_add_right _ _) hY2
      hnb'1 hnb'2
    omega
  -- sum over blocks
  have hL : ∀ i, i < nb → (N : ℝ) * A.avgMin Sst J - ((J * wmax A : ℕ) : ℝ) * (2 * N / 2 ^ e + 1) ≤
      ((∑ j ∈ Finset.range N, fminS A Sst J (win J (y0 + 3 ^ k * j) (0 + i * J)) : ℕ) : ℝ) := by
    intro i hi
    have hle : (i + 1) * J ≤ nb * J := Nat.mul_le_mul_right _ hi
    have hiJ : (i + 1) * J = i * J + J := by ring
    rw [avgMin_eq]
    exact block_sum_lower J (fminS A Sst J) (J * wmax A) (fminS_le_wmax A Sst J) y0 (3 ^ k) a e
      (0 + i * J) N (by rw [hN, hH]) hc ha1 ha2 (by omega)
  have hU : ∀ i, i < nb' →
      ((∑ j ∈ Finset.range N, fmaxS A R J (win J (2 ^ H + j) (0 + i * J)) : ℕ) : ℝ) ≤
        N * A.avgMax R J := by
    intro i hi
    have hle : (i + 1) * J ≤ nb' * J := Nat.mul_le_mul_right _ hi
    have hiJ : (i + 1) * J = i * J + J := by ring
    rw [avgMax_eq]
    exact le_of_eq (block_sum_eq J (fmaxS A R J) H (0 + i * J) N hN (by omega))
  have hsumM := sum_double_lower N nb
    (fun i j => fminS A Sst J (win J (y0 + 3 ^ k * j) (0 + i * J)))
    (fun j => A.W (ofBitsFrom uB (y0 + 3 ^ k * j))) hWm _ hL
  have hsumN := sum_double_upper N nb'
    (A.wsum A.start (List.replicate k true) + uB.length * wmax A + J * wmax A)
    (fun i j => fmaxS A R J (win J (2 ^ H + j) (0 + i * J)))
    (fun j => A.W (ofBitsFrom (List.replicate k true) (ofBitsFrom uB (2 ^ H + j)))) hWn _ hU
  -- by contradiction: assume $W(T^k n_j) \le W(n_j) + C$ for every $j$
  by_contra hcon
  have hle : ∀ j ∈ Finset.range N, A.W (ofBitsFrom uB (y0 + 3 ^ k * j)) ≤
      A.W (ofBitsFrom (List.replicate k true) (ofBitsFrom uB (2 ^ H + j))) + C := by
    intro j _
    obtain ⟨h1, h2⟩ := climb_chain k X0 (ofBitsFrom uB (2 ^ H + j)) hk1
    by_contra hlt
    exact hcon ⟨_, h1, h2, by rw [hT j]; exact not_le.mp hlt⟩
  have hsum : ∑ j ∈ Finset.range N, A.W (ofBitsFrom uB (y0 + 3 ^ k * j)) ≤
      ∑ j ∈ Finset.range N, A.W (ofBitsFrom (List.replicate k true) (ofBitsFrom uB (2 ^ H + j))) +
        N * C := by
    calc _ ≤ ∑ j ∈ Finset.range N,
          (A.W (ofBitsFrom (List.replicate k true) (ofBitsFrom uB (2 ^ H + j))) + C) :=
          Finset.sum_le_sum hle
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsumR := Nat.cast_le (α := ℝ) |>.mpr hsum
  rw [Nat.cast_add, Nat.cast_mul] at hsumR
  have hNe : 2 ^ e ≤ N := by rw [hN, hH]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have herr := err_le J (wmax A) N e hNe
  rw [← hδ] at herr
  have hbr := bracket g ε δ (A.avgMin Sst J) (A.avgMax R J) (A.wsum A.start (List.replicate k true))
    C C1 _ a k nb nb' J e uB.length (wmax A) hg hε (by rw [hδ]; positivity) hδg haMin haMax
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast (show 2 * a ≤ nb * J by omega)) (by exact_mod_cast hnb1)
    (by exact_mod_cast (show nb' * J ≤ a + e + J by omega)) (by exact_mod_cast ha3) hw1 rfl hkbig
  have hK : ((A.wsum A.start (List.replicate k true) + uB.length * wmax A + J * wmax A : ℕ) : ℝ) =
      (A.wsum A.start (List.replicate k true) : ℝ) + uB.length * wmax A + J * wmax A := by
    push_cast; ring
  have hN0 : (0 : ℝ) < N := by rw [hN]; positivity
  refine final_contra (N : ℝ) nb nb' (A.avgMin Sst J) (A.avgMax R J)
    ((A.wsum A.start (List.replicate k true) + uB.length * wmax A + J * wmax A : ℕ) : ℝ) C
    (3 * J * δ) _ _ _ hN0 (by positivity) hsumM hsumN hsumR herr ?_
  rw [hK]
  linarith

end UCM4

namespace WAut
variable {P : Type u} [Fintype P] (A : WAut P)

open UCM4 in
/-- Module `U_CM4`: step 7 (the climb) and the window lemma of the written proof. -/
theorem countMon_climb (hd : ∀ z : ℚ, OddDen z → ∃ S, A.Bottom S ∧ A.dens z ≤ A.gB S)
    {Sst : Finset P} (hS : A.Bottom Sst) (hpos : 0 < A.gB Sst)
    (hmax : ∀ S, A.Bottom S → A.gB S ≤ A.gB Sst) (X0 C : ℕ) :
    ∃ n J, X0 < n ∧ 1 ≤ J ∧ (∀ i, i < J → X0 < T^[i] n) ∧ A.W n + C < A.W (T^[J] n) := by
  classical
  set g := A.gB Sst with hg
  -- step 0: $d(-1) \le g$ and $W(1^k) \le kg + C_1$
  obtain ⟨C1, hC1⟩ := A.dens_spec oddDen_neg_one
  obtain ⟨S1, hS1, hd1⟩ := hd (-1) oddDen_neg_one
  have hdg : A.dens (-1) ≤ g := hd1.trans (hmax S1 hS1)
  have hw1 : ∀ k : ℕ, (A.wsum A.start (List.replicate k true) : ℝ) ≤ k * g + C1 := by
    intro k
    have h := hC1 k
    rw [wPref_neg_one, abs_le] at h
    have : (k : ℝ) * A.dens (-1) ≤ k * g := mul_le_mul_of_nonneg_left hdg (by positivity)
    linarith [h.2]
  -- the constants $\varepsilon = g/36$, $e$, $\delta = w_{\max}/2^e$
  set ε : ℝ := g / 36 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨e, he⟩ : ∃ e : ℕ, 72 * (wmax A : ℝ) ≤ 2 ^ e * g := by
    obtain ⟨e, he⟩ := exists_nat_gt (72 * (wmax A : ℝ) / g)
    refine ⟨e, ?_⟩
    have h2 : (e : ℝ) ≤ 2 ^ e := by exact_mod_cast (Nat.lt_two_pow_self).le
    rw [div_lt_iff₀ hpos] at he
    have h3 := mul_le_mul_of_nonneg_right h2 hpos.le
    linarith
  set δ : ℝ := (wmax A : ℝ) / 2 ^ e with hδ
  have hδg : 72 * δ ≤ g := by
    have h2e : (0 : ℝ) < 2 ^ e := by positivity
    rw [hδ, mul_div_assoc', div_le_iff₀ h2e]
    linarith
  -- the set of reachable states, and closedness of the bottom classes
  set R : Finset P := Finset.univ.filter (fun s => A.Reachable s) with hRdef
  have hRmem : ∀ s, s ∈ R ↔ A.Reachable s := by intro s; simp [hRdef]
  have hRcl : ∀ s ∈ R, ∀ b, A.step s b ∈ R := by
    intro s hs b
    rw [hRmem] at hs ⊢
    obtain ⟨w, hw⟩ := hs
    exact ⟨w ++ [b], by rw [runFrom_append, hw]; rfl⟩
  have hstR : A.start ∈ R := (hRmem _).mpr ⟨[], rfl⟩
  have hScl : ∀ s ∈ Sst, ∀ b, A.step s b ∈ Sst := hS.2.2.1
  -- fix the window length J by the ergodic estimate
  obtain ⟨J0, hJ0⟩ := A.lemmaE_all ε hε0
  have hEv : ∀ᶠ J : ℕ in Filter.atTop, g - ε < A.avgMin Sst J / J :=
    (A.lemmaE_bottom hS).2.eventually (lt_mem_nhds (by linarith))
  obtain ⟨J1, hJ1⟩ := Filter.eventually_atTop.mp hEv
  set J := max (max J0 J1) 1 with hJdef
  have hJ1' : 1 ≤ J := le_max_right _ _
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1'
  have haMin : (J : ℝ) * (g - ε) ≤ A.avgMin Sst J := by
    have := hJ1 J (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [lt_div_iff₀ hJpos] at this
    linarith
  have haMax : A.avgMax R J ≤ J * (g + ε) := by
    obtain ⟨S2, hS2, h2⟩ := hJ0 J (le_trans (le_max_left _ _) (le_max_left _ _)) R hRmem
    have h3 := hmax S2 hS2
    have : (J : ℝ) * (A.gB S2 + ε) ≤ J * (g + ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  clear_value J
  -- the entry word and $k$ (a multiple of $\varphi(2^\ell)$, with $3^k \equiv 1 \pmod{2^\ell}$)
  obtain ⟨uB, huB⟩ := hS.2.1
  have hφ : 1 ≤ Nat.totient (2 ^ uB.length) := Nat.totient_pos.mpr (by positivity)
  obtain ⟨t0, ht0⟩ := exists_nat_gt (4 * (3 * J * δ + C1 + uB.length * (wmax A : ℝ) +
    J * (wmax A : ℝ) + (e + J) * (g + ε) + 5 * g / 12 + C) / g)
  obtain ⟨k, hkdef⟩ : ∃ k, k = Nat.totient (2 ^ uB.length) * (t0 + X0 + 1) := ⟨_, rfl⟩
  have hk1 : t0 + X0 + 1 ≤ k := by rw [hkdef]; exact Nat.le_mul_of_pos_left _ hφ
  have h3k : 3 ^ k ≡ 1 [MOD 2 ^ uB.length] := by
    have h := Nat.ModEq.pow_totient (x := 3) (n := 2 ^ uB.length)
      (Nat.Coprime.pow_right _ (by norm_num))
    rw [hkdef, pow_mul]
    simpa using h.pow (t0 + X0 + 1)
  have hkbig : 3 * J * δ + C1 + uB.length * (wmax A : ℝ) + J * (wmax A : ℝ) + (e + J) * (g + ε) +
      5 * g / 12 + C < k * g / 4 := by
    have h1 : (t0 : ℝ) ≤ k := by exact_mod_cast (show t0 ≤ k by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [div_lt_iff₀ hpos] at ht0
    linarith
  obtain ⟨n, hn1, hn2, hn3⟩ := climb_core A Sst R hScl hRcl hstR uB huB g ε δ C1 e J k X0 C hJ1'
    hpos hε hδ hδg haMin haMax (hw1 k) (by omega) h3k hkbig
  exact ⟨n, k, hn1, by omega, hn2, hn3⟩

end WAut

end Collatz.Buchi.R3.Z01
