/-
Implementation of the module `U_MWT` (no markers of gaps in the proofs).
Steps 4 (windows, reading from the top) and 5 (a bottom class all of whose outputs are $\gamma$, reading from the top) of the argument reading from the top in the written proof.

**Note on imports**: besides `Defs`, `U_Win` and `U_Trap`, this file imports `U_MLam` and `U_MNon`.
`trap_of_monM` uses step 2 (`inLamM_nonempty`, module `U_MNon`) and step 3 (`inLamM_chain`, module `U_MLam`) of the written argument,
so it depends on Win, Trap, MLam and MNon. There is no cycle
(`U_MNon` and `U_MLam` do not import `U_MWT`; `U_MMain` imports `U_MWT`, `U_MNon` and `U_MLam`).

Route (auxiliary lemmas in the namespace `…Z01.UMWT`):
* `window_allM` (step 4): $\theta = N/(2^tD)$ (reduced, $D = 3^{\mu'}b_0$). With $c_p := 2^pN \bmod D$,
  the digit at position $t + p + 1$ is $[D \le 2c_p]$, and $c_{p+1} = 2c_p \bmod D$ (a copy of `step_div_mod` of the module `U_MQ`).
  $2^Jc_p = D\,v + c_{p+J}$ ($v$ is the value of the $J$ digits from position $t+p+1$ read from the top, `pow_mul_val`). Period $\varphi(D)$ (Euler).
  Covering: if $y \equiv c_0 \pmod E$, then $2^fc_0 \equiv y \pmod D$ (apply `two_pow_cover` of the module `U_PrimRoot` to
  $x := y\,c_0^{\varphi(D)-1}$; the direction "$c_{p+1} \equiv 2c_p$" of the written proof). The core of windows is a copy of `window_core` of the module `U_Win`
  (independent of the reading direction). The starting position $\pi_0$ of the periodic part in the written proof is $t + 1$.
* `trap_of_monM` (step 5): by steps 2 and 3, $\xi := \mathcal N(\theta_0/3^\mu) \in \Lambda^{\mathrm M}$, and the odd part of the denominator is
  $3^{\mu+c-d}b_0$. By the windows of step 4 and the lemma `count_good`, the set of states visited infinitely often by the run of $\xi$ has no outgoing transitions, and
  all its outputs are $\gamma$ (the argument of `trap_of_mon` of the module `U_Trap`, factored out into the lemma `trap_of_stream` about input streams
  and copied). The entering word is the first $e_2 + 1$ digits of $\xi$, and since $\lfloor\xi\rfloor = 1$ it starts with 1.
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_Win
import CollatzProof.Buchi.R3.Z01.U_Trap
import CollatzProof.Buchi.R3.Z01.U_MLam
import CollatzProof.Buchi.R3.Z01.U_MNon

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UMWT

/-! ### Floors and digits (a copy of auxiliary lemmas of the module `U_MQ`) -/

theorem floor_natdiv (x d : ℕ) (hd : 0 < d) : ⌊(x : ℚ) / d⌋₊ = x / d := by
  rw [Nat.floor_eq_iff (by positivity)]
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ hdq]
    exact_mod_cast Nat.div_mul_le_self x d
  · rw [div_lt_iff₀ hdq]
    have h1 := Nat.lt_div_mul_add (a := x) hd
    have h2 : ((x : ℕ) : ℚ) < ((x / d * d + d : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at h2
    linarith

theorem eq_num_div {θ : ℚ} (h0 : 0 ≤ θ) : θ = (θ.num.toNat : ℚ) / θ.den := by
  have h : (θ.num.toNat : ℤ) = θ.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0)
  have h' : (θ.num.toNat : ℚ) = (θ.num : ℚ) := by exact_mod_cast h
  rw [h', Rat.num_div_den]

theorem floor_pow_mul {θ : ℚ} (h0 : 0 ≤ θ) (i : ℕ) :
    ⌊(2 : ℚ) ^ i * θ⌋₊ = 2 ^ i * θ.num.toNat / θ.den := by
  have e : (2 : ℚ) ^ i * θ = ((2 ^ i * θ.num.toNat : ℕ) : ℚ) / (θ.den : ℕ) := by
    conv_lhs => rw [eq_num_div h0]
    push_cast
    ring
  rw [e, floor_natdiv _ _ θ.den_pos]

theorem mdig_eq {θ : ℚ} (h0 : 0 ≤ θ) (i : ℕ) :
    mdig θ i = decide (⌊(2 : ℚ) ^ i * θ⌋₊ % 2 = 1) := by
  unfold mdig
  rw [← Int.natCast_floor_eq_floor (by positivity)]
  have h : ∀ n : ℕ, ((n : ℤ) % 2 ≠ 0) ↔ (n % 2 = 1) := by intro n; omega
  exact decide_eq_decide.mpr (h _)

theorem step_div_mod (x d : ℕ) (hd : 0 < d) :
    (2 * x) / d % 2 = 2 * (x % d) / d % 2 ∧ (2 * x) % d = 2 * (x % d) % d := by
  have hx : 2 * x = 2 * (x % d) + d * (2 * (x / d)) := by
    have := Nat.div_add_mod x d
    rw [mul_left_comm]
    omega
  refine ⟨?_, ?_⟩
  · rw [hx, Nat.add_mul_div_left _ _ hd]
    omega
  · rw [hx, Nat.add_mul_mod_self_left]

/-- A doubling step: if $c < D$, then $\lfloor 2c/D\rfloor$ is $[D \le 2c]$, and $2c = D[D \le 2c] + (2c \bmod D)$. -/
theorem dbl_step {c D : ℕ} (hc : c < D) :
    (2 * c / D % 2 = 1 ↔ D ≤ 2 * c) ∧ 2 * c = D * (if D ≤ 2 * c then 1 else 0) + 2 * c % D := by
  have hdm := Nat.div_add_mod (2 * c) D
  rcases Nat.lt_or_ge (2 * c) D with h | h
  · have h0 : 2 * c / D = 0 := Nat.div_eq_of_lt h
    refine ⟨?_, ?_⟩
    · rw [h0]
      exact ⟨fun hx => absurd hx (by decide), fun hx => absurd hx (by omega)⟩
    · rw [h0] at hdm
      generalize 2 * c % D = r at hdm ⊢
      split_ifs <;> omega
  · have h1 : 2 * c / D = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [h1] at hdm
      generalize 2 * c % D = r at hdm ⊢
      split_ifs <;> omega

/-- Digits in the direction of reading from the top: if $\theta = N/(2^tD)$, the digit at position $t + p + 1$ is $[D \le 2c_p]$, $c_p = 2^pN \bmod D$. -/
theorem mdig_shift {θ : ℚ} (h0 : 0 ≤ θ) {t D : ℕ} (hD0 : 0 < D) (hD : θ.den = 2 ^ t * D) (p : ℕ) :
    mdig θ (t + p + 1) = decide (D ≤ 2 * (2 ^ p * θ.num.toNat % D)) := by
  rw [mdig_eq h0, floor_pow_mul h0, hD]
  have e : 2 ^ (t + p + 1) * θ.num.toNat = 2 ^ t * (2 * (2 ^ p * θ.num.toNat)) := by ring
  rw [e, Nat.mul_div_mul_left _ _ (by positivity : 0 < 2 ^ t), (step_div_mod _ _ hD0).1]
  exact decide_eq_decide.mpr (dbl_step (Nat.mod_lt _ hD0)).1

/-! ### Values read from the top -/

/-- The value read from the top (the first digit is the most significant): $\sum_{i<J} f(i)2^{J-1-i}$. -/
def mv (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | J + 1 => 2 * mv f J + (if f J then 1 else 0)

theorem mv_lt (f : ℕ → Bool) : ∀ J, mv f J < 2 ^ J
  | 0 => by simp [mv]
  | J + 1 => by
    have := mv_lt f J
    simp only [mv, pow_succ]
    split_ifs <;> omega

theorem mv_inj {f g : ℕ → Bool} : ∀ J, mv f J = mv g J → ∀ i, i < J → f i = g i
  | 0 => fun _ i hi => absurd hi (Nat.not_lt_zero _)
  | J + 1 => by
    intro h i hi
    simp only [mv] at h
    have htop : f J = g J := by
      cases hf : f J <;> cases hg : g J
      · rfl
      · rw [hf, hg] at h; simp at h; omega
      · rw [hf, hg] at h; simp at h; omega
      · rfl
    have hrest : mv f J = mv g J := by
      rw [htop] at h
      split_ifs at h <;> omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact mv_inj J hrest i hi
    · exact htop

/-- $2^Jc_p = D\,v + c_{p+J}$ ($c_p = 2^pN \bmod D$, and $v$ is the value of $[D \le 2c_{p+i}]$ ($i < J$) read from the top). -/
theorem pow_mul_val {D N : ℕ} (hD : 0 < D) (p : ℕ) : ∀ J,
    2 ^ J * (2 ^ p * N % D) =
      D * mv (fun i => decide (D ≤ 2 * (2 ^ (p + i) * N % D))) J + 2 ^ (p + J) * N % D
  | 0 => by simp [mv]
  | J + 1 => by
    have ih := pow_mul_val (N := N) hD p J
    have hc : 2 ^ (p + J) * N % D < D := Nat.mod_lt _ hD
    have hs := (dbl_step hc).2
    have hsucc : 2 ^ (p + (J + 1)) * N % D = 2 * (2 ^ (p + J) * N % D) % D := by
      rw [show 2 ^ (p + (J + 1)) * N = 2 * (2 ^ (p + J) * N) by ring, (step_div_mod _ _ hD).2]
    rw [hsucc]
    simp only [mv, decide_eq_true_eq]
    generalize mv (fun i => decide (D ≤ 2 * (2 ^ (p + i) * N % D))) J = V at ih ⊢
    generalize 2 ^ (p + J) * N % D = c at ih hs ⊢
    generalize (if D ≤ 2 * c then 1 else 0) = b at hs ⊢
    generalize 2 * c % D = r at hs ⊢
    generalize 2 ^ p * N % D = x at ih ⊢
    rw [pow_succ]
    calc 2 ^ J * 2 * x = 2 * (2 ^ J * x) := by ring
      _ = 2 * (D * V + c) := by rw [ih]
      _ = 2 * (D * V) + 2 * c := by ring
      _ = 2 * (D * V) + (D * b + r) := by rw [hs]
      _ = D * (2 * V + b) + r := by ring

/-! ### Lemmas on remainders (a copy of auxiliary lemmas of the module `U_Win`) -/

theorem eq_of_modEq_lt {D x y : ℕ} (h : x ≡ y [MOD D]) (hx : x < D) (hy : y < D) : x = y := by
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem coprime_two {D : ℕ} (hD : D % 2 = 1) : Nat.Coprime 2 D :=
  Nat.coprime_comm.mp (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hD))

theorem coprime_of_modEq {b0 μ' β y c0 : ℕ} (hμ : β + 1 ≤ μ')
    (hc : Nat.Coprime c0 (3 ^ μ' * b0)) (hy : y ≡ c0 [MOD 3 ^ (β + 1) * b0]) :
    Nat.Coprime y (3 ^ μ' * b0) := by
  have hED : 3 ^ (β + 1) * b0 ∣ 3 ^ μ' * b0 := Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 hμ) b0
  have hcE : Nat.Coprime c0 (3 ^ (β + 1) * b0) := Nat.Coprime.coprime_dvd_right hED hc
  have hyE : Nat.Coprime y (3 ^ (β + 1) * b0) := by
    unfold Nat.Coprime; rw [hy.gcd_eq]; exact hcE
  have h3 : Nat.Coprime y 3 :=
    Nat.Coprime.coprime_dvd_right (Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) b0) hyE
  have hb : Nat.Coprime y b0 := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) hyE
  exact Nat.Coprime.mul_right (Nat.Coprime.pow_right μ' h3) hb

/-- The exponent for covering (in the direction of reading from the top, $c_{p+1} \equiv 2c_p$): if $y \equiv c_0 \pmod E$ and $c_0$ is coprime to $D$,
there is $f$ with $2^fc_0 \equiv y \pmod D$ (apply `two_pow_cover` to $x := y\,c_0^{\varphi(D)-1}$). -/
theorem exists_two_pow_mul_dbl {b0 μ' y c0 : ℕ} (hb : b0 % 2 = 1) (h3 : ¬ 3 ∣ b0)
    (hμ : padicValNat 3 (orderOf (2 : ZMod b0)) + 1 ≤ μ')
    (hc : Nat.Coprime c0 (3 ^ μ' * b0))
    (hy : y ≡ c0 [MOD 3 ^ (padicValNat 3 (orderOf (2 : ZMod b0)) + 1) * b0]) :
    ∃ f, 2 ^ f * c0 ≡ y [MOD 3 ^ μ' * b0] := by
  set β := padicValNat 3 (orderOf (2 : ZMod b0)) with hβ
  set D := 3 ^ μ' * b0 with hDdef
  set E := 3 ^ (β + 1) * b0 with hEdef
  have hED : E ∣ D := Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 hμ) b0
  have hb0 : 0 < b0 := by omega
  have hD0 : 0 < D := by positivity
  have hP : 0 < Nat.totient D := Nat.totient_pos.mpr hD0
  have hcP : c0 ^ Nat.totient D ≡ 1 [MOD D] := Nat.ModEq.pow_totient hc
  have hpow : c0 ^ (Nat.totient D - 1) * c0 = c0 ^ Nat.totient D := by
    rw [← pow_succ, Nat.sub_add_cancel hP]
  have hx : y * c0 ^ (Nat.totient D - 1) ≡ 1 [MOD E] := by
    have h1 : y * c0 ^ (Nat.totient D - 1) ≡ c0 * c0 ^ (Nat.totient D - 1) [MOD E] :=
      hy.mul_right _
    have h2 : c0 * c0 ^ (Nat.totient D - 1) = c0 ^ Nat.totient D := by rw [mul_comm, hpow]
    rw [h2] at h1
    exact h1.trans (hcP.of_dvd hED)
  obtain ⟨f, hf⟩ := two_pow_cover hb h3 hμ hx
  refine ⟨f, ?_⟩
  have h1 : 2 ^ f * c0 ≡ y * c0 ^ (Nat.totient D - 1) * c0 [MOD D] := hf.mul_right c0
  rw [mul_assoc, hpow] at h1
  have h2 : y * c0 ^ Nat.totient D ≡ y * 1 [MOD D] := hcP.mul_left y
  rw [mul_one] at h2
  exact h1.trans h2

/-! ### The core of windows (a copy of `interval_hit` and `window_core` of the module `U_Win`, independent of the reading direction) -/

/-- An interval $(VD/T, (V+1)D/T)$ of length greater than $E + 1$ contains integers of every class modulo $E$. -/
theorem interval_hit {D E T V c0 : ℕ} (hE : 0 < E) (hT : 0 < T) (hV : V < T) (hD : T * (E + 1) < D) :
    ∃ y, 0 < y ∧ y < D ∧ y ≡ c0 [MOD E] ∧ V * D < T * y ∧ T * y < (V + 1) * D := by
  set X := V * D / T with hXdef
  set r := (c0 + (E - 1) * (X + 1)) % E with hrdef
  have hX1 : T * X ≤ V * D := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hX2 : V * D < T * (X + 1) := Nat.lt_mul_div_succ _ hT
  have hr : r < E := Nat.mod_lt _ hE
  have hTr : T * (r + 1) ≤ T * E := Nat.mul_le_mul_left T hr
  have hVT : (V + 1) * D ≤ T * D := Nat.mul_le_mul_right D hV
  refine ⟨X + 1 + r, by positivity, ?_, ?_, ?_, ?_⟩
  · have : T * (X + 1 + r) < T * D := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  · have h1 : r ≡ c0 + (E - 1) * (X + 1) [MOD E] := Nat.mod_modEq _ _
    have h2 : X + 1 + r ≡ X + 1 + (c0 + (E - 1) * (X + 1)) [MOD E] := h1.add_left _
    have e : X + 1 + (c0 + (E - 1) * (X + 1)) = c0 + E * (X + 1) := by
      obtain ⟨E', rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [e] at h2
    refine h2.trans ?_
    unfold Nat.ModEq
    exact Nat.add_mul_mod_self_left _ _ _
  · nlinarith
  · nlinarith

/-- The core of windows: if the sequence of values $c$ "takes every value in $(0, D)$ congruent to $c_{\pi_0}$ modulo $E$ at arbitrarily late positions", then
when $2^J(E+1) < D$, for every $V < 2^J$ there are arbitrarily late positions $p$ with $VD < 2^Jc_p < (V+1)D$. -/
theorem window_core {c : ℕ → ℕ} {D E p0 J : ℕ} (hE : 0 < E) (hJ : 2 ^ J * (E + 1) < D)
    (hcov : ∀ y, 0 < y → y < D → y ≡ c p0 [MOD E] → ∀ q, ∃ p, q ≤ p ∧ p0 ≤ p ∧ c p = y)
    {V : ℕ} (hV : V < 2 ^ J) (q : ℕ) :
    ∃ p, q ≤ p ∧ p0 ≤ p ∧ V * D < 2 ^ J * c p ∧ 2 ^ J * c p < (V + 1) * D := by
  obtain ⟨y, hy0, hyD, hyE, h1, h2⟩ := interval_hit (c0 := c p0) hE (by positivity) hV hJ
  obtain ⟨p, hq, hp0, hcp⟩ := hcov y hy0 hyD hyE q
  exact ⟨p, hq, hp0, by rw [hcp]; exact h1, by rw [hcp]; exact h2⟩

/-! ### Runs (a copy of auxiliary lemmas of the module `U_Trap`) -/

section Gen
variable {Q : Type u} {Γ : Type v} (M : LTrans Q Γ)

theorem runFrom_append : ∀ (q : Q) (a b : List Bool), M.runFrom q (a ++ b) = M.runFrom (M.runFrom q a) b
  | _, [], _ => rfl
  | q, x :: a, b => runFrom_append (M.step q x) a b

theorem goodRun_append (S : Set Q) (γ : Γ) : ∀ (q : Q) (a b : List Bool),
    GoodRun M S γ q (a ++ b) ↔ GoodRun M S γ q a ∧ GoodRun M S γ (M.runFrom q a) b
  | q, [], b => by simp [GoodRun, LTrans.runFrom]
  | q, x :: a, b => by
    simp only [List.cons_append, GoodRun, LTrans.runFrom]
    rw [goodRun_append S γ (M.step q x) a b]
    tauto

/-- A path along the run on an infinite input. -/
theorem runFrom_range (s : ℕ → Bool) (i : ℕ) : ∀ L,
    M.runFrom (stState M s i) ((List.range L).map (fun k => s (i + k))) = stState M s (i + L)
  | 0 => rfl
  | L + 1 => by
    rw [List.range_succ, List.map_append, runFrom_append, runFrom_range s i L]
    rfl

/-- Pigeonhole: a path shrinks to length at most $\lvert Q\rvert - 1$. -/
theorem exists_short [Fintype Q] (q p : Q) (w : List Bool) (hw : M.runFrom q w = p) :
    ∃ w', M.runFrom q w' = p ∧ w'.length < Fintype.card Q := by
  induction hL : w.length using Nat.strong_induction_on generalizing w with
  | _ L ih =>
    by_cases hlt : L < Fintype.card Q
    · exact ⟨w, hw, hL ▸ hlt⟩
    · have hcard : Fintype.card Q < Fintype.card (Fin (L + 1)) := by simp; omega
      obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (L + 1) => M.runFrom q (w.take k)) hcard
      have hcut : ∀ i j : ℕ, i < j → j ≤ L → M.runFrom q (w.take i) = M.runFrom q (w.take j) →
          ∃ w', M.runFrom q w' = p ∧ w'.length < Fintype.card Q := by
        intro i j hij hjL he
        have h1 : M.runFrom q (w.take i ++ w.drop j) = p := by
          rw [runFrom_append, he, ← runFrom_append, List.take_append_drop]; exact hw
        have h2 : (w.take i ++ w.drop j).length < L := by
          simp only [List.length_append, List.length_take, List.length_drop]; omega
        exact ih _ h2 _ h1 rfl
      have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hxy' with h | h
      · exact hcut x y h (by omega) hf
      · exact hcut y x h (by omega) hf.symm

/-- If the tail of the run stays in `S` and the output is `γ`, the finite words read from the tail are good. -/
theorem good_of_tail (s : ℕ → Bool) (S : Set Q) (γ : Γ) {e e2 : ℕ}
    (hS : ∀ i, e2 ≤ i → stState M s i ∈ S) (hγ : ∀ i, e ≤ i → stOut M s i = some γ) :
    ∀ L p, e ≤ p → e2 ≤ p → GoodRun M S γ (stState M s p) (List.ofFn (fun i : Fin L => s (p + i)))
  | 0, _, _, _ => by simp [GoodRun]
  | L + 1, p, h1, h2 => by
    rw [List.ofFn_succ]
    have ih := good_of_tail s S γ hS hγ L (p + 1) (by omega) (by omega)
    have e1 : (fun i : Fin L => s (p + ((Fin.succ i : Fin (L + 1)) : ℕ))) =
        (fun i : Fin L => s (p + 1 + i)) := by
      funext i; congr 1; simp only [Fin.val_succ]; omega
    simp only [Fin.val_zero, add_zero]
    rw [e1]
    exact ⟨hS (p + 1) (by omega), hγ p h1, ih⟩

end Gen

/-- Bernoulli type: $a^h(a+h) \le a(a+1)^h$. -/
theorem bern (a : ℕ) : ∀ h, a ^ h * (a + h) ≤ a * (a + 1) ^ h
  | 0 => by simp
  | h + 1 => by
    have ih := bern a h
    have h1 : a * (a + (h + 1)) ≤ (a + 1) * (a + h) := by nlinarith
    calc a ^ (h + 1) * (a + (h + 1)) = a ^ h * (a * (a + (h + 1))) := by ring
      _ ≤ a ^ h * ((a + 1) * (a + h)) := Nat.mul_le_mul_left _ h1
      _ = (a + 1) * (a ^ h * (a + h)) := by ring
      _ ≤ (a + 1) * (a * (a + 1) ^ h) := Nat.mul_le_mul_left _ ih
      _ = a * (a + 1) ^ (h + 1) := by ring

/-- If $h := n(2^n-1) + 1$, then $n(2^n-1)^h < 2^{hn}$. -/
theorem count_lt {n : ℕ} (hn : 1 ≤ n) :
    n * (2 ^ n - 1) ^ (n * (2 ^ n - 1) + 1) < 2 ^ ((n * (2 ^ n - 1) + 1) * n) := by
  set a := 2 ^ n - 1 with ha
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have ha1 : 1 ≤ a := by omega
  have hpow : 2 ^ ((n * a + 1) * n) = (a + 1) ^ (n * a + 1) := by
    rw [mul_comm, pow_mul, ha, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ n)]
  rw [hpow]
  have hb := bern a (n * a + 1)
  have hapos : 0 < a ^ (n * a + 1) := Nat.pos_of_ne_zero (by positivity)
  have h3 : a * (n * a ^ (n * a + 1)) < a ^ (n * a + 1) * (a + (n * a + 1)) := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h3 hb)

/-! ### The body of the trapping lemma of the written proof (for input streams, independent of the reading direction) -/

open Classical in
/-- If the input stream `s` is periodic from position `p0`, every word of length $h\lvert Q\rvert$ occurs from `p0` on,
$\lvert Q\rvert(2^{\lvert Q\rvert}-1)^h < 2^{h\lvert Q\rvert}$, and the output is `γ` from position `e` on, then the set `B` of states visited infinitely often by the run
contains the run from some position on, has no outgoing transitions, and all its outputs are `γ`. -/
theorem trap_of_stream {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    (s : ℕ → Bool) {p0 P e : ℕ} {γ : Γ} (hP : 0 < P) (hper : ∀ i, p0 ≤ i → s (i + P) = s i) (h : ℕ)
    (hcount : Fintype.card Q * (2 ^ Fintype.card Q - 1) ^ h < 2 ^ (h * Fintype.card Q))
    (hwin : ∀ v : List Bool, v.length = h * Fintype.card Q →
      ∃ p, p0 ≤ p ∧ ∀ i, i < h * Fintype.card Q → s (p + i) = v.getD i false)
    (hγ : ∀ i, e ≤ i → stOut M s i = some γ) :
    ∃ (B : Set Q) (e2 : ℕ), (∀ i, e2 ≤ i → stState M s i ∈ B) ∧
      ∀ q ∈ B, ∀ b, M.step q b ∈ B ∧ M.out q b = some γ := by
  set ℓ := h * Fintype.card Q with hℓdef
  have hperk : ∀ k i, p0 ≤ i → s (i + k * P) = s i := by
    intro k
    induction k with
    | zero => intro i _; simp
    | succ k ih =>
      intro i hi
      rw [show i + (k + 1) * P = (i + k * P) + P by ring, hper _ (by nlinarith), ih i hi]
  -- the set of states visited infinitely often
  set st : ℕ → Q := stState M s with hstdef
  set S : Set Q := {q | ∀ N, ∃ i, N ≤ i ∧ st i = q} with hSdef
  have hfin : ∃ e2, ∀ i, e2 ≤ i → st i ∈ S := by
    have hq : ∀ q : Q, ∃ N, ∀ i, N ≤ i → st i = q → q ∈ S := by
      intro q
      by_cases hqS : q ∈ S
      · exact ⟨0, fun _ _ _ => hqS⟩
      · have hqS' : ¬ ∀ N, ∃ i, N ≤ i ∧ st i = q := hqS
        obtain ⟨N, hN⟩ := not_forall.mp hqS'
        exact ⟨N, fun i hi hst => absurd ⟨i, hi, hst⟩ hN⟩
    choose N hN using hq
    exact ⟨Finset.univ.sup N, fun i hi =>
      hN (st i) i (le_trans (Finset.le_sup (Finset.mem_univ _)) hi) rfl⟩
  obtain ⟨e2, he2⟩ := hfin
  refine ⟨S, e2, he2, ?_⟩
  by_contra hbad
  obtain ⟨p, hp, b, hpb⟩ : ∃ p ∈ S, ∃ b, ¬ (M.step p b ∈ S ∧ M.out p b = some γ) := by
    by_contra hh
    exact hbad (fun q hq b => by_contra (fun hc => hh ⟨q, hq, b, hc⟩))
  -- a bad word for each `q ∈ S`
  have hkill : ∀ q ∈ S, ∃ w : List Bool, w.length ≤ Fintype.card Q ∧ ¬ GoodRun M S γ q w := by
    intro q hq
    obtain ⟨i, hi, hqi⟩ := hq e2
    obtain ⟨j, hj, hpj⟩ := hp i
    have hpath := runFrom_range M s i (j - i)
    rw [show i + (j - i) = j by omega, ← hstdef, hqi, hpj] at hpath
    obtain ⟨w', hw', hlen⟩ := exists_short M q p _ hpath
    refine ⟨w' ++ [b], by simp; omega, ?_⟩
    rw [goodRun_append, hw']
    rintro ⟨_, hg⟩
    exact hpb ⟨hg.1, hg.2.1⟩
  -- every word is good
  have hall : ∀ w : Fin ℓ → Bool, ∃ q ∈ S, GoodRun M S γ q (List.ofFn w) := by
    intro w
    obtain ⟨q, hq0, hq⟩ := hwin (List.ofFn w) (by simp)
    set q' := q + (e + e2) * P with hq'def
    have hq'e : e ≤ q' := by nlinarith
    have hq'e2 : e2 ≤ q' := by nlinarith
    refine ⟨st q', he2 q' hq'e2, ?_⟩
    have hg := good_of_tail M s S γ he2 hγ ℓ q' hq'e hq'e2
    have heq : (fun i : Fin ℓ => s (q' + i)) = w := by
      funext i
      rw [show q' + (i : ℕ) = (q + i) + (e + e2) * P by ring, hperk _ _ (by omega), hq i i.isLt]
      simp
    rw [heq] at hg
    exact hg
  have hcg := count_good M S γ hkill h
  have hcardall : Nat.card {v : Fin (h * Fintype.card Q) → Bool //
      ∃ q ∈ S, GoodRun M S γ q (List.ofFn v)} = 2 ^ ℓ := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  rw [hcardall] at hcg
  exact (not_le.mpr hcount) hcg

end UMWT

section MUnits
variable {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ]

open UMWT in
/-- Module `U_MWT`: step 4 (windows, reading from the top) of the argument reading from the top in the written proof. -/
theorem window_allM {θ : ℚ} (h1 : 1 ≤ θ) {t b0 μ' J : ℕ} (hb : b0 % 2 = 1) (h3 : ¬ 3 ∣ b0)
    (hμ : padicValNat 3 (orderOf (2 : ZMod b0)) + 1 ≤ μ') (hD : θ.den = 2 ^ t * (3 ^ μ' * b0))
    (hJ : 2 ^ J * (3 ^ (padicValNat 3 (orderOf (2 : ZMod b0)) + 1) * b0 + 1) < 3 ^ μ' * b0) :
    ∃ p0 P, 0 < P ∧ (∀ i, p0 ≤ i → mdig θ (i + P) = mdig θ i) ∧
      ∀ v : List Bool, v.length = J → ∃ p, p0 ≤ p ∧ ∀ i, i < J → mdig θ (p + i) = v.getD i false := by
  set β := padicValNat 3 (orderOf (2 : ZMod b0)) with hβ
  set D := 3 ^ μ' * b0 with hDdef
  set E := 3 ^ (β + 1) * b0 with hEdef
  have hb0 : 0 < b0 := by omega
  have hE : 0 < E := by positivity
  have hD0 : 0 < D := by positivity
  have hDodd : D % 2 = 1 := by
    rw [hDdef, Nat.mul_mod, Nat.pow_mod]; simp [hb]
  have h0 : (0 : ℚ) ≤ θ := by linarith
  have hdig := mdig_shift h0 hD0 hD
  -- the numerator is coprime to the denominator
  have hcopN : Nat.Coprime θ.num.toNat D := by
    have hnn : 0 ≤ θ.num := Rat.num_nonneg.mpr h0
    have e : θ.num.toNat = θ.num.natAbs := by
      have h1 := Int.toNat_of_nonneg hnn
      have h2 := Int.natAbs_of_nonneg hnn
      omega
    rw [e]
    exact Nat.Coprime.coprime_dvd_right (by rw [hD]; exact Dvd.intro_left _ rfl) θ.reduced
  generalize θ.num.toNat = N at hdig hcopN
  set c : ℕ → ℕ := fun p => 2 ^ p * N % D with hcdef
  have hclt : ∀ p, c p < D := fun p => Nat.mod_lt _ hD0
  have hc0 : Nat.Coprime (c 0) D := by
    simp only [hcdef, pow_zero, one_mul]
    unfold Nat.Coprime
    rw [(Nat.mod_modEq N D).gcd_eq]
    exact hcopN
  have hcmod : ∀ p, c p ≡ 2 ^ p * c 0 [MOD D] := by
    intro p
    simp only [hcdef, pow_zero, one_mul]
    exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq N D).symm.mul_left _)
  have hφ : 2 ^ Nat.totient D ≡ 1 [MOD D] := Nat.ModEq.pow_totient (coprime_two hDodd)
  have hcper : ∀ p, c (p + Nat.totient D) = c p := by
    intro p
    have h1 : 2 ^ (p + Nat.totient D) * N = 2 ^ Nat.totient D * (2 ^ p * N) := by
      rw [pow_add]; ring
    have h2 : 2 ^ Nat.totient D * (2 ^ p * N) ≡ 1 * (2 ^ p * N) [MOD D] := hφ.mul_right _
    rw [one_mul] at h2
    show 2 ^ (p + Nat.totient D) * N % D = 2 ^ p * N % D
    rw [h1]
    exact h2
  -- covering
  have hcov : ∀ y, 0 < y → y < D → y ≡ c 0 [MOD E] → ∀ q, ∃ p, q ≤ p ∧ 0 ≤ p ∧ c p = y := by
    intro y _ hyD hyE q
    obtain ⟨f, hf⟩ := exists_two_pow_mul_dbl hb h3 hμ hc0 hyE
    have hP : 0 < Nat.totient D := Nat.totient_pos.mpr hD0
    set k := f + q * Nat.totient D with hk
    have hkq : q ≤ k := by
      have : q ≤ q * Nat.totient D := Nat.le_mul_of_pos_right q hP
      omega
    have hPq : (2 ^ Nat.totient D) ^ q ≡ 1 [MOD D] := by
      have := hφ.pow q
      rwa [one_pow] at this
    have h2 : 2 ^ k * c 0 ≡ y [MOD D] := by
      have e : 2 ^ k * c 0 = (2 ^ Nat.totient D) ^ q * (2 ^ f * c 0) := by
        rw [hk, pow_add, pow_mul]; ring
      rw [e]
      have := hPq.mul_right (2 ^ f * c 0)
      rw [one_mul] at this
      exact this.trans hf
    exact ⟨k, hkq, Nat.zero_le _, eq_of_modEq_lt ((hcmod k).trans h2) (hclt k) hyD⟩
  refine ⟨t + 1, Nat.totient D, Nat.totient_pos.mpr hD0, ?_, ?_⟩
  · intro i hi
    obtain ⟨p, rfl⟩ : ∃ p, i = t + p + 1 := ⟨i - t - 1, by omega⟩
    rw [show t + p + 1 + Nat.totient D = t + (p + Nat.totient D) + 1 by ring, hdig, hdig]
    exact congrArg (fun x => decide (D ≤ 2 * x)) (hcper p)
  · intro v hv
    set V := mv (fun i => v.getD i false) J with hVdef
    have hVlt : V < 2 ^ J := mv_lt _ J
    have hJ' : 2 ^ J * (E + 1) < D := hJ
    obtain ⟨p, -, -, hlo, hhi⟩ := window_core hE hJ' hcov hVlt 0
    have hval := pow_mul_val (N := N) hD0 p J
    set W := mv (fun i => decide (D ≤ 2 * (2 ^ (p + i) * N % D))) J with hWdef
    have hcpJ : 2 ^ (p + J) * N % D < D := Nat.mod_lt _ hD0
    have hcp : c p = 2 ^ p * N % D := rfl
    rw [hcp, hval] at hlo hhi
    clear_value W
    generalize 2 ^ (p + J) * N % D = r at hlo hhi hcpJ
    have hWV : W = V := by
      have hle : W ≤ V := by
        by_contra hc
        have : D * (V + 1) ≤ D * W := Nat.mul_le_mul_left D (by omega)
        nlinarith
      have hge : V ≤ W := by
        by_contra hc
        have : D * (W + 1) ≤ D * V := Nat.mul_le_mul_left D (by omega)
        nlinarith
      omega
    refine ⟨t + p + 1, by omega, ?_⟩
    intro i hi
    rw [show t + p + 1 + i = t + (p + i) + 1 by ring, hdig]
    rw [hWdef, hVdef] at hWV
    exact mv_inj J hWV i hi

open UMWT Classical in
/-- The trap: step 5 of the argument reading from the top in the written proof. -/
theorem trap_of_monM (M : LTrans Q Γ) {X0 : ℕ} (hM : MonLam M true X0)
    (hU : RunsUnbounded M true) : Trap M true := by
  -- steps 2 and 3: a point of $\Lambda^{\mathrm M}$, and the chain with powers of 3 accumulated in the denominator
  obtain ⟨θ0, hθ0⟩ := inLamM_nonempty M hM hU
  obtain ⟨b0, c, d, hb0, hb03, hch⟩ := inLamM_chain M hM hθ0
  have hb0pos : 0 < b0 := by omega
  set β := padicValNat 3 (orderOf (2 : ZMod b0)) with hβ
  set E := 3 ^ (β + 1) * b0 with hEdef
  set n := Fintype.card Q with hndef
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  set h := n * (2 ^ n - 1) + 1 with hhdef
  have hcount : n * (2 ^ n - 1) ^ h < 2 ^ (h * n) := count_lt hn
  set μ := d + 2 ^ (h * n) * (E + 1) + β + 1 with hμdef
  obtain ⟨hIn, t, hden⟩ := hch μ (by omega)
  set ξ := Nrm (θ0 / 3 ^ μ) with hξdef
  have hμ' : μ + c - d = c + 2 ^ (h * n) * (E + 1) + β + 1 := by omega
  have hJ : 2 ^ (h * n) * (E + 1) < 3 ^ (μ + c - d) * b0 := by
    rw [hμ']
    have h1 : c + 2 ^ (h * n) * (E + 1) + β + 1 < 3 ^ (c + 2 ^ (h * n) * (E + 1) + β + 1) :=
      Nat.lt_pow_self (by norm_num)
    have h2 : 3 ^ (c + 2 ^ (h * n) * (E + 1) + β + 1) ≤
        3 ^ (c + 2 ^ (h * n) * (E + 1) + β + 1) * b0 := Nat.le_mul_of_pos_right _ hb0pos
    omega
  -- step 4: windows
  obtain ⟨p0, P, hP, hper, hwin⟩ := window_allM hIn.1 hb0 hb03 (by omega) hden hJ
  obtain ⟨e, γ, hγ⟩ := hIn.2.2.2
  -- the body of the trapping lemma
  obtain ⟨B, e2, hB, hcl⟩ := trap_of_stream M (mdig ξ) hP hper h hcount hwin hγ
  -- the first digit is 1
  have hm0 : mdig ξ 0 = true := by
    unfold mdig
    have hfl : ⌊(2 : ℚ) ^ 0 * ξ⌋ = 1 := by
      rw [pow_zero, one_mul, Int.floor_eq_iff]
      constructor
      · push_cast; exact hIn.1
      · push_cast; linarith [hIn.2.1]
    rw [hfl]
    decide
  refine ⟨B, γ, (List.range (e2 + 1)).map (fun k => mdig ξ (0 + k)), ?_, ?_, hcl⟩
  · have := runFrom_range M (mdig ξ) 0 (e2 + 1)
    rw [show stState M (mdig ξ) 0 = M.start from rfl, zero_add] at this
    rw [this]
    exact hB _ (by omega)
  · intro _
    rw [List.range_succ_eq_map]
    simp [hm0]

end MUnits

end Collatz.Buchi.R3.Z01
