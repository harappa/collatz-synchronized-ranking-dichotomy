/-
Implementation of module `U_OA` (arithmetic of residues and orbits; stages 3, 4, and 7 of the proof of `OddNL.oddNL`). The declarations are
proved without gaps. The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.OddNL.OA`. It uses `U_U0` of `R3/H5`
(`iter_add`, `sig_add`).

Outline of the proof:
* `choose_g_odd`: $\gamma_0 := \gamma \bmod 2^v$, $g := \gamma_0 + 2^vw$. By identity (1) `iter_add`,
  $T^v(g) = T^v(\gamma_0) + 3^{S_v(\gamma_0)}w$. Since $3^{S_v(\gamma_0)}$ is invertible modulo $2^{R-v}$,
  $w$ is the representative in `ZMod (2^(R-v))` of $(-(T^v(\gamma_0) + 1)\cdot 3^{-S_v(\gamma_0)})$.
* `sig_ge_of_negOne`: if $2^j \mid y + 1$, then $y$ is odd and $2(T(y) + 1) = 3(y + 1)$, so $2^{j-1} \mid T(y) + 1$.
  By induction $S_j(y) = j$. $S_t(g) = S_v(g) + S_{t-v}(T^v g)$ (`sig_add`).
* `solve_resid`: $g - Y = 2^vd$ (an integer); $c := k^a\Delta'$ is odd and invertible modulo $2^{R-v}$, and $r$ is the representative of $d c^{-1}$.
  If $c\sigma - d = 2^{R-v}e$, then $g - (Y + c2^v\sigma) = 2^R(-e)$.
* `value_lb`: $x = g + 2^t(2^{R-t}q)$, $T^t(x) = T^t(g) + 3^{S_t(g)}2^{R-t}q$, $2^t \le 2^v3^{S_t(g)}$.
* `two_adic_split`: `Nat.exists_eq_two_pow_mul_odd`.
-/
import CollatzProof.Buchi.R3.OddNL.Defs
import CollatzProof.Buchi.R3.H5.U_U0

set_option autoImplicit false

namespace Collatz.Buchi.R3.OddNL

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

namespace OA

/-- An odd number is coprime to $2^n$. -/
lemma coprime_two_pow_of_odd {a : ℕ} (ha : Odd a) (n : ℕ) : Nat.Coprime a (2 ^ n) :=
  (Nat.coprime_two_right.mpr ha).pow_right n

/-- An odd step: $2(T(y) + 1) = 3(y + 1)$. -/
lemma two_mul_T_add_one_of_odd {y : ℕ} (hy : y % 2 = 1) : 2 * (T y + 1) = 3 * (y + 1) := by
  unfold T
  split_ifs with h
  · omega
  · omega

lemma sig_one_of_odd {y : ℕ} (hy : y % 2 = 1) : sig 1 y = 1 := by
  simp [sig, Finset.filter_singleton, hy]

/-- If $y \equiv -1 \pmod{2^j}$, then $y, T(y), \dots, T^{j-1}(y)$ are all odd: $S_j(y) = j$. -/
lemma sig_eq_of_dvd : ∀ (j y : ℕ), 2 ^ j ∣ y + 1 → sig j y = j
  | 0, y, _ => by simp [sig]
  | j + 1, y, h => by
    have hy : y % 2 = 1 := by
      have h2 : 2 ∣ y + 1 := (dvd_pow_self 2 (Nat.succ_ne_zero j)).trans h
      omega
    have hT : 2 ^ j ∣ T y + 1 := by
      obtain ⟨c, hc⟩ := h
      refine ⟨3 * c, ?_⟩
      have h2 := two_mul_T_add_one_of_odd hy
      have h3 : 2 * (T y + 1) = 2 * (2 ^ j * (3 * c)) := by
        rw [h2, hc, pow_succ]; ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h3
    rw [add_comm j 1, sig_add, sig_one_of_odd hy, Function.iterate_one, sig_eq_of_dvd j (T y) hT]

end OA

/-- The $g$ of stage 3: $g \equiv \gamma \pmod{2^v}$, $T^v(g) \equiv -1 \pmod{2^{R-v}}$, $g < 2^R$. -/
lemma choose_g_odd (γ v R : ℕ) (hvR : v ≤ R) :
    ∃ g < 2 ^ R, g % 2 ^ v = γ % 2 ^ v ∧ (T^[v] g + 1) % 2 ^ (R - v) = 0 := by
  have : NeZero (2 ^ (R - v)) := ⟨by positivity⟩
  have hγ0lt : γ % 2 ^ v < 2 ^ v := Nat.mod_lt _ (by positivity)
  have hcop : Nat.Coprime (3 ^ sig v (γ % 2 ^ v)) (2 ^ (R - v)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  have hinv := ZMod.coe_mul_inv_eq_one (n := 2 ^ (R - v)) _ hcop
  obtain ⟨w', hw'⟩ : ∃ w' : ZMod (2 ^ (R - v)), w' =
      -(((T^[v] (γ % 2 ^ v) : ℕ) : ZMod (2 ^ (R - v))) + 1) *
        ((3 ^ sig v (γ % 2 ^ v) : ℕ) : ZMod (2 ^ (R - v)))⁻¹ := ⟨_, rfl⟩
  have hw : w'.val < 2 ^ (R - v) := ZMod.val_lt w'
  have hpow : 2 ^ R = 2 ^ v * 2 ^ (R - v) := by rw [← pow_add]; congr 1; omega
  refine ⟨γ % 2 ^ v + 2 ^ v * w'.val, ?_, ?_, ?_⟩
  · calc γ % 2 ^ v + 2 ^ v * w'.val < 2 ^ v + 2 ^ v * w'.val := by omega
      _ = 2 ^ v * (w'.val + 1) := by ring
      _ ≤ 2 ^ v * 2 ^ (R - v) := Nat.mul_le_mul_left _ hw
      _ = 2 ^ R := hpow.symm
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hγ0lt]
  · rw [iter_add]
    have h0 := (ZMod.natCast_eq_natCast_iff' (T^[v] (γ % 2 ^ v) + 3 ^ sig v (γ % 2 ^ v) * w'.val + 1)
      0 (2 ^ (R - v))).mp (by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one,
          Nat.cast_zero, hw']
        linear_combination (-(((T^[v] (γ % 2 ^ v) : ℕ) : ZMod (2 ^ (R - v))) + 1)) * hinv)
    rw [h0, Nat.zero_mod]

/-- Stage 4: if $T^v(g) \equiv -1 \pmod{2^{R-v}}$, then the times $v, \dots, R-1$ are all odd, and $S_t(g) \ge t - v$. -/
lemma sig_ge_of_negOne {g v R : ℕ} (h : (T^[v] g + 1) % 2 ^ (R - v) = 0) :
    ∀ t, v ≤ t → t ≤ R → t - v ≤ sig t g := by
  intro t hvt htR
  have hdvd : 2 ^ (t - v) ∣ T^[v] g + 1 :=
    (pow_dvd_pow 2 (by omega : t - v ≤ R - v)).trans (Nat.dvd_of_mod_eq_zero h)
  have h1 := OA.sig_eq_of_dvd (t - v) _ hdvd
  have hsplit : sig t g = sig v g + sig (t - v) (T^[v] g) := by
    rw [← sig_add]; congr 1; omega
  omega

/-- The residue of stage 3: $\Delta = 2^v\Delta'$ ($\Delta'$ odd), the multiplier $k^a$ odd. If $Y \equiv g \pmod{2^v}$, there is
a class of $\sigma$ modulo $2^{R-v}$ with $Y + k^a\Delta\sigma \equiv g \pmod{2^R}$ (the written proof's $\varphi(s)$). -/
lemma solve_resid {kk Δ' v R Y g : ℕ} (hkk : Odd kk) (hΔ : Odd Δ') (hvR : v ≤ R)
    (hY : Y % 2 ^ v = g % 2 ^ v) :
    ∃ r < 2 ^ (R - v), ∀ σ, σ % 2 ^ (R - v) = r → (Y + kk * (2 ^ v * Δ') * σ) % 2 ^ R = g % 2 ^ R := by
  have : NeZero (2 ^ (R - v)) := ⟨by positivity⟩
  have hR : (2 : ℤ) ^ R = 2 ^ v * 2 ^ (R - v) := by rw [← pow_add]; congr 1; omega
  obtain ⟨d, hd⟩ : ((2 ^ v : ℕ) : ℤ) ∣ (g : ℤ) - Y := Nat.modEq_iff_dvd.mp hY
  have hcop : Nat.Coprime (kk * Δ') (2 ^ (R - v)) := OA.coprime_two_pow_of_odd (hkk.mul hΔ) _
  have hinv := ZMod.coe_mul_inv_eq_one (n := 2 ^ (R - v)) _ hcop
  refine ⟨((d : ZMod (2 ^ (R - v))) * ((kk * Δ' : ℕ) : ZMod (2 ^ (R - v)))⁻¹).val, ZMod.val_lt _, ?_⟩
  intro σ hσ
  have hσz : ((σ : ℕ) : ZMod (2 ^ (R - v))) =
      (d : ZMod (2 ^ (R - v))) * ((kk * Δ' : ℕ) : ZMod (2 ^ (R - v)))⁻¹ := by
    rw [← ZMod.natCast_mod σ (2 ^ (R - v)), hσ, ZMod.natCast_zmod_val]
  have hdiv : ((2 ^ (R - v) : ℕ) : ℤ) ∣ ((kk * Δ' * σ : ℕ) : ℤ) - d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hσz]
    linear_combination (d : ZMod (2 ^ (R - v))) * hinv
  obtain ⟨e, he⟩ := hdiv
  have key : Nat.ModEq (2 ^ R) (Y + kk * (2 ^ v * Δ') * σ) g := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨-e, ?_⟩
    push_cast at hd he ⊢
    linear_combination hd - 2 ^ v * he + e * hR
  exact key

/-- The lower bound on values in stage 7: if $x \equiv g \pmod{2^R}$ and $S_t(g) \ge t - v$ ($t \in [v, R]$), then for $t \le R$,
$2^vT^t(x) + 2^R > x$. -/
lemma value_lb {x g v R : ℕ} (hg : g < 2 ^ R) (hx : x % 2 ^ R = g) (hvR : v ≤ R)
    (hσ : ∀ t, v ≤ t → t ≤ R → t - v ≤ sig t g) :
    ∀ t, t ≤ R → x < 2 ^ v * T^[t] x + 2 ^ R := by
  intro t htR
  obtain ⟨q, hq⟩ : ∃ q, q = x / 2 ^ R := ⟨_, rfl⟩
  have hxR : x = g + 2 ^ R * q := by
    have := Nat.mod_add_div x (2 ^ R)
    rw [hx, ← hq] at this
    exact this.symm
  have hpow : 2 ^ R = 2 ^ t * 2 ^ (R - t) := by rw [← pow_add]; congr 1; omega
  have hxt : x = g + 2 ^ t * (2 ^ (R - t) * q) := by rw [hxR, hpow, mul_assoc]
  have hT : T^[t] x = T^[t] g + 3 ^ sig t g * (2 ^ (R - t) * q) := by
    rw [hxt, iter_add]
  have hkey : 2 ^ t ≤ 2 ^ v * 3 ^ sig t g := by
    by_cases htv : t ≤ v
    · calc 2 ^ t ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) htv
        _ ≤ 2 ^ v * 3 ^ sig t g := Nat.le_mul_of_pos_right _ (by positivity)
    · have htv' : v ≤ t := (not_le.mp htv).le
      have h1 := hσ t htv' htR
      calc 2 ^ t = 2 ^ v * 2 ^ (t - v) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ v * 3 ^ (t - v) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
        _ ≤ 2 ^ v * 3 ^ sig t g := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h1)
  have hR' : 2 ^ R * q ≤ 2 ^ v * T^[t] x := by
    rw [hT]
    calc 2 ^ R * q = 2 ^ t * (2 ^ (R - t) * q) := by rw [hpow, mul_assoc]
      _ ≤ (2 ^ v * 3 ^ sig t g) * (2 ^ (R - t) * q) := Nat.mul_le_mul_right _ hkey
      _ = 2 ^ v * (3 ^ sig t g * (2 ^ (R - t) * q)) := by ring
      _ ≤ 2 ^ v * (T^[t] g + 3 ^ sig t g * (2 ^ (R - t) * q)) := by
        rw [mul_add]; exact Nat.le_add_left _ _
  generalize 2 ^ v * T^[t] x = B at hR' ⊢
  generalize 2 ^ R * q = A at hxR hR'
  generalize (2 : ℕ) ^ R = P at hg hxR ⊢
  omega

/-- The 2-adic decomposition of $\Delta > 0$. -/
lemma two_adic_split {Δ : ℕ} (hΔ : 0 < Δ) : ∃ v Δ', Δ = 2 ^ v * Δ' ∧ Odd Δ' := by
  obtain ⟨v, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.mp hΔ)
  exact ⟨v, m, he, hm⟩

end Collatz.Buchi.R3.OddNL
