/-
Implementation of module `U_OW`. The declarations are proved without placeholder markers.
It uses only the proved components of `R3/H5` (`iter_add`, `factor_of_window`, `badWindow_count`, `U5b.choose_g`, `U5b.toQ`,
`U5b.rho_nonneg`) and no other module. The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.OddNL.OW`.
Source: stages 4–6 of the proof of `OddNL.oddNL` (the linear formula; the primed window lemma via `badWindow_count`, through the natural-number form `H5.winCountPert`; the sum of windows).
It follows the zone A part of `good_s` of `R3/H5` (`U_U5b.lean`).
-/
import CollatzProof.Buchi.R3.OddNL.Defs
import CollatzProof.Buchi.R3.H5.U_U0
import CollatzProof.Buchi.R3.H5.U_U1b
import CollatzProof.Buchi.R3.H5.U_U3
import CollatzProof.Buchi.R3.H5.U_U5b

set_option autoImplicit false

namespace Collatz.Buchi.R3.OddNL.OW

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

/-- The linear formula of stage 4 (natural-number form): if $x \equiv g \pmod{2^R}$ and $g \le Z \le x$, then for $t \le R$,
$2^tT^t(x) = 2^tT^t(g) + 3^{S_t(g)}(Z - g) + 3^{S_t(g)}Y + 3^{S_t(g)}k^ps$ ($x = Y + k^ps + Z$). -/
lemma lin_eq {g R t Y kp s Z : ℕ} (ht : t ≤ R) (hZ : g ≤ Z)
    (hmod : (Y + kp * s + Z) % 2 ^ R = g) :
    2 ^ t * T^[t] (Y + kp * s + Z) =
      2 ^ t * T^[t] g + 3 ^ sig t g * (Z - g) + 3 ^ sig t g * Y + 3 ^ sig t g * kp * s := by
  have hdm := Nat.div_add_mod (Y + kp * s + Z) (2 ^ R)
  rw [hmod] at hdm
  obtain ⟨w, hw⟩ : ∃ w, w = 2 ^ (R - t) * ((Y + kp * s + Z) / 2 ^ R) := ⟨_, rfl⟩
  have h2w : 2 ^ t * w = 2 ^ R * ((Y + kp * s + Z) / 2 ^ R) := by
    rw [hw, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' ht]
  have hxw : Y + kp * s + Z = g + 2 ^ t * w := by omega
  have h2w' : 2 ^ t * w = Z - g + Y + kp * s := by omega
  rw [hxw, iter_add]
  calc 2 ^ t * (T^[t] g + 3 ^ sig t g * w) = 2 ^ t * T^[t] g + 3 ^ sig t g * (2 ^ t * w) := by ring
    _ = _ := by rw [h2w']; ring

end Collatz.Buchi.R3.OddNL.OW

namespace Collatz.Buchi.R3.OddNL

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

/-! ## Module `U_OW` (a good $s$, stages 4–6 of the proof of `OddNL.oddNL`) -/

/-- **Existence of a good $s$** (stages 4–6 of the proof of `OddNL.oddNL`). $x(s) = Y(s) + k^ps + Z$ ($Y(s) < k^p$ is $x_{\mathrm{low}}(S(s))$,
$Z = k^{p+L}b$), all $\equiv g \pmod{2^R}$. The window width $W$ does not depend on $s$, and from the sum condition `hsum` and
$k^L \le k^{B_q}\lvert A\rvert$, there is $s \in A$ such that at every time in $[t_0, R]$, $u$ appears at a position $\ge p + L + B'$. -/
lemma good_s_odd {k : ℕ} (hk : 3 ≤ k) {u : List ℕ} (hu : u ≠ []) (hDu : Dig k u) (hcan : Canon u)
    {g v R p L Bp Bq t0 : ℕ} (W : ℕ → ℕ) (hg : g < 2 ^ R) (hvt : v ≤ t0) (htR : t0 ≤ R)
    (hσ : ∀ t, v ≤ t → t ≤ R → t - v ≤ sig t g)
    (hW : ∀ t, t0 ≤ t → t ≤ R → 1 ≤ W t ∧ W t + 3 ≤ L ∧ 4 * k ^ (Bp + W t) * 2 ^ t ≤ 3 ^ (t - v))
    (A : Finset ℕ) (hA : ∀ s ∈ A, s < k ^ L) (hAc : k ^ L ≤ k ^ Bq * A.card)
    (hsum : 6 * (k : ℚ) ^ Bq * (∑ t ∈ Finset.Icc t0 R, rhoQ k u.length ^ (W t / u.length)) < 1)
    (Y : ℕ → ℕ) (Z : ℕ) (hY : ∀ s ∈ A, Y s < k ^ p) (hZ : g ≤ Z)
    (hx : ∀ s ∈ A, (Y s + k ^ p * s + Z) % 2 ^ R = g) :
    ∃ s ∈ A, ∀ t, t0 ≤ t → t ≤ R →
      ∃ α β : List ℕ, Nat.digits k (T^[t] (Y s + k ^ p * s + Z)) = α ++ u ++ β ∧
        p + L + Bp ≤ α.length := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hkpos : 0 < k := by omega
  set Good : ℕ → ℕ → Prop := fun t s =>
    ∃ α β : List ℕ, Nat.digits k (T^[t] (Y s + k ^ p * s + Z)) = α ++ u ++ β ∧
      p + L + Bp ≤ α.length with hGood
  have hwin : ∀ t s g' w, p + L + Bp ≤ g' →
      HasFactor u (wd k w (T^[t] (Y s + k ^ p * s + Z) / k ^ g' % k ^ w)) → Good t s := by
    intro t s g' w hg' h
    obtain ⟨α, β, h1, h2⟩ := factor_of_window hk2 hu hcan h
    exact ⟨α, β, h1, le_trans hg' h2⟩
  -- stage 6: for each time, the set of $s$ whose window does not contain $u$ (the natural-number form of the primed window lemma)
  have hAb : ∀ t : ℕ, ∃ F : Finset ℕ, t ∈ Finset.Icc t0 R →
      (∀ s ∈ A, ¬ Good t s → s ∈ F) ∧
      (F.card : ℚ) ≤ 6 * (k : ℚ) ^ L * rhoQ k u.length ^ (W t / u.length) := by
    intro t
    by_cases ht : t ∈ Finset.Icc t0 R
    swap
    · exact ⟨∅, fun h => absurd h ht⟩
    obtain ⟨ht0', htR'⟩ := Finset.mem_Icc.mp ht
    obtain ⟨hW1, hW3, hW4⟩ := hW t ht0' htR'
    obtain ⟨σ, hσdef⟩ : ∃ σ, σ = sig t g := ⟨_, rfl⟩
    have hσt : t - v ≤ σ := hσdef ▸ hσ t (by omega) htR'
    obtain ⟨ν, hν⟩ : ∃ ν, ν = 3 ^ σ * k ^ p := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ t * T^[t] g + 3 ^ σ * (Z - g) := ⟨_, rfl⟩
    have H1 : 4 * 2 ^ t * k ^ (p + L + Bp + W t) ≤ ν * k ^ L := by
      calc 4 * 2 ^ t * k ^ (p + L + Bp + W t) = (4 * k ^ (Bp + W t) * 2 ^ t) * k ^ (p + L) := by
            rw [show p + L + Bp + W t = (Bp + W t) + (p + L) by ring, pow_add]; ring
        _ ≤ 3 ^ (t - v) * k ^ (p + L) := Nat.mul_le_mul_right _ hW4
        _ ≤ 3 ^ σ * k ^ (p + L) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hσt)
        _ = ν * k ^ L := by rw [hν, pow_add]; ring
    obtain ⟨g', hg', hνg, h4g⟩ :=
      U5b.choose_g hk2 (2 ^ t) ν (p + L + Bp) (W t) L (by positivity) H1 hW3
    obtain ⟨e, he⟩ : ∃ e : ℕ → ℕ, e = fun s => if s ∈ A then 3 ^ σ * Y s else 0 := ⟨_, rfl⟩
    have helt : ∀ s, e s < 2 ^ t * k ^ g' := by
      intro s
      rw [he]
      dsimp only
      split_ifs with hs
      · calc 3 ^ σ * Y s < 3 ^ σ * k ^ p := Nat.mul_lt_mul_of_pos_left (hY s hs) (by positivity)
          _ = ν := hν.symm
          _ ≤ 2 ^ t * k ^ g' := hνg
      · positivity
    obtain ⟨V, hV⟩ : ∃ V : ℕ → ℕ, V = fun s => (ν * s + c + e s) / 2 ^ t := ⟨_, rfl⟩
    have hbw := badWindow_count hk2 hu hDu (c := c) (D := 2 ^ t * k ^ g') (L := L) (w := W t)
      (g := g') (by positivity) hνg h4g hW1 V e helt
      (by intro s _; rw [hV]; dsimp only; rw [Nat.div_div_eq_div_mul])
    refine ⟨_, fun _ => ⟨?_, U5b.toQ (by omega) u.length (W t / u.length) _ L hbw⟩⟩
    intro s hs hng
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hA s hs, fun hf => hng (hwin t s g' (W t) hg' ?_)⟩
    have hval : T^[t] (Y s + k ^ p * s + Z) = V s := by
      have h1 := OW.lin_eq htR' hZ (hx s hs) (t := t)
      rw [← hσdef] at h1
      have h2 : ν * s + c + e s = 2 ^ t * T^[t] (Y s + k ^ p * s + Z) := by
        rw [h1, hν, hc, he]; dsimp only; simp only [hs, ↓reduceIte]; ring
      rw [hV]; dsimp only
      rw [h2, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hval]; exact hf
  -- the counting of stage 6: the total number of bad $s$ is $< k^L/k^{B_q} \le \lvert A\rvert$
  choose FA hFA using hAb
  suffices hex : ∃ s ∈ A, ∀ t, t0 ≤ t → t ≤ R → Good t s by
    obtain ⟨s, hs, h⟩ := hex
    exact ⟨s, hs, h⟩
  by_contra hno
  have hcov : A ⊆ (Finset.Icc t0 R).biUnion FA := by
    intro s hs
    have hns : ¬ ∀ t, t0 ≤ t → t ≤ R → Good t s := fun h => hno ⟨s, hs, h⟩
    simp only [not_forall] at hns
    obtain ⟨t, ht0', htR', hng⟩ := hns
    have htI : t ∈ Finset.Icc t0 R := Finset.mem_Icc.mpr ⟨ht0', htR'⟩
    exact Finset.mem_biUnion.mpr ⟨t, htI, (hFA t htI).1 s hs hng⟩
  have hcardA : A.card ≤ ∑ t ∈ Finset.Icc t0 R, (FA t).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hsumQ : (A.card : ℚ) ≤
      (k : ℚ) ^ L * (6 * ∑ t ∈ Finset.Icc t0 R, rhoQ k u.length ^ (W t / u.length)) := by
    calc (A.card : ℚ) ≤ ∑ t ∈ Finset.Icc t0 R, ((FA t).card : ℚ) := by exact_mod_cast hcardA
      _ ≤ ∑ t ∈ Finset.Icc t0 R, 6 * (k : ℚ) ^ L * rhoQ k u.length ^ (W t / u.length) :=
          Finset.sum_le_sum (fun t ht => (hFA t ht).2)
      _ = (k : ℚ) ^ L * (6 * ∑ t ∈ Finset.Icc t0 R, rhoQ k u.length ^ (W t / u.length)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          ring
  have hkq : (0 : ℚ) < k := by exact_mod_cast hkpos
  have hkL : (0 : ℚ) < (k : ℚ) ^ L := by positivity
  have hkBq : (0 : ℚ) ≤ (k : ℚ) ^ Bq := by positivity
  have hAcQ : (k : ℚ) ^ L ≤ (k : ℚ) ^ Bq * A.card := by exact_mod_cast hAc
  have hcontra : (k : ℚ) ^ L < (k : ℚ) ^ L := by
    calc (k : ℚ) ^ L ≤ (k : ℚ) ^ Bq * A.card := hAcQ
      _ ≤ (k : ℚ) ^ Bq *
            ((k : ℚ) ^ L * (6 * ∑ t ∈ Finset.Icc t0 R, rhoQ k u.length ^ (W t / u.length))) :=
          mul_le_mul_of_nonneg_left hsumQ hkBq
      _ = (k : ℚ) ^ L *
            (6 * (k : ℚ) ^ Bq * (∑ t ∈ Finset.Icc t0 R, rhoQ k u.length ^ (W t / u.length))) := by
          ring
      _ < (k : ℚ) ^ L * 1 := mul_lt_mul_of_pos_left hsum hkL
      _ = (k : ℚ) ^ L := mul_one _
  exact lt_irrefl _ hcontra

end Collatz.Buchi.R3.OddNL
