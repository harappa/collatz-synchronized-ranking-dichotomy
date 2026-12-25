import CollatzProof.Buchi.R3.H4.Defs

/-!
# Module `U_U15k` of `R3/H4`: a uniform extension making all `2^j` multiples killing words (a shared component for bounded waiting in leading-digit alignment)

Implementation. Auxiliary lemmas are in
`Collatz.Buchi.R3.H4.UU15k`.

Route (a reformulation of the written proof's route): induction on `K`. The `K`-th target uses that, for the current word `p` (of length `n`),
the lower `n + L` digits of `2^K val(p ++ v)` split as `lw n (2^K val p) ++ lw L (c + 2^K val v)` (with carry `c < 2^K`).
Taking the target of the upper part to be `lw K c ++ t` (`t` a killing extension of the uniform length
`W'` of `TopShort.kill_uniform`), `2^K x ≡ k^K val t (mod k^(K + W'))` can be solved
(for even bases `x = (k/2)^K val t`; for odd bases use the inverse `(k^L + 1)/2` of `2`).
The earlier killing words for `j < K` remain killing words when extended upward (`KillAll_mono`). The length `W_{K+1} = W_K + K + W'`
does not depend on `w`, so the written proof's argument on "finiteness of the states `(Sb, c_j)`" is not needed.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

namespace UU15k

/-- A solution of `2^j x ≡ k^j y (mod k^(j+l))` (every base `k ≥ 2`). -/
lemma exists_solve (k j l y : ℕ) :
    ∃ x, 2 ^ j * x ≡ k ^ j * y [MOD k ^ (j + l)] := by
  rcases Nat.even_or_odd k with ⟨h, hh⟩ | ⟨h, hh⟩
  · -- Even bases: `k = 2h`.
    refine ⟨h ^ j * y, ?_⟩
    have : 2 ^ j * (h ^ j * y) = k ^ j * y := by
      rw [hh, ← two_mul, mul_pow, mul_assoc]
    rw [this]
  · -- Odd bases: `2` is invertible modulo `k^L`.
    set M := k ^ (j + l) with hM
    have hMo : M % 2 = 1 := by
      rw [hM, Nat.pow_mod, hh]; simp [Nat.add_mod]
    set i := (M + 1) / 2 with hi
    have h2i : 2 * i = M + 1 := by omega
    have hinv : 2 ^ j * i ^ j ≡ 1 [MOD M] := by
      rw [← mul_pow, h2i]
      have h1 : M + 1 ≡ 1 [MOD M] := by
        show (M + 1) % M = 1 % M
        rw [Nat.add_mod_left]
      simpa using h1.pow j
    refine ⟨i ^ j * (k ^ j * y), ?_⟩
    rw [← mul_assoc]
    simpa using hinv.mul_right (k ^ j * y)

/-- A word hitting the target of the upper part: for a carry `c < 2^j` and any word `t`, there is a word `v` of length `j + |t|`
with `lw (j + |t|) (c + 2^j val v) = lw j c ++ t`. -/
lemma hit {k : ℕ} (hk : 2 ≤ k) {j c : ℕ} (hc : c < 2 ^ j) {t : List ℕ} (ht : Dig k t) :
    ∃ v, Dig k v ∧ v.length = j + t.length ∧
      lw k (j + t.length) (c + 2 ^ j * Nat.ofDigits k v) = lw k j c ++ t := by
  set L := j + t.length with hL
  obtain ⟨x, hx⟩ := exists_solve k j t.length (Nat.ofDigits k t)
  refine ⟨lw k L x, lw_dig (by omega) L x, lw_length k L x, ?_⟩
  have hck : c < k ^ j := lt_of_lt_of_le hc (Nat.pow_le_pow_left hk j)
  have hval : Nat.ofDigits k (lw k j c ++ t) = c + k ^ j * Nat.ofDigits k t := by
    rw [Nat.ofDigits_append, ofDigits_lw hk, lw_length, Nat.mod_eq_of_lt hck]
  have hdig : Dig k (lw k j c ++ t) := (lw_dig (by omega) j c).append ht
  have hlen : (lw k j c ++ t).length = L := by simp [lw_length, hL]
  have hcong : c + 2 ^ j * Nat.ofDigits k (lw k L x) ≡ c + k ^ j * Nat.ofDigits k t [MOD k ^ L] := by
    rw [ofDigits_lw hk]
    refine Nat.ModEq.add_left c ?_
    exact ((Nat.mod_modEq x (k ^ L)).mul_left (2 ^ j)).trans hx
  rw [lw_congr hk hcong, ← hval, ← hlen, lw_ofDigits hk hdig]

/-- How the lower digits of `2^j` times split when a word `v` is added on top. -/
lemma lw_split (k j : ℕ) (hk : 2 ≤ k) (p v : List ℕ) (L : ℕ) :
    lw k (p.length + L) (2 ^ j * Nat.ofDigits k (p ++ v)) =
      lw k p.length (2 ^ j * Nat.ofDigits k p) ++
        lw k L (2 ^ j * Nat.ofDigits k p / k ^ p.length + 2 ^ j * Nat.ofDigits k v) := by
  have hX : 2 ^ j * Nat.ofDigits k (p ++ v) =
      2 ^ j * Nat.ofDigits k p + k ^ p.length * (2 ^ j * Nat.ofDigits k v) := by
    rw [Nat.ofDigits_append]; ring
  rw [lw_add, hX]
  congr 1
  · apply lw_congr hk
    show (2 ^ j * Nat.ofDigits k p + k ^ p.length * (2 ^ j * Nat.ofDigits k v)) % k ^ p.length =
      (2 ^ j * Nat.ofDigits k p) % k ^ p.length
    rw [Nat.add_mul_mod_self_left]
  · rw [Nat.add_mul_div_left _ _ (by positivity)]

/-- The carry is less than `2^j`. -/
lemma carry_lt {k : ℕ} (hk : 2 ≤ k) (j : ℕ) {p : List ℕ} (hp : Dig k p) :
    2 ^ j * Nat.ofDigits k p / k ^ p.length < 2 ^ j := by
  have h1 : Nat.ofDigits k p < k ^ p.length :=
    Nat.ofDigits_lt_base_pow_length (by omega) (fun d hd => hp d hd)
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  exact Nat.mul_lt_mul_of_pos_left h1 (by positivity)

end UU15k

open UU15k in
/-- An extension of uniform length `W` whose lower digits of `2^j` times form a killing word for every `j < K` (a `K`-fold `TopShort.kill_uniform`). -/
theorem killK_uniform {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    (A : DFA (Option ℕ × Option ℕ) σ) (K : ℕ) :
    ∃ W, ∀ w, Dig k w → ∃ z, Dig k z ∧ z.length = W ∧
      ∀ j, j < K → KillAll k A (lw k (w.length + W) (2 ^ j * Nat.ofDigits k (w ++ z))) := by
  obtain ⟨W', hW'⟩ := kill_uniform (k := k) (A := A) (by omega)
  induction K with
  | zero => exact ⟨0, fun w _ => ⟨[], Dig.nil k, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
  | succ K ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨W + (K + W'), fun w hw => ?_⟩
    obtain ⟨z1, hz1, hz1l, hK1⟩ := hW w hw
    set p := w ++ z1 with hp
    have hpd : Dig k p := hw.append hz1
    have hpl : p.length = w.length + W := by simp [hp, hz1l]
    set c := 2 ^ K * Nat.ofDigits k p / k ^ p.length with hc
    set a := lw k p.length (2 ^ K * Nat.ofDigits k p) with ha
    have had : Dig k (a ++ lw k K c) := (lw_dig (by omega) _ _).append (lw_dig (by omega) _ _)
    obtain ⟨t, ht, htl, hkt⟩ := hW' (a ++ lw k K c) had
    obtain ⟨v, hv, hvl, hvt⟩ := hit hk (carry_lt hk K hpd) ht
    refine ⟨z1 ++ v, hz1.append hv, by simp [hz1l, hvl, htl], ?_⟩
    intro j hj
    have e1 : w ++ (z1 ++ v) = p ++ v := by simp [hp]
    have e2 : w.length + (W + (K + W')) = p.length + (K + W') := by rw [hpl]; omega
    rw [e1, e2, lw_split k j hk p v (K + W')]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have h0 := hK1 j hj
      rw [← hpl] at h0
      exact KillAll_mono h0 (lw_dig (by omega) _ _)
    · rw [← ha, ← hc, ← htl, hvt, ← List.append_assoc]
      exact hkt

end Collatz.Buchi.R3.H4
