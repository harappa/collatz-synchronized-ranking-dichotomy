import CollatzProof.Buchi.R3.H8.Defs
import CollatzProof.Buchi.R3.H8.U_CLIMB
import CollatzProof.Buchi.R3.H8.U_WHIT
import CollatzProof.Buchi.R3.H8.U_SPLIT
import CollatzProof.Buchi.R3.H8.U_AUX
import CollatzProof.Buchi.R3.F56.Main
/-!
# `R3/H8`, module `U_MAIN`: the assembly

Upstream: `U_CLIMB.lean`, `U_WHIT.lean`, `U_SPLIT.lean`, `U_AUX.lean`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H8.UMAIN`. `guardHit` follows a skeleton of the proof,
and the arithmetic glue (`hP`, `hxlow`) is filled in by the two lemmas of `UMAIN`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H8.UMAIN

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

/-- The glue `hP`: from the slope `3^M k^m ≤ 2^M N` and `K 2^M ≤ 3^M` (`K = k^(a+L+Bp)`), `k^(a+m+L+Bp) ≤ N`. -/
lemma slope_le {k a m L Bp M Nn : ℕ} (hslope : 3 ^ M * k ^ m ≤ 2 ^ M * Nn)
    (hm : k ^ (a + L + Bp) * 2 ^ M ≤ 3 ^ M) : k ^ (a + m + L + Bp) ≤ Nn := by
  have h1 : 2 ^ M * k ^ (a + m + L + Bp) ≤ 2 ^ M * Nn := by
    calc 2 ^ M * k ^ (a + m + L + Bp) = k ^ (a + L + Bp) * 2 ^ M * k ^ m := by
          rw [show a + m + L + Bp = (a + L + Bp) + m by omega, pow_add]; ring
      _ ≤ 3 ^ M * k ^ m := Nat.mul_le_mul_right _ hm
      _ ≤ 2 ^ M * Nn := hslope
  exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos M)

/-- The value of a non-empty canonical digit sequence is positive. -/
lemma ofDigits_pos_of_canon {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hD : Dig k w) (hc : Canon w)
    (hne : w ≠ []) : 1 ≤ Nat.ofDigits k w := by
  rcases Nat.eq_zero_or_pos (Nat.ofDigits k w) with h0 | h0
  · exfalso
    have h := U5c.digits_of_canon (by omega) hD hc
    rw [h0, Nat.digits_zero] at h
    exact hne h.symm
  · exact h0

/-- The glue `hxlow`: if `b ≥ 1`, then `k^(a+m+L) ≤ X + k^a (p + k^m (s + k^L b))`. -/
lemma low_bound (k X a m L p s b : ℕ) (hb : 1 ≤ b) :
    k ^ (a + m + L) ≤ X + k ^ a * (p + k ^ m * (s + k ^ L * b)) := by
  calc k ^ (a + m + L) = k ^ a * (k ^ m * (k ^ L * 1)) := by rw [pow_add, pow_add]; ring
    _ ≤ k ^ a * (k ^ m * (k ^ L * b)) := by gcongr
    _ ≤ k ^ a * (p + k ^ m * (s + k ^ L * b)) := by
          gcongr
          calc k ^ m * (k ^ L * b) ≤ k ^ m * (s + k ^ L * b) := by gcongr; omega
            _ ≤ p + k ^ m * (s + k ^ L * b) := Nat.le_add_left _ _
    _ ≤ X + k ^ a * (p + k ^ m * (s + k ^ L * b)) := Nat.le_add_left _ _

end Collatz.Buchi.R3.H8.UMAIN

set_option autoImplicit false

namespace Collatz.Buchi.R3.H8

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

universe u

/-- **The guard hit** (`guardHit_stmt`). In the order of the table of quantifiers of the written proof: `even_split` → `H5.exclFamily` → `window_hit` →
`exists_m` → `climb_affine` → `clog_bounds` → the application of `window_hit` → `x := [l ++ u ++ v s ++ ζ (v s) ++ f]` →
the exclusion is the last conjunct of `exclFamily`, and the cut-off is `orbit_above` and `two_pow_t_le`. -/
theorem guardHit : guardHit_stmt.{u} := by
  intro τ _ k hk hev R N hN hwf B c d0 hd0
  classical
  obtain ⟨e, k', he, hkk, hk'⟩ := even_split hk hev
  obtain ⟨u, l, f, Bp, ζ, hu0, hDu, hcu, hDl, hDf, hζ, hexcl⟩ := exclFamily hk hN hwf
  set a := (l ++ u).length with ha
  set X := Nat.ofDigits k (l ++ u) with hX
  obtain ⟨L, hBL, hwin⟩ := window_hit hk hu0 hDu hcu Bp B
  obtain ⟨m, hcm, hm⟩ := exists_m (k ^ (a + L + Bp)) c e he
  obtain ⟨p, hp, A, Nn, hslope, hclimb⟩ := climb_affine he hkk hk' X a m c d0 hd0 hcm
  have hP : k ^ (a + m + L + Bp) ≤ Nn := UMAIN.slope_le hslope hm
  have hNn1 : 1 ≤ Nn := le_trans (Nat.one_le_pow _ _ (by omega)) hP
  obtain ⟨hg1, hg2⟩ := clog_bounds hk hNn1
  set g := Nat.clog k Nn with hg
  let v : ℕ → List ℕ := fun s => wd k m p ++ wd k L s
  have hv : ∀ s, Dig k (v s) := fun s =>
    (U5c.dig_wd (by omega) m p).append (U5c.dig_wd (by omega) L s)
  let b : ℕ → ℕ := fun s => Nat.ofDigits k (ζ (v s) ++ f)
  have hb : ∀ s, b s < k ^ Bp := fun s => ofDigits_lt_pow hk
    (((hζ (v s) (hv s)).1).append hDf) (hζ (v s) (hv s)).2.2.2
  obtain ⟨s, hs, α, β, hy, hα⟩ := hwin A Nn g b hb hNn1 hg1 hg2
  set x := Nat.ofDigits k (l ++ u ++ v s ++ ζ (v s) ++ f) with hxdef
  have hxval : x = X + k ^ a * (p + k ^ m * (s + k ^ L * b s)) := by
    have := U5c.seed_eq k l u (ζ (v s) ++ f) m L p s hp hs
    rw [hxdef, show l ++ u ++ v s ++ ζ (v s) ++ f =
      (l ++ u) ++ (wd k m p ++ (wd k L s ++ (ζ (v s) ++ f))) by simp [v]]
    exact this
  have hlen : (l ++ u ++ v s ++ ζ (v s) ++ f).length ≤ α.length := by
    have h1 := (hζ (v s) (hv s)).2.2.2
    have hPg : a + m + L + Bp ≤ g := (Nat.pow_le_pow_iff_right (by omega)).mp (le_trans hP hg1)
    simp only [List.length_append, v, U5c.wd_length] at h1 ⊢
    simp only [List.length_append] at ha
    omega
  have hcl := hclimb (s + k ^ L * b s)
  rw [← hxval] at hcl
  have hb1 : 1 ≤ b s := by
    have hz := hζ (v s) (hv s)
    exact UMAIN.ofDigits_pos_of_canon hk (hz.1.append hDf) hz.2.2.1
      (by simp [hz.2.1])
  have hxlow : k ^ (a + m + L) ≤ x := by
    rw [hxval]; exact UMAIN.low_bound k X a m L p s (b s) hb1
  refine ⟨x, e * a + (e * m - c), by omega, ?_, hcl.2, ?_⟩
  · exact orbit_above hxlow (two_pow_t_le hkk (by omega) a m c) hBL
  · rw [hcl.1]
    exact hexcl (v s) (hv s) _ α β hy hlen

/-- **The barrier for even bases** (`evenGuard_stmt`): apply `guardHit` to `≺''` (`splitRel`). -/
theorem evenGuard : evenGuard_stmt.{u} := by
  intro τ _ k hk hev R N hN hwf D c d0 hd0 hD B hH
  obtain ⟨x, t, ht1, hB, ht, hnot⟩ :=
    guardHit hk hev (splitRel_recognized hN c d0) (splitRel_wf hwf c d0) B c d0 hd0
  have hmem : ∀ n, n % 2 ^ c = d0 → n ∈ D := fun n hn => by
    have := hD (n / 2 ^ c)
    rwa [← hn, Nat.mod_add_div] at this
  apply hnot
  by_cases hx : x % 2 ^ c = d0
  · exact Or.inl ⟨hH x t (hmem x hx) ht1 (hmem _ ht) hB, ht, hx⟩
  · exact Or.inr ⟨ht, hx⟩

/-! ## The corollaries: apply the reductions (no `sorry`) of `Statements.lean` -/

theorem thm1Pow2 : thm1Pow2_stmt.{u} := thm1Pow2_of evenGuard

theorem thm2Pow2 : thm2Pow2_stmt.{u} := thm2Pow2_of evenGuard

theorem q4entPow2 : q4entPow2_stmt.{u} := q4entPow2_of evenGuard

theorem thm1All : thm1All_stmt.{u} := thm1All_of evenGuard R3.F56.thm1

theorem q4evenAll : q4evenAll_stmt.{u} := q4evenAll_of thm1All R3.F56.descHD

theorem q4evenPow2 : q4evenPow2_stmt.{u} := q4evenPow2_of q4evenAll

end Collatz.Buchi.R3.H8
