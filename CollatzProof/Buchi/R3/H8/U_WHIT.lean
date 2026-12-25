import CollatzProof.Buchi.R3.H8.Defs
/-!
# `R3/H8`, module `U_WHIT`: the window hit

Proved without `sorry`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H8.UWHIT`.

Outline of proof (following the written proof): $\lambda := \lvert u\rvert$; with `H5.decay_exists`, take $K$ with
$(6k^{B_p} + 1)(k^\lambda - 1)^K \le k^{\lambda K}$, and set $w := \lambda K$, $L := w + 3 + B_0$.
For each $\beta' < k^{B_p}$, count the bad $s$ with `H5.badWindow_count` ($\nu := N$, $D := k^g$, $e := 0$); summing
with `Finset.card_biUnion_le`, the union of the bad $s$ has fewer than $k^L$ elements. Apply an $s$ outside the union to
$\beta' := b(s)$, and get the decomposition of the digits with `H5.factor_of_window`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H8

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

namespace UWHIT

/-- The hypothesis `4 D k^w ≤ ν k^L` of the window lemma (`D = k^g`, `L = w + 3 + B0`), from `k^g < k N` and `k ≥ 2`. -/
lemma four_le {k : ℕ} (hk : 2 ≤ k) {Nn g w B0 : ℕ} (hg : k ^ g < k * Nn) :
    4 * k ^ g * k ^ w ≤ Nn * k ^ (w + 3 + B0) := by
  have hk3 : 4 * k ≤ k ^ 3 := by
    have : 4 * k ≤ k * k * k := by
      have h4 : 4 ≤ k * k := by nlinarith
      nlinarith
    simpa [pow_succ, mul_assoc] using this
  have hB : 1 ≤ k ^ B0 := Nat.one_le_pow _ _ (by omega)
  calc 4 * k ^ g * k ^ w ≤ 4 * (k * Nn) * k ^ w := by
        apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hg.le
    _ = (4 * k) * Nn * k ^ w := by ring
    _ ≤ k ^ 3 * Nn * k ^ w := by
        apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_right _ hk3
    _ = Nn * (k ^ w * k ^ 3) * 1 := by ring
    _ ≤ Nn * (k ^ w * k ^ 3) * k ^ B0 := Nat.mul_le_mul_left _ hB
    _ = Nn * k ^ (w + 3 + B0) := by rw [pow_add, pow_add]; ring

end UWHIT

open UWHIT in
/-- The window hit. -/
theorem window_hit {k : ℕ} (hk : 2 ≤ k) {u : List ℕ} (hu0 : u ≠ []) (huk : Dig k u)
    (hcan : Canon u) (Bp B0 : ℕ) :
    ∃ L, B0 < k ^ L ∧ ∀ (A Nn g : ℕ) (b : ℕ → ℕ), (∀ s, b s < k ^ Bp) → 1 ≤ Nn → Nn ≤ k ^ g →
      k ^ g < k * Nn →
        ∃ s, s < k ^ L ∧ ∃ α β : List ℕ, Nat.digits k (A + Nn * (s + k ^ L * b s)) = α ++ u ++ β ∧
          g ≤ α.length := by
  set lam := u.length with hlam
  have hlam0 : 0 < lam := List.length_pos_iff.mpr hu0
  have hKk : 2 ≤ k ^ lam := by
    calc 2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ lam := Nat.pow_le_pow_right (by omega) hlam0
  obtain ⟨K, -, hdec⟩ := decay_exists (k ^ lam) (6 * k ^ Bp + 1) hKk
  -- `K ≥ 1` (if `K = 0`, then `6 k^Bp + 1 ≤ 1`)
  have hK1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0; simp at hdec
      have : 1 ≤ k ^ Bp := Nat.one_le_pow _ _ (by omega)
      omega
    · exact h0
  set w := lam * K with hw
  have hw1 : 1 ≤ w := by rw [hw]; nlinarith
  have hwdiv : w / lam = K := by rw [hw]; exact Nat.mul_div_cancel_left K hlam0
  set L := w + 3 + B0 with hL
  refine ⟨L, ?_, ?_⟩
  · calc B0 < 2 ^ B0 := Nat.lt_two_pow_self
      _ ≤ k ^ B0 := Nat.pow_le_pow_left hk B0
      _ ≤ k ^ L := Nat.pow_le_pow_right (by omega) (by omega)
  intro A Nn g b hb hN1 hNg hgN
  have hD : 0 < k ^ g := by positivity
  have h4 : 4 * k ^ g * k ^ w ≤ Nn * k ^ L := four_le hk hgN
  -- The set of bad `s` for each `β'`
  set bad : ℕ → Finset ℕ := fun β' => (Finset.range (k ^ L)).filter
    (fun s => ¬ HasFactor u (wd k w ((A + Nn * (s + k ^ L * β')) / k ^ g % k ^ w))) with hbad
  have hbadc : ∀ β', (bad β').card * k ^ (lam * K) ≤ 6 * k ^ L * (k ^ lam - 1) ^ K := by
    intro β'
    have := badWindow_count (k := k) (u := u) hk hu0 huk (ν := Nn) (c := A + Nn * k ^ L * β')
      (D := k ^ g) (L := L) (w := w) (g := g) hD hNg h4 hw1
      (fun s => A + Nn * (s + k ^ L * β')) (fun _ => 0) (fun _ => hD)
      (fun s _ => by congr 1; ring)
    rw [← hlam, hwdiv] at this
    exact this
  set S := (Finset.range (k ^ Bp)).biUnion bad with hS
  have hSc : S.card * k ^ (lam * K) ≤ k ^ Bp * (6 * k ^ L * (k ^ lam - 1) ^ K) := by
    calc S.card * k ^ (lam * K) ≤ (∑ β' ∈ Finset.range (k ^ Bp), (bad β').card) * k ^ (lam * K) :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ β' ∈ Finset.range (k ^ Bp), (bad β').card * k ^ (lam * K) := Finset.sum_mul _ _ _
      _ ≤ ∑ _β' ∈ Finset.range (k ^ Bp), 6 * k ^ L * (k ^ lam - 1) ^ K :=
          Finset.sum_le_sum (fun β' _ => hbadc β')
      _ = k ^ Bp * (6 * k ^ L * (k ^ lam - 1) ^ K) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hQ : 1 ≤ (k ^ lam - 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hlt : S.card < (Finset.range (k ^ L)).card := by
    rw [Finset.card_range]
    by_contra hcon
    rw [not_lt] at hcon
    rw [← pow_mul] at hdec
    have e1 : k ^ L * k ^ (lam * K) ≤ S.card * k ^ (lam * K) := Nat.mul_le_mul_right _ hcon
    have e2 : k ^ L * ((6 * k ^ Bp + 1) * (k ^ lam - 1) ^ K) ≤ k ^ L * k ^ (lam * K) :=
      Nat.mul_le_mul_left _ hdec
    have e3 : k ^ L * 1 ≤ k ^ L * (k ^ lam - 1) ^ K := Nat.mul_le_mul_left _ hQ
    have hkL : 1 ≤ k ^ L := Nat.one_le_pow _ _ (by omega)
    nlinarith
  obtain ⟨s, hsR, hsS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hsL : s < k ^ L := Finset.mem_range.mp hsR
  refine ⟨s, hsL, ?_⟩
  have hnb : s ∉ bad (b s) := by
    intro hmem
    exact hsS (Finset.mem_biUnion.mpr ⟨b s, Finset.mem_range.mpr (hb s), hmem⟩)
  have hfac : HasFactor u (wd k w ((A + Nn * (s + k ^ L * b s)) / k ^ g % k ^ w)) := by
    by_contra hcon
    exact hnb (Finset.mem_filter.mpr ⟨hsR, hcon⟩)
  exact factor_of_window hk hu0 hcan hfac

end Collatz.Buchi.R3.H8
