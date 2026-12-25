import CollatzProof.Buchi.R3.Q5UB.Defs

/-!
# Implementation of the module `U_TERRAS` of `R3/Q5UB`

Lemma 1 (the Terras bijection, family version). The theorems are proved with no holes.

Outline of the proof (shortened with the existing lemmas `SyncDicho.FMap.cyl` and `follow_diff`, instead of the induction in the written proof):
* `orb_walk`: under `AllD2` every class is active, and each step is an edge by `edge_of_step`.
* `orb_inj`: by `follow_diff`, $2^n(g^nz' - g^nz) = \prod A\,(z' - z)$. Since $g^nz \equiv g^nz' \pmod{2^m}$,
  $2^m2^n \mid \prod A\,(z' - z)$. $A$ is odd ($\gcd(A, 2^m) = 1$, $m \ge 1$), so $2^m2^n \mid z' - z$.
* `orb_surj`: the positive representative $(r \bmod Q) + Q$ of the `r` of `SyncDicho.FMap.cyl` ($Q = 2^m2^n$; $\prod d = 2^n$ under `AllD2`).
* `orb_of_mod`: apply `SyncDicho.FMap.cyl` to the sequence of classes of the orbit of `z`; by its representative $x$ and `orb_inj`, $z \equiv x \equiv r$,
  hence $z' \equiv r$, and by `SyncDicho.FMap.cyl` $z'$ also follows the same sequence.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Q5UB

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open scoped ENNReal Topology

namespace UTERRAS

/-- $m \ge 1$ from `two_le` of the type `FMap (2 ^ m)`. -/
theorem one_le_m (m : ℕ) (g : FMap (2 ^ m)) : 1 ≤ m := by
  have h := g.two_le
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp at h
  · exact h0

/-- Under `AllD2`, the orbit of a positive point stays positive. -/
theorem iter_pos (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (z : ℕ) (hz : 1 ≤ z) :
    ∀ t, 1 ≤ g.step^[t] z := by
  intro t
  induction t with
  | zero => simpa using hz
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨β, hβ, -⟩ := hd (g.cls (g.step^[t] z))
    exact (g.step_spec _ ih hβ).2

/-- Under `AllD2`, the product of the denominators is $2^n$. -/
theorem prodD_eq (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (n : ℕ) (p : ℕ → Fin (2 ^ m)) :
    g.prodD n p = 2 ^ n := by
  unfold FMap.prodD
  have h : ∀ i ∈ Finset.range n, g.coefD (p i) = 2 := fun i _ => by
    obtain ⟨β, hβ, hβd⟩ := hd (p i)
    rw [g.coefD_of hβ, hβd]
  rw [Finset.prod_congr rfl h, Finset.prod_const, Finset.card_range]

/-- The product of the multipliers is coprime to $2^m2^n$ ($A$ is odd). -/
theorem prodA_coprime (m : ℕ) (g : FMap (2 ^ m)) (n : ℕ) (p : ℕ → Fin (2 ^ m)) :
    Nat.Coprime (g.prodA n p) (2 ^ m * 2 ^ n) := by
  have hm := one_le_m m g
  have hcop2 : Nat.Coprime (g.prodA n p) 2 := by
    unfold FMap.prodA
    apply Nat.Coprime.prod_left
    intro i _
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (by omega)) (g.coefA_coprime _)
  rw [← pow_add]
  exact Nat.Coprime.pow_right _ hcop2

/-- A positive representative of an integer `r`: $1 \le x$, $x \equiv r \pmod Q$. -/
theorem pos_rep (r : ℤ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ x : ℕ, 1 ≤ x ∧ (x : ℤ) ≡ r [ZMOD (Q : ℤ)] := by
  have hQ0 : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hnn : 0 ≤ r % (Q : ℤ) := Int.emod_nonneg r hQ0
  refine ⟨(r % (Q : ℤ)).toNat + Q, by omega, ?_⟩
  have hc : (((r % (Q : ℤ)).toNat + Q : ℕ) : ℤ) = r % (Q : ℤ) + (Q : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hnn]
  rw [hc]
  show (r % (Q : ℤ) + (Q : ℤ)) % (Q : ℤ) = r % (Q : ℤ)
  rw [Int.add_emod_right, Int.emod_emod]

end UTERRAS

theorem orb_walk (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (n z : ℕ) (hz : 1 ≤ z) :
    g.Walk n (fun t => g.cls (g.step^[t] z)) := by
  intro i _
  have hpos := UTERRAS.iter_pos m g hd z hz i
  obtain ⟨β, hβ, -⟩ := hd (g.cls (g.step^[i] z))
  obtain ⟨β', hβ', -⟩ := hd (g.cls (g.step (g.step^[i] z)))
  have h := g.edge_of_step (g.step^[i] z) ⟨hpos, by simp [FMap.ActiveClass, hβ]⟩
    (by simp [FMap.ActiveClass, hβ'])
  show g.Edge (g.cls (g.step^[i] z)) (g.cls (g.step^[i + 1] z))
  rw [Function.iterate_succ_apply']
  exact h

theorem orb_inj (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (n z z' : ℕ) (hz : 1 ≤ z) (hz' : 1 ≤ z')
    (h : ∀ t ≤ n, g.cls (g.step^[t] z) = g.cls (g.step^[t] z')) :
    z % (2 ^ m * 2 ^ n) = z' % (2 ^ m * 2 ^ n) := by
  have hw : g.Walk n (fun t => g.cls (g.step^[t] z)) := orb_walk m g hd n z hz
  have hdiff := g.follow_diff hw hz hz' (fun i _ => rfl) (fun i hi => (h i hi).symm) n le_rfl
  rw [UTERRAS.prodD_eq m g hd] at hdiff
  -- $g^n z \equiv g^n z' \pmod{2^m}$
  have hmodM : ((2 ^ m : ℕ) : ℤ) ∣ ((g.step^[n] z' : ℕ) : ℤ) - ((g.step^[n] z : ℕ) : ℤ) := by
    have h1 : (g.step^[n] z) % 2 ^ m = (g.step^[n] z') % 2 ^ m := by
      have := congrArg Fin.val (h n le_rfl)
      simpa [FMap.cls] using this
    exact Nat.modEq_iff_dvd.mp h1
  set P : ℕ := g.prodA n (fun t => g.cls (g.step^[t] z)) with hP
  have hcop : IsCoprime ((2 ^ m * 2 ^ n : ℕ) : ℤ) (P : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr (UTERRAS.prodA_coprime m g n _)).symm
  have hdvd : ((2 ^ m * 2 ^ n : ℕ) : ℤ) ∣ (P : ℤ) * ((z' : ℤ) - (z : ℤ)) := by
    obtain ⟨k, hk⟩ := hmodM
    refine ⟨k, ?_⟩
    rw [← hdiff, hk]
    push_cast
    ring
  have hdvd' := hcop.dvd_of_dvd_mul_left hdvd
  exact Nat.modEq_iff_dvd.mpr hdvd'

theorem orb_of_mod (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (n z z' : ℕ) (hz : 1 ≤ z) (hz' : 1 ≤ z')
    (h : z % (2 ^ m * 2 ^ n) = z' % (2 ^ m * 2 ^ n)) :
    ∀ t ≤ n, g.cls (g.step^[t] z) = g.cls (g.step^[t] z') := by
  have hw : g.Walk n (fun t => g.cls (g.step^[t] z)) := orb_walk m g hd n z hz
  obtain ⟨r, -, hr⟩ := g.cyl n _ hw
  rw [UTERRAS.prodD_eq m g hd] at hr
  obtain ⟨x, hx1, hxr⟩ := UTERRAS.pos_rep r (2 ^ m * 2 ^ n) (by positivity)
  have hxf := hr x hx1 hxr
  have hzx : z % (2 ^ m * 2 ^ n) = x % (2 ^ m * 2 ^ n) :=
    orb_inj m g hd n z x hz hx1 (fun t ht => (hxf t ht).symm)
  have hz'r : (z' : ℤ) ≡ r [ZMOD ((2 ^ m * 2 ^ n : ℕ) : ℤ)] := by
    have h1 : z' ≡ x [MOD 2 ^ m * 2 ^ n] := h.symm.trans hzx
    exact (Int.natCast_modEq_iff.mpr h1).trans hxr
  intro t ht
  exact (hr z' hz' hz'r t ht).symm

theorem orb_surj (m : ℕ) (g : FMap (2 ^ m)) (hd : AllD2 g) (n : ℕ) (p : ℕ → Fin (2 ^ m))
    (hp : g.Walk n p) : ∃ z, 1 ≤ z ∧ ∀ t ≤ n, g.cls (g.step^[t] z) = p t := by
  obtain ⟨r, -, hr⟩ := g.cyl n p hp
  rw [UTERRAS.prodD_eq m g hd] at hr
  obtain ⟨x, hx1, hxr⟩ := UTERRAS.pos_rep r (2 ^ m * 2 ^ n) (by positivity)
  exact ⟨x, hx1, hr x hx1 hxr⟩

theorem lemma1 : lemma1_stmt := by
  intro m g hd n
  exact ⟨fun z hz => orb_walk m g hd n z hz,
    fun z z' hz hz' => ⟨orb_inj m g hd n z z' hz hz', orb_of_mod m g hd n z z' hz hz'⟩,
    fun p hp => orb_surj m g hd n p hp⟩

end Collatz.Buchi.R3.Q5UB
