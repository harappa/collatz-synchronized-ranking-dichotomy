import CollatzProof.Buchi.R3.H8.GuardWide

/-!
# The guard hit (`guardHitAt_stmt`) and the barrier for `D` containing a class (`classGuardAt_stmt`) are equivalent in each base

A reduction in the written proof, formalized in Lean. With the base `k` fixed, the statements
`guardHitAt_stmt k` (the base-`k` form of `guardHit_stmt`) and `classGuardAt_stmt k` (the base-`k` form of the wide form `evenGuardWide_stmt`) are given, and
**in every base `k ≥ 2` the two are equivalent** (`guard_iff`). Even bases are not used.

- `guardHitAt_stmt` ⇒ `classGuardAt_stmt`: apply the former to the relation `≺''` (`splitRel R c d0'`, `d0' = d0 mod 2^c`). `≺''` is automatic in base `k`
  (`splitRel_recognized`; classes modulo `2^c` are read in every base by a finite machine reading from the low digits), and well-founded if `R` is
  (`splitRel_wf`, without transitivity). The cut-off is raised to `max B d0` (for the case `d0 ≥ 2^c`).
- `classGuardAt_stmt` ⇒ `guardHitAt_stmt`: take `D` to be the class `{n | n ≡ d0 (mod 2^c)}` itself. It follows with the same `R`.

Consequence: the question of `classGuardAt_stmt` without transitivity in odd bases
**is exactly the question whether `guardHitAt_stmt` holds in odd bases** (apply `guard_iff` to an odd `k`).

The written proof's reduction has the form `d0 < 2^c`; here the cut-off is raised so that `d0` is arbitrary
(the wide form, the same as `H8.evenGuardWide_stmt`). Otherwise the route is that of the written proof's reduction.

-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H8

open Collatz.Buchi
open Collatz.Buchi.R3.F56 (ContainsClass)

universe u

/-- **The base-`k` form of `guardHit_stmt`**: for every relation `≺` that is automatic in base `k` with least-significant-digit alignment and well-founded
(transitivity not assumed), every cut-off `B`, and every class `d0 < 2^c` modulo `2^c`, there are `x` and a time `t ≥ 1` with `T^i x > B` (`0 ≤ i ≤ t`),
`T^t x ≡ d0 (mod 2^c)`, `T^t x ⊀ x`. `guardHit_stmt` states this for every even base. -/
def guardHitAt_stmt.{v} (k : ℕ) : Prop :=
  ∀ {τ : Type v} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
    ∀ (B c d0 : ℕ), d0 < 2 ^ c →
      ∃ x t, 1 ≤ t ∧ (∀ i, i ≤ t → B < T^[i] x) ∧ T^[t] x % 2 ^ c = d0 ∧ ¬ R (T^[t] x) x

/-- **The base-`k` form of the wide form of `evenGuard_stmt`**: let `≺` be automatic in base `k` with least-significant-digit alignment and well-founded
(transitivity not assumed), and `D ⊇ d0 + 2^c ℕ` (`d0` and `c` arbitrary; `D` need not be automatic). Then for
every cut-off `B`, (H$_D$) with cut-off `B` fails. `evenGuardWide_stmt` states this for every even base. -/
def classGuardAt_stmt.{v} (k : ℕ) : Prop :=
  ∀ {τ : Type v} [Fintype τ] {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
    ∀ {D : Set ℕ} {c d0 : ℕ}, ContainsClass D c d0 → ∀ B, ¬ HDB D R B

/-- `guardHitAt_stmt` ⇒ `classGuardAt_stmt` (for each base `k`; even bases are not used). -/
theorem classGuardAt_of_guardHitAt {k : ℕ} (h : guardHitAt_stmt.{u} k) : classGuardAt_stmt.{u} k := by
  intro τ _ R N hN hwf D c d0 hD B hH
  have hlt : d0 % 2 ^ c < 2 ^ c := Nat.mod_lt _ (by positivity)
  obtain ⟨x, t, ht1, hB, ht, hnot⟩ :=
    h (splitRel_recognized hN c (d0 % 2 ^ c)) (splitRel_wf hwf c (d0 % 2 ^ c)) (max B d0) c (d0 % 2 ^ c) hlt
  apply hnot
  by_cases hx : x % 2 ^ c = d0 % 2 ^ c
  · have h0 : max B d0 < x := by simpa using hB 0 (Nat.zero_le _)
    have hs : max B d0 < T^[t] x := hB t le_rfl
    have hxD : x ∈ D := mem_of_containsClass hD hx (le_of_lt (lt_of_le_of_lt (le_max_right _ _) h0))
    have htD : T^[t] x ∈ D := mem_of_containsClass hD ht (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs))
    exact Or.inl ⟨hH x t hxD ht1 htD (fun i hi => lt_of_le_of_lt (le_max_left _ _) (hB i hi)), ht, hx⟩
  · exact Or.inr ⟨ht, hx⟩

/-- `classGuardAt_stmt` ⇒ `guardHitAt_stmt` (for each base `k`, with the same `≺`; `D` is taken to be the class itself). -/
theorem guardHitAt_of_classGuardAt {k : ℕ} (h : classGuardAt_stmt.{u} k) : guardHitAt_stmt.{u} k := by
  intro τ _ R N hN hwf B c d0 hd0
  let D : Set ℕ := {n | n % 2 ^ c = d0}
  have hD : ContainsClass D c d0 := by
    intro m
    show (d0 + 2 ^ c * m) % 2 ^ c = d0
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
  by_contra hno
  apply h hN hwf hD B
  intro z s hz hs hzs hcut
  by_contra hR
  exact hno ⟨z, s, hs, hcut, hzs, hR⟩

/-- **The equivalence**: in each base, `guardHitAt_stmt` and `classGuardAt_stmt` (the wide form) are equivalent. Neither `2 ≤ k` nor parity is used. -/
theorem guard_iff (k : ℕ) : guardHitAt_stmt.{u} k ↔ classGuardAt_stmt.{u} k :=
  ⟨classGuardAt_of_guardHitAt, guardHitAt_of_classGuardAt⟩

/-- `guardHit_stmt` (every even base) is the universal statement of the base-`k` form. -/
theorem guardHitAt_of_guardHit (h : guardHit_stmt.{u}) {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0) :
    guardHitAt_stmt.{u} k := by
  intro τ _ R N hN hwf B c d0 hd0
  exact h hk hev hN hwf B c d0 hd0

/-- **The wide form `evenGuardWide_stmt` is a corollary of `guardHit_stmt`**. -/
theorem evenGuardWide_of_guardHit (h : guardHit_stmt.{u}) : evenGuardWide_stmt.{u} := by
  intro τ _ k hk hev R N hN hwf D c d0 hD B
  exact classGuardAt_of_guardHitAt (guardHitAt_of_guardHit h hk hev) hN hwf hD B

/-- `guardHit_stmt` is also a corollary of `evenGuardWide_stmt` (the converse of the equivalence, even bases). -/
theorem guardHit_of_evenGuardWide (h : evenGuardWide_stmt.{u}) : guardHit_stmt.{u} := by
  intro τ _ k hk hev R N hN hwf B c d0 hd0
  refine guardHitAt_of_classGuardAt (k := k) ?_ hN hwf B c d0 hd0
  intro τ' _ R' N' hN' hwf' D c' d0' hD' B'
  exact h hk hev hN' hwf' hD' B'

/-- A restatement of the question for odd bases: in an odd base `k`, `classGuardAt_stmt` without transitivity is equivalent to `guardHitAt_stmt` in base `k`. -/
theorem j10_iff_guardHitAt {k : ℕ} (_hodd : k % 2 = 1) :
    classGuardAt_stmt.{u} k ↔ guardHitAt_stmt.{u} k := (guard_iff k).symm

/-! ## Check: neither side of the equivalence is vacuous (in even bases both sides are theorems) -/

example : guardHitAt_stmt.{0} 2 := guardHitAt_of_guardHit guardHit le_rfl rfl
example : classGuardAt_stmt.{0} 2 := (guard_iff 2).1 (guardHitAt_of_guardHit guardHit le_rfl rfl)

end Collatz.Buchi.R3.H8
