import CollatzProof.Buchi.R3.F56.Statements

/-!
# `R3/H8`: statements on return maps in even bases (including the corollaries for the bases `2^e` and the forms for every base)

Scope: the part for the bases `2^e` of the even-numbers result `F56.q4even_stmt` (in the written proof, a reduction relying on Theorem 12 of
Mangano (2026)), and the parts for the bases `2^e` of `F56.thm1_stmt` and `F56.thm2_stmt` (in the written proof, for the bases `2^e`,
only type T1 was covered, by `F56.thm3_stmt`, and types T2 and T3 only under the condition `log₂ ρ(D) < h_*` of the entropy form,
a corollary of Theorem 12 of Mangano (2026)).

**Route of the construction (our own)**: without using Theorem 12 of Mangano (2026),
the guard argument (independent of the base) and the climb in even bases (the Terras translation) are used at a single
time. The center is `guardHit_stmt` (the guard hit). From it, `evenGuard_stmt` (in every even base, if `D` contains a class,
then (H$_D$) without waiting and with cut-off `B` fails; transitivity is not needed) follows in a few lines, and for the bases `2^e`,
`F56.q4even_stmt`, `F56.thm1_stmt` and `F56.thm2_stmt` (with neither the conditions of the types T0–T2
nor the entropy condition) are its corollaries.
In the work we searched we did not find the same or a stronger claim;
for the attribution see the note at `guardHit_stmt`.
The form of (H$_D$) in even bases without transitivity is `evenHD` in `EvenHD.lean`.

Definitions reused: `HD`, `DescRet`, `ClassUnion`, `ContainsClass`, `TypeT012` (`R3/F56/Statements.lean`),
`RelRecognizedBy` (`Order.lean`; least-significant-digit alignment, pair words padded with the least digit 0), `AutoWFAcc.IsReturn`.

This file contains only `def … _stmt : Prop` and reductions between statements (no `sorry`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H8

open Collatz.Buchi
open Collatz.Buchi.R3.F56 (HD DescRet ClassUnion ContainsClass TypeT012 thm1_stmt descHD_stmt)

/-! ## Definitions -/

/-- (H$_D$) with cut-off `B`: if `z ∈ D`, `s ≥ 1`, `T^s z ∈ D`, and the intermediate values `T^i z` (`0 ≤ i ≤ s`) are all above `B`, then
`T^s z ≺ z`. `HDB D R 2` follows from `HD D R` (only the end point `> 2`) (`hdb_of_hd`). -/
def HDB (D : Set ℕ) (R : ℕ → ℕ → Prop) (B : ℕ) : Prop :=
  ∀ z s, z ∈ D → 1 ≤ s → T^[s] z ∈ D → (∀ i, i ≤ s → B < T^[i] z) → R (T^[s] z) z

/-- "Descends along `T_D`" with cut-off `B` (the statement of the entropy form: for every point `n > B` of `D` with a return time
`j`, `T^j n ≺ n`). For `B = 2` it is the same as `DescRet`. -/
def DescRetB (D : Set ℕ) (R : ℕ → ℕ → Prop) (B : ℕ) : Prop :=
  ∀ n, n ∈ D → B < n → ∀ j, AutoWFAcc.IsReturn D n j → R (T^[j] n) n

/-! ## The central statements (the main theorems of the construction) -/

/-- **The guard hit** (proved in Lean; in the work we searched we did not find the same or a stronger claim. Attribution: in our reading it can also be obtained
by modifying the proof of the Lean theorem of EvanOman (2026) (replacing the 2-adic target at the end point; every base) and, for the bases `2` and `2^e`, by
modifying the proof of Theorem 3 of carry_finch (2026, rStation, v2) (changing the choice of the initial low word); none of these sketches has been checked. For
the bases `2` and `2^e`, the case `c = 0` is contained in the statement of Theorem 3 of carry_finch (2026, v2) (any `B`). For `c = 0`, the statement of EvanOman
(2026) gives only `B ≤ 2`): the base `k` is even (`k = 2^e k'`, `e ≥ 1`, `k'` any odd number; this includes the powers of 2), and `≺` is automatic in base
`k` with least-significant-digit alignment and well-founded (**transitivity is not assumed**). Then for every cut-off `B` and every class `d0` modulo `2^c`,
there are `x` and a time `t ≥ 1` with `T^i x > B` (`0 ≤ i ≤ t`), `T^t x ≡ d0 (mod 2^c)`, `T^t x ⊀ x`. -/
def guardHit_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ∀ (B c d0 : ℕ), d0 < 2 ^ c →
        ∃ x t, 1 ≤ t ∧ (∀ i, i ≤ t → B < T^[i] x) ∧ T^[t] x % 2 ^ c = d0 ∧ ¬ R (T^[t] x) x

/-- **The barrier for even bases** (proved in Lean; in the work we searched we did not find the same or a stronger claim. Attribution as
for `guardHit_stmt` (see its note; the implication from `guardHit_stmt` is `classGuardAt_of_guardHitAt` in `GuardIff.lean`). For the bases
`2` and `2^e`, the case `c = 0` (`D ⊇ ℕ`) is contained in the statement of Theorem 3 of carry_finch (2026, v2) (any `B`). In the other even
bases, the statement of EvanOman (2026) and the Lean implication give only `B ≤ 2`, and `B ≥ 3` in the even bases that are not powers of 2 is
contained in neither statement): the base `k` is even, `≺` is automatic in base `k` with least-significant-digit alignment and well-founded
(no transitivity), and `D ⊇ d0 + 2^c ℕ` (`D` need not be automatic, `c ≥ 0`). Then for every cut-off `B`, (H$_D$) with cut-off `B` fails. -/
def evenGuard_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → k % 2 = 0 →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, d0 < 2 ^ c → ContainsClass D c d0 → ∀ B, ¬ HDB D R B

/-! ## Statements of the parts for the bases `2^e` of the written proof's claims (including the entropy form) -/

/-- **The even-numbers result in the bases `2^e`** (in the written proof, a reduction from Theorem 12 of Mangano (2026); proved, relying on that theorem): `k = 2^e`
(`e ≥ 1`), `≺` automatic in base `k` with least-significant-digit alignment, transitive, and well-founded, and `D ⊇ 2ℕ` (automaticity of `D` is not needed:
the written proof's statement has "`D` is automatic in base `k`", and the form without it is taken in the same strength as `F56.q4even_stmt`). Then `≺` does not
descend along `T_D`. -/
def q4evenPow2_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, (∀ n, n % 2 = 0 → n ∈ D) → ¬ DescRet D R

/-- **The even-numbers result in every base `k ≥ 2`**. The reduction goes through `thm1All_stmt` and
`F56.descHD_stmt` (`q4evenAll_of`), not through `F56.q4even`. The case of the bases `2^e` is `q4evenPow2_stmt`. -/
def q4evenAll_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ}, (∀ n, n % 2 = 0 → n ∈ D) → ¬ DescRet D R

/-- **`F56.thm1_stmt` in the bases `2^e`** (`F56.thm1_stmt` covers odd bases only; this is the same statement in the bases `2^e`. Not found in the work we
searched; attribution as in the note at `guardHit_stmt`: in our reading the central `guardHit_stmt` and `evenGuard_stmt` can also be obtained by modifying
EvanOman (2026), and for the bases `2^e` Theorem 3 of carry_finch (2026, v2); unchecked): if `k = 2^e`, `≺` is automatic, transitive and well-founded,
and `D ⊇ d0 + 2^c ℕ` (`c ≥ 1`), then (H$_D$) fails. Transitivity is kept as a hypothesis to match `F56.thm1_stmt` (the construction does not use it). -/
def thm1Pow2_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, 1 ≤ c → d0 < 2 ^ c → ContainsClass D c d0 → ¬ HD D R

/-- **`F56.thm1_stmt` in every base** (not found in the work we searched; attribution as in the note at `guardHit_stmt`: in our reading also obtainable
by modifying EvanOman (2026), and for `2^e` Theorem 3 of carry_finch (2026, v2); unchecked): odd bases by `F56.thm1`, even bases by `evenGuard_stmt`. -/
def thm1All_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c d0 : ℕ}, 1 ≤ c → d0 < 2 ^ c → ContainsClass D c d0 → ¬ HD D R

/-- **`F56.thm2_stmt` in the bases `2^e`** (`F56.thm2_stmt` covers the types T0–T2 in the even bases that are not powers of 2; this is the same statement in
the bases `2^e`. Informally, in the bases `2^e` only T0 (`F56.thm0`) and T1 (`F56.thm3`) were proved, and T2 only under the condition of the entropy form.
The whole of T2 was not found in the work we searched; attribution as in the note at `guardHit_stmt`: in our reading also obtainable by modifying
EvanOman (2026), and for `2^e` Theorem 3 of carry_finch (2026, v2); unchecked). -/
def thm2Pow2_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, 1 ≤ c → ClassUnion D c → D.Nonempty → TypeT012 D c → ¬ HD D R

/-- **The entropy form in the bases `2^e`, without the entropy condition** (the entropy form: `D` a union of classes modulo `2^c`,
`log₂ ρ(D) < h_*`, base 2 (hence `2^e`), transitive and well-founded, cut-off `B` ⇒ no descent along `T_D`; a corollary of Theorem 12 of Mangano (2026)). Here
the condition `log₂ ρ(D) < h_*` is removed, and only that `D` is non-empty is assumed (**stronger than the entropy form**; not found in the work we searched;
attribution as in the note at `guardHit_stmt`: in our reading also obtainable by modifying EvanOman (2026), and for `2^e` carry_finch (2026, v2); unchecked). -/
def q4entPow2_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, ClassUnion D c → D.Nonempty → ∀ B, ¬ DescRetB D R B

/-! ## Reductions between statements (no `sorry`) -/

universe u

lemma hdb_of_hd {D : Set ℕ} {R : ℕ → ℕ → Prop} (h : HD D R) : HDB D R 2 :=
  fun z s hz hs hsD hB => h z s hz hs hsD (hB s le_rfl)

/-- The chain: if the relation is transitive and descends along `T_D` with cut-off `B`, then (H$_D$) with cut-off `B` holds (a copy of `F56.descHD`). -/
theorem hdb_of_descRetB {D : Set ℕ} {R : ℕ → ℕ → Prop} {B : ℕ}
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : DescRetB D R B) : HDB D R B := by
  intro z s
  induction s using Nat.strong_induction_on generalizing z with
  | _ s ih =>
  intro hz hs hsD hB
  classical
  have hex : ∃ j, 1 ≤ j ∧ T^[j] z ∈ D := ⟨s, hs, hsD⟩
  obtain ⟨hj1, hjD⟩ := Nat.find_spec hex
  have hjs : Nat.find hex ≤ s := Nat.find_min' hex ⟨hs, hsD⟩
  have hret : AutoWFAcc.IsReturn D z (Nat.find hex) :=
    ⟨hj1, hjD, fun i hi1 hij hiD => Nat.find_min hex hij ⟨hi1, hiD⟩⟩
  have hR := hdesc z hz (by simpa using hB 0 (Nat.zero_le _)) _ hret
  rcases Nat.eq_or_lt_of_le hjs with heq | hlt
  · rw [← heq]; exact hR
  · have e : ∀ i, T^[i] (T^[Nat.find hex] z) = T^[i + Nat.find hex] z := fun i => by
      rw [Function.iterate_add_apply]
    have hss : s - Nat.find hex + Nat.find hex = s := by omega
    have h1 := ih (s - Nat.find hex) (by omega) (T^[Nat.find hex] z) hjD (by omega)
      (by rw [e, hss]; exact hsD) (fun i hi => by rw [e]; exact hB _ (by omega))
    rw [e, hss] at h1
    exact htrans _ _ _ h1 hR

/-- A non-empty union `D` of classes contains a class. -/
lemma containsClass_of_classUnion {D : Set ℕ} {c : ℕ} (hD : ClassUnion D c) {d : ℕ} (hd : d ∈ D) :
    ContainsClass D c (d % 2 ^ c) := by
  intro m
  rw [hD, Nat.add_mul_mod_self_left, Nat.mod_mod, ← hD]
  exact hd

/-- From the barrier for even bases, the form of `F56.thm1_stmt` in the bases `2^e`. -/
theorem thm1Pow2_of (hE : evenGuard_stmt.{u}) : thm1Pow2_stmt.{u} := by
  intro τ _ e he R N hN _ hwf D c d0 _ hd0 hD hH
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hev : 2 ^ e % 2 = 0 := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ]; simp
  exact hE hk hev hN hwf hd0 hD 2 (hdb_of_hd hH)

/-- From the barrier for even bases, the form of `F56.thm2_stmt` in the bases `2^e` (the type condition `TypeT012` is not used). -/
theorem thm2Pow2_of (hE : evenGuard_stmt.{u}) : thm2Pow2_stmt.{u} := by
  intro τ _ e he R N hN htrans hwf D c hc hDc hne _ hH
  obtain ⟨d, hd⟩ := hne
  exact thm1Pow2_of hE he hN htrans hwf hc (Nat.mod_lt _ (by positivity))
    (containsClass_of_classUnion hDc hd) hH

/-- From the barrier for even bases and the chain, the entropy form in the bases `2^e` (without the entropy condition). -/
theorem q4entPow2_of (hE : evenGuard_stmt.{u}) : q4entPow2_stmt.{u} := by
  intro τ _ e he R N hN htrans hwf D c hDc hne B hdesc
  obtain ⟨d, hd⟩ := hne
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hev : 2 ^ e % 2 = 0 := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ]; simp
  exact hE hk hev hN hwf (Nat.mod_lt _ (by positivity)) (containsClass_of_classUnion hDc hd) B
    (hdb_of_descRetB htrans hdesc)

/-- From the barrier for even bases and `F56.thm1_stmt` (odd bases), the form of `F56.thm1_stmt` in every base. -/
theorem thm1All_of (hE : evenGuard_stmt.{u}) (h1 : thm1_stmt.{u}) : thm1All_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf D c d0 hc hd0 hD hH
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · exact hE hk hev hN hwf hd0 hD 2 (hdb_of_hd hH)
  · exact h1 (by omega) hodd hN htrans hwf hc hd0 hD hH

/-- From the form of `F56.thm1_stmt` in every base and the chain, the even-numbers result in every base (`D' = 2ℕ`, `c = 1`, `d0 = 0`). -/
theorem q4evenAll_of (h : thm1All_stmt.{u}) (hC : descHD_stmt) : q4evenAll_stmt.{u} := by
  intro τ _ k hk R N hN htrans hwf D heven hdesc
  exact h hk hN htrans hwf (c := 1) (d0 := 0) le_rfl (by norm_num)
    (fun m => heven _ (by omega)) (hC D R htrans hdesc)

/-- From the even-numbers result in every base, the even-numbers result in the bases `2^e`. -/
theorem q4evenPow2_of (h : q4evenAll_stmt.{u}) : q4evenPow2_stmt.{u} := by
  intro τ _ e he R N hN htrans hwf D heven
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  exact h hk hN htrans hwf heven

end Collatz.Buchi.R3.H8
