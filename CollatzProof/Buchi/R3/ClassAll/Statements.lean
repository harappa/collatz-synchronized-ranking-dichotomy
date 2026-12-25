import CollatzProof.Buchi.R3.H8.EvenHD
import CollatzProof.Buchi.R3.Wide.Main

/-!
# Statement of the main theorem of the accompanying paper: every base $k \ge 2$, `D` a union of classes

The earlier theorems (with the type conditions `TypeT0` / `TypeT012` / `TypeT1`) are rearranged as corollaries of one statement,
"every base $k \ge 2$, `D` a nonempty union of residue classes". No mathematics beyond the earlier results is added: the proof combines `H8.evenHD`
(even bases, no transitivity) and `Wide.thm1` (odd bases).

Evidence for the even-base part (`H8.evenGuard`): the Lean kernel, and an exhaustive search over small cases (numerical; no
non-failing candidate in the settled range). Remarks on the level of checking (including the absence of a check by a human
expert) are collected in one place at the head of `R3/Paper3.lean`.

**Base-by-base form**: the main theorem is `classHD_base_stmt` (transitivity is assumed only for odd bases),
and the earlier main theorem `classHD_all_stmt` (transitivity assumed at every base) is its corollary.


-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.ClassAll

open Collatz.Buchi
open Collatz.Buchi.R3.F56 (HD ClassUnion)

universe u

/-- **Main theorem (base-by-base form)**: for every base `k ≥ 2`, let `≺` be recognized by a finite automaton in base `k` with least-significant-digit alignment
(`RelRecognizedBy k R N`) and well-founded, and **transitive when `k` is odd** (transitivity is not assumed for even bases).
If `D` is a nonempty union of residue classes modulo `2^c` (`ClassUnion D c`, any `c ≥ 0`), then (H$_D$) fails.
(H$_D$) (`F56.HD`) requires `T^s z ≺ z` at **every later visit** `T^s z ∈ D` from `z ∈ D` to `D` (`s ≥ 1`, `T^s z > 2`; not only
the first return). Even bases: `H8.evenHD_stmt`; odd bases: `Wide.thm1_stmt`.
Whether transitivity can be dropped for odd bases is not settled (an open question of the accompanying paper). -/
def classHD_base_stmt.{v} : Prop :=
  ∀ {τ : Type v} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (k % 2 = 1 → ∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, ClassUnion D c → D.Nonempty → ¬ HD D R

/-- **The earlier main theorem**. A corollary of `classHD_base_stmt`: for every base `k ≥ 2`, let `≺` be recognized by a finite automaton in base `k` with
least-significant-digit alignment (`RelRecognizedBy k R N`), transitive and well-founded. If `D` is a nonempty union of residue classes modulo `2^c`
(`ClassUnion D c`, any `c ≥ 0`), then (H$_D$) fails. Here (H$_D$) (`F56.HD`) requires `T^s z ≺ z` at **every later visit**
`T^s z ∈ D` from `z ∈ D` to `D` (`s ≥ 1`, `T^s z > 2`; not only the first return).

Transitivity is not used for even bases (`H8.evenHD_stmt`). It is used for odd bases (`Wide.thm1_stmt`).
What the odd-base form becomes without transitivity is not settled. -/
def classHD_all_stmt.{v} : Prop :=
  ∀ {τ : Type v} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ {D : Set ℕ} {c : ℕ}, ClassUnion D c → D.Nonempty → ¬ HD D R

end Collatz.Buchi.R3.ClassAll
