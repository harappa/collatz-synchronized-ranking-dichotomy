import CollatzProof.Buchi.R3.H3.Statements
import CollatzProof.Buchi.R3.F34.Order
import CollatzProof.Buchi.AutoWFWindow
import CollatzProof.Buchi.AutoWF2eX0

/-!
# Shared definitions of `R3/H3` (no `sorry`)

All the implementation files `U_*.lean` import this file.
The existing components (`l4_Rec` and `l4_rec_*` of `R3/F34/Order.lean`, `autoWF_X0_all`, `autoWF_pow2_X0`) are also visible from here.
Source: the lexicographic results of the written proof (theorem `H3.r6g`, corollary `H3.r6bar`, proposition `H3.r6blk`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi

/-- The partwise replacement `f` of one step M (the lemma `edge` of module `U_P`): $f(1) = (2)$, $f(2) = (1,1)$,
$f(\mu) = (\mu - 2, 1, 1)$ ($\mu \ge 3$). $f(\mu) = \lambda(3B_\mu)$ (the lemma `fM_eq`). -/
def fM (μ : ℕ) : Multiset ℕ :=
  if μ = 1 then {2} else if μ = 2 then {1, 1} else {μ - 2, 1, 1}

/-- $U^\ast = \{(1^a) \uplus (2^b) : a \ge 1, b \ge 0, (a, b) \ne (1, 0)\}$ (from the written proof). -/
def inU (π : Multiset ℕ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ ¬ (a = 1 ∧ b = 0) ∧ π = Multiset.replicate a 1 + Multiset.replicate b 2

/-- $Z = \bigcup_{(\mu) \in S(X_0)} \{B_\mu 2^j : j \ge 0\}$ (from the written proof). -/
def inZ (X0 x : ℕ) : Prop :=
  ∃ μ j : ℕ, Odd μ ∧ 2 ^ μ - 1 ≤ X0 ∧ x = 2 ^ j * (2 ^ μ - 1)

open Classical in
/-- The stage label $c'$ (from the written proof): 2 if $3 \mid x$, 0 if $x \in Z$, and 1 otherwise. -/
noncomputable def cfun (X0 x : ℕ) : ℕ :=
  if x % 3 = 0 then 2 else if inZ X0 x then 0 else 1

/-- Pointwise sum (the shorter list is extended by 0). Used for the form of the separation lemma `lam_sep` of the stage sequence `pseq`. -/
def addL : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addL p q

/-! ## Unfolding `cfun` (with proofs) -/

theorem cfun_of_mod (X0 x : ℕ) (h : x % 3 = 0) : cfun X0 x = 2 := by
  simp [cfun, h]

theorem cfun_of_Z (X0 x : ℕ) (h3 : x % 3 ≠ 0) (hZ : inZ X0 x) : cfun X0 x = 0 := by
  simp [cfun, h3, hZ]

theorem cfun_of_not (X0 x : ℕ) (h3 : x % 3 ≠ 0) (hZ : ¬ inZ X0 x) : cfun X0 x = 1 := by
  simp [cfun, h3, hZ]

theorem cfun_le_two (X0 x : ℕ) : cfun X0 x ≤ 2 := by
  unfold cfun; split_ifs <;> omega

/-- $Z \cap 3\mathbb N = \emptyset$ ($\mu$ is odd, so $B_\mu \equiv 1 \pmod 3$). -/
theorem inZ_not_mod (X0 x : ℕ) (hZ : inZ X0 x) : x % 3 ≠ 0 := by
  obtain ⟨μ, j, ⟨t, rfl⟩, -, rfl⟩ := hZ
  have h4 : ∀ t : ℕ, (2 ^ (2 * t + 1) - 1) % 3 = 1 := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      have h1 : 1 ≤ 2 ^ (2 * t + 1) := Nat.one_le_two_pow
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, pow_add]
      omega
  have h2 : ∀ j : ℕ, 2 ^ j % 3 = 1 ∨ 2 ^ j % 3 = 2 := by
    intro j
    induction j with
    | zero => left; norm_num
    | succ j ih => rw [pow_succ]; omega
  intro h
  rw [Nat.mul_mod, h4] at h
  rcases h2 j with h' | h' <;> rw [h'] at h <;> norm_num at h

end Collatz.Buchi.R3.H3
