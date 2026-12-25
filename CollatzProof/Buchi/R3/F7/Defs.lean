import CollatzProof.Buchi.R3.F7.Statements

/-!
# Definitions for the module `F7.U0` of `R3/F7`

The definitions used by module `F7.U0`, and a lemma about them.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

/-- The orbit along the label sequence `q`: `lorb q x 0 = x`, `lorb q x (i+1) = brApp (q i) (lorb q x i)`. -/
def lorb (q : ℕ → Branch) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i + 1 => brApp (q i) (lorb q x i)

/-- An `FMap` in which every class halts (a container for reusing `rho_pos`, `rho_pow_M`, `PresAux.classAffine_semilinear` for `NDMap`;
`classAffine` does not depend on the map, so it agrees by definition). [`F7.U0`] -/
def haltFMap (M : ℕ) (hM : 2 ≤ M) : FMap M where
  br _ := none
  two_le := hM
  F1 _ _ h := by cases h
  F2 _ _ h := by cases h
  F3 _ _ h := by cases h
  F4 _ _ h := by cases h

namespace NDMap

variable (G : NDMap M)

open Classical in
/-- The set of all branches used (finite). Used to count labelled walks of length `< M` as a finite set. [`F7.U0`]
Classical, since `Branch` has no `DecidableEq` (one could also write `deriving instance DecidableEq` in a separate file). -/
noncomputable def allBr : Finset Branch := Finset.univ.biUnion G.br

/-- [`F7.U0`] `classAffine` agrees by definition with that of `haltFMap` (to reuse `classAffine_recognizable` and
`PresAux.classAffine_semilinear`). -/
lemma classAffine_eq (a c : Fin M → ℕ) :
    G.classAffine a c = (haltFMap M G.two_le).classAffine a c := rfl

end NDMap

end Collatz.Buchi.R3.F7
