import CollatzProof.Buchi.R3.F7.U6

/-!
# Module `F7.U7` of `R3/F7`

Proofs of the lemmas of module `F7.U7`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

namespace NDMap

variable (G : NDMap M)

/-- [`F7.U7`] (a″) ⇒ (a′) (reusing `classAffine_recognizable`). -/
lemma condA''_to_condA' : G.CondA'' → G.CondA' := by
  rintro ⟨a, c, hfib, F, hdesc⟩ k hk
  exact ⟨G.classAffine a c,
    classAffine_recognizable (by have := G.two_le; omega) hk a c, hfib, F, hdesc⟩


end NDMap

end Collatz.Buchi.R3.F7
