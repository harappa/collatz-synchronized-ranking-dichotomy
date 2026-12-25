/-
Bundling of the conditional form of theorem `Z03.z03skPrime_stmt`. A conditional theorem with the transcription `MaynardThm34Hyp` (`Statements.lean`) of
Theorem 3.4 of Maynard (arXiv:1405.2593v2) as a hypothesis (argument). It is not made an `axiom`.
It is not counted among the main results of the written proof.
-/
import CollatzProof.Buchi.R3.Z03.U_BRIDGE
import CollatzProof.Buchi.R3.Z03.U_FAM
import CollatzProof.Buchi.R3.Z03.U_THM
import CollatzProof.Buchi.R3.Z03.U_AUT
import CollatzProof.Buchi.R3.Z03.U_CHK

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z03

/-- Lemma `Z03.z03p_stmt` (`z03p_stmt`) under `MaynardThm34Hyp` (Theorem 3.4 of Maynard): for every `B`, primes `B < p < q` and `j ≥ 1` with `q = T^j(p)`, intermediate points odd and `≥ p`. -/
theorem z03pCond : z03pCond_stmt := fun h => z03p_of_fixedTwo (fixedTwo_of_hyp 2 (by norm_num) h)

/-- Theorem `Z03.z03skPrime_stmt` (`z03skPrime_stmt`) under the same hypothesis: for `≺` without finite cycles, invariant under all prime permutations fixing finitely many primes, every `N₀` has an odd `n > N₀` with `T(n) ⊀ n`. -/
theorem z03skPrimeCond : z03skPrimeCond_stmt := fun h => z03skPrime_of_z03p (z03pCond h)

/-- The corollary (`z03skCor_stmt`) under the same hypothesis. There is no relation definable with parameters in `(ℕ, ×)` and without finite cycles such that `T(n) ≺ n` for all `n > 2`. -/
theorem z03skCorCond : z03skCorCond_stmt := fun h => z03skCor_of_z03skPrime (z03skPrimeCond h)

end Collatz.Buchi.R3.Z03
