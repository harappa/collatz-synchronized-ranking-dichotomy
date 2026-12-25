/-
# Assembly for the theorem on rational readers (transitive, forward well-founded relations; every base $b \ge 2$; orbit side: families with $Q = 1$)

Statements: `RatRd/Statements.lean`. Implementation: `U_CORE` (reader side: standard form, form with $P$ empty, general form, core lemma, the leading-digit
version, the counterexample in the usual direction), `U_ORB1` (reduction and certificates) and `U_ORB2` (the family theorem on the orbit side).

-/
import CollatzProof.Buchi.R3.RatRd.U_CORE
import CollatzProof.Buchi.R3.RatRd.U_ORB1
import CollatzProof.Buchi.R3.RatRd.U_ORB2
