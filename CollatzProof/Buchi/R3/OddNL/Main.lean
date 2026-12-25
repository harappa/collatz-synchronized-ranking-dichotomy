import CollatzProof.Buchi.R3.OddNL.U_OM
import CollatzProof.Buchi.R3.OddNL.U_CC

/-!
# Theorem `OddNL.oddNL` without hypotheses

`R3/H5` contains only the statement `H5.oddNL_stmt` of theorem `OddNL.oddNL` and the hypothesis `H5.HypCoverL` (covering lemma `OddNL.coverL`).
Here `OddNL.coverL` is formalized as well (modules `U_CF`, `U_CH`, `U_CD`, `U_CC`, `U_OT`, `U_OA`, `U_OW`, `U_OK`, `U_OM`).

- `oddNL`: theorem `OddNL.oddNL` of the written proof. No hypotheses.
- `coverL`, `coverL_suff`, `coverL_n0one_false`: the covering lemma `OddNL.coverL`, its sufficient condition, and its failure for `n_0 = 1`.
- `hypCoverL`: the hypothesis `H5.HypCoverL` holds.

The statement `OddNL.winPrime_stmt` (the real form of the primed window lemma) is optional; the route to `OddNL.oddNL` uses the natural-number form `H5.winCountPert`, so
it is not proved.
-/
