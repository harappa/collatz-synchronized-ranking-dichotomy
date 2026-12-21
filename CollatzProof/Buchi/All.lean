/-
Index of the formalization (numbers are those of the paper; the root module `Paper` restates its results). The names `LemmaB` and `lemmaB*` refer to Corollary 3.5 (no ranking function with automatic graph decreases along `T`), called Lemma B in the author's working notes.
* `LemmaB`: the general part (linear bounds on numbers of digits, pumping), a non-strict form (`lemmaB'`) and Corollary 3.5 (`lemmaB`).
* `NonVacuous`: the hypothesis of Corollary 3.5 is not vacuous (the graph of the identity map is recognized).
* `Order`: the comparison extended to automatic strict partial orders with finite down-sets, recognition of `<`, and Corollary 3.5 rederived (Theorem 3.7, Lemma 3.6).
* `General`: Lemmas 3.1 and 3.2 in value form, Theorem 3.4 (Theorem C) for a general map `f`, and Corollary 3.5 derived from it.
* `AutoWFOdd`: for an odd base `k ≥ 3`, no transitive well-founded relation that is automatic in base `k` represents the descent of `T`.
* `AutoWF2e`: the same for a base `k = 2^e`. Corollary `autoWF_odd_or_pow2`: no such relation exists if `k` is an odd number at least 3 or a power of 2.
* `AutoWFEven`: the same for even bases that are not powers of 2, and the corollary `autoWF_all` for every base `k ≥ 2`.
* `AutoWF2eX0`: in a base `2^e`, the same holds even if the descent is required only from `X0` on.
* `SyncDicho`: the dichotomy for the family of maps modulo `M` (synchronized ranking function ⇔ excursions linearly bounded ⇔ no expanding cycle) and the absence of neutral cycles under the conditions of Proposition 4.4.
* `AutoWFAcc`: the same in every base for the return maps to a union of residue classes modulo `2^c` that contains all odd numbers (including the Syracuse map).
* `AutoWFWindow`: the same in every base for bounded waiting rules (the descent may occur at any of the next `r` steps, above `B`), and for descent required only from some `X0` on.
* `SyncDichoPres`: in the dichotomy, rankings whose graph is definable in Presburger arithmetic are equivalent to the same conditions.
* `SyncDichoNeutral`: a neutral cycle excludes every ranking function (Proposition 4.5), and the criterion for all maps of the family (Corollary 4.10).
-/
import CollatzProof.Buchi.LemmaB
import CollatzProof.Buchi.NonVacuous
import CollatzProof.Buchi.Order
import CollatzProof.Buchi.General
import CollatzProof.Buchi.AutoWFOdd
import CollatzProof.Buchi.AutoWF2e
import CollatzProof.Buchi.AutoWFEven
import CollatzProof.Buchi.AutoWF2eX0
import CollatzProof.Buchi.SyncDicho
import CollatzProof.Buchi.AutoWFAcc
import CollatzProof.Buchi.AutoWFWindow
import CollatzProof.Buchi.SyncDichoPres
import CollatzProof.Buchi.SyncDichoNeutral
