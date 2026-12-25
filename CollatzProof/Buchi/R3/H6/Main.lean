import CollatzProof.Buchi.R3.H6.U_MAIN
import CollatzProof.Buchi.R3.H6.U_MSB

/-!
# Summary of `R3/H6`

The corollaries `za` (machines reading from the least significant digit) and `za_msb` (machines reading from the most
significant digit). In the Zeckendorf numeration system, $T$ does not descend at every step along any transitive, well-founded,
Zeckendorf-automatic relation. The written proof avoids `p`-adic tools (it uses congruences modulo $2^m$ and Cayley–Hamilton).
-/
