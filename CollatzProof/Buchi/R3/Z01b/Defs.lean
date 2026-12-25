/-
Computable definitions (no `sorry`) used for the computer check of theorem `Z01b.pw3_*`.
The implementation modules (`U_P3*`) prove soundness on top of these and evaluate all cases by `decide +kernel` (`native_decide` is not used).

Numbering of codes: a code with 3 states (`Code 2`) is represented by `c < 46656 = 729 · 64`. The transitions are the ternary digits of `c % 729`
(position `2 s + b`), and the outputs are the binary digits of `c / 729` (position `2 s + b`; 1 is a counted letter). Transducers with 1 or 2 states can be
represented by codes with 3 states by adding unreachable states (`F` does not change; module `U_P3R`).

Expanded states: `e = 4 s + l` (`s < 3` is the state of the transducer, `l ≤ 3` the length of the current run; run lengths are truncated at 3.
This is faithful only when runs have length at most 3, which is checked by `runsLe3`).

The product machine (modules `U_P3T`, `U_P3Sa`, `U_P3Sb`): states `(ph, e₁, e₂)`. `ph = 0`: nothing read yet; `ph = 1`: even (the digits of $Tm$ copy those of $m$
from the second digit on); `ph = 2 + c`: odd, with carry `c ∈ {0,1,2}` of $3m+1$. `e₁` is the expanded state of the stream of $m$, and `e₂` that of the stream of $Tm$.
The weight is the tuple of differences $c_\ell(Tm) - c_\ell(m)$ of the numbers of separators of lengths 1, 2, 3.
-/
import CollatzProof.Buchi.R3.Z01b.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

/-! ## Numbering of codes -/

/-- The transition $\delta(s, b)$ of the code numbered `c` (`s < 3`). -/
def ndl (c s : ℕ) (b : Bool) : ℕ := (c % 729) / 3 ^ (2 * s + b.toNat) % 3

/-- Whether the output of the code numbered `c` is a counted letter. -/
def nol (c s : ℕ) (b : Bool) : Bool := (c / 729) / 2 ^ (2 * s + b.toNat) % 2 == 1

theorem ndl_lt (c s : ℕ) (b : Bool) : ndl c s b < 3 := Nat.mod_lt _ (by norm_num)

/-- The code numbered `c` (3 states, start state 0). -/
def codeOf (c : ℕ) : Code 2 :=
  (fun s b => ⟨ndl c s.val b, ndl_lt c s.val b⟩, fun s b => nol c s.val b)

/-! ## Bit sets -/

/-- The bit set `S` contains `e`. -/
def mem (S e : ℕ) : Bool := (S >>> e) % 2 == 1

/-- `S ∪ f(S)`, iterated `k` times. -/
def iterU (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, S => S
  | k + 1, S => iterU f k (S ||| f S)

/-! ## Reachability on the states of the transducer -/

/-- The image in one step of a set of states of the transducer (3 bits). -/
def simg (c S : ℕ) : ℕ :=
  (List.range 3).foldl (fun acc s =>
    if mem S s then acc ||| (1 <<< ndl c s false) ||| (1 <<< ndl c s true) else acc) 0

/-- The set of reachable states of the transducer (an over-approximation; closure is checked by `sclosed`). -/
def sreach (c : ℕ) : ℕ := iterU (simg c) 3 1

/-- The set `R` is closed under transitions. -/
def sclosed (c R : ℕ) : Bool :=
  (List.range 3).all (fun s => !mem R s || (mem R (ndl c s false) && mem R (ndl c s true)))

/-- Every output in reading `w` from `s` is a counted letter. -/
def allG (c : ℕ) : ℕ → List Bool → Bool
  | _, [] => true
  | s, b :: w => nol c s b && allG c (ndl c s b) w

/-- Words of length 4. -/
def words4 : List (List Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].flatMap fun d =>
    [false, true].map fun e => [a, b, d, e]

/-- Runs have length at most 3: from no state of the closed reachable set is there a word of length 4 all of whose outputs are counted letters. -/
def runsLe3 (c : ℕ) : Bool :=
  sclosed c (sreach c) &&
    (List.range 3).all (fun s => !mem (sreach c) s || words4.all (fun w => !allG c s w))

/-- The image in one step along edges with counted letters only. -/
def gimg (c S : ℕ) : ℕ :=
  (List.range 3).foldl (fun acc s =>
    if mem S s then
      (if nol c s false then acc ||| (1 <<< ndl c s false) else acc) |||
      (if nol c s true then (1 <<< ndl c s true) else 0)
    else acc) 0

/-- A witness that runs are unbounded: a reachable state `s` to which one can return in one or more steps along edges with counted letters only. -/
def runsUnb (c : ℕ) : Bool :=
  (List.range 3).any (fun s => mem (sreach c) s && mem (iterU (gimg c) 3 (gimg c (1 <<< s))) s)

/-! ## The expanded automaton (states `e = 4 s + l`) -/

/-- One step on expanded states. -/
def estep (c e : ℕ) (b : Bool) : ℕ :=
  4 * ndl c (e / 4) b + (if nol c (e / 4) b then min (e % 4 + 1) 3 else 0)

/-- Whether the transition closes a run of length `e % 4 ≥ 1`. -/
def closes (c e : ℕ) (b : Bool) : Bool := e % 4 != 0 && !nol c (e / 4) b

/-- The image in one step of a set of expanded states (12 bits). -/
def eimg (c S : ℕ) : ℕ :=
  (List.range 12).foldl (fun acc e =>
    if mem S e then acc ||| (1 <<< estep c e false) ||| (1 <<< estep c e true) else acc) 0

/-- The set `R` is closed under the expanded transitions. -/
def eclosed (c R : ℕ) : Bool :=
  (List.range 12).all (fun e => !mem R e || (mem R (estep c e false) && mem R (estep c e true)))

/-- The reachable expanded states (an over-approximation; closure is checked by `eclosed`). -/
def ereach (c : ℕ) : ℕ := iterU (eimg c) 12 1

/-- The expanded states reachable from `t` (including `t`; closure is checked by `eclosed`). -/
def efrom (c t : ℕ) : ℕ := iterU (eimg c) 12 (1 <<< t)

/-- The maximum run length of the reachable expanded states. -/
def maxLen (c : ℕ) : ℕ :=
  (List.range 12).foldl (fun acc e => if mem (ereach c) e then max acc (e % 4) else acc) 0

/-- The lengths of the closing transitions lying on cycles (bit `l`), and whether it was confirmed by closure that the others do not lie on cycles. -/
def cycInfo (c : ℕ) : ℕ × Bool :=
  (List.range 12).foldl (fun acc e =>
    if mem (ereach c) e then
      [false, true].foldl (fun acc2 b =>
        if closes c e b then
          let F := efrom c (estep c e b)
          if mem F e then (acc2.1 ||| (1 <<< (e % 4)), acc2.2)
          else (acc2.1, acc2.2 && eclosed c F)
        else acc2) acc
    else acc) (0, true)

/-- Classification: 0 = runs unbounded, 1 = no values, 2 = the number of a maximal value unbounded, 3 = the bounded case (with values),
4 = a candidate for the case with a stage, 5 = check failed (should not occur). -/
def classify (c : ℕ) : ℕ :=
  if runsUnb c then 0 else
  if !(runsLe3 c && eclosed c (ereach c)) then 5 else
  let L := maxLen c
  if L == 0 then 1 else
  let p := cycInfo c
  if mem p.1 L then 2 else
  if p.1 == 0 then (if p.2 then 3 else 5) else 4

/-! ## The product machine and witnesses for the case with a stage -/

/-- The tuple (of integers) of differences of the numbers of separators of lengths 1, 2, 3. -/
abbrev W3 : Type := ℤ × ℤ × ℤ

/-- The tuple whose component for length `l` (1 to 3) is `k`. -/
def unitW (l : ℕ) (k : ℤ) : W3 :=
  if l = 1 then (k, 0, 0) else if l = 2 then (0, k, 0) else if l = 3 then (0, 0, k) else (0, 0, 0)

/-- Read one digit in an expanded state: the next state and the weight of the closed run (with sign `sg`). -/
def track (c : ℕ) (sg : ℤ) (e : ℕ) (b : Bool) : ℕ × W3 :=
  (estep c e b, if closes c e b then unitW (e % 4) sg else (0, 0, 0))

/-- States of the product machine. -/
abbrev PSt : Type := ℕ × ℕ × ℕ

/-- One step of the machine producing the digits of $Tm$ (the machine of proposition `Z01b.dec` (a) in the written proof): in state `ph` (0 = nothing read yet, 1 = even,
copying, `2 + c` = odd with carry `c` of $3m+1$), read the digit `b` of $m$ and return the next state and the digits of $Tm$ (zero or one of them).
The parity is determined by the first digit, and the first digit of $3m+1$ (always 0) is discarded by $/2$. -/
def tstep (ph : ℕ) (b : Bool) : ℕ × List Bool :=
  if ph = 0 then (if b then 4 else 1, [])
  else if ph = 1 then (1, [b])
  else (2 + (3 * b.toNat + (ph - 2)) / 2, [(3 * b.toNat + (ph - 2)) % 2 == 1])

/-- The digits flushed at the end of the word (carry 1 → `1`, 2 → `01`). -/
def tflush (ph : ℕ) : List Bool := if ph = 3 then [true] else if ph = 4 then [false, true] else []

/-- Run the machine for the digits of $Tm$ on a word (the state reached and the list of digits output). If $m \ge 1$, the list of digits output followed by `tflush`
is `Nat.bits (T m)` (module `U_TAUT`). -/
def trun : ℕ → List Bool → ℕ × List Bool
  | ph, [] => (ph, [])
  | ph, b :: w => ((trun (tstep ph b).1 w).1, (tstep ph b).2 ++ (trun (tstep ph b).1 w).2)

/-- Read a list of digits in expanded states (the weight counts closed runs, with sign `sg`). -/
def trackL (c : ℕ) (sg : ℤ) : ℕ → List Bool → ℕ × W3
  | e, [] => (e, (0, 0, 0))
  | e, t :: l => ((trackL c sg (track c sg e t).1 l).1,
      (track c sg e t).2 + (trackL c sg (track c sg e t).1 l).2)

/-- One step of the product machine: read the digit `b` of $m$ with `e₁`, and read the digits of $Tm$ output by `tstep` with `e₂`. -/
def pstep (c : ℕ) (p : PSt) (b : Bool) : PSt × W3 :=
  (((tstep p.1 b).1, (track c (-1) p.2.1 b).1, (trackL c 1 p.2.2 (tstep p.1 b).2).1),
    (track c (-1) p.2.1 b).2 + (trackL c 1 p.2.2 (tstep p.1 b).2).2)

/-- End of the word: close the last run of $m$, flush the carry, and close the last run of $Tm$. -/
def pfin (c : ℕ) (p : PSt) : W3 :=
  (if p.2.1 % 4 != 0 then unitW (p.2.1 % 4) (-1) else (0, 0, 0)) +
    (trackL c 1 p.2.2 (tflush p.1)).2 +
    (if (trackL c 1 p.2.2 (tflush p.1)).1 % 4 != 0 then
      unitW ((trackL c 1 p.2.2 (tflush p.1)).1 % 4) 1 else (0, 0, 0))

/-- The state and the sum of weights after reading a word. -/
def prun (c : ℕ) : PSt → List Bool → PSt × W3
  | p, [] => (p, (0, 0, 0))
  | p, b :: w => ((prun c (pstep c p b).1 w).1, (pstep c p b).2 + (prun c (pstep c p b).1 w).2)

/-- The start state. -/
def pstart : PSt := (0, 0, 0)

/-- The weight of a word (for the word of $m$, it is the tuple $c_\ell(Tm) - c_\ell(m)$; module `U_P3T`). -/
def ptotal (c : ℕ) (w : List Bool) : W3 := (prun c pstart w).2 + pfin c (prun c pstart w).1

/-- The sign of `a + k b` (for large `k`) for one component of the tuple. -/
def evSign (a b : ℤ) : ℤ := if b ≠ 0 then (if 0 < b then 1 else -1) else (if 0 < a then 1 else if a < 0 then -1 else 0)

/-- For large `k`, `a + k b` is lexicographically positive (starting from the component of length 3). -/
def evPos (a b : W3) : Bool :=
  let s3 := evSign a.2.2 b.2.2
  let s2 := evSign a.2.1 b.2.1
  let s1 := evSign a.1 b.1
  0 < s3 || (s3 = 0 && (0 < s2 || (s2 = 0 && 0 < s1)))

/-- A witness `(x, y, z)` for the case with a stage: `x` reaches a state `P`, a nonempty `y` returns to `P`, and `z` ends with 1.
For large `k`, the number $m_k$ of the word `x y^k z` satisfies $F(Tm_k) >_{\mathrm{mul}} F(m_k)$ (in the length order). -/
def stageOK (c : ℕ) (x y z : List Bool) : Bool :=
  runsLe3 c && y != [] && z.getLast? == some true &&
    (let P := (prun c pstart x).1
     (prun c P y).1 == P &&
       evPos ((prun c pstart x).2 + (prun c P z).2 + pfin c (prun c P z).1) (prun c P y).2)

/-- One row of the table of witnesses: the number of the code and `(x, y, z)` (words are `List Bool`). -/
abbrev Cert : Type := ℕ × List Bool × List Bool × List Bool

/-- The check of number `c`: the classification is not 4, or the table has a correct witness. Classification 5 fails. -/
def okCode (tbl : List Cert) (c : ℕ) : Bool :=
  let k := classify c
  k != 5 && (k != 4 || tbl.any (fun r => r.1 == c && stageOK c r.2.1 r.2.2.1 r.2.2.2))

/-- `okCode` for every number in the interval `[a, a + k)`. -/
def okRange (tbl : List Cert) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => okCode tbl a && okRange tbl (a + 1) k

/-- Witnesses `(number, x, y, z)` for the 342 codes with a stage (found by computer search; words from the least significant digit.
That they pass `stageOK` is checked by the kernel: `okRange certTable`). -/
def certTable : List Cert := [
  (4015, [true, false, true, false, false], [false, false], [true]),
  (4018, [true, false, false], [false, false], [true, true]),
  (4021, [true, true, false, false], [false, false], [true, true, true]),
  (4042, [false, true, true], [true, true], [false, false, true]),
  (4045, [false, true, false], [false, false], [true, false, true]),
  (4048, [false, false, false, false, false], [false, false], [true, false, true]),
  (4096, [true, false, true, false, false], [false, true, true, false, false], [true]),
  (4099, [true, false, false], [false, true, true, false, false], [true]),
  (4102, [true, false, false], [false, true, true, false, false], [true]),
  (4123, [false, true, true], [true, true], [false, false, true]),
  (4126, [true, true, false, false], [false, true, true, false, false], [true]),
  (4129, [true, true, false, false], [false, true, true, false, false], [true]),
  (4258, [true, false, true, false], [false, true, true, false], [true]),
  (4261, [true, false, false], [false, false], [true, true]),
  (4264, [true, false, false, true, false], [false, false], [true, true]),
  (4285, [true, false, true, false, false], [false, true, true, false, false], [true]),
  (4288, [true, true, false, false, false], [false, false], [true, true]),
  (4291, [true, false, false, false], [false, false], [true, true]),
  (4298, [false, true, true], [true, true], [true, false, false, true]),
  (4312, [false, false, true], [false, true], [false, false, true]),
  (4315, [false, true], [true, true], [true, false, false, true]),
  (4318, [false, false, true], [false, true], [false, false, true]),
  (4325, [false, true, false], [true, false], [true]),
  (4352, [false, true, false], [true, false], [true]),
  (4746, [true, true, false, false], [false, false], [true]),
  (4747, [true, true, true, false], [false, true, true, true, false], [true]),
  (4748, [false, true, true], [true], [true]),
  (4773, [true, false, false, false, false], [false, false], [false, true, true, true]),
  (4774, [false, false, false], [false, false], [true, false, true]),
  (4775, [false, true, false, false], [false, false], [true]),
  (4827, [true, true, false, false], [false, true, true, false, false], [true]),
  (4828, [true, true, true, false], [false, true, true, true, false], [true]),
  (4829, [true, true, true, false], [false, true, true, true, false], [true]),
  (4854, [true, true, false, false], [false, true, true, false, false], [true]),
  (4855, [true, true, false, false], [false, true, true, false, false], [true]),
  (4856, [false, true, true], [false], [true]),
  (4989, [true, false, false, false, false], [false, false], [false, true, true, false, true]),
  (4990, [false, true, true], [false, false], [true]),
  (4991, [false, true, true], [false, false, true], [true]),
  (5016, [true, false, false, false, false], [false, false], [true, true, false, true]),
  (5017, [true, true, false, false, false], [false, false], [true]),
  (5018, [true, true, false, false, false], [false, false], [true]),
  (5029, [false, true, false, true], [false, true], [false, true]),
  (5043, [true, true, false, false], [true, true, false, false], [true]),
  (5044, [false, true], [true, true], [false, true]),
  (5045, [false], [true, true], [true]),
  (5056, [false, false], [false, false], [false, true]),
  (5083, [false, false], [false, false], [false, true]),
  (5476, [true, false, true, false], [false, true, true, false], [true, true]),
  (5477, [false, true, false, false], [true], [true]),
  (5479, [true, true, false, false], [false, false], [true, true, true]),
  (5503, [false, false, false, false, false], [false, false], [true, false, true]),
  (5504, [false, true, false, false], [false, false], [true]),
  (5506, [false, false, false, false, false], [false, false], [true, false, true]),
  (5557, [true, false, true, false], [false, true, true, false], [false, false, true, true]),
  (5558, [true, true, true, false], [false, true, true, true, false], [true]),
  (5560, [true, false, false], [false, true, true, false, false], [true]),
  (5584, [true, true, false, false], [false, true, true, false, false], [true]),
  (5585, [false, true, false, false], [false], [true]),
  (5587, [true, true, false, false], [false, true, true, false, false], [true]),
  (5719, [false, true, false, true], [false, false, true], [true]),
  (5720, [false, true, true], [false, false, true], [false, true]),
  (5722, [true, false, false, true, false], [false, false], [false, true, true, false, true]),
  (5746, [true, true, false, false, false], [false, false], [true]),
  (5747, [true, true, false, false, false], [false, false], [true]),
  (5749, [true, false, false, false], [false, false], [true, true, false, true]),
  (5773, [false, true], [true, true], [false, true]),
  (5774, [false, true, true], [true, true], [true]),
  (5776, [false, false, true], [false, true], [false, false, true]),
  (6949, [true, false, false, false], [true, false], [true]),
  (6952, [true, false, false, false], [true, false], [true]),
  (6955, [true, false, false, false], [true, false], [true]),
  (6958, [false, false, false], [false, false], [false, true]),
  (6961, [false, false, false], [false, false], [false, true]),
  (6964, [false, false, false], [false, false], [false, true]),
  (7030, [false, false, true, false], [true, true, false], [true]),
  (7033, [false, false, true, false], [true, true, false], [true]),
  (7036, [true, true, false, false], [true, false, true, false], [true]),
  (7039, [false, false, true, true, true], [true, true], [true]),
  (7042, [false, false, true, true], [true, true], [true]),
  (7045, [false, false, true, true, true], [true, true], [true]),
  (7192, [false, false, true, true], [false, true, true], [true]),
  (7195, [false, false, true, true], [false, true, true], [true]),
  (7198, [true, false, false, false], [true, false, false], [true]),
  (7201, [false, false, true, false], [false, false], [true]),
  (7204, [false, false, true, false], [false, false], [true]),
  (7207, [false, false, false], [false, false], [false, true]),
  (7214, [false, true, false], [true, false], [true, true, false, true]),
  (7223, [false, true, true], [true, true], [true]),
  (7232, [false, true, true], [true, true], [true]),
  (7264, [false, false], [false, false], [true]),
  (7267, [false, false], [false, false], [true]),
  (7270, [false, false], [false, false], [true]),
  (7680, [true, false, false, false], [true, false], [true, true]),
  (7681, [false, true, true, true, true], [true, true], [true]),
  (7682, [true, false, false], [true, true, false, false, false], [true]),
  (7689, [true, false, false, false, false], [false, false], [false, true]),
  (7690, [false, false, false], [false, false], [false, true]),
  (7691, [false, true, false, false], [false, false], [true]),
  (7761, [true, false, false, false], [true, false, true, false], [true]),
  (7762, [false, true, true, false], [true, true, false], [true]),
  (7763, [true, false, false], [true, false, true, false], [true]),
  (7770, [true, false, false, false], [true, false, false], [true]),
  (7771, [false, false, true], [true, true], [false, true]),
  (7772, [true, false, false], [true, false], [true]),
  (7923, [true, false, false, false], [true, false, false], [true, true]),
  (7924, [true, false, false, false], [true, false, false], [true, true]),
  (7925, [true, false, false, false], [true, false, false], [true, true, true]),
  (7932, [true, false, false, false, false], [false, false], [true, true, true]),
  (7933, [false, false, true, false], [false, false], [true]),
  (7934, [false, false], [false, false], [false, true]),
  (7945, [false, false], [false, false], [true, true]),
  (7954, [true, false, false], [false, true, true, false, false], [true]),
  (7963, [false, false, true], [false, true], [true]),
  (7995, [true, false, false, true, false], [true, false], [true]),
  (7996, [false, false], [false, false], [false, true, true]),
  (7997, [false], [true, false], [true]),
  (8410, [true, false, false, false], [true, false], [true]),
  (8411, [true, false, false], [true, false], [true, true]),
  (8413, [true, false, false, false], [true, false], [true]),
  (8419, [false, false, false], [false, false], [false, true]),
  (8420, [false, false, false, false], [false, false], [false, true]),
  (8422, [false, false, false], [false, false], [false, true]),
  (8491, [false, false, true, false], [true, true, false], [true]),
  (8492, [true, false, false], [true, false, true, false], [true]),
  (8494, [true, true, false, false], [true, false, true, false], [true]),
  (8500, [false, false, true, true, true], [true, true], [true]),
  (8501, [true, false, false], [true, false], [true]),
  (8503, [false, false, true, true, true], [true, true], [true]),
  (8653, [false, false, true, true], [false, true, true], [true]),
  (8654, [true, false, false, false], [true, false, false], [true, true]),
  (8656, [true, false, false, false], [true, false, false], [true]),
  (8662, [false, false, true, false], [false, false], [true]),
  (8663, [false, true, false], [false, false], [false, true]),
  (8665, [false, false, false], [false, false], [false, true]),
  (8725, [false, false], [false, false], [true]),
  (8726, [false, true, false], [true, false], [true]),
  (8728, [false, false], [false, false], [true]),
  (9874, [true, false, false, false], [false, false], [false, true]),
  (9877, [true, false, false, false, false], [false, false], [true]),
  (9880, [true, false, false, false], [false, false], [true]),
  (9955, [true, false, true, false, false], [false, true, true, false, false], [true]),
  (9958, [true, true, false, false], [false, true, true, false, false], [true]),
  (9961, [true, true, false, false], [false, true, true, false, false], [true]),
  (10117, [true, false, false, false], [false, false], [true, true]),
  (10120, [true, true, false, false, false], [false, false], [true, true, true]),
  (10123, [true, false, false, false], [false, false], [true]),
  (10130, [false, true, false], [true, false], [true]),
  (10148, [false, true, true], [true, true], [true]),
  (10184, [false, true, false], [true, false], [true]),
  (10605, [true, true, false, false, false], [false, false], [true, true]),
  (10606, [false, true, false, false], [false, false], [true]),
  (10607, [false, true, false, false], [false, false], [true]),
  (10686, [true, true, false, false], [false, true, true, false, false], [true]),
  (10687, [true, true, false, false], [false, true, true, false, false], [true]),
  (10688, [false, true, false, false], [false], [true]),
  (10848, [true, false, false, false, false], [false, false], [true, true, true]),
  (10849, [true, true, false, false, false], [false, false], [true, true, true]),
  (10850, [true, true, false, false, false], [false, false], [true, true, true]),
  (10861, [false, false], [false, false], [false, true]),
  (10879, [false, false, true], [false, true], [true]),
  (10915, [false, false], [false, false], [false, true]),
  (11335, [true, false, false, false, false], [false, false], [true, true]),
  (11336, [false, true, false, false], [false, false], [true]),
  (11338, [true, false, false, false], [false, false], [true]),
  (11416, [true, true, false, false], [false, true, true, false, false], [true]),
  (11417, [false, true, false, false], [false], [true]),
  (11419, [true, true, false, false], [false, true, true, false, false], [true]),
  (11578, [true, true, false, false, false], [false, false], [true, true, true]),
  (11579, [true, true, false, false, false], [false, false], [true, true, true]),
  (11581, [true, false, false, false], [false, false], [true]),
  (12436, [false, true, true], [true, true], [true, false, false, true]),
  (12512, [false, false, true], [false, true], [false, false, true]),
  (12515, [false, false, true], [false, true], [false, false, true]),
  (12518, [false, true], [true, true], [true, false, false, true]),
  (12679, [false, true, false], [true, false], [true]),
  (12764, [true, false, true, false, false], [false, true, true, false, false], [true]),
  (12767, [true, false, false], [false, true, true, false, false], [true, true]),
  (12770, [true, true, false, false], [false, true, true, false, false], [true, true]),
  (12782, [false, true], [true, true], [false, false, true]),
  (12785, [true, false, false], [true, true, false, false, false, false], [true]),
  (12788, [true, false, false], [true, true, false, false, false, false], [true]),
  (12791, [false, true], [true, true], [false, false, true]),
  (12794, [false, false, false, true], [false, true], [true]),
  (12797, [false, true], [false, true], [true]),
  (12922, [false, true, false], [true, false], [true]),
  (13007, [true, false, true, false], [false, true, true, false], [true]),
  (13010, [true, false, false, false, true, false], [true, true, false, false], [true, true]),
  (13013, [true, true, false, false, true, false], [true, true, false, false], [true, true, false, true]),
  (13025, [true, false, true, false, false], [false, true, true, false, false], [true]),
  (13028, [true, false, false, false, false], [true, false, false, false], [true]),
  (13031, [true, false, false, false, false], [true, false, false, false], [true]),
  (13034, [true, false, true, false, false, false], [false, false], [true]),
  (13037, [true, true, false, false, false], [false, false], [true, true, true]),
  (13040, [true, false, false, false], [false, false], [true, true]),
  (13163, [false, true, false, true], [false, true], [false, true]),
  (13245, [true, true, false, false], [true, true, false, false], [true]),
  (13246, [false], [true, true], [true]),
  (13247, [false, true, false, true], [false, true], [true]),
  (13406, [false, false], [false, false], [false, true]),
  (13497, [true, true, false, false], [false, true, true, false, false], [true]),
  (13498, [true, true, false, false], [false, true, true, false, false], [true]),
  (13499, [true, true, false, false], [false, true, true, false, false], [true]),
  (13515, [true, false, false, false, false], [true, true, false, false, false, false], [true]),
  (13516, [false, true, true], [false], [true]),
  (13517, [true, true, false, false, false], [false, true, true, false, false, false], [true]),
  (13524, [true, false, false, false, false, false], [false, false], [true, true, true]),
  (13525, [false, true, true], [false, true], [true]),
  (13526, [false, false, false, true], [false, true], [true]),
  (13649, [false, false], [false, false], [false, true]),
  (13740, [true, false, true, true, false, false], [true, true, false, false], [true, true, false, true]),
  (13741, [false, true, true], [false, false, true], [true]),
  (13742, [false, true, false, true], [false, false, true], [true]),
  (13758, [true, false, false, false, false], [true, false, false, false], [true, true]),
  (13759, [true, true, true, false], [false, true, true, true, false], [true]),
  (13760, [true, true, true, false], [false, true, true, true, false], [true]),
  (13767, [true, true, false, false, false], [false, false], [true]),
  (13768, [false, true, true], [true], [true]),
  (13769, [true, true, true, false], [false, true, true, true, false], [true]),
  (13973, [false, false, true], [false, true], [false, false, true]),
  (13975, [false, true, true], [true, true], [true]),
  (13976, [false, true, false, true], [false, true], [true]),
  (14225, [true, false, false], [false, true, true, false, false], [true, true, false, true]),
  (14227, [true, true, false, false], [false, true, true, false, false], [true]),
  (14228, [true, true, false, false], [false, true, true, false, false], [true]),
  (14243, [true, false, false], [true, true, false, false, false, false], [true]),
  (14245, [false, true, false, false], [false], [true]),
  (14246, [true, true, false, false, false], [false, true, true, false, false, false], [true]),
  (14252, [false, false, false, true], [false, true], [true]),
  (14254, [false, false, true], [false, true], [true]),
  (14255, [false, false, false, true], [false, true], [true]),
  (14468, [true, false, false, false, true, false], [true, true, false, false], [true, true, false, true]),
  (14470, [false, true, true], [false, false, true], [false, true]),
  (14471, [false, true, false, true], [false, false, true], [true]),
  (14486, [true, false, false, false, false], [true, false, false, false], [true]),
  (14488, [true, true, true, false], [false, true, true, true, false], [true]),
  (14489, [true, false, true, false], [false, true, true, false], [false, false, true, true]),
  (14495, [true, true, false, false, false], [false, false], [true, true, true]),
  (14497, [false, true, false, false], [true], [true]),
  (14498, [true, true, true, false], [false, true, true, true, false], [true]),
  (24100, [false, true, false], [true, false], [true, true, false, true]),
  (24181, [false, true, true], [true, true], [true]),
  (24262, [false, true, true], [true, true], [true]),
  (24338, [false, false, true, true], [false, false], [true]),
  (24341, [false, false], [false, false], [true]),
  (24344, [false, false, true, false], [false, false], [true]),
  (24428, [false, false, true, true], [false, false], [true]),
  (24431, [false, false, false, false], [false, false], [true]),
  (24434, [false, false, true, true], [false, false], [true]),
  (24446, [false, false, true, true], [true, true], [true]),
  (24449, [false, false, true, true], [true, true], [true]),
  (24452, [false, false, true, true], [true, true], [true]),
  (24455, [false, false, false, false], [false, false], [true]),
  (24458, [false, false, false, false], [false, false], [true]),
  (24461, [false, false, false, false], [false, false], [true]),
  (24509, [false, false, true, true], [false, true, true], [true]),
  (24512, [true, false, false, true, false], [false, true, false], [true]),
  (24515, [false, false, true, true], [false, true, true], [true]),
  (24527, [false, false, true, false], [true, true, false], [true]),
  (24530, [true, false, false, false], [true, false, true, false, false], [true]),
  (24533, [false, false, true, false], [true, true, false], [true]),
  (24536, [true, false, false, true, false], [false, true, true, false, false], [true]),
  (24539, [true, true, false, false], [false, true, true, false, false], [true]),
  (24542, [true, true, false, false], [false, true, true, false, false], [true]),
  (24827, [false, false], [false, false], [true, true]),
  (24908, [false, false, true], [false, true], [true]),
  (24989, [true, false, false], [false, true, true, false, false], [true]),
  (25071, [true, false, false, true, false], [true, false], [true]),
  (25072, [false], [true, false], [true]),
  (25073, [false, false], [false, false], [false, true, true]),
  (25161, [true, false, false, false], [false, false], [true, true, true]),
  (25162, [false, false, false], [false, false], [true]),
  (25163, [false, false, true, true], [false, false], [true]),
  (25179, [true, false, false, false], [true, false, false], [true]),
  (25180, [true, false, false, false], [true, false, false], [true]),
  (25181, [false, false, true, true], [true, true], [true]),
  (25188, [true, false, false, false], [false, false], [true]),
  (25189, [false, true, false], [false, false], [true]),
  (25190, [false, false], [false, false], [true]),
  (25242, [true, false, false, true, false], [false, true, false], [true]),
  (25243, [true, false, false], [false, true, false], [false, true, true, true]),
  (25244, [true, false, false, true, false], [false, true, false], [false, true, true, true]),
  (25260, [true, false, false, true, false], [true, false, true, false], [true]),
  (25261, [true, false, false, true, false], [true, false, true, false], [true]),
  (25262, [false, true, false], [true, true, false], [true]),
  (25269, [true, false, false, false], [true, false], [true, true]),
  (25270, [true, false, false], [true, true, false, false, false], [true]),
  (25271, [false, true, true, true], [true, true], [true]),
  (25799, [false, false], [false, false], [true]),
  (25801, [false, true, false], [true, false], [true]),
  (25802, [false, false, true, false], [false, false], [true]),
  (25889, [false, false, false, false], [false, false], [true]),
  (25891, [false, false, false], [false, false], [true]),
  (25892, [false, false, true, true], [false, false], [true]),
  (25907, [false, false, true, true], [true, true], [true]),
  (25909, [true, false, false, false], [true, false, false], [true]),
  (25910, [false, false, true, true], [true, true], [true]),
  (25916, [false, false, false, false], [false, false], [true]),
  (25918, [false, false, false], [false, false], [true]),
  (25919, [false, false, false, false], [false, false], [true]),
  (25970, [true, false, false, true, false], [false, true, false], [true]),
  (25972, [true, false, false], [false, true, false], [false, true, true]),
  (25973, [false, false, true, true], [false, true, true], [true]),
  (25988, [true, false, false, false], [true, false, true, false, false], [true]),
  (25990, [true, false, false, true, false], [true, false, true, false], [true]),
  (25991, [false, false, true, false], [true, true, false], [true]),
  (25997, [true, true, false, false], [false, true, true, false, false], [true]),
  (25999, [true, false, false], [true, false], [true, true]),
  (26000, [true, false, false, false], [true, false], [true]),
  (35764, [false, true, false], [true, false], [true]),
  (35845, [false, true, true], [true, true], [true]),
  (36007, [false, true, false], [true, false], [true]),
  (36092, [true, false, false, true, true, false, false], [false, true, true, false, false], [true, true]),
  (36095, [true, false, false, true, true, false, false], [false, true, true, false, false], [true]),
  (36098, [true, true, false, false], [false, true, true, false, false], [true, true, true]),
  (36110, [true, false, false, false], [true, false, false], [true]),
  (36113, [true, false, false, false], [true, false, false], [true]),
  (36116, [true, false, false, false], [true, false, false], [true]),
  (36119, [true, false, false, false, false], [false, false], [true]),
  (36122, [true, false, false, false, false], [false, false], [true]),
  (36125, [true, false, false, false], [false, false], [true]),
  (36491, [false, false], [false, false], [false, true]),
  (36572, [false, false, true], [false, true], [true]),
  (36734, [false, false], [false, false], [false, true]),
  (36825, [true, true, false, false], [false, true, true, false, false], [true, true, true]),
  (36826, [true, true, false, false], [false, true, true, false, false], [true, true, true]),
  (36827, [true, true, false, false], [false, true, true, false, false], [true, true, true]),
  (36843, [true, false, false, false, false], [true, false, false], [true]),
  (36844, [false, true, false, false], [false], [true]),
  (36845, [true, true, false, false], [false, true, true, false, false], [true]),
  (36852, [true, true, false, false], [false, false], [false, true, true]),
  (36853, [false, true, false, false, false], [false, false], [true]),
  (36854, [false, true, false, false], [false, false], [true]),
  (37553, [true, false, false, true, true, false, false], [false, true, true, false, false], [true]),
  (37555, [true, true, false, false], [false, true, true, false, false], [true, true, true]),
  (37556, [true, true, false, false], [false, true, true, false, false], [true, true, true]),
  (37571, [true, false, false, false], [true, false, false], [true]),
  (37573, [false, true, false, false], [false], [true]),
  (37574, [true, false, false, false], [true, false, false], [true]),
  (37580, [true, false, false, false, false], [false, false], [true]),
  (37582, [false, true, false, false, false], [false, false], [true]),
  (37583, [true, false, false, false], [false, false], [false, true, true])]

end Collatz.Buchi.R3.Z01b
