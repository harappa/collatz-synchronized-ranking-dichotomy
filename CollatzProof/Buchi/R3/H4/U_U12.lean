import CollatzProof.Buchi.R3.H4.Defs
import CollatzProof.Buchi.R3.H4.U_U11s

/-!
# Module `U_U12` of `R3/H4`: the machine for $E_\prec$ in leading-digit alignment (first half of the quantitative corollary of `H4.densSUp`, explicit form)

Shows `eprec_machine_up` without `sorry`.

Outline:
1. The transducers of the upstream `tTrans_even`, `tTrans_odd` (`U_U11s`) emit, from the input `w` (least significant digit first),
   `encPair k (T n) n ++ (0,0)^p`.
2. A machine `P` reading that pair word from the least significant digit: it follows the leading-digit-alignment machine `A` backwards,
   by subsets of states (`preStep`). The three length differences (`T n` has the same number of digits as `n`, one fewer, or one more)
   are run side by side, shifting the position of the lowest blank. In the case of one fewer (which happens only when `n` is even), the
   preceding digit of `T n = n/2` is recovered from the stored preceding digit of `n` and the carry of doubling (for even bases the parity
   of the current digit, for odd bases the parity of the sum of the lower digits) (`yHat`). Only one digit (on the side of `n`) is stored.
3. Trailing `(0,0)` letters are dropped using only a flag right after the last letter that is not `(0,0)` (`flagDFA`).
4. A copy of `P` is run for each branch of the transducer (1 for even bases, 2 for odd bases); the machine accepts if some branch accepts (`Dm`).
Number of states: $2^{11}(k+1)2^{3N}$ for `P`, $(6k^2+1)$ times that for even bases, $(12$ times that$)^2$ for odd bases;
both are at most `fUp k N = 2^(12N+32) k^3`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

namespace UU12

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

/-! ## 1. Digits -/

/-- The `i`-th digit of `Y` in base `k` (the least significant digit is digit 0). -/
def dg (k Y i : ℕ) : ℕ := Y / k ^ i % k

lemma dg_eq_zero {k : ℕ} (hk : 2 ≤ k) {Y i : ℕ} (h : (Nat.digits k Y).length ≤ i) : dg k Y i = 0 := by
  have h1 : Y < k ^ i := (Nat.digits_length_le_iff (by omega) Y).mp h
  unfold dg
  rw [Nat.div_eq_of_lt h1, Nat.zero_mod]

lemma dg_top_ne_zero {k : ℕ} (hk : 2 ≤ k) {Y m : ℕ} (h : (Nat.digits k Y).length = m + 1) :
    dg k Y m ≠ 0 := by
  have h1 : Y < k ^ (m + 1) := (Nat.digits_length_le_iff (by omega) Y).mp (le_of_eq h)
  have h2 : ¬ Y < k ^ m := by
    intro h'
    have := (Nat.digits_length_le_iff (by omega) Y).mpr h'
    omega
  have hkm : 0 < k ^ m := by positivity
  have h3 : Y / k ^ m < k := by
    rw [Nat.div_lt_iff_lt_mul hkm]
    calc Y < k ^ (m + 1) := h1
      _ = k * k ^ m := by ring
  have h4 : 1 ≤ Y / k ^ m := by
    rw [Nat.le_div_iff_mul_le hkm]; omega
  unfold dg
  rw [Nat.mod_eq_of_lt h3]
  omega

lemma dg_lt {k : ℕ} (hk : 2 ≤ k) (Y i : ℕ) : dg k Y i < k := Nat.mod_lt _ (by omega)

lemma digits_eq_range {k : ℕ} (hk : 2 ≤ k) (Y : ℕ) :
    Nat.digits k Y = (List.range (Nat.digits k Y).length).map (dg k Y) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    have := Nat.getD_digits Y i hk
    rw [List.getElem_eq_getD 0, this]; rfl

lemma padTo_eq_range {k : ℕ} (hk : 2 ≤ k) (Y L : ℕ) (hL : (Nat.digits k Y).length ≤ L) :
    padTo L (Nat.digits k Y) = (List.range L).map (dg k Y) := by
  unfold padTo
  have hL' : L = (Nat.digits k Y).length + (L - (Nat.digits k Y).length) := by omega
  conv_rhs => rw [hL', List.range_add, List.map_append, List.map_map]
  conv_lhs => rw [digits_eq_range hk Y]
  rw [List.length_map, List.length_range]
  congr 1
  symm
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp, ?_⟩
  intro b hb
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  simp only [Function.comp_apply]
  exact dg_eq_zero hk (by omega)

/-- A letter of the pair word (the pair of `i`-th digits). -/
def letter (k y x i : ℕ) : ℕ × ℕ := (dg k y i, dg k x i)

lemma encPair_eq_range {k : ℕ} (hk : 2 ≤ k) (y x : ℕ) :
    encPair k y x = (List.range (max (Nat.digits k y).length (Nat.digits k x).length)).map
      (letter k y x) := by
  unfold encPair
  rw [padTo_eq_range hk y _ (le_max_left _ _), padTo_eq_range hk x _ (le_max_right _ _)]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [letter]

/-! ## 2. Reading the pair word in leading-digit alignment backwards -/

lemma encTop_rev_fst (k y x : ℕ) :
    (encTop k y x).reverse.map Prod.fst =
      List.replicate (max (Nat.digits k y).length (Nat.digits k x).length -
        (Nat.digits k y).length) none ++ (Nat.digits k y).map some := by
  rw [List.map_reverse]
  unfold encTop
  rw [List.map_fst_zip (by simp [digUp])]
  simp [digUp, List.reverse_append, List.map_reverse]

lemma encTop_rev_snd (k y x : ℕ) :
    (encTop k y x).reverse.map Prod.snd =
      List.replicate (max (Nat.digits k y).length (Nat.digits k x).length -
        (Nat.digits k x).length) none ++ (Nat.digits k x).map some := by
  rw [List.map_reverse]
  unfold encTop
  rw [List.map_snd_zip (by simp [digUp])]
  simp [digUp, List.reverse_append, List.map_reverse]

lemma pair_ext {α β : Type*} {l₁ l₂ : List (α × β)} (h₁ : l₁.map Prod.fst = l₂.map Prod.fst)
    (h₂ : l₁.map Prod.snd = l₂.map Prod.snd) : l₁ = l₂ := by
  rw [← List.zip_unzip l₁, ← List.zip_unzip l₂, List.unzip_fst, List.unzip_snd,
    List.unzip_fst, List.unzip_snd, h₁, h₂]

/-! ## 3. Backward subsets -/

section Rev

variable {σ : Type u} (A : DFA (Option ℕ × Option ℕ) σ)

/-- The set of states that lead to acceptance when the letter `c` is prepended (in the direction of `A`, which reads from the top). -/
def preStep (S : Set σ) (c : Option ℕ × Option ℕ) : Set σ := {q | A.step q c ∈ S}

lemma foldl_preStep : ∀ (l : List (Option ℕ × Option ℕ)) (S : Set σ),
    l.foldl (preStep A) S = {q | A.evalFrom q l.reverse ∈ S} := by
  intro l
  induction l with
  | nil => intro S; ext q; simp [DFA.evalFrom_nil]
  | cons c l ih =>
    intro S
    rw [List.foldl_cons, ih]
    ext q
    simp [preStep, List.reverse_cons, DFA.evalFrom_append_singleton]

end Rev

/-! ## 4. The flag machine dropping trailing `(0,0)` -/

section Flag

variable {C F : Type*} (cs : C → ℕ × ℕ → C) (h : ℕ × ℕ → C → F) (c0 : C) (f0 : F) (acc : Set F)

/-- The content `C` advances on every letter, and the flag `F` is rewritten by `h` only right after a letter that is not `(0,0)`. -/
def flagDFA : DFA (ℕ × ℕ) (C × F) where
  step s l := (cs s.1 l, if l = (0, 0) then s.2 else h l (cs s.1 l))
  start := (c0, f0)
  accept := {s | s.2 ∈ acc}

lemma flag_fst : ∀ (w : List (ℕ × ℕ)) (s : C × F),
    ((flagDFA cs h c0 f0 acc).evalFrom s w).1 = w.foldl cs s.1 := by
  intro w
  induction w with
  | nil => intro s; rfl
  | cons l w ih =>
    intro s
    rw [DFA.evalFrom_cons, ih]
    rfl

lemma flag_zeros : ∀ (p : ℕ) (s : C × F),
    ((flagDFA cs h c0 f0 acc).evalFrom s (List.replicate p (0, 0))).2 = s.2 := by
  intro p
  induction p with
  | zero => intro s; rfl
  | succ p ih =>
    intro s
    rw [List.replicate_succ, DFA.evalFrom_cons, ih]
    show (if ((0 : ℕ), (0 : ℕ)) = (0, 0) then s.2 else h (0, 0) (cs s.1 (0, 0))) = s.2
    simp

lemma flag_last (w : List (ℕ × ℕ)) (l : ℕ × ℕ) (hl : l ≠ (0, 0)) (s : C × F) :
    ((flagDFA cs h c0 f0 acc).evalFrom s (w ++ [l])).2 = h l ((w ++ [l]).foldl cs s.1) := by
  rw [DFA.evalFrom_append_singleton]
  show (if l = (0, 0) then _ else h l (cs ((flagDFA cs h c0 f0 acc).evalFrom s w).1 l)) = _
  simp only [hl, ite_false]
  rw [flag_fst, List.foldl_append]
  rfl

end Flag


/-! ## 5. The content machine (tracking `n > 2`, the preceding digit of `n`, the carry of doubling, the three subsets) -/

/-- The value capped at 3. -/
def cap3 (n : ℕ) : Fin 4 := ⟨min n 3, by omega⟩

/-- A digit as an element of `Fin k`. -/
def toFin {k : ℕ} (hk : 0 < k) (d : ℕ) : Fin k := ⟨d % k, Nat.mod_lt d hk⟩

/-- The carry of doubling at the current position (of doubling `T n = n/2` when `n` is even): for even bases the parity of the current digit,
for odd bases the parity of (the preceding carry + the preceding digit); 0 at the least significant position. -/
def cNew (k : ℕ) (px : Option (Fin k)) (pc : Fin 2) (b : ℕ) : ℕ :=
  if k % 2 = 0 then b % 2 else
    match px with
    | none => 0
    | some p => (pc.val + p.val) % 2

/-- Recovering the preceding digit of `n/2` (`px` is the preceding digit of `n`, `pc` the preceding carry, `cn` the current carry). -/
def yHat (k : ℕ) (px : Option (Fin k)) (pc : Fin 2) (cn : ℕ) : Option ℕ :=
  px.map (fun p => (p.val + k * cn - pc.val) / 2)

/-- The content state. -/
structure Core (k : ℕ) (σ : Type u) where
  v : Fin 4
  w : Fin 4
  px : Option (Fin k)
  pc : Fin 2
  S0 : Set σ
  S1 : Set σ
  S2 : Set σ

/-- The correspondence between content states and a product (for counting). -/
def coreEquiv (k : ℕ) (σ : Type u) :
    Core k σ ≃ Fin 4 × Fin 4 × Option (Fin k) × Fin 2 × Set σ × Set σ × Set σ where
  toFun c := (c.v, c.w, c.px, c.pc, c.S0, c.S1, c.S2)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section CoreM

variable {σ : Type u} {k : ℕ} (hk : 0 < k) (A : DFA (Option ℕ × Option ℕ) σ)

/-- One step of the content (letter `(a, b)`: `a` is a digit of `T n`, `b` a digit of `n`). -/
def cs (c : Core k σ) (l : ℕ × ℕ) : Core k σ where
  v := cap3 (c.v.val + l.2 * c.w.val)
  w := cap3 (c.w.val * k)
  px := some (toFin hk l.2)
  pc := ⟨cNew k c.px c.pc l.2 % 2, Nat.mod_lt _ (by norm_num)⟩
  S0 := preStep A c.S0 (some l.1, some l.2)
  S1 := preStep A c.S1 (yHat k c.px c.pc (cNew k c.px c.pc l.2), some l.2)
  S2 := preStep A c.S2 (some l.1, c.px.map Fin.val)

/-- The initial content state. -/
def c0 : Core k σ := ⟨cap3 0, cap3 1, none, 0, A.accept, A.accept, A.accept⟩

variable (x y : ℕ)

/-- Closed form: the preceding digit of `n`. -/
def pxC : ℕ → Option (Fin k)
  | 0 => none
  | j + 1 => some (toFin hk (dg k x j))

/-- Closed form: the preceding carry. -/
def pcC : ℕ → Fin 2
  | 0 => 0
  | j + 1 => ⟨cNew k (pxC hk x j) (pcC j) (dg k x j) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- Closed form: the carry at digit `j` (as computed by the machine). -/
def cAlg (j : ℕ) : ℕ := cNew k (pxC hk x j) (pcC hk x j) (dg k x j)

/-- The letters passed backwards to `A` in the three cases. -/
def fed0 (i : ℕ) : Option ℕ × Option ℕ := (some (dg k y i), some (dg k x i))
def fed1 (i : ℕ) : Option ℕ × Option ℕ :=
  (yHat k (pxC hk x i) (pcC hk x i) (cAlg hk x i), some (dg k x i))
def fed2 (i : ℕ) : Option ℕ × Option ℕ := (some (dg k y i), (pxC hk x i).map Fin.val)

/-- The content in closed form. -/
def closed (j : ℕ) : Core k σ where
  v := cap3 (x % k ^ j)
  w := cap3 (k ^ j)
  px := pxC hk x j
  pc := pcC hk x j
  S0 := ((List.range j).map (fed0 (k := k) x y)).foldl (preStep A) A.accept
  S1 := ((List.range j).map (fed1 hk x)).foldl (preStep A) A.accept
  S2 := ((List.range j).map (fed2 hk x y)).foldl (preStep A) A.accept

lemma cap_add (a c d : ℕ) : min (min a 3 + d * min c 3) 3 = min (a + c * d) 3 := by
  rcases Nat.lt_or_ge c 3 with hc | hc
  · rw [Nat.min_eq_left hc.le, Nat.mul_comm d c]
    omega
  · rw [Nat.min_eq_right hc]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; simp
    · have : 3 ≤ c * d := by nlinarith
      have : 3 ≤ d * 3 := by omega
      omega

lemma cap_mul (a k : ℕ) (hk : 1 ≤ k) : min (min a 3 * k) 3 = min (a * k) 3 := by
  rcases Nat.lt_or_ge a 3 with ha | ha
  · rw [Nat.min_eq_left ha.le]
  · rw [Nat.min_eq_right ha]
    have : 3 ≤ a * k := by nlinarith
    have : 3 ≤ 3 * k := by omega
    omega

lemma closed_zero : closed hk A x y 0 = c0 A := by
  simp [closed, c0, pxC, pcC, Nat.mod_one]

lemma closed_succ (j : ℕ) :
    cs hk A (closed hk A x y j) (letter k y x j) = closed hk A x y (j + 1) := by
  simp only [cs, closed, letter, Core.mk.injEq]
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · apply Fin.ext
    simp only [cap3]
    rw [Nat.mod_pow_succ, cap_add]
    rfl
  · apply Fin.ext
    simp only [cap3]
    rw [cap_mul _ _ (by omega), pow_succ]
  · rw [List.range_succ, List.map_append, List.foldl_append]; rfl
  · rw [List.range_succ, List.map_append, List.foldl_append]; rfl
  · rw [List.range_succ, List.map_append, List.foldl_append]; rfl

lemma core_eval (j : ℕ) :
    ((List.range j).map (letter k y x)).foldl (cs hk A) (c0 A) = closed hk A x y j := by
  induction j with
  | zero => rw [closed_zero]; rfl
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    exact closed_succ hk A x y j

end CoreM

/-! ## 6. Carries and recovering the digits of `n/2` -/

section Halve

variable {k : ℕ} (hk : 0 < k) (x : ℕ)

lemma cNew_lt (px : Option (Fin k)) (pc : Fin 2) (b : ℕ) : cNew k px pc b < 2 := by
  unfold cNew
  split_ifs
  · omega
  · cases px with
    | none => simp
    | some p => simp only; omega

lemma pcC_succ_val (j : ℕ) : (pcC hk x (j + 1)).val = cAlg hk x j := by
  show cNew k (pxC hk x j) (pcC hk x j) (dg k x j) % 2 = cAlg hk x j
  exact Nat.mod_eq_of_lt (cNew_lt _ _ _)

lemma dg_mod (Y i : ℕ) : dg k Y i % k = dg k Y i := Nat.mod_mod _ _

/-- If `n` is even, the machine's carry is `(n / k^j) mod 2` (the carry of doubling `n/2`). -/
lemma cAlg_eq (hx : x % 2 = 0) : ∀ j, cAlg hk x j = x / k ^ j % 2 := by
  by_cases he : k % 2 = 0
  · intro j
    show cNew k _ _ _ = _
    unfold cNew
    simp only [he, ↓reduceIte]
    unfold dg
    exact Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero he)
  · intro j
    induction j with
    | zero =>
      show cNew k none 0 (dg k x 0) = _
      unfold cNew
      simp only [he, ↓reduceIte]
      simp [hx]
    | succ j ih =>
      show cNew k (some (toFin hk (dg k x j))) (pcC hk x (j + 1)) (dg k x (j + 1)) = _
      unfold cNew
      simp only [he, ↓reduceIte]
      rw [pcC_succ_val, ih]
      simp only [toFin, dg_mod]
      unfold dg
      set Q := x / k ^ j with hQ
      have hQ' : x / k ^ (j + 1) = Q / k := by
        rw [hQ, Nat.div_div_eq_div_mul, pow_succ]
      rw [hQ']
      have h1 := Nat.div_add_mod Q k
      have h2 : k * (Q / k) % 2 = Q / k % 2 := by
        rw [Nat.mul_mod]
        have : k % 2 = 1 := by omega
        rw [this, one_mul, Nat.mod_mod]
      omega

lemma halve_digit (k Q : ℕ) (hk : 0 < k) :
    Q / 2 % k = (Q % k + k * (Q / k % 2) - Q % 2) / 2 := by
  have h1 := Nat.div_add_mod Q k
  have h2 := Nat.div_add_mod (Q / k) 2
  have hr := Nat.mod_lt Q hk
  have hc : Q / k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  set r := Q % k
  set c := Q / k % 2
  set a := Q / k / 2
  have hkc : k * c ≤ k := by
    rcases Nat.lt_or_ge c 1 with h | h
    · have : c = 0 := by omega
      rw [this]; omega
    · have : c = 1 := by omega
      rw [this]; omega
  set s := k * c + r with hs
  have hQ : Q = 2 * (k * a) + s := by
    rw [hs, ← h1, ← h2]; ring
  have hQ2 : Q / 2 = k * a + s / 2 := by omega
  have hQm : Q % 2 = s % 2 := by omega
  rw [hQ2, hQm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- If `n` is even, the left band of `fed1` is the digits of `n/2` delayed by one. -/
lemma fed1_fst_succ (hx : x % 2 = 0) (i : ℕ) :
    (fed1 hk x (i + 1)).1 = some (dg k (x / 2) i) := by
  show yHat k (some (toFin hk (dg k x i))) (pcC hk x (i + 1)) (cAlg hk x (i + 1)) = _
  simp only [yHat, Option.map_some, Option.some.injEq]
  rw [pcC_succ_val, cAlg_eq hk x hx, cAlg_eq hk x hx]
  simp only [toFin, dg_mod]
  unfold dg
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2, ← Nat.div_div_eq_div_mul,
    halve_digit k (x / k ^ i) hk, pow_succ, ← Nat.div_div_eq_div_mul]

lemma fed1_fst_zero : (fed1 hk x 0).1 = none := rfl

lemma fed2_snd_succ (i : ℕ) : (fed2 hk x 0 (i + 1)).2 = some (dg k x i) := by
  show (some (toFin hk (dg k x i))).map Fin.val = _
  simp [toFin, dg_mod]

end Halve

/-! ## 7. The machine `P` reading the pair word -/

/-- Flags: whether the left and right of the last letter that is not `(0,0)` are 0, whether `n > 2`, and acceptance in each of the three cases. -/
abbrev Flags := Bool × Bool × Bool × Bool × Bool × Bool

section PM

variable {σ : Type u} {k : ℕ} (hk : 0 < k) (A : DFA (Option ℕ × Option ℕ) σ)

open Classical in
/-- Rewriting the flags. -/
noncomputable def hflag (l : ℕ × ℕ) (c : Core k σ) : Flags :=
  (decide (l.1 = 0), decide (l.2 = 0), decide (2 < c.v.val), decide (A.start ∈ c.S0),
    decide (A.start ∈ c.S1), decide (A.start ∈ c.S2))

/-- Accepting flags: `n > 2`, and `A` does not accept in the case given by the length difference (equal, left shorter, right shorter). -/
def accF : Set Flags :=
  {f | f.2.2.1 = true ∧ ((f.1 = false ∧ f.2.1 = false ∧ f.2.2.2.1 = false) ∨
    (f.1 = true ∧ f.2.1 = false ∧ f.2.2.2.2.1 = false) ∨
    (f.1 = false ∧ f.2.1 = true ∧ f.2.2.2.2.2 = false))}

/-- The machine reading the pair word `encPair k (T n) n ++ (0,0)^p` from the least significant digit. -/
noncomputable def PM : DFA (ℕ × ℕ) (Core k σ × Flags) :=
  flagDFA (cs hk A) (hflag A) (c0 A) (true, true, false, false, false, false) accF

lemma mem_foldl_preStep (l : List (Option ℕ × Option ℕ)) :
    A.start ∈ l.foldl (preStep A) A.accept ↔ l.reverse ∈ A.accepts := by
  rw [foldl_preStep]
  rfl

end PM

section Cases

variable {k : ℕ} (hk2 : 2 ≤ k)

include hk2

lemma fed0_rev (x y M : ℕ) (hy : (Nat.digits k y).length = M) (hx : (Nat.digits k x).length = M) :
    (List.range M).map (fed0 (k := k) x y) = (encTop k y x).reverse := by
  apply pair_ext
  · rw [encTop_rev_fst, hy, hx, digits_eq_range hk2 y, hy]
    simp [List.map_map, fed0, Function.comp_def]
  · rw [encTop_rev_snd, hy, hx, digits_eq_range hk2 x, hx]
    simp [List.map_map, fed0, Function.comp_def]

lemma fed1_rev (x m : ℕ) (hxe : x % 2 = 0) (hy : (Nat.digits k (x / 2)).length = m)
    (hx : (Nat.digits k x).length = m + 1) :
    (List.range (m + 1)).map (fed1 (k := k) (by omega) x) = (encTop k (x / 2) x).reverse := by
  apply pair_ext
  · rw [encTop_rev_fst, hy, hx, digits_eq_range hk2 (x / 2), hy]
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, fed1_fst_zero, List.map_map,
      List.map_map]
    have : max m (m + 1) - m = 1 := by omega
    rw [this]
    simp only [List.replicate_one, List.singleton_append, List.cons.injEq, true_and]
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    exact fed1_fst_succ (by omega) x hxe i
  · rw [encTop_rev_snd, hy, hx, digits_eq_range hk2 x, hx]
    simp [List.map_map, fed1, Function.comp_def]

lemma fed2_rev (x y m : ℕ) (hy : (Nat.digits k y).length = m + 1)
    (hx : (Nat.digits k x).length = m) :
    (List.range (m + 1)).map (fed2 (k := k) (by omega) x y) = (encTop k y x).reverse := by
  apply pair_ext
  · rw [encTop_rev_fst, hy, hx, digits_eq_range hk2 y, hy]
    simp [List.map_map, fed2, Function.comp_def]
  · rw [encTop_rev_snd, hy, hx, digits_eq_range hk2 x, hx]
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
    have : max (m + 1) m - m = 1 := by omega
    rw [this]
    simp only [List.replicate_one, List.singleton_append, List.cons.injEq]
    refine ⟨rfl, ?_⟩
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    exact fed2_snd_succ (by omega) x i

/-- The relation between the numbers of digits of `T n` and `n` (`n > 2`). -/
lemma len_T (x : ℕ) (hx : 2 < x) :
    (Nat.digits k (T x)).length ≤ (Nat.digits k x).length + 1 ∧
      (Nat.digits k x).length ≤ (Nat.digits k (T x)).length + 1 ∧
      (x % 2 = 1 → (Nat.digits k x).length ≤ (Nat.digits k (T x)).length) := by
  have hb : 1 < k := by omega
  have hxl : x < k ^ (Nat.digits k x).length := Nat.lt_base_pow_length_digits hb
  have hyl : T x < k ^ (Nat.digits k (T x)).length := Nat.lt_base_pow_length_digits hb
  have hT1 : T x ≤ 2 * x := by unfold T; split_ifs <;> omega
  have hT2 : x ≤ 2 * T x := by unfold T; split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.digits_length_le_iff hb, pow_succ]
    have : 2 * k ^ (Nat.digits k x).length ≤ k ^ (Nat.digits k x).length * k := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hk2
    omega
  · rw [Nat.digits_length_le_iff hb, pow_succ]
    have : 2 * k ^ (Nat.digits k (T x)).length ≤ k ^ (Nat.digits k (T x)).length * k := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hk2
    omega
  · intro hodd
    rw [Nat.digits_length_le_iff hb]
    have : x ≤ T x := by unfold T; split_ifs <;> omega
    omega

end Cases

/-! ## 8. Correctness of `P` -/

section PC

variable {σ : Type u} {k : ℕ} (hk2 : 2 ≤ k) (A : DFA (Option ℕ × Option ℕ) σ)

include hk2

open Classical in
theorem PM_correct (x p : ℕ) :
    (PM (k := k) (by omega) A).evalFrom (PM (k := k) (by omega) A).start
        (encPair k (T x) x ++ List.replicate p (0, 0)) ∈ (PM (k := k) (by omega) A).accept ↔
      2 < x ∧ encTop k (T x) x ∉ A.accepts := by
  have hk : 0 < k := by omega
  rw [encPair_eq_range hk2, DFA.evalFrom_of_append]
  show ((flagDFA (cs hk A) (hflag A) (c0 A) (true, true, false, false, false, false) accF).evalFrom
    ((flagDFA (cs hk A) (hflag A) (c0 A) (true, true, false, false, false, false) accF).evalFrom
      (c0 A, (true, true, false, false, false, false)) _) (List.replicate p (0, 0))).2 ∈ accF ↔ _
  rw [flag_zeros]
  rcases Nat.eq_zero_or_pos (max (Nat.digits k (T x)).length (Nat.digits k x).length) with hM | hM
  · rw [hM]
    have hx0 : x = 0 := by
      have : (Nat.digits k x).length = 0 := by omega
      exact Nat.digits_eq_nil_iff_eq_zero.mp (List.length_eq_zero_iff.mp this)
    subst hx0
    simp [accF]
  · obtain ⟨m, hm⟩ : ∃ m, max (Nat.digits k (T x)).length (Nat.digits k x).length = m + 1 :=
      ⟨max (Nat.digits k (T x)).length (Nat.digits k x).length - 1, by omega⟩
    have hl : letter k (T x) x m ≠ (0, 0) := by
      intro h
      simp only [letter, Prod.mk.injEq] at h
      rcases Nat.lt_or_ge (Nat.digits k x).length (m + 1) with h1 | h1
      · exact dg_top_ne_zero hk2 (by omega) h.1
      · exact dg_top_ne_zero hk2 (by omega) h.2
    rw [hm, List.range_succ, List.map_append, List.map_singleton, flag_last _ _ _ _ _ _ _ hl,
      ← List.map_singleton, ← List.map_append, ← List.range_succ, core_eval]
    have hxk : x % k ^ (m + 1) = x := Nat.mod_eq_of_lt ((Nat.digits_length_le_iff (b := k) (by omega) x).mp (by omega))
    have hfl : hflag A (letter k (T x) x m) (closed hk A x (T x) (m + 1)) =
        (decide (dg k (T x) m = 0), decide (dg k x m = 0), decide (2 < min x 3),
          decide (A.start ∈ ((List.range (m + 1)).map (fed0 (k := k) x (T x))).foldl
            (preStep A) A.accept),
          decide (A.start ∈ ((List.range (m + 1)).map (fed1 hk x)).foldl (preStep A) A.accept),
          decide (A.start ∈ ((List.range (m + 1)).map (fed2 hk x (T x))).foldl
            (preStep A) A.accept)) := by
      simp only [hflag, letter, closed, cap3, hxk]
      rfl
    rw [hfl]
    by_cases hx : 2 < x
    · obtain ⟨l1, l2, l3⟩ := len_T hk2 x hx
      have hT0 : T x ≠ 0 := by unfold T; split_ifs <;> omega
      rcases (by omega : ((Nat.digits k (T x)).length = m + 1 ∧ (Nat.digits k x).length = m + 1) ∨
          ((Nat.digits k (T x)).length = m ∧ (Nat.digits k x).length = m + 1) ∨
          ((Nat.digits k (T x)).length = m + 1 ∧ (Nat.digits k x).length = m)) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := dg_top_ne_zero hk2 h1
        have e2 := dg_top_ne_zero hk2 h2
        have e3 : A.start ∈ ((List.range (m + 1)).map (fed0 (k := k) x (T x))).foldl
            (preStep A) A.accept ↔ encTop k (T x) x ∈ A.accepts := by
          rw [mem_foldl_preStep, fed0_rev hk2 x (T x) (m + 1) h1 h2, List.reverse_reverse]
        simp [accF, e1, e2, e3, hx]
      · have e1 : dg k (T x) m = 0 := dg_eq_zero hk2 (by omega)
        have e2 := dg_top_ne_zero hk2 h2
        have hxe : x % 2 = 0 := by
          by_contra h; have := l3 (by omega); omega
        have hTx : T x = x / 2 := by unfold T; simp [hxe]
        have e3 : A.start ∈ ((List.range (m + 1)).map (fed1 hk x)).foldl
            (preStep A) A.accept ↔ encTop k (T x) x ∈ A.accepts := by
          rw [mem_foldl_preStep, hTx, fed1_rev hk2 x m hxe (by rw [← hTx]; exact h1) h2,
            List.reverse_reverse]
        simp [accF, e1, e2, e3, hx]
      · have e1 := dg_top_ne_zero hk2 h1
        have e2 : dg k x m = 0 := dg_eq_zero hk2 (by omega)
        have e3 : A.start ∈ ((List.range (m + 1)).map (fed2 hk x (T x))).foldl
            (preStep A) A.accept ↔ encTop k (T x) x ∈ A.accepts := by
          rw [mem_foldl_preStep, fed2_rev hk2 x (T x) m h1 h2, List.reverse_reverse]
        simp [accF, e1, e2, e3, hx]
    · have : ¬ 2 < min x 3 := by omega
      simp [accF, this, hx]

end PC

/-! ## 9. A copy of `P` for each branch of the transducer -/

section Trans

variable {b : ℕ} {ρ : Type} {Q : Type u} (tr : Fin b → PairTrans ρ) (P : DFA (ℕ × ℕ) Q)

/-- For each branch, keep the state of the transducer and the state of `P` reading the emitted pair word. Accept if some branch succeeds and accepts. -/
def Dm : DFA ℕ (Fin b → ρ × Q) where
  step s d := fun i => (((tr i).step (s i).1 d).1, P.evalFrom (s i).2 ((tr i).step (s i).1 d).2)
  start := fun i => ((tr i).start, P.start)
  accept := {s | ∃ i t, (tr i).fin (s i).1 = some t ∧ P.evalFrom (s i).2 t ∈ P.accept}

lemma Dm_evalFrom : ∀ (w : List ℕ) (s : Fin b → ρ × Q) (i : Fin b),
    (Dm tr P).evalFrom s w i =
      (((tr i).run (s i).1 w).1, P.evalFrom (s i).2 ((tr i).run (s i).1 w).2) := by
  intro w
  induction w with
  | nil => intro s i; rfl
  | cons d w ih =>
    intro s i
    rw [DFA.evalFrom_cons, ih]
    simp only [PairTrans.run, DFA.evalFrom_of_append]
    rfl

lemma Dm_accepts (w : List ℕ) : w ∈ (Dm tr P).accepts ↔
    ∃ i o, (tr i).out w = some o ∧ P.evalFrom P.start o ∈ P.accept := by
  rw [DFA.mem_accepts]
  unfold DFA.eval
  show (∃ i t, (tr i).fin ((Dm tr P).evalFrom (Dm tr P).start w i).1 = some t ∧
    P.evalFrom ((Dm tr P).evalFrom (Dm tr P).start w i).2 t ∈ P.accept) ↔ _
  simp only [Dm_evalFrom]
  constructor
  · rintro ⟨i, t, h1, h2⟩
    refine ⟨i, ((tr i).run (tr i).start w).2 ++ t, ?_, ?_⟩
    · simp only [PairTrans.out]
      rw [show (Dm tr P).start i = ((tr i).start, P.start) from rfl] at h1
      rw [h1]; rfl
    · rw [DFA.evalFrom_of_append]; exact h2
  · rintro ⟨i, o, h1, h2⟩
    unfold PairTrans.out at h1
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h1
    exact ⟨i, t, ht, by rw [DFA.evalFrom_of_append] at h2; exact h2⟩

theorem machine_of_trans {k : ℕ} [Fintype ρ] [Fintype Q] (hT : TransSpec k tr) (S : Set ℕ)
    (hP : ∀ n p, P.evalFrom P.start (encPair k (T n) n ++ List.replicate p (0, 0)) ∈ P.accept ↔
      n ∈ S) :
    ∃ D : DFA ℕ (Fin (Fintype.card (Fin b → ρ × Q))), RegRecognized k S D := by
  refine ⟨DFA.reindex (Fintype.equivFin _) (Dm tr P), fun w hw => ?_⟩
  rw [DFA.accepts_reindex, Dm_accepts]
  constructor
  · rintro ⟨i, o, h1, h2⟩
    obtain ⟨p, rfl⟩ := hT.2 w hw i o h1
    exact (hP _ p).mp h2
  · intro hS
    obtain ⟨i, hi⟩ := hT.1 w hw
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hi
    obtain ⟨p, rfl⟩ := hT.2 w hw i o ho
    exact ⟨i, _, ho, (hP _ p).mpr hS⟩

end Trans

/-! ## 10. Counting -/

open Classical in
noncomputable instance instFintypeCore (k : ℕ) (σ : Type u) [Fintype σ] : Fintype (Core k σ) :=
  Fintype.ofEquiv _ (coreEquiv k σ).symm

lemma card_core (k : ℕ) (σ : Type u) [Fintype σ] :
    Fintype.card (Core k σ) = 32 * (k + 1) * 2 ^ (3 * Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (coreEquiv k σ)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_set]
  ring

lemma card_PM (k : ℕ) (σ : Type u) [Fintype σ] :
    Fintype.card (Core k σ × Flags) = 2048 * (k + 1) * 2 ^ (3 * Fintype.card σ) := by
  rw [Fintype.card_prod, card_core]
  simp only [Flags, Fintype.card_prod, Fintype.card_bool]
  ring

lemma bound_even (k N r : ℕ) (hk : 2 ≤ k) (hr : r ≤ 6 * k ^ 2 + 1) :
    r * (2048 * (k + 1) * 2 ^ (3 * N)) ≤ 2 ^ (12 * N + 32) * k ^ 3 := by
  have h1 : 6 * k ^ 2 + 1 ≤ 7 * k ^ 2 := by nlinarith
  have h2 : k + 1 ≤ 2 * k := by omega
  have h3 : 2 ^ 15 * 2 ^ (3 * N) ≤ 2 ^ (12 * N + 32) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc r * (2048 * (k + 1) * 2 ^ (3 * N))
      ≤ (7 * k ^ 2) * (2048 * (2 * k) * 2 ^ (3 * N)) := by
        apply Nat.mul_le_mul (hr.trans h1)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 28672 * 2 ^ (3 * N) * k ^ 3 := by ring
    _ ≤ (2 ^ 15 * 2 ^ (3 * N)) * k ^ 3 := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; norm_num
    _ ≤ 2 ^ (12 * N + 32) * k ^ 3 := Nat.mul_le_mul_right _ h3

lemma bound_odd (k N r : ℕ) (hk : 2 ≤ k) (hr : r ≤ 12) :
    (r * (2048 * (k + 1) * 2 ^ (3 * N))) ^ 2 ≤ 2 ^ (12 * N + 32) * k ^ 3 := by
  have h2 : k + 1 ≤ 2 * k := by omega
  have h3 : 2 ^ (6 * N) ≤ 2 ^ (12 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (r * (2048 * (k + 1) * 2 ^ (3 * N))) ^ 2
      ≤ (12 * (2048 * (2 * k) * 2 ^ (3 * N))) ^ 2 := by
        apply Nat.pow_le_pow_left
        apply Nat.mul_le_mul hr
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 2415919104 * 2 ^ (6 * N) * k ^ 2 := by ring
    _ ≤ 2 ^ 32 * 2 ^ (12 * N) * k ^ 3 := by
        apply Nat.mul_le_mul _ h4
        apply Nat.mul_le_mul _ h3
        norm_num
    _ = 2 ^ (12 * N + 32) * k ^ 3 := by ring

end UU12

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

open UU12 in
/-- Main theorem: at most `fUp k N = 2^(12N+32) k^3` states. -/
theorem eprec_machine_up : eprec_machine_up_stmt.{u} := by
  intro σ _ k hk R A hA
  classical
  have hk0 : 0 < k := by omega
  have hP : ∀ n p, (PM hk0 A).evalFrom (PM hk0 A).start
      (encPair k (T n) n ++ List.replicate p (0, 0)) ∈ (PM hk0 A).accept ↔ n ∈ EPrec R := by
    intro n p
    rw [PM_correct hk A n p, hA]
    rfl
  by_cases he : k % 2 = 0
  · obtain ⟨ρ, hρ, tr, hcard, hT⟩ := tTrans_even hk he
    obtain ⟨D, hD⟩ := machine_of_trans tr (PM hk0 A) hT _ hP
    refine ⟨_, D, ?_, hD⟩
    rw [Fintype.card_fun, Fintype.card_prod, card_PM, Fintype.card_fin, pow_one]
    exact bound_even k _ _ hk hcard
  · obtain ⟨ρ, hρ, tr, hcard, hT⟩ := tTrans_odd hk (by omega)
    obtain ⟨D, hD⟩ := machine_of_trans tr (PM hk0 A) hT _ hP
    refine ⟨_, D, ?_, hD⟩
    rw [Fintype.card_fun, Fintype.card_prod, card_PM, Fintype.card_fin]
    exact bound_odd k _ _ hk hcard

end Collatz.Buchi.R3.H4
