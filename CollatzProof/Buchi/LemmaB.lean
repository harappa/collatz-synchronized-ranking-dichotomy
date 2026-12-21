/-
Lean formalization of Corollary 3.5 of the paper and of a non-strict form of it (called Lemma B and Lemma B′ in the author's working notes).

* General part: on base-`k` pair words (least significant digit first, minimally padded with 0), a function `Φ : ℕ → ℕ` whose graph is
  recognized by a finite automaton is bounded linearly by the input, in terms of numbers of digits (`len_phi_le`). If moreover `Φ → ∞`, it is
  also bounded from below (`len_le_len_phi`). Both are pumping arguments.
* Corollaries for the Collatz map `T n = n/2` (even), `(3n+1)/2` (odd):
  - Non-strict form (`lemmaB'`): a function with recognizable graph and `Φ → ∞` cannot satisfy `Φ (T n) ≤ Φ n` for all `n > 2`.
  - Corollary 3.5 (`lemmaB`): a function with recognizable graph cannot satisfy `Φ (T n) < Φ n` for all `n > 2`.
  Both use that the orbit of `2^a - 1` climbs to about `(3/2)^a` times its starting value.

That the relations definable in Büchi arithmetic `(ℕ, +, V_k)` are exactly those recognizable in base `k` (Büchi, Bruyère) is
not formalized. The hypothesis here is the automaton form (`GraphRecognizedBy`). It constrains only the behavior on minimally padded
words; other words may also be accepted (a weaker hypothesis than the standard convention).
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Zip

namespace Collatz.Buchi

open List

/-- Pad with 0 up to length `L`. -/
def padTo (L : ℕ) (l : List ℕ) : List ℕ := l ++ List.replicate (L - l.length) 0

/-- The pair word in base `k`: read from the least significant digit; the shorter representation is padded with 0 to the length of the longer one. -/
def encPair (k n m : ℕ) : List (ℕ × ℕ) :=
  List.zip (padTo (max (Nat.digits k n).length (Nat.digits k m).length) (Nat.digits k n))
    (padTo (max (Nat.digits k n).length (Nat.digits k m).length) (Nat.digits k m))

/-- The graph of `Φ` is recognized by `M` (on minimally padded pair words). -/
def GraphRecognizedBy {σ : Type*} (k : ℕ) (Φ : ℕ → ℕ) (M : DFA (ℕ × ℕ) σ) : Prop :=
  ∀ n m, encPair k n m ∈ M.accepts ↔ m = Φ n

/-- The graph of `Φ` is recognizable in base `k` (there is a finite-state automaton). -/
def KRecognizable (k : ℕ) (Φ : ℕ → ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : DFA (ℕ × ℕ) σ), GraphRecognizedBy k Φ M

/-! ### Encoding lemmas -/

lemma length_padTo (L : ℕ) (l : List ℕ) : (padTo L l).length = max L l.length := by
  simp [padTo]; omega

lemma map_fst_encPair (k n m : ℕ) :
    (encPair k n m).map Prod.fst =
      Nat.digits k n ++ List.replicate
        (max (Nat.digits k n).length (Nat.digits k m).length - (Nat.digits k n).length) 0 := by
  unfold encPair
  rw [List.map_fst_zip]
  · rfl
  · simp only [length_padTo]; omega

lemma map_snd_encPair (k n m : ℕ) :
    (encPair k n m).map Prod.snd =
      Nat.digits k m ++ List.replicate
        (max (Nat.digits k n).length (Nat.digits k m).length - (Nat.digits k m).length) 0 := by
  unfold encPair
  rw [List.map_snd_zip]
  · rfl
  · simp only [length_padTo]; omega

lemma encPair_swap (k n m : ℕ) : (encPair k n m).map Prod.swap = encPair k m n := by
  unfold encPair
  rw [List.zip_swap, max_comm]

/-- A word whose two tracks are the digits of `n` and of `m` padded with zeros, at least one of them unpadded, is `encPair k n m`. -/
lemma eq_encPair_of_tracks {k n m : ℕ} {w : List (ℕ × ℕ)} {i j : ℕ}
    (h1 : w.map Prod.fst = Nat.digits k n ++ List.replicate i 0)
    (h2 : w.map Prod.snd = Nat.digits k m ++ List.replicate j 0)
    (hij : i = 0 ∨ j = 0) : w = encPair k n m := by
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  simp only [List.length_map, List.length_append, List.length_replicate] at l1 l2
  have hL : max (Nat.digits k n).length (Nat.digits k m).length = w.length := by omega
  unfold encPair
  rw [hL]
  have e1 : padTo w.length (Nat.digits k n) = w.map Prod.fst := by
    rw [h1, padTo]; congr 2; omega
  have e2 : padTo w.length (Nat.digits k m) = w.map Prod.snd := by
    rw [h2, padTo]; congr 2; omega
  rw [e1, e2, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]

/-- A normal digit list (every digit `< k`, most significant digit nonzero) is the digit list of its value. -/
lemma digits_ofDigits_of_last {k : ℕ} (hk : 2 ≤ k) (D : List ℕ) (d : ℕ)
    (hD : ∀ x ∈ D, x < k) (hd : d < k) (hd0 : d ≠ 0) :
    Nat.digits k (Nat.ofDigits k (D ++ [d])) = D ++ [d] := by
  apply Nat.digits_ofDigits k (by omega)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hD x hx
    · simp at hx; omega
  · intro _; simpa using hd0

/-! ### Pumping -/

/-- A state that a word `b` maps to itself is also mapped to itself by every repetition of `b`. -/
lemma evalFrom_flatten_replicate {α σ : Type*} (M : DFA α σ) {q : σ} {b : List α}
    (hb : M.evalFrom q b = q) (t : ℕ) :
    M.evalFrom q (List.flatten (List.replicate t b)) = q := by
  induction t with
  | zero => simp [DFA.evalFrom_nil]
  | succ t ih =>
    rw [List.replicate_succ, List.flatten_cons, DFA.evalFrom_of_append, hb, ih]

/-- Pumping inside a segment `v` (a nonempty tail of `v` is kept). -/
lemma pump_region {α σ : Type*} [Fintype σ] (M : DFA α σ) {u v : List α}
    (hacc : u ++ v ∈ M.accepts) (hlen : Fintype.card σ < v.length) :
    ∃ a b c r, v = a ++ b ++ c ++ r ∧ b ≠ [] ∧ r ≠ [] ∧
      ∀ t : ℕ, u ++ (a ++ List.flatten (List.replicate t b) ++ c ++ r) ∈ M.accepts := by
  set s := M.evalFrom M.start u with hs
  have hx : (v.take (Fintype.card σ)).length = Fintype.card σ := by
    simp; omega
  obtain ⟨q, a, b, c, hsplit, -, hbne, ha, hb, hc⟩ :=
    M.evalFrom_split (s := s) (x := v.take (Fintype.card σ)) (by omega) rfl
  refine ⟨a, b, c, v.drop (Fintype.card σ), ?_, hbne, ?_, ?_⟩
  · rw [← hsplit, List.take_append_drop]
  · intro h
    have := congrArg List.length h
    simp at this; omega
  · intro t
    rw [DFA.mem_accepts] at hacc ⊢
    unfold DFA.eval at hacc ⊢
    rw [DFA.evalFrom_of_append] at hacc ⊢
    rw [← hs] at hacc ⊢
    have hv : v = v.take (Fintype.card σ) ++ v.drop (Fintype.card σ) :=
      (List.take_append_drop _ _).symm
    rw [hv, DFA.evalFrom_of_append] at hacc
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_of_append, ha,
      evalFrom_flatten_replicate M hb, hc]
    exact hacc

/-! ### Pumping on a padded track (the core of the general part) -/

/-- When only the `X` side is long and the `Y` side is padded with sufficiently many 0s, pumping `X` gives a family of values. -/
lemma pump_pad {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (M : DFA (ℕ × ℕ) σ) {X Y : ℕ}
    (hacc : encPair k X Y ∈ M.accepts)
    (hlen : (Nat.digits k Y).length + Fintype.card σ < (Nat.digits k X).length) :
    ∃ f : ℕ → ℕ, (∀ t, encPair k (f t) Y ∈ M.accepts) ∧ (∀ t, t ≤ (Nat.digits k (f t)).length) ∧
      (Nat.digits k (f 0)).length < (Nat.digits k X).length := by
  set w := encPair k X Y with hw
  set lamY := (Nat.digits k Y).length with hlamY
  set lX := (Nat.digits k X).length with hlX
  have hmax : max lX lamY = lX := by omega
  have hfst : w.map Prod.fst = Nat.digits k X := by
    rw [hw, map_fst_encPair]; simp [← hlX, ← hlamY, hmax]
  have hsnd : w.map Prod.snd = Nat.digits k Y ++ List.replicate (lX - lamY) 0 := by
    rw [hw, map_snd_encPair]; simp [← hlX, ← hlamY, hmax]
  have hwlen : w.length = lX := by
    have := congrArg List.length hfst; simpa using this
  -- split
  set u := w.take lamY with hu
  set v := w.drop lamY with hv
  have huv : u ++ v = w := List.take_append_drop _ _
  have hvlen : v.length = lX - lamY := by simp [hv, hwlen]
  obtain ⟨a, b, c, r, hvsplit, hbne, hrne, hpump⟩ :=
    pump_region M (u := u) (v := v) (by rw [huv]; exact hacc) (by omega)
  -- the second components of the elements of v are 0, and the first components of the elements of w are digits
  have hsndv : ∀ e ∈ v, e.2 = 0 := by
    intro e he
    have h1 : v.map Prod.snd = List.replicate (lX - lamY) 0 := by
      rw [hv, List.map_drop, hsnd, List.drop_left' (by rfl)]
    have : e.2 ∈ v.map Prod.snd := List.mem_map_of_mem he
    rw [h1] at this
    exact List.eq_of_mem_replicate this
  have hfstw : ∀ e ∈ w, e.1 < k := by
    intro e he
    have : e.1 ∈ w.map Prod.fst := List.mem_map_of_mem he
    rw [hfst] at this
    exact Nat.digits_lt_base (by omega) this
  have hsndu : u.map Prod.snd = Nat.digits k Y := by
    rw [hu, List.map_take, hsnd, List.take_left' (by rfl)]
  -- the last element of r
  obtain ⟨r', e, hre⟩ : ∃ r' e, r = r' ++ [e] := by
    rcases List.eq_nil_or_concat r with h | ⟨r', e, h⟩
    · exact absurd h hrne
    · exact ⟨r', e, by simpa using h⟩
  have hXne : X ≠ 0 := by
    intro h0; simp [h0] at hlX; omega
  have hlastX : e.1 ≠ 0 := by
    have hw' : w = (u ++ a ++ b ++ c ++ r') ++ [e] := by
      rw [← huv, hvsplit, hre]; simp
    have hl : (Nat.digits k X).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hXne) = e.1 := by
      have : Nat.digits k X = (u ++ a ++ b ++ c ++ r').map Prod.fst ++ [e.1] := by
        rw [← hfst, hw']; simp
      simp [this]
    rw [← hl]
    exact Nat.getLast_digit_ne_zero k hXne
  have he_mem : e ∈ w := by rw [← huv, hvsplit, hre]; simp
  -- the pumped words
  let wt : ℕ → List (ℕ × ℕ) := fun t =>
    u ++ (a ++ List.flatten (List.replicate t b) ++ c ++ r)
  have hmem : ∀ t, ∀ x ∈ wt t, x ∈ w := by
    intro t x hx
    simp only [wt, List.mem_append, List.mem_flatten, List.mem_replicate] at hx
    rw [← huv, hvsplit]
    rcases hx with hx | ((hx | ⟨l, ⟨-, rfl⟩, hx⟩) | hx) | hx
    · simp [hx]
    · simp [hx]
    · simp [hx]
    · simp [hx]
    · simp [hx]
  have hmemv : ∀ t, ∀ x ∈ a ++ List.flatten (List.replicate t b) ++ c ++ r, x ∈ v := by
    intro t x hx
    simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hx
    rw [hvsplit]
    rcases hx with ((hx | ⟨l, ⟨-, rfl⟩, hx⟩) | hx) | hx
    · simp [hx]
    · simp [hx]
    · simp [hx]
    · simp [hx]
  -- normal form of the first track
  have hwt_split : ∀ t, wt t = (u ++ a ++ List.flatten (List.replicate t b) ++ c ++ r') ++ [e] := by
    intro t; simp [wt, hre]
  let D : ℕ → List ℕ := fun t =>
    (u ++ a ++ List.flatten (List.replicate t b) ++ c ++ r').map Prod.fst
  have hfst_t : ∀ t, (wt t).map Prod.fst = D t ++ [e.1] := by
    intro t; rw [hwt_split t]; simp [D]
  have hD_lt : ∀ t, ∀ x ∈ D t, x < k := by
    intro t x hx
    simp only [D, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    apply hfstw
    apply hmem t
    rw [hwt_split t]; exact List.mem_append_left _ hy
  refine ⟨fun t => Nat.ofDigits k (D t ++ [e.1]), ?_, ?_, ?_⟩
  · intro t
    have hdig := digits_ofDigits_of_last hk (D t) e.1 (hD_lt t) (hfstw e he_mem) hlastX
    have h1 : (wt t).map Prod.fst =
        Nat.digits k (Nat.ofDigits k (D t ++ [e.1])) ++ List.replicate 0 0 := by
      rw [hdig, hfst_t]; simp
    have h2 : (wt t).map Prod.snd =
        Nat.digits k Y ++ List.replicate ((wt t).length - lamY) 0 := by
      simp only [wt, List.map_append]
      rw [hsndu]
      congr 1
      rw [List.eq_replicate_iff]
      constructor
      · simp [hu, hwlen]; omega
      · intro y hy
        simp only [← List.map_append, List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hsndv x (hmemv t x (by simpa using hx))
    have := eq_encPair_of_tracks h1 h2 (Or.inl rfl)
    rw [← this]
    exact hpump t
  · intro t
    rw [digits_ofDigits_of_last hk (D t) e.1 (hD_lt t) (hfstw e he_mem) hlastX]
    have hl : (D t ++ [e.1]).length = (wt t).length := by
      rw [← hfst_t, List.length_map]
    rw [hl]
    simp only [wt, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate_nat]
    have : 1 ≤ b.length := List.length_pos_iff.mpr hbne
    nlinarith
  · rw [digits_ofDigits_of_last hk (D 0) e.1 (hD_lt 0) (hfstw e he_mem) hlastX]
    have hl : (D 0 ++ [e.1]).length = (wt 0).length := by
      rw [← hfst_t, List.length_map]
    rw [hl]
    have hwl : lX = (u ++ v).length := by rw [huv, hwlen]
    rw [hwl, hvsplit]
    simp only [wt, List.length_append, List.replicate_zero, List.flatten_nil, List.length_nil]
    have : 1 ≤ b.length := List.length_pos_iff.mpr hbne
    omega

/-! ### General part: linear bounds -/

/-- Bound from above: the number of digits of `Φ m` is at most the number of digits of `m` plus the number of states. -/
theorem len_phi_le {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ}
    {M : DFA (ℕ × ℕ) σ} (hM : GraphRecognizedBy k Φ M) (m : ℕ) :
    (Nat.digits k (Φ m)).length ≤ (Nat.digits k m).length + Fintype.card σ := by
  by_contra hcon
  replace hcon := Nat.lt_of_not_le hcon
  -- pump the Φ m side with the swapped automaton
  have hacc' : encPair k (Φ m) m ∈ (M.comap Prod.swap).accepts := by
    rw [DFA.mem_accepts, DFA.eval_comap, encPair_swap]
    exact (hM m (Φ m)).mpr rfl
  obtain ⟨f, hf, -, hf0⟩ := pump_pad hk (M.comap Prod.swap) hacc' hcon
  have h0 : encPair k m (f 0) ∈ M.accepts := by
    have := hf 0
    rw [DFA.mem_accepts, DFA.eval_comap, encPair_swap] at this
    exact this
  have := (hM m (f 0)).mp h0
  rw [this] at hf0
  exact lt_irrefl _ hf0

/-- Bound from below: if `Φ → ∞`, the number of digits of `m` is at most the number of digits of `Φ m` plus the number of states. -/
theorem len_le_len_phi {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ}
    {M : DFA (ℕ × ℕ) σ} (hM : GraphRecognizedBy k Φ M)
    (htend : ∀ B, ∃ N, ∀ n, N ≤ n → B < Φ n) (m : ℕ) :
    (Nat.digits k m).length ≤ (Nat.digits k (Φ m)).length + Fintype.card σ := by
  by_contra hcon
  replace hcon := Nat.lt_of_not_le hcon
  obtain ⟨f, hf, hflen, -⟩ := pump_pad hk M ((hM m (Φ m)).mpr rfl) hcon
  obtain ⟨N, hN⟩ := htend (Φ m)
  have hval : Φ (f (N + 1)) = Φ m := ((hM (f (N + 1)) (Φ m)).mp (hf (N + 1))).symm
  have hne : f (N + 1) ≠ 0 := by
    intro h0
    have := hflen (N + 1)
    rw [h0] at this; simp at this
  have hbig : N ≤ f (N + 1) := by
    have h1 := Nat.base_pow_length_digits_le k (f (N + 1)) (by omega) hne
    have h2 : k ^ (N + 1) ≤ k ^ (Nat.digits k (f (N + 1))).length :=
      Nat.pow_le_pow_right (by omega) (hflen (N + 1))
    have h3 : N < k ^ N := Nat.lt_pow_self (by omega)
    have h4 : k * k ^ N ≤ k * f (N + 1) := by
      calc k * k ^ N = k ^ (N + 1) := by ring
        _ ≤ _ := h2
        _ ≤ _ := h1
    have h5 : k ^ N ≤ f (N + 1) := Nat.le_of_mul_le_mul_left h4 (by omega)
    omega
  have := hN _ hbig
  omega

/-- From digit bounds to value bounds. -/
lemma lt_of_len_le {k a b s : ℕ} (hk : 2 ≤ k)
    (h : (Nat.digits k a).length ≤ (Nat.digits k b).length + s) :
    a < k ^ s * (k * b + 1) := by
  have h1 : a < k ^ (Nat.digits k a).length := Nat.lt_base_pow_length_digits (by omega)
  have h2 : k ^ (Nat.digits k a).length ≤ k ^ ((Nat.digits k b).length + s) :=
    Nat.pow_le_pow_right (by omega) h
  have h3 : k ^ (Nat.digits k b).length ≤ k * b + 1 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · simp [hb]
    · have := Nat.base_pow_length_digits_le k b (by omega) (by omega)
      omega
  calc a < k ^ ((Nat.digits k b).length + s) := lt_of_lt_of_le h1 h2
    _ = k ^ s * k ^ (Nat.digits k b).length := by ring
    _ ≤ k ^ s * (k * b + 1) := Nat.mul_le_mul_left _ h3

/-! ### Corollaries for the Collatz map -/

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The orbit of `2^a - 1`: after `j ≤ a` steps it is `3^j 2^(a-j) - 1`. -/
lemma T_iter_mersenne (a : ℕ) : ∀ j, j ≤ a → T^[j] (2 ^ a - 1) = 3 ^ j * 2 ^ (a - j) - 1 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hP : 1 ≤ 3 ^ j * 2 ^ (a - (j + 1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsplit : 3 ^ j * 2 ^ (a - j) = 2 * (3 ^ j * 2 ^ (a - (j + 1))) := by
      have : a - j = (a - (j + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    have hgoal : 3 ^ (j + 1) * 2 ^ (a - (j + 1)) = 3 * (3 ^ j * 2 ^ (a - (j + 1))) := by ring
    rw [hsplit, hgoal]
    set P := 3 ^ j * 2 ^ (a - (j + 1))
    unfold T
    split_ifs <;> omega

lemma two_pow_le_T_iter (a : ℕ) (j : ℕ) (hj : j ≤ a) : 2 ^ a - 1 ≤ T^[j] (2 ^ a - 1) := by
  rw [T_iter_mersenne a j hj]
  have : 2 ^ a ≤ 3 ^ j * 2 ^ (a - j) := by
    calc 2 ^ a = 2 ^ j * 2 ^ (a - j) := by rw [← pow_add]; congr 1; omega
      _ ≤ 3 ^ j * 2 ^ (a - j) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) j)
  omega

/-- Weak descent accumulates along the orbit (while the intermediate values exceed `2`). -/
lemma phi_iter_le {Φ : ℕ → ℕ} (hdesc : ∀ n, 2 < n → Φ (T n) ≤ Φ n) (a : ℕ) (ha : 2 ≤ a) :
    ∀ j, j ≤ a → Φ (T^[j] (2 ^ a - 1)) ≤ Φ (2 ^ a - 1) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply']
    have h3 : 2 < T^[j] (2 ^ a - 1) := by
      have := two_pow_le_T_iter a j (by omega)
      have h4 : 4 ≤ 2 ^ a := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      omega
    exact le_trans (hdesc _ h3) (ih (by omega))

/-- `(3/2)^a` exceeds any constant (natural-number form). -/
lemma exists_three_pow_gt (K : ℕ) : ∃ a, 2 ≤ a ∧ K * 2 ^ a < 3 ^ a - 1 := by
  refine ⟨2 * (K + 2), by omega, ?_⟩
  set c := K + 2
  have h1 : 3 ^ (2 * c) = 9 ^ c := by rw [pow_mul]; norm_num
  have h2 : 2 ^ (2 * c) = 4 ^ c := by rw [pow_mul]; norm_num
  have h3 : 4 ^ c * 2 ^ c ≤ 9 ^ c := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) c
  have h4 : c < 2 ^ c := Nat.lt_two_pow_self
  have h5 : 1 ≤ 4 ^ c := Nat.one_le_pow _ _ (by norm_num)
  rw [h1, h2]
  have h6 : (K + 2) * 4 ^ c ≤ 4 ^ c * 2 ^ c := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h7 : K * 4 ^ c + 2 * 4 ^ c ≤ 9 ^ c := by nlinarith
  omega

/-- **Non-strict form of Corollary 3.5**: a function whose graph is recognizable in base `k` and with `Φ → ∞` cannot satisfy
`Φ (T n) ≤ Φ n` for all `n > 2`. -/
theorem lemmaB' {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ}
    {M : DFA (ℕ × ℕ) σ} (hM : GraphRecognizedBy k Φ M)
    (htend : ∀ B, ∃ N, ∀ n, N ≤ n → B < Φ n) :
    ¬ ∀ n, 2 < n → Φ (T n) ≤ Φ n := by
  intro hdesc
  set s := Fintype.card σ
  set C := k ^ s
  -- show that 3^a - 1 ≤ K 2^a for a constant K, contradicting exists_three_pow_gt
  obtain ⟨a, ha, hbig⟩ := exists_three_pow_gt (C * (k * (C * (k + 1)) + 1))
  set n := 2 ^ a - 1
  set m := T^[a] n
  have hm : m = 3 ^ a - 1 := by
    simp only [m, n]; rw [T_iter_mersenne a a le_rfl]; simp
  have hdesc_a : Φ m ≤ Φ n := phi_iter_le hdesc a ha a le_rfl
  -- bound from above: Φ n < C (k n + 1)
  have hup : Φ n < C * (k * n + 1) := lt_of_len_le hk (len_phi_le hk hM n)
  -- bound from below: m < C (k Φ m + 1)
  have hlow : m < C * (k * Φ m + 1) := lt_of_len_le hk (len_le_len_phi hk hM htend m)
  have hn : n < 2 ^ a := by simp only [n]; have := Nat.one_le_two_pow (n := a); omega
  have hn1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  -- combine
  have hC : 1 ≤ C := Nat.one_le_pow _ _ (by omega)
  have key : m < C * (k * (C * (k + 1)) + 1) * 2 ^ a := by
    have e1 : Φ m < C * (k * n + 1) := lt_of_le_of_lt hdesc_a hup
    have e2 : k * n + 1 ≤ (k + 1) * 2 ^ a := by nlinarith
    have e3 : Φ m < C * ((k + 1) * 2 ^ a) :=
      lt_of_lt_of_le e1 (Nat.mul_le_mul_left _ e2)
    have e4 : k * Φ m + 1 ≤ k * (C * ((k + 1) * 2 ^ a)) := by
      have : k * Φ m < k * (C * ((k + 1) * 2 ^ a)) := Nat.mul_lt_mul_of_pos_left e3 (by omega)
      omega
    calc m < C * (k * Φ m + 1) := hlow
      _ ≤ C * (k * (C * ((k + 1) * 2 ^ a))) := Nat.mul_le_mul_left _ e4
      _ = C * (k * (C * (k + 1))) * 2 ^ a := by ring
      _ ≤ C * (k * (C * (k + 1)) + 1) * 2 ^ a := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
  rw [hm] at key
  omega

/-- A strict ranking function satisfies `n ≤ 2^(Φ n + 1)` (since `T n ≥ n/2`). -/
lemma le_two_pow_of_rank {Φ : ℕ → ℕ} (hdesc : ∀ n, 2 < n → Φ (T n) < Φ n) :
    ∀ n, n ≤ 2 ^ (Φ n + 1) := by
  have key : ∀ v, ∀ n, Φ n = v → n ≤ 2 ^ (v + 1) := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro n hv
      by_cases hn : n ≤ 2
      · have : 2 ≤ 2 ^ (v + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (v + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · replace hn := Nat.lt_of_not_le hn
        have hlt : Φ (T n) < v := hv ▸ hdesc n hn
        have hT : T n ≤ 2 ^ (Φ (T n) + 1) := ih _ hlt _ rfl
        have hT' : T n ≤ 2 ^ v :=
          le_trans hT (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hhalf : n ≤ 2 * T n := by
          unfold T; split_ifs <;> omega
        calc n ≤ 2 * T n := hhalf
          _ ≤ 2 * 2 ^ v := Nat.mul_le_mul_left _ hT'
          _ = 2 ^ (v + 1) := by ring
  exact fun n => key _ n rfl

/-- **Corollary 3.5**: there is no `Φ : ℕ → ℕ` whose graph is recognizable in base `k` such that `Φ (T n) < Φ n`
for all `n > 2`. -/
theorem lemmaB {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ}
    {M : DFA (ℕ × ℕ) σ} (hM : GraphRecognizedBy k Φ M) :
    ¬ ∀ n, 2 < n → Φ (T n) < Φ n := by
  intro hdesc
  have hgrow := le_two_pow_of_rank hdesc
  have htend : ∀ B, ∃ N, ∀ n, N ≤ n → B < Φ n := by
    intro B
    refine ⟨2 ^ (B + 1) + 1, fun n hn => ?_⟩
    by_contra hle
    replace hle := Nat.le_of_not_lt hle
    have := hgrow n
    have : 2 ^ (Φ n + 1) ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact lemmaB' hk hM htend (fun n hn => le_of_lt (hdesc n hn))

/-- Corollary 3.5 in a form that hides the automaton. -/
theorem lemmaB_recognizable {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ} (hΦ : KRecognizable k Φ) :
    ¬ ∀ n, 2 < n → Φ (T n) < Φ n := by
  obtain ⟨σ, _, M, hM⟩ := hΦ
  exact lemmaB hk hM

end Collatz.Buchi
