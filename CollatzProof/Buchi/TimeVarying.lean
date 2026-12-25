/-
Lean check of the theorem `z16_tv` (a barrier for descent of automatic relations with an added time component).

Statement (`z16_tv`): for every base `k ≥ 2`, for every relation `≺` on `ℕ²` (`R (τ, y) (t, x)` means `(τ, y) ≺ (t, x)`) that is recognized by a
deterministic finite automaton on the word with least-significant-digit alignment `encQuad` of 4 tracks `(τ, y, t, x)` (the word of pairs of `def:automatic` of the accompanying paper extended to 4 tracks),
is transitive, and is well-founded on `ℕ²`, it is not the case that `(t + 1, T x) ≺ (t, x)` for all `t` and all `x > 2`.
No hypotheses (the standard three axioms).

The proof follows the route of the written proof (the induction on `P_C(t, x)`: `T^i x ≤ C (max(x, t + i) + 1)`):
* `pump4` (the pumping lemma): reduced to the existing `pump_top_val` via the two-track machine `yDFA` that reads only the `y` track.
* `rel_chain4` (the chain lemma), `step_generic` (the split into cases A and B), `long_point`, `fam_bound_of_PC` ((E)).
* Odd bases: `no_long_odd`; even bases that are not powers of 2: `no_long_even` (`family_even_tv`);
  bases `2^e`: `key_tv`, `long_orbit_of_key`, `step_pow2` (`family_bound_tv`).
* `family_even_tv` and `family_bound_tv` are copies of the bodies of the existing `family_even` and `family_bound`, changed in three places:
  the hypothesis (P3′), the family index `τ0 + 2 j + 2` in the window estimate, and the lower limit `b (τ0 + s + K + ρ) + 2 b d h + 1` of the covering.
* `exists_PC`: well-founded induction on `ℕ²`. `z16_tv`: contradiction at the point `(0, 2^a - 1)`.
-/
import CollatzProof.Buchi.AutoWFEven

namespace Collatz.Buchi
namespace TimeVarying

open AutoWF AutoWF2e

/-! ### Encoding of 4 tracks -/

/-- The length of 4 tracks: the maximum of the numbers of base-`k` digits of the 4 numbers. -/
def len4 (k τ y t x : ℕ) : ℕ :=
  max (max (Nat.digits k τ).length (Nat.digits k y).length)
    (max (Nat.digits k t).length (Nat.digits k x).length)

/-- The word of 4 tracks `⟨τ, y, t, x⟩_k`: read from the lowest digit, each track padded with 0 up to `len4` (`padTo` is the one in `LemmaB.lean`). -/
def encQuad (k τ y t x : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  List.zip (padTo (len4 k τ y t x) (Nat.digits k τ))
    (List.zip (padTo (len4 k τ y t x) (Nat.digits k y))
      (List.zip (padTo (len4 k τ y t x) (Nat.digits k t))
        (padTo (len4 k τ y t x) (Nat.digits k x))))

/-- A relation `R` on `ℕ²` (`R (τ, y) (t, x)` means `(τ, y) ≺ (t, x)`) is recognized by `A` in base `k`. -/
def RelRecognized4 {σ : Type*} (k : ℕ) (R : ℕ × ℕ → ℕ × ℕ → Prop)
    (A : DFA (ℕ × ℕ × ℕ × ℕ) σ) : Prop :=
  ∀ τ y t x, encQuad k τ y t x ∈ A.accepts ↔ R (τ, y) (t, x)

/-! ### Decomposition of the upper segment -/

/-- The letter `(0, d, 0, 0)` with only the `y` track. -/
def ylet (d : ℕ) : ℕ × ℕ × ℕ × ℕ := (0, d, 0, 0)

/-- The 4 tracks of the lower `n0` letters. -/
def lowW (k n0 τ : ℕ) (Lo : List ℕ) (t x : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  List.zip (padTo n0 (Nat.digits k τ))
    (List.zip Lo (List.zip (padTo n0 (Nat.digits k t)) (padTo n0 (Nat.digits k x))))

lemma padTo_add (n m : ℕ) (l : List ℕ) (hl : l.length ≤ n) :
    padTo (n + m) l = padTo n l ++ List.replicate m 0 := by
  unfold padTo
  rw [List.append_assoc, List.replicate_append_replicate]
  congr 2; omega

lemma padTo_self (n : ℕ) (l : List ℕ) (hl : l.length = n) : padTo n l = l := by
  unfold padTo; rw [hl, Nat.sub_self]; simp

lemma length_padTo_le (n : ℕ) (l : List ℕ) (hl : l.length ≤ n) : (padTo n l).length = n := by
  rw [length_padTo]; omega

lemma zip_rep_ylet (D : List ℕ) :
    List.zip (List.replicate D.length 0)
      (List.zip D (List.zip (List.replicate D.length 0) (List.replicate D.length 0))) =
      D.map ylet := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons, ih]
    rfl

/-- Decomposition: if the digits of `y` are `Lo ++ D` (`Lo` of length `n0`, the other three tracks of at most `n0` digits), the word of 4 tracks is
the lower `n0` letters followed by the letters `(0, d, 0, 0)` for the digits `d` of `D`. -/
lemma encQuad_split {k : ℕ} (hk : 2 ≤ k) {τ t x n0 : ℕ} {Lo D : List ℕ}
    (hLo : Lo.length = n0) (hLod : ∀ d ∈ Lo, d < k) (hDd : ∀ d ∈ D, d < k) (hD : D ≠ [])
    (hlast : D.getLast hD ≠ 0)
    (hτ : (Nat.digits k τ).length ≤ n0) (ht : (Nat.digits k t).length ≤ n0)
    (hx : (Nat.digits k x).length ≤ n0) :
    encQuad k τ (Nat.ofDigits k (Lo ++ D)) t x = lowW k n0 τ Lo t x ++ D.map ylet := by
  have hdig : Nat.digits k (Nat.ofDigits k (Lo ++ D)) = Lo ++ D := by
    apply Nat.digits_ofDigits k (by omega)
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact hLod d h
      · exact hDd d h
    · intro h
      rw [List.getLast_append_of_ne_nil h hD]
      exact hlast
  have hlen : len4 k τ (Nat.ofDigits k (Lo ++ D)) t x = n0 + D.length := by
    unfold len4
    rw [hdig, List.length_append, hLo]
    omega
  unfold encQuad
  rw [hlen, hdig, padTo_add _ _ _ hτ, padTo_add _ _ _ ht, padTo_add _ _ _ hx,
    padTo_self (n0 + D.length) (Lo ++ D) (by rw [List.length_append, hLo])]
  have h1 := length_padTo_le n0 _ hτ
  have h2 := length_padTo_le n0 _ ht
  have h3 := length_padTo_le n0 _ hx
  rw [List.zip_append (l₁ := padTo n0 (Nat.digits k t)) (by rw [h2, h3]),
    List.zip_append (l₁ := Lo) (by rw [List.length_zip, h2, h3, hLo]; simp),
    List.zip_append (l₁ := padTo n0 (Nat.digits k τ))
      (by rw [List.length_zip, List.length_zip, h1, h2, h3, hLo]; simp)]
  unfold lowW
  rw [zip_rep_ylet]

/-- The two-track machine that reads only the `y` track (initial state `q0`; a letter `(d, e)` is read as `(0, d, 0, 0)`). -/
def yDFA {σ : Type*} (A : DFA (ℕ × ℕ × ℕ × ℕ) σ) (q0 : σ) : DFA (ℕ × ℕ) σ where
  step q p := A.step q (ylet p.1)
  start := q0
  accept := A.accept

lemma yDFA_evalFrom {σ : Type*} (A : DFA (ℕ × ℕ × ℕ × ℕ) σ) (q0 : σ) :
    ∀ (w : List (ℕ × ℕ)) (q : σ),
      (yDFA A q0).evalFrom q w = A.evalFrom q (w.map (fun p => ylet p.1)) := by
  intro w
  induction w with
  | nil => intro q; rfl
  | cons p w ih =>
    intro q
    rw [DFA.evalFrom_cons, List.map_cons, DFA.evalFrom_cons, ih]
    rfl

lemma encPair_zero_map (k m : ℕ) :
    (encPair k m 0).map (fun p => ylet p.1) = (Nat.digits k m).map ylet := by
  have h : (fun p : ℕ × ℕ => ylet p.1) = ylet ∘ Prod.fst := rfl
  rw [h, ← List.map_map, map_fst_encPair]
  simp

lemma yDFA_accepts {σ : Type*} (A : DFA (ℕ × ℕ × ℕ × ℕ) σ) (U : List (ℕ × ℕ × ℕ × ℕ)) (k m : ℕ) :
    encPair k m 0 ∈ (yDFA A (A.evalFrom A.start U)).accepts ↔
      U ++ (Nat.digits k m).map ylet ∈ A.accepts := by
  rw [DFA.mem_accepts, DFA.mem_accepts]
  unfold DFA.eval
  rw [yDFA_evalFrom, encPair_zero_map, DFA.evalFrom_of_append]
  rfl

/-! ### Pumping at the top (4 tracks; the pumping lemma) -/

/-- **Pumping lemma**: a word in which only the `y` track is long (at least `|σ| + 1` digits longer than the other three) is pumped at a
loop within the last `|σ| + 1` letters. Reduced to `pump_top_val` (2 tracks) by the machine `yDFA` that reads only the `y` track. -/
lemma pump4 {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (A : DFA (ℕ × ℕ × ℕ × ℕ) σ)
    {τ y t x : ℕ} (hacc : encQuad k τ y t x ∈ A.accepts)
    (hτ : (Nat.digits k τ).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length)
    (ht : (Nat.digits k t).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length)
    (hx : (Nat.digits k x).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length) :
    ∃ f : ℕ → ℕ, ∃ l p P Bv Cv : ℕ, 1 ≤ p ∧ p ≤ Fintype.card σ ∧
      (Nat.digits k y).length ≤ l + Fintype.card σ + 1 ∧ 0 < Cv ∧
      (∀ s, encQuad k τ (f s) t x ∈ A.accepts) ∧ f 1 = y ∧
      (∀ s, (k ^ p - 1) * f s + k ^ l * Bv =
        (k ^ p - 1) * P + k ^ (l + p * s) * (Bv + (k ^ p - 1) * Cv)) ∧
      (∀ s, k ^ (l + p * s) ≤ f s) := by
  set c := Fintype.card σ with hc
  set ly := (Nat.digits k y).length with hly
  set n0 := ly - (c + 1) with hn0
  set Lo := (Nat.digits k y).take n0 with hLo
  set Dt := (Nat.digits k y).drop n0 with hDt
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0] at hly; simp at hly; omega
  have hLolen : Lo.length = n0 := by rw [hLo, List.length_take]; omega
  have hDtlen : Dt.length = c + 1 := by rw [hDt, List.length_drop]; omega
  have hDtne : Dt ≠ [] := by intro h; rw [h] at hDtlen; simp at hDtlen
  have hdlt : ∀ d ∈ Nat.digits k y, d < k := fun d hd => Nat.digits_lt_base (by omega) hd
  have hLod : ∀ d ∈ Lo, d < k := fun d hd => hdlt d (List.mem_of_mem_take hd)
  have hDtd : ∀ d ∈ Dt, d < k := fun d hd => hdlt d (List.mem_of_mem_drop hd)
  have hDtlast : Dt.getLast hDtne ≠ 0 := by
    rw [show Dt.getLast hDtne = (Nat.digits k y).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hy0)
      from List.getLast_drop hDtne]
    exact Nat.getLast_digit_ne_zero k hy0
  have hyeq : Nat.ofDigits k (Lo ++ Dt) = y := by
    rw [hLo, hDt, List.take_append_drop, Nat.ofDigits_digits]
  set X' := Nat.ofDigits k Dt with hX'
  have hdX' : Nat.digits k X' = Dt :=
    Nat.digits_ofDigits k (by omega) Dt hDtd (fun h => hDtlast)
  have hτ0 : (Nat.digits k τ).length ≤ n0 := by omega
  have ht0 : (Nat.digits k t).length ≤ n0 := by omega
  have hx0 : (Nat.digits k x).length ≤ n0 := by omega
  set U := lowW k n0 τ Lo t x with hU
  have hsplit : ∀ D : List ℕ, (∀ d ∈ D, d < k) → (hD : D ≠ []) → D.getLast hD ≠ 0 →
      encQuad k τ (Nat.ofDigits k (Lo ++ D)) t x = U ++ D.map ylet :=
    fun D hDd hD hl => encQuad_split hk hLolen hLod hDd hD hl hτ0 ht0 hx0
  set M' := yDFA A (A.evalFrom A.start U) with hM'
  have hacc' : encPair k X' 0 ∈ M'.accepts := by
    rw [hM', yDFA_accepts, hdX', ← hsplit Dt hDtd hDtne hDtlast, hyeq]
    exact hacc
  have hlen' : (Nat.digits k 0).length + c + 1 ≤ (Nat.digits k X').length := by
    rw [hdX', hDtlen]; simp
  obtain ⟨f', l, p, P, Bv, Cv, hp1, hpc, -, hCv, hacc'', hf1, hval, hlow⟩ :=
    pump_top_val hk M' hacc' hlen'
  have hf'0 : ∀ s, f' s ≠ 0 := by
    intro s h0
    have := hlow s
    rw [h0] at this
    have : 1 ≤ k ^ (l + p * s) := Nat.one_le_pow _ _ (by omega)
    omega
  set f : ℕ → ℕ := fun s => Nat.ofDigits k (Lo ++ Nat.digits k (f' s)) with hf
  have hfval : ∀ s, f s = Nat.ofDigits k Lo + k ^ n0 * f' s := by
    intro s
    simp only [hf]
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, hLolen]
  refine ⟨f, n0 + l, p, Nat.ofDigits k Lo + k ^ n0 * P, Bv, Cv, hp1, hpc, ?_, hCv, ?_, ?_, ?_, ?_⟩
  · omega
  · intro s
    have hne : Nat.digits k (f' s) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (hf'0 s)
    show encQuad k τ (Nat.ofDigits k (Lo ++ Nat.digits k (f' s))) t x ∈ A.accepts
    rw [hsplit (Nat.digits k (f' s)) (fun d hd => Nat.digits_lt_base (by omega) hd) hne
      (Nat.getLast_digit_ne_zero k (hf'0 s))]
    have := hacc'' s
    rw [hM', yDFA_accepts] at this
    exact this
  · show Nat.ofDigits k (Lo ++ Nat.digits k (f' 1)) = y
    rw [hf1, hdX', hyeq]
  · intro s
    rw [hfval s]
    have h := hval s
    calc (k ^ p - 1) * (Nat.ofDigits k Lo + k ^ n0 * f' s) + k ^ (n0 + l) * Bv
        = (k ^ p - 1) * Nat.ofDigits k Lo + k ^ n0 * ((k ^ p - 1) * f' s + k ^ l * Bv) := by
          rw [pow_add]; ring
      _ = (k ^ p - 1) * Nat.ofDigits k Lo +
          k ^ n0 * ((k ^ p - 1) * P + k ^ (l + p * s) * (Bv + (k ^ p - 1) * Cv)) := by rw [h]
      _ = (k ^ p - 1) * (Nat.ofDigits k Lo + k ^ n0 * P) +
          k ^ (n0 + l + p * s) * (Bv + (k ^ p - 1) * Cv) := by
          rw [show n0 + l + p * s = n0 + (l + p * s) by ring, pow_add]; ring
  · intro s
    rw [hfval s, show n0 + l + p * s = n0 + (l + p * s) by ring, pow_add]
    have := Nat.mul_le_mul_left (k ^ n0) (hlow s)
    omega

/-- The difference along the pumping family: `f (s + 1) = f s + β k^(p s)`, `β = k^l (B + (k^p - 1) C) > 0`. -/
lemma pump_rec {k p l P Bv Cv : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hCv : 0 < Cv) {f : ℕ → ℕ}
    (hval : ∀ s, (k ^ p - 1) * f s + k ^ l * Bv =
        (k ^ p - 1) * P + k ^ (l + p * s) * (Bv + (k ^ p - 1) * Cv)) :
    ∃ β, 0 < β ∧ ∀ s, f (s + 1) = f s + β * k ^ (p * s) := by
  have hkp : 2 ≤ k ^ p := le_trans hk (by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ p := Nat.pow_le_pow_right (by omega) hp)
  refine ⟨k ^ l * (Bv + (k ^ p - 1) * Cv), ?_, fun s => ?_⟩
  · have : 0 < (k ^ p - 1) * Cv := Nat.mul_pos (by omega) hCv
    positivity
  · have h1 := hval s
    have h2 := hval (s + 1)
    have hb : 1 ≤ k ^ p - 1 := by omega
    have e1 : k ^ (l + p * (s + 1)) = k ^ (l + p * s) * (k ^ p - 1) + k ^ (l + p * s) := by
      rw [show l + p * (s + 1) = (l + p * s) + p by ring, pow_add]
      have : k ^ p = (k ^ p - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    have h3 : (k ^ p - 1) * f (s + 1) = (k ^ p - 1) * (f s + k ^ l * (Bv + (k ^ p - 1) * Cv) * k ^ (p * s)) := by
      have e2 : k ^ l * (Bv + (k ^ p - 1) * Cv) * k ^ (p * s) = k ^ (l + p * s) * (Bv + (k ^ p - 1) * Cv) := by
        rw [pow_add]; ring
      rw [e2, mul_add]
      rw [e1] at h2
      nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h3

/-! ### Chain (the chain lemma) -/

/-- **Chain lemma**: if `T^m z > 2` (`m < J`), then `(τ + j, T^j z) ≺ (τ, z)` for `1 ≤ j ≤ J`. -/
lemma rel_chain4 {R : ℕ × ℕ → ℕ × ℕ → Prop} (htrans : ∀ a b c, R a b → R b c → R a c)
    (hdesc : ∀ t x, 2 < x → R (t + 1, T x) (t, x)) (τ z J : ℕ) (hJ : ∀ m, m < J → 2 < T^[m] z) :
    ∀ j, 1 ≤ j → j ≤ J → R (τ + j, T^[j] z) (τ, z) := by
  intro j hj1 hjJ
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simpa using hdesc τ z (by simpa using hJ 0 (by omega))
    · have h1 := ih hpos (by omega)
      have h2 := hdesc (τ + j) (T^[j] z) (hJ j (by omega))
      rw [← Function.iterate_succ_apply' T j z] at h2
      exact htrans _ _ _ (by rw [show τ + (j + 1) = τ + j + 1 by ring]; exact h2) h1


/-! ### The time-relative bound on excursions `P_C`, and the common part of the induction step (the split into cases A and B of the written proof) -/

/-- `P_C(t, x)`: `T^i x ≤ C (max(x, t + i) + 1)` for every `i`. -/
def PC (C t x : ℕ) : Prop := ∀ i, T^[i] x ≤ C * (max x (t + i) + 1)

/-- The common part of the induction step: given a bound at the first long time `j0`, `P_C(t, x)` holds. If there is no long time,
`T^i x < k^(N+2) (W_i + 1)` by `lem:len-val`. -/
lemma step_generic {k N C t x : ℕ} (hk : 2 ≤ k) (hC : k ^ (N + 2) ≤ C)
    (hlong : ∀ j0, 1 ≤ j0 → (∀ j, j < j0 → 2 < T^[j] x) →
      (∀ j, j < j0 → (Nat.digits k (T^[j] x)).length <
        (Nat.digits k (max x (t + j))).length + N + 2) →
      (Nat.digits k (max x (t + j0))).length + N + 2 ≤ (Nat.digits k (T^[j0] x)).length →
      ∀ i, j0 ≤ i → T^[i] x ≤ C * (max x (t + i) + 1)) :
    PC C t x := by
  classical
  intro i
  by_cases hex : ∃ j, j ≤ i ∧
      (Nat.digits k (max x (t + j))).length + N + 2 ≤ (Nat.digits k (T^[j] x)).length
  · obtain ⟨hj0i, hj0long⟩ := Nat.find_spec hex
    obtain ⟨j0, hj0⟩ : ∃ j0, Nat.find hex = j0 := ⟨_, rfl⟩
    rw [hj0] at hj0i hj0long
    have hmin : ∀ j, j < j0 → (Nat.digits k (T^[j] x)).length <
        (Nat.digits k (max x (t + j))).length + N + 2 := by
      intro j hj
      have := Nat.find_min hex (hj0 ▸ hj)
      push Not at this
      exact this (by omega)
    have hj0pos : 1 ≤ j0 := by
      by_contra h
      have h0 : j0 = 0 := by omega
      rw [h0, Function.iterate_zero_apply] at hj0long
      have := Nat.le_length_digits_le k x (max x (t + 0)) (le_max_left _ _)
      omega
    have hW1 : 1 ≤ (Nat.digits k (max x (t + j0))).length := by
      have : max x (t + j0) ≠ 0 := by omega
      exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr this)
    have hlong3 : 3 ≤ (Nat.digits k (T^[j0] x)).length := by omega
    have hgt : ∀ j, j < j0 → 2 < T^[j] x := by
      intro j hj
      by_contra hle
      push Not at hle
      have hsm := iter_small (T^[j] x) hle (j0 - j)
      rw [← Function.iterate_add_apply, show j0 - j + j = j0 by omega] at hsm
      have hne : T^[j0] x ≠ 0 := by
        intro h0; rw [h0] at hlong3; simp at hlong3
      have h1 := Nat.base_pow_length_digits_le k (T^[j0] x) (by omega) hne
      have h2 : k ^ 3 ≤ k ^ (Nat.digits k (T^[j0] x)).length :=
        Nat.pow_le_pow_right (by omega) hlong3
      have h3 : k ^ 3 = k * (k * k) := by ring
      have h4 : 4 ≤ k * k := by nlinarith
      have h5 : k * (k * k) ≤ k * T^[j0] x := by omega
      have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
      omega
    exact hlong j0 hj0pos hgt hmin hj0long i hj0i
  · push Not at hex
    have h1 := hex i le_rfl
    have h2 := lt_of_len_le hk (show (Nat.digits k (T^[i] x)).length ≤
      (Nat.digits k (max x (t + i))).length + (N + 1) by omega)
    have h3 : k ^ (N + 1) * (k * max x (t + i) + 1) ≤ k ^ (N + 2) * (max x (t + i) + 1) := by
      have : k * max x (t + i) + 1 ≤ k * (max x (t + i) + 1) := by nlinarith
      calc k ^ (N + 1) * (k * max x (t + i) + 1) ≤ k ^ (N + 1) * (k * (max x (t + i) + 1)) :=
            Nat.mul_le_mul_left _ this
        _ = k ^ (N + 2) * (max x (t + i) + 1) := by ring
    have h4 : k ^ (N + 2) * (max x (t + i) + 1) ≤ C * (max x (t + i) + 1) :=
      Nat.mul_le_mul_right _ hC
    omega

/-- The point `(t + j0, T^j0 x)` at the first long time lies below `(t, x)` and satisfies the length condition for pumping. -/
lemma long_point {R : ℕ × ℕ → ℕ × ℕ → Prop} (htrans : ∀ a b c, R a b → R b c → R a c)
    (hdesc : ∀ t x, 2 < x → R (t + 1, T x) (t, x)) {k N t x j0 : ℕ} (hj0 : 1 ≤ j0)
    (hgt : ∀ j, j < j0 → 2 < T^[j] x)
    (hlong : (Nat.digits k (max x (t + j0))).length + N + 2 ≤ (Nat.digits k (T^[j0] x)).length) :
    R (t + j0, T^[j0] x) (t, x) ∧
      (Nat.digits k (t + j0)).length + N + 1 ≤ (Nat.digits k (T^[j0] x)).length ∧
      (Nat.digits k t).length + N + 1 ≤ (Nat.digits k (T^[j0] x)).length ∧
      (Nat.digits k x).length + N + 1 ≤ (Nat.digits k (T^[j0] x)).length := by
  have h1 := Nat.le_length_digits_le k (t + j0) (max x (t + j0)) (le_max_right _ _)
  have h2 := Nat.le_length_digits_le k t (max x (t + j0)) (le_trans (by omega) (le_max_right _ _))
  have h3 := Nat.le_length_digits_le k x (max x (t + j0)) (le_max_left _ _)
  refine ⟨rel_chain4 htrans hdesc t x j0 hgt j0 hj0 le_rfl, by omega, by omega, by omega⟩

/-- From `P_C` of the lower point, a bound on the excursions of the points of the family (the form of (P3′)). -/
lemma fam_bound_of_PC {R : ℕ × ℕ → ℕ × ℕ → Prop} (htrans : ∀ a b c, R a b → R b c → R a c)
    (hdesc : ∀ t x, 2 < x → R (t + 1, T x) (t, x)) {C t x τ : ℕ}
    (ih : ∀ τ' z, R (τ', z) (t, x) → PC C τ' z) {z : ℕ} (hz : R (τ, z) (t, x)) (J : ℕ)
    (hJ : ∀ m, m < J → 2 < T^[m] z) :
    ∀ i, T^[i] (T^[J] z) ≤ C * (max (T^[J] z) (τ + J + i) + 1) := by
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · subst h0
    intro i
    have := ih τ z hz i
    simpa using this
  · have hrel := htrans _ _ _ (rel_chain4 htrans hdesc τ z J hJ J hpos le_rfl) hz
    exact ih _ _ hrel

/-! ### Odd bases (the case of odd bases in the induction of the written proof) -/

/-- For odd bases, long times do not occur (independently of `C`). The second half of the proof of `autoWF_odd` is carried out with `P_C`. -/
lemma no_long_odd {σ : Type*} [Fintype σ] {k : ℕ} (hk3 : 3 ≤ k) (hodd : k % 2 = 1)
    {R : ℕ × ℕ → ℕ × ℕ → Prop} {A : DFA (ℕ × ℕ × ℕ × ℕ) σ} (hA : RelRecognized4 k R A)
    {C t x : ℕ} (ih : ∀ τ' z, R (τ', z) (t, x) → PC C τ' z) {τ y : ℕ} (hy : R (τ, y) (t, x))
    (hτ : (Nat.digits k τ).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length)
    (ht : (Nat.digits k t).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length)
    (hx : (Nat.digits k x).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length) : False := by
  have hk : 2 ≤ k := by omega
  obtain ⟨f, l, p, P, Bv, Cv, hp, -, -, hCv, hacc, -, hval, -⟩ :=
    pump4 hk A ((hA τ y t x).mpr hy) hτ ht hx
  obtain ⟨β, hβ, hrec⟩ := pump_rec hk hp hCv hval
  have hfR : ∀ s, R (τ, f s) (t, x) := fun s => (hA τ (f s) t x).mp (hacc s)
  set u := k ^ (2 * p) with hu
  set γ := β * (1 + k ^ p) with hγ
  have hz : ∀ s, f (2 * s) = f 0 + γ * gs u s := by
    intro s
    induction s with
    | zero => simp [gs]
    | succ s ih =>
      have h2 : 2 * (s + 1) = (2 * s + 1) + 1 := by ring
      rw [h2, hrec, hrec, ih, gs]
      have e1 : k ^ (p * (2 * s)) = u ^ s := by rw [hu, ← pow_mul]; congr 1; ring
      have e2 : k ^ (p * (2 * s + 1)) = k ^ p * u ^ s := by
        rw [hu, ← pow_mul, ← pow_add]; congr 1; ring
      rw [e1, e2, hγ]; ring
  have hu4 : u % 4 = 1 := by
    have hkp : k ^ p % 2 = 1 := by rw [Nat.pow_mod, hodd]; simp
    obtain ⟨j, hj⟩ : ∃ j, k ^ p = 2 * j + 1 := ⟨k ^ p / 2, by omega⟩
    have : u = 4 * (j * j + j) + 1 := by rw [hu, pow_mul', hj]; ring
    omega
  have hu1 : 1 ≤ u := by omega
  have hγ0 : γ ≠ 0 := by
    rw [hγ]; exact Nat.mul_ne_zero (by omega) (by positivity)
  obtain ⟨ρ, γ', hγ'odd, hγeq⟩ := Nat.exists_eq_two_pow_mul_odd hγ0
  have hγ'1 : γ' % 2 = 1 := Nat.odd_iff.mp hγ'odd
  obtain ⟨e, he⟩ := T_iter_add ρ (f 0)
  obtain ⟨K, hK2, hKbig⟩ := exists_three_pow_gt (C * 2 ^ ρ)
  have ha : (3 ^ e * γ') % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hγ'1]; simp
  -- put the time τ into the lower limit of the covering (`S_0 = τ + κ + ρ`)
  obtain ⟨s, hs, q, hq⟩ :=
    cover u hu4 (3 ^ e * γ') (T^[ρ] (f 0) + 1) ha K (τ + (K + ρ))
  set z := f (2 * s) with hzdef
  have hzval : z = f 0 + 2 ^ ρ * (γ' * gs u s) := by
    rw [hzdef, hz, hγeq]; ring
  have hTρ : T^[ρ] z = T^[ρ] (f 0) + 3 ^ e * (γ' * gs u s) := by
    rw [hzval, he]
  have hm : T^[ρ] z + 1 = 2 ^ K * q := by
    rw [hTρ, ← hq]; ring
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0] at hm; simp at hm
    · exact h0
  have hTρ' : T^[ρ] z = 2 ^ K * q - 1 := by omega
  have hTK : T^[K + ρ] z = 3 ^ K * q - 1 := by
    rw [Function.iterate_add_apply, hTρ', T_iter_mersenne_mul K q hq1 K le_rfl]
    simp
  have hzs : s ≤ z := by
    have h1 := le_gs u hu1 s
    have h2 : gs u s ≤ γ * gs u s := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hγ0)
    rw [hzdef, hz]; omega
  -- `P_C(τ, z)` at `i = κ + ρ`. Since `z ≥ τ + κ + ρ`, the maximum is `z`
  have hbd := ih τ z (hfR _) (K + ρ)
  rw [max_eq_left (by omega), hTK] at hbd
  have hzle := le_two_pow_T_iter ρ z
  have hz1 : z + 1 ≤ 2 ^ ρ * (2 ^ K * q) := by
    have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
    calc z + 1 ≤ 2 ^ ρ * T^[ρ] z + 2 ^ ρ := by omega
      _ = 2 ^ ρ * (T^[ρ] z + 1) := by ring
      _ = 2 ^ ρ * (2 ^ K * q) := by rw [hm]
  have hb1 : C * (z + 1) ≤ C * 2 ^ ρ * 2 ^ K * q := by
    calc C * (z + 1) ≤ C * (2 ^ ρ * (2 ^ K * q)) := Nat.mul_le_mul_left _ hz1
      _ = C * 2 ^ ρ * 2 ^ K * q := by ring
  have hb2 : C * 2 ^ ρ * 2 ^ K * q < (3 ^ K - 1) * q :=
    Nat.mul_lt_mul_of_pos_right hKbig (by omega)
  have hb3 : (3 ^ K - 1) * q = 3 ^ K * q - q := by rw [Nat.sub_mul, one_mul]
  omega


/-! ### Time-dependent versions of the family lemmas (`family_bound_tv`, `family_even_tv`)

Copies of the bodies of `family_even` (`AutoWFEven.lean`) and `family_bound` (`AutoWF2e.lean`). Three places are changed:
the hypothesis (P3) is replaced by (P3′) (the bound on excursions is `C (max(z, τ0 + J + i) + 1)`), the family index in the window estimate (Step 2) is changed from
`j + 2` to `τ0 + 2 j + 2`, and the lower limit of the covering (Steps 4 and 5) is changed from `0` to `b (τ0 + s + K + ρ) + 2 b d h + 1`. -/

/-- If `u ≥ 3`, then `r² ≤ 1 + u + ⋯ + u^(r-1)`. -/
lemma three_pow_ge (r : ℕ) : 2 * r + 1 ≤ 3 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ]; omega

lemma gs_sq (u : ℕ) (hu : 3 ≤ u) : ∀ r, r * r ≤ gs u r := by
  intro r
  induction r with
  | zero => simp [gs]
  | succ r ih =>
    rw [gs]
    have h1 : 3 ^ r ≤ u ^ r := Nat.pow_le_pow_left hu r
    have h2 := three_pow_ge r
    nlinarith

theorem family_even_tv (C b : ℕ) (hbodd : b % 2 = 1) (a : ℤ) (β₀ w : ℕ) (hβ : 0 < β₀)
    (hw3 : 3 ≤ w) (hwodd : w % 2 = 1)
    (h : ℕ) (hh : 1 ≤ h) (f : ℕ → ℕ)
    (hfam : ∀ t, (b : ℤ) * (f t : ℤ) = a + 2 ^ (h * t) * ((β₀ : ℤ) * (w : ℤ) ^ t))
    (hlow : ∀ t, 2 ^ (h * t) ≤ f t)
    (τ0 : ℕ) (hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ C * (max (T^[J] (f t)) (τ0 + J + i) + 1)) : False := by
  have hbz : (b : ℤ) % 2 = 1 := by omega
  have hbpos : (0 : ℤ) < b := by omega
  -- lower bound on the orbit
  have horb : ∀ t m, m ≤ h * t → 2 ^ (h * t - m) ≤ T^[m] (f t) := by
    intro t m hm
    have h1 := le_two_pow_T_iter m (f t)
    have h2 := hlow t
    have h3 : 2 ^ (h * t) = 2 ^ m * 2 ^ (h * t - m) := by
      rw [← pow_add]; congr 1; omega
    rw [h3] at h2
    exact Nat.le_of_mul_le_mul_left (le_trans h2 h1) (by positivity)
  -- agreement of parities
  have hqa : ∀ t m, m ≤ h * t → Drift2.q (f t : ℤ) 1 m = Drift2.q a b m := by
    intro t m hm
    rw [← Drift2.q_mul (b : ℤ) hbz (f t) m, hfam t]
    exact Drift2.q_agree (b : ℤ) hbz a ((β₀ : ℤ) * (w : ℤ) ^ t) (h * t) m hm
  -- the climb is bounded on every window
  have hdrift : ∀ i j, i ≤ j → 3 ^ (Drift2.q a b j - Drift2.q a b i) ≤ (2 * C) * 2 ^ (j - i) := by
    intro i j hij
    have hEt : τ0 + 2 * j + 2 ≤ h * (τ0 + 2 * j + 2) := by nlinarith
    have hgt : ∀ m < i, 2 < T^[m] (f (τ0 + 2 * j + 2)) := by
      intro m hm
      have h1 := horb (τ0 + 2 * j + 2) m (by omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (h * (τ0 + 2 * j + 2) - m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hz4 : 4 ≤ T^[i] (f (τ0 + 2 * j + 2)) := by
      have h1 := horb (τ0 + 2 * j + 2) i (by omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (h * (τ0 + 2 * j + 2) - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hzbig : τ0 + i + (j - i) ≤ T^[i] (f (τ0 + 2 * j + 2)) := by
      have h1 := horb (τ0 + 2 * j + 2) i (by omega)
      have h4 : 2 ^ (τ0 + j + 2) ≤ 2 ^ (h * (τ0 + 2 * j + 2) - i) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h5 : τ0 + j + 2 < 2 ^ (τ0 + j + 2) := Nat.lt_two_pow_self
      omega
    have hbd := hB (τ0 + 2 * j + 2) i hgt (j - i)
    rw [max_eq_left hzbig] at hbd
    have hqz : Drift2.q ((T^[i] (f (τ0 + 2 * j + 2)) : ℕ) : ℤ) 1 (j - i) = Drift2.q a b j - Drift2.q a b i := by
      have h1 := Drift2.q_add (f (τ0 + 2 * j + 2) : ℤ) 1 i (j - i)
      rw [Drift2.num_nat, show i + (j - i) = j by omega, hqa (τ0 + 2 * j + 2) j (by omega),
        hqa (τ0 + 2 * j + 2) i (by omega)] at h1
      omega
    obtain ⟨z, hz⟩ : ∃ z, T^[i] (f (τ0 + 2 * j + 2)) = z := ⟨_, rfl⟩
    rw [hz] at hqz hbd hz4
    have hid := Drift2.identity (z : ℤ) 1 (by norm_num) (j - i)
    rw [Drift2.num_nat, hqz] at hid
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Drift2.q a b j - Drift2.q a b i = Δ := ⟨_, rfl⟩
    rw [hΔ] at hid ⊢
    have hge : 3 ^ Δ * z ≤ 2 ^ (j - i) * T^[j - i] z := by
      have h0 : (0:ℤ) ≤ 1 * (Drift2.S (z:ℤ) 1 (j - i) : ℤ) := by positivity
      have : ((3 ^ Δ * z : ℕ) : ℤ) ≤ ((2 ^ (j - i) * T^[j - i] z : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have h1 : 3 ^ Δ * z ≤ 2 ^ (j - i) * (C * (z + 1)) := le_trans hge (Nat.mul_le_mul_left _ hbd)
    have h2 : 2 ^ (j - i) * (C * (z + 1)) ≤ (2 * C) * 2 ^ (j - i) * z := by
      calc 2 ^ (j - i) * (C * (z + 1)) ≤ 2 ^ (j - i) * (C * (2 * z)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = (2 * C) * 2 ^ (j - i) * z := by ring
    exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) (by omega)
  -- eventually periodic
  obtain ⟨s, t', hst, heq⟩ : ∃ s t', s < t' ∧ Drift2.num a b s = Drift2.num a b t' := by
    by_contra hcon
    exact Drift2.no_bounded_upward_drift a b hbz hbpos (2 * C) (fun i t hit => hdrift i t hit)
      (fun s t hst heq => hcon ⟨s, t, hst, heq⟩)
  obtain ⟨d, rfl⟩ : ∃ d, t' = s + d := ⟨t' - s, by omega⟩
  have hd : 1 ≤ d := by omega
  obtain ⟨γ, hγ⟩ : ∃ γ, Drift2.num a b s = γ := ⟨_, rfl⟩
  have hγd : Drift2.num γ b d = γ := by rw [← hγ, ← Drift2.num_add]; exact heq.symm
  obtain ⟨δ, hδ⟩ : ∃ δ, Drift2.q γ b d = δ := ⟨_, rfl⟩
  have hper : ∀ m, Drift2.num a b (s + d * m) = γ ∧
      Drift2.q a b (s + d * m) = Drift2.q a b s + m * δ := by
    intro m
    induction m with
    | zero => simpa using hγ
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [show s + d * (m + 1) = (s + d * m) + d by ring, Drift2.num_add, ih1, hγd,
        Drift2.q_add, ih2, ih1, hδ]
      exact ⟨rfl, by ring⟩
  -- the family of updates (even if the period has no odd steps, the ratio is at least 3 since w ≥ 3)
  have hhs : s + 1 ≤ h * (s + 1) := by nlinarith
  obtain ⟨L0, hL0⟩ : ∃ L0, h * (s + 1) - s = L0 := ⟨_, rfl⟩
  have hL01 : 1 ≤ L0 := by omega
  have hEJ : ∀ r, h * (s + 1 + d * r) = (s + d * (h * r)) + L0 := by
    intro r
    have : h * (s + 1 + d * r) = h * (s + 1) + d * (h * r) := by ring
    omega
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ → ℕ, ∀ r, z r = T^[s + d * (h * r)] (f (s + 1 + d * r)) :=
    ⟨_, fun r => rfl⟩
  have hzB : ∀ r i, τ0 + (s + d * (h * r)) + i ≤ z r → T^[i] (z r) ≤ C * (z r + 1) := by
    intro r i hbig
    have hgt : ∀ m < s + d * (h * r), 2 < T^[m] (f (s + 1 + d * r)) := by
      intro m hm
      have h1 := horb (s + 1 + d * r) m (by rw [hEJ]; omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (h * (s + 1 + d * r) - m) :=
        Nat.pow_le_pow_right (by norm_num) (by rw [hEJ]; omega)
      omega
    have hb := hB (s + 1 + d * r) (s + d * (h * r)) hgt i
    rw [← hzdef r, max_eq_left hbig] at hb
    exact hb
  obtain ⟨u, hu⟩ : ∃ u, 3 ^ (h * δ) * w ^ d = u := ⟨_, rfl⟩
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁, 3 ^ Drift2.q a b s * 2 ^ L0 * β₀ * w ^ (s + 1) = β₁ := ⟨_, rfl⟩
  have hzval : ∀ r, (b : ℤ) * (z r : ℤ) = γ + (β₁ : ℤ) * (u : ℤ) ^ r := by
    intro r
    have h1 := Drift2.num_mul (b : ℤ) hbz (f (s + 1 + d * r)) (s + d * (h * r))
    rw [hfam, hEJ r, pow_add, mul_assoc, Drift2.shadow (b : ℤ) hbz] at h1
    obtain ⟨hp1, hp2⟩ := hper (h * r)
    rw [hp1, hp2] at h1
    rw [hzdef, ← h1, ← hβ₁, ← hu]
    push_cast
    ring
  have hu3 : 3 ≤ u := by
    rw [← hu]
    have h1 : 1 ≤ 3 ^ (h * δ) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : w ≤ w ^ d := Nat.le_self_pow (by omega) w
    nlinarith
  have huodd : u % 2 = 1 := by
    rw [← hu, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod w, hwodd]; norm_num
  obtain ⟨v1, hv1⟩ : ∃ v1, u ^ 2 = v1 + 1 :=
    ⟨u ^ 2 - 1, by have : 1 ≤ u ^ 2 := Nat.one_le_pow _ _ (by omega); omega⟩
  have hv4 : (v1 + 1) % 4 = 1 := by
    obtain ⟨j, hj⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
    have : (2 * j + 1) ^ 2 = 4 * (j * j + j) + 1 := by ring
    rw [← hv1, hj, this]; omega
  have hv1pos : 8 ≤ v1 := by nlinarith
  have hzeven : ∀ r', b * z (2 * r') = b * z 0 + (β₁ * v1) * gs (v1 + 1) r' := by
    intro r'
    have h1 := hzval (2 * r')
    have h0 := hzval 0
    have hg := pow_eq_one_add_gs v1 r'
    have hv1z : ((u : ℤ) ^ 2) = (v1 : ℤ) + 1 := by exact_mod_cast hv1
    have hgz : ((v1 : ℤ) + 1) ^ r' = 1 + (v1 : ℤ) * (gs (v1 + 1) r' : ℤ) := by exact_mod_cast hg
    have : ((b * z (2 * r') : ℕ) : ℤ) = ((b * z 0 + (β₁ * v1) * gs (v1 + 1) r' : ℕ) : ℤ) := by
      push_cast
      rw [h1, h0, pow_mul, hv1z, hgz]
      ring
    exact_mod_cast this
  have hβ₁pos : 0 < β₁ := by
    rw [← hβ₁]
    have : 0 < w := by omega
    positivity
  have hW0 : β₁ * v1 ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨ρ, W', hW'odd, hWeq⟩ := Nat.exists_eq_two_pow_mul_odd hW0
  have hW'1 : W' % 2 = 1 := Nat.odd_iff.mp hW'odd
  obtain ⟨e', he'⟩ := T_iter_add ρ (z 0)
  obtain ⟨K, -, hKbig⟩ := exists_three_pow_gt (C * 2 ^ ρ)
  have ha : (3 ^ e' * W') % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hW'1]; simp
  obtain ⟨r', hr', Q', hQ'⟩ := cover (v1 + 1) hv4 (3 ^ e' * W') (b * (T^[ρ] (z 0) + 1)) ha K
    (b * (τ0 + s + K + ρ) + 2 * b * d * h + 1)
  have hev := hzeven r'
  rw [hWeq] at hev
  have hGsq : r' * r' ≤ gs (v1 + 1) r' := gs_sq (v1 + 1) (by omega) r'
  obtain ⟨G, hG⟩ : ∃ G, gs (v1 + 1) r' = G := ⟨_, rfl⟩
  rw [hG] at hev hQ' hGsq
  have hbigz : τ0 + (s + d * (h * (2 * r'))) + (K + ρ) ≤ z (2 * r') := by
    have hr1 : 1 ≤ r' := by omega
    have hW1 : 1 ≤ 2 ^ ρ * W' := Nat.mul_pos (Nat.two_pow_pos ρ) (by omega)
    have e3 : b * (τ0 + s + K + ρ) + 2 * b * d * h * r' ≤
        (b * (τ0 + s + K + ρ) + 2 * b * d * h + 1) * r' := by
      have h1 := Nat.le_mul_of_pos_right (b * (τ0 + s + K + ρ)) hr1
      have h2 : (b * (τ0 + s + K + ρ) + 2 * b * d * h + 1) * r' =
          b * (τ0 + s + K + ρ) * r' + 2 * b * d * h * r' + r' := by ring
      omega
    have e5 : b * (τ0 + (s + d * (h * (2 * r'))) + (K + ρ)) ≤ b * z (2 * r') := by
      calc b * (τ0 + (s + d * (h * (2 * r'))) + (K + ρ))
          = b * (τ0 + s + K + ρ) + 2 * b * d * h * r' := by ring
        _ ≤ (b * (τ0 + s + K + ρ) + 2 * b * d * h + 1) * r' := e3
        _ ≤ r' * r' := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hr'
        _ ≤ G := hGsq
        _ ≤ 2 ^ ρ * W' * G := Nat.le_mul_of_pos_left _ hW1
        _ ≤ b * z (2 * r') := by rw [hev]; omega
    exact Nat.le_of_mul_le_mul_left e5 (by omega)
  have hzzB := hzB (2 * r') (K + ρ) hbigz
  obtain ⟨zz, hzz⟩ : ∃ zz, z (2 * r') = zz := ⟨_, rfl⟩
  rw [hzz] at hev hzzB
  have hge : z 0 ≤ zz := by
    by_contra hlt
    push Not at hlt
    have : b * zz < b * z 0 := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    omega
  have hcop2 : ∀ n, Nat.Coprime (2 ^ n) b := fun n =>
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  have hsub : b * (zz - z 0) = 2 ^ ρ * (W' * G) := by
    have h1 : b * (zz - z 0) + b * z 0 = b * zz := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hge]
    rw [show 2 ^ ρ * (W' * G) = 2 ^ ρ * W' * G by ring]
    omega
  obtain ⟨M, hM⟩ : 2 ^ ρ ∣ zz - z 0 :=
    (hcop2 ρ).dvd_of_dvd_mul_left ⟨W' * G, hsub⟩
  have hzzeq : zz = z 0 + 2 ^ ρ * M := by omega
  have hbM : b * M = W' * G := by
    rw [hM] at hsub
    have : 2 ^ ρ * (b * M) = 2 ^ ρ * (W' * G) := by rw [← hsub]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hTρ : T^[ρ] zz = T^[ρ] (z 0) + 3 ^ e' * M := by rw [hzzeq, he']
  have hdvd2 : 2 ^ K ∣ b * (T^[ρ] zz + 1) := by
    refine ⟨Q', ?_⟩
    rw [hTρ, ← hQ']
    calc b * (T^[ρ] (z 0) + 3 ^ e' * M + 1) = 3 ^ e' * (b * M) + b * (T^[ρ] (z 0) + 1) := by ring
      _ = 3 ^ e' * W' * G + b * (T^[ρ] (z 0) + 1) := by rw [hbM]; ring
  obtain ⟨Q, hQ⟩ := (hcop2 K).dvd_of_dvd_mul_left hdvd2
  have hQ1 : 1 ≤ Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · rw [h0] at hQ; simp at hQ
    · exact h0
  have hTρ' : T^[ρ] zz = 2 ^ K * Q - 1 := by omega
  have hTK : T^[K + ρ] zz = 3 ^ K * Q - 1 := by
    rw [Function.iterate_add_apply, hTρ', T_iter_mersenne_mul K Q hQ1 K le_rfl]
    simp
  have hzle := le_two_pow_T_iter ρ zz
  have hz1 : zz + 1 ≤ 2 ^ ρ * (2 ^ K * Q) := by
    have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
    calc zz + 1 ≤ 2 ^ ρ * T^[ρ] zz + 2 ^ ρ := by omega
      _ = 2 ^ ρ * (T^[ρ] zz + 1) := by ring
      _ = 2 ^ ρ * (2 ^ K * Q) := by rw [hQ]
  have hbd := hzzB
  rw [hTK] at hbd
  have hb1 : C * (zz + 1) ≤ C * 2 ^ ρ * 2 ^ K * Q := by
    calc C * (zz + 1) ≤ C * (2 ^ ρ * (2 ^ K * Q)) := Nat.mul_le_mul_left _ hz1
      _ = C * 2 ^ ρ * 2 ^ K * Q := by ring
  have hb2 : C * 2 ^ ρ * 2 ^ K * Q < (3 ^ K - 1) * Q :=
    Nat.mul_lt_mul_of_pos_right hKbig (by omega)
  have hb3 : (3 ^ K - 1) * Q = 3 ^ K * Q - Q := by rw [Nat.sub_mul, one_mul]
  omega


theorem family_bound_tv (C b : ℕ) (hbodd : b % 2 = 1) (a : ℤ) (β₀ : ℕ) (hβ : 0 < β₀)
    (g h : ℕ) (hh : 1 ≤ h) (f : ℕ → ℕ)
    (hfam : ∀ t, (b : ℤ) * (f t : ℤ) = a + 2 ^ (g + h * t) * (β₀ : ℤ))
    (hlow : ∀ t, 2 ^ (g + h * t) ≤ f t)
    (τ0 : ℕ) (hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ C * (max (T^[J] (f t)) (τ0 + J + i) + 1)) :
    ∃ Q, 3 ^ Q ≤ b ∧ ∀ t, Drift2.q a b t ≤ Q := by
  have hbz : (b : ℤ) % 2 = 1 := by omega
  have hbpos : (0 : ℤ) < b := by omega
  -- lower bound on the orbit
  have horb : ∀ t m, m ≤ g + h * t → 2 ^ (g + h * t - m) ≤ T^[m] (f t) := by
    intro t m hm
    have h1 := le_two_pow_T_iter m (f t)
    have h2 := hlow t
    have h3 : 2 ^ (g + h * t) = 2 ^ m * 2 ^ (g + h * t - m) := by
      rw [← pow_add]; congr 1; omega
    rw [h3] at h2
    exact Nat.le_of_mul_le_mul_left (le_trans h2 h1) (by positivity)
  -- agreement of parities
  have hqa : ∀ t m, m ≤ g + h * t → Drift2.q (f t : ℤ) 1 m = Drift2.q a b m := by
    intro t m hm
    rw [← Drift2.q_mul (b : ℤ) hbz (f t) m, hfam t]
    exact Drift2.q_agree (b : ℤ) hbz a β₀ (g + h * t) m hm
  -- the climb is bounded on every window
  have hdrift : ∀ i j, i ≤ j → 3 ^ (Drift2.q a b j - Drift2.q a b i) ≤ (2 * C) * 2 ^ (j - i) := by
    intro i j hij
    have hEt : τ0 + 2 * j + 2 ≤ g + h * (τ0 + 2 * j + 2) := by nlinarith
    have hgt : ∀ m < i, 2 < T^[m] (f (τ0 + 2 * j + 2)) := by
      intro m hm
      have h1 := horb (τ0 + 2 * j + 2) m (by omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (g + h * (τ0 + 2 * j + 2) - m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hz4 : 4 ≤ T^[i] (f (τ0 + 2 * j + 2)) := by
      have h1 := horb (τ0 + 2 * j + 2) i (by omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (g + h * (τ0 + 2 * j + 2) - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hzbig : τ0 + i + (j - i) ≤ T^[i] (f (τ0 + 2 * j + 2)) := by
      have h1 := horb (τ0 + 2 * j + 2) i (by omega)
      have h4 : 2 ^ (τ0 + j + 2) ≤ 2 ^ (g + h * (τ0 + 2 * j + 2) - i) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h5 : τ0 + j + 2 < 2 ^ (τ0 + j + 2) := Nat.lt_two_pow_self
      omega
    have hbd := hB (τ0 + 2 * j + 2) i hgt (j - i)
    rw [max_eq_left hzbig] at hbd
    have hqz : Drift2.q ((T^[i] (f (τ0 + 2 * j + 2)) : ℕ) : ℤ) 1 (j - i) = Drift2.q a b j - Drift2.q a b i := by
      have h1 := Drift2.q_add (f (τ0 + 2 * j + 2) : ℤ) 1 i (j - i)
      rw [Drift2.num_nat, show i + (j - i) = j by omega, hqa (τ0 + 2 * j + 2) j (by omega),
        hqa (τ0 + 2 * j + 2) i (by omega)] at h1
      omega
    obtain ⟨z, hz⟩ : ∃ z, T^[i] (f (τ0 + 2 * j + 2)) = z := ⟨_, rfl⟩
    rw [hz] at hqz hbd hz4
    have hid := Drift2.identity (z : ℤ) 1 (by norm_num) (j - i)
    rw [Drift2.num_nat, hqz] at hid
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Drift2.q a b j - Drift2.q a b i = Δ := ⟨_, rfl⟩
    rw [hΔ] at hid ⊢
    have hge : 3 ^ Δ * z ≤ 2 ^ (j - i) * T^[j - i] z := by
      have h0 : (0:ℤ) ≤ 1 * (Drift2.S (z:ℤ) 1 (j - i) : ℤ) := by positivity
      have : ((3 ^ Δ * z : ℕ) : ℤ) ≤ ((2 ^ (j - i) * T^[j - i] z : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have h1 : 3 ^ Δ * z ≤ 2 ^ (j - i) * (C * (z + 1)) := le_trans hge (Nat.mul_le_mul_left _ hbd)
    have h2 : 2 ^ (j - i) * (C * (z + 1)) ≤ (2 * C) * 2 ^ (j - i) * z := by
      calc 2 ^ (j - i) * (C * (z + 1)) ≤ 2 ^ (j - i) * (C * (2 * z)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = (2 * C) * 2 ^ (j - i) * z := by ring
    exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) (by omega)
  -- eventually periodic
  obtain ⟨s, t', hst, heq⟩ : ∃ s t', s < t' ∧ Drift2.num a b s = Drift2.num a b t' := by
    by_contra hcon
    exact Drift2.no_bounded_upward_drift a b hbz hbpos (2 * C) (fun i t hit => hdrift i t hit)
      (fun s t hst heq => hcon ⟨s, t, hst, heq⟩)
  obtain ⟨d, rfl⟩ : ∃ d, t' = s + d := ⟨t' - s, by omega⟩
  have hd : 1 ≤ d := by omega
  obtain ⟨γ, hγ⟩ : ∃ γ, Drift2.num a b s = γ := ⟨_, rfl⟩
  have hγd : Drift2.num γ b d = γ := by rw [← hγ, ← Drift2.num_add]; exact heq.symm
  have hper : ∀ m, Drift2.num a b (s + d * m) = γ ∧
      Drift2.q a b (s + d * m) = Drift2.q a b s + m * Drift2.q γ b d := by
    intro m
    induction m with
    | zero => simpa using hγ
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [show s + d * (m + 1) = (s + d * m) + d by ring, Drift2.num_add, ih1, hγd,
        Drift2.q_add, ih2, ih1]
      exact ⟨rfl, by ring⟩
  -- the period has no odd steps
  have hδ0 : Drift2.q γ b d = 0 := by
    by_contra hne
    have hδ1 : 1 ≤ Drift2.q γ b d := Nat.one_le_iff_ne_zero.mpr hne
    obtain ⟨δ, hδ⟩ : ∃ δ, Drift2.q γ b d = δ := ⟨_, rfl⟩
    rw [hδ] at hper hδ1
    have hhs : s + 1 ≤ h * (s + 1) := by nlinarith
    obtain ⟨L0, hL0⟩ : ∃ L0, g + h * (s + 1) - s = L0 := ⟨_, rfl⟩
    have hL01 : 1 ≤ L0 := by omega
    have hEJ : ∀ r, g + h * (s + 1 + d * r) = (s + d * (h * r)) + L0 := by
      intro r
      have : h * (s + 1 + d * r) = h * (s + 1) + d * (h * r) := by ring
      omega
    obtain ⟨z, hzdef⟩ : ∃ z : ℕ → ℕ, ∀ r, z r = T^[s + d * (h * r)] (f (s + 1 + d * r)) :=
      ⟨_, fun r => rfl⟩
    have hzB : ∀ r i, τ0 + (s + d * (h * r)) + i ≤ z r → T^[i] (z r) ≤ C * (z r + 1) := by
      intro r i hbig
      have hgt : ∀ m < s + d * (h * r), 2 < T^[m] (f (s + 1 + d * r)) := by
        intro m hm
        have h1 := horb (s + 1 + d * r) m (by rw [hEJ]; omega)
        have h4 : 2 ^ 2 ≤ 2 ^ (g + h * (s + 1 + d * r) - m) :=
          Nat.pow_le_pow_right (by norm_num) (by rw [hEJ]; omega)
        omega
      have hb := hB (s + 1 + d * r) (s + d * (h * r)) hgt i
      rw [← hzdef r, max_eq_left hbig] at hb
      exact hb
    obtain ⟨u, hu⟩ : ∃ u, 3 ^ (h * δ) = u := ⟨_, rfl⟩
    obtain ⟨β₁, hβ₁⟩ : ∃ β₁, 3 ^ Drift2.q a b s * 2 ^ L0 * β₀ = β₁ := ⟨_, rfl⟩
    have hzval : ∀ r, (b : ℤ) * (z r : ℤ) = γ + (β₁ : ℤ) * (u : ℤ) ^ r := by
      intro r
      have h1 := Drift2.num_mul (b : ℤ) hbz (f (s + 1 + d * r)) (s + d * (h * r))
      rw [hfam, hEJ r, pow_add, mul_assoc, Drift2.shadow (b : ℤ) hbz] at h1
      obtain ⟨hp1, hp2⟩ := hper (h * r)
      rw [hp1, hp2] at h1
      rw [hzdef, ← h1, ← hβ₁, ← hu]
      push_cast
      ring
    have hu3 : 3 ≤ u := by
      have : 1 ≤ h * δ := Nat.mul_pos hh hδ1
      rw [← hu]
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (h * δ) := Nat.pow_le_pow_right (by norm_num) this
    have huodd : u % 2 = 1 := by rw [← hu, Nat.pow_mod]; norm_num
    obtain ⟨v1, hv1⟩ : ∃ v1, u ^ 2 = v1 + 1 :=
      ⟨u ^ 2 - 1, by have : 1 ≤ u ^ 2 := Nat.one_le_pow _ _ (by omega); omega⟩
    have hv4 : (v1 + 1) % 4 = 1 := by
      obtain ⟨j, hj⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
      have : (2 * j + 1) ^ 2 = 4 * (j * j + j) + 1 := by ring
      rw [← hv1, hj, this]; omega
    have hv1pos : 8 ≤ v1 := by nlinarith
    have hzeven : ∀ r', b * z (2 * r') = b * z 0 + (β₁ * v1) * gs (v1 + 1) r' := by
      intro r'
      have h1 := hzval (2 * r')
      have h0 := hzval 0
      have hg := pow_eq_one_add_gs v1 r'
      have hv1z : ((u : ℤ) ^ 2) = (v1 : ℤ) + 1 := by exact_mod_cast hv1
      have hgz : ((v1 : ℤ) + 1) ^ r' = 1 + (v1 : ℤ) * (gs (v1 + 1) r' : ℤ) := by exact_mod_cast hg
      have : ((b * z (2 * r') : ℕ) : ℤ) = ((b * z 0 + (β₁ * v1) * gs (v1 + 1) r' : ℕ) : ℤ) := by
        push_cast
        rw [h1, h0, pow_mul, hv1z, hgz]
        ring
      exact_mod_cast this
    have hβ₁pos : 0 < β₁ := by rw [← hβ₁]; positivity
    have hW0 : β₁ * v1 ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    obtain ⟨ρ, W', hW'odd, hWeq⟩ := Nat.exists_eq_two_pow_mul_odd hW0
    have hW'1 : W' % 2 = 1 := Nat.odd_iff.mp hW'odd
    obtain ⟨e', he'⟩ := T_iter_add ρ (z 0)
    obtain ⟨K, -, hKbig⟩ := exists_three_pow_gt (C * 2 ^ ρ)
    have ha : (3 ^ e' * W') % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hW'1]; simp
    obtain ⟨r', hr', Q', hQ'⟩ := cover (v1 + 1) hv4 (3 ^ e' * W') (b * (T^[ρ] (z 0) + 1)) ha K
      (b * (τ0 + s + K + ρ) + 2 * b * d * h + 1)
    have hev := hzeven r'
    rw [hWeq] at hev
    have hGsq : r' * r' ≤ gs (v1 + 1) r' := gs_sq (v1 + 1) (by omega) r'
    obtain ⟨G, hG⟩ : ∃ G, gs (v1 + 1) r' = G := ⟨_, rfl⟩
    rw [hG] at hev hQ' hGsq
    have hbigz : τ0 + (s + d * (h * (2 * r'))) + (K + ρ) ≤ z (2 * r') := by
      have hr1 : 1 ≤ r' := by omega
      have hW1 : 1 ≤ 2 ^ ρ * W' := Nat.mul_pos (Nat.two_pow_pos ρ) (by omega)
      have e3 : b * (τ0 + s + K + ρ) + 2 * b * d * h * r' ≤
          (b * (τ0 + s + K + ρ) + 2 * b * d * h + 1) * r' := by
        have h1 := Nat.le_mul_of_pos_right (b * (τ0 + s + K + ρ)) hr1
        have h2 : (b * (τ0 + s + K + ρ) + 2 * b * d * h + 1) * r' =
            b * (τ0 + s + K + ρ) * r' + 2 * b * d * h * r' + r' := by ring
        omega
      have e5 : b * (τ0 + (s + d * (h * (2 * r'))) + (K + ρ)) ≤ b * z (2 * r') := by
        calc b * (τ0 + (s + d * (h * (2 * r'))) + (K + ρ))
            = b * (τ0 + s + K + ρ) + 2 * b * d * h * r' := by ring
          _ ≤ (b * (τ0 + s + K + ρ) + 2 * b * d * h + 1) * r' := e3
          _ ≤ r' * r' := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hr'
          _ ≤ G := hGsq
          _ ≤ 2 ^ ρ * W' * G := Nat.le_mul_of_pos_left _ hW1
          _ ≤ b * z (2 * r') := by rw [hev]; omega
      exact Nat.le_of_mul_le_mul_left e5 (by omega)
    have hzzB := hzB (2 * r') (K + ρ) hbigz
    obtain ⟨zz, hzz⟩ : ∃ zz, z (2 * r') = zz := ⟨_, rfl⟩
    rw [hzz] at hev hzzB
    have hge : z 0 ≤ zz := by
      by_contra hlt
      push Not at hlt
      have : b * zz < b * z 0 := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      omega
    have hcop2 : ∀ n, Nat.Coprime (2 ^ n) b := fun n =>
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
    have hsub : b * (zz - z 0) = 2 ^ ρ * (W' * G) := by
      have h1 : b * (zz - z 0) + b * z 0 = b * zz := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hge]
      rw [show 2 ^ ρ * (W' * G) = 2 ^ ρ * W' * G by ring]
      omega
    obtain ⟨M, hM⟩ : 2 ^ ρ ∣ zz - z 0 :=
      (hcop2 ρ).dvd_of_dvd_mul_left ⟨W' * G, hsub⟩
    have hzzeq : zz = z 0 + 2 ^ ρ * M := by omega
    have hbM : b * M = W' * G := by
      rw [hM] at hsub
      have : 2 ^ ρ * (b * M) = 2 ^ ρ * (W' * G) := by rw [← hsub]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    have hTρ : T^[ρ] zz = T^[ρ] (z 0) + 3 ^ e' * M := by rw [hzzeq, he']
    have hdvd2 : 2 ^ K ∣ b * (T^[ρ] zz + 1) := by
      refine ⟨Q', ?_⟩
      rw [hTρ, ← hQ']
      calc b * (T^[ρ] (z 0) + 3 ^ e' * M + 1) = 3 ^ e' * (b * M) + b * (T^[ρ] (z 0) + 1) := by ring
        _ = 3 ^ e' * W' * G + b * (T^[ρ] (z 0) + 1) := by rw [hbM]; ring
    obtain ⟨Q, hQ⟩ := (hcop2 K).dvd_of_dvd_mul_left hdvd2
    have hQ1 : 1 ≤ Q := by
      rcases Nat.eq_zero_or_pos Q with h0 | h0
      · rw [h0] at hQ; simp at hQ
      · exact h0
    have hTρ' : T^[ρ] zz = 2 ^ K * Q - 1 := by omega
    have hTK : T^[K + ρ] zz = 3 ^ K * Q - 1 := by
      rw [Function.iterate_add_apply, hTρ', T_iter_mersenne_mul K Q hQ1 K le_rfl]
      simp
    have hzle := le_two_pow_T_iter ρ zz
    have hz1 : zz + 1 ≤ 2 ^ ρ * (2 ^ K * Q) := by
      have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
      calc zz + 1 ≤ 2 ^ ρ * T^[ρ] zz + 2 ^ ρ := by omega
        _ = 2 ^ ρ * (T^[ρ] zz + 1) := by ring
        _ = 2 ^ ρ * (2 ^ K * Q) := by rw [hQ]
    have hbd := hzzB
    rw [hTK] at hbd
    have hb1 : C * (zz + 1) ≤ C * 2 ^ ρ * 2 ^ K * Q := by
      calc C * (zz + 1) ≤ C * (2 ^ ρ * (2 ^ K * Q)) := Nat.mul_le_mul_left _ hz1
        _ = C * 2 ^ ρ * 2 ^ K * Q := by ring
    have hb2 : C * 2 ^ ρ * 2 ^ K * Q < (3 ^ K - 1) * Q :=
      Nat.mul_lt_mul_of_pos_right hKbig (by omega)
    have hb3 : (3 ^ K - 1) * Q = 3 ^ K * Q - Q := by rw [Nat.sub_mul, one_mul]
    omega
  -- the numerator reaches 0
  have hS0 : Drift2.S γ b d = 0 := Drift2.S_eq_zero γ b d hδ0
  have hid := Drift2.identity γ b hbz d
  rw [hγd, hδ0, hS0] at hid
  have hγ0 : γ = 0 := by
    have h2 : (2:ℤ) ≤ 2 ^ d := by
      calc (2:ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero] at hid
    have : ((2:ℤ) ^ d - 1) * γ = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact h0
  have hqle : ∀ t, Drift2.q a b t ≤ Drift2.q a b s := by
    intro t
    by_cases hts : t ≤ s
    · exact Drift2.q_mono a b hts
    · obtain ⟨i, rfl⟩ : ∃ i, t = s + i := ⟨t - s, by omega⟩
      rw [Drift2.q_add, hγ, hγ0, Drift2.q_zero_left]
      omega
  refine ⟨Drift2.q a b s, ?_, hqle⟩
  -- 3^Q ∣ b
  have hid2 := Drift2.identity a b hbz s
  rw [hγ, hγ0, mul_zero] at hid2
  by_cases hq0 : Drift2.q a b s = 0
  · rw [hq0, pow_zero]; omega
  · have h3 := Drift2.S_mod_three a b s (by omega)
    have hcop : Nat.Coprime (3 ^ Drift2.q a b s) (Drift2.S a b s) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
    have hdvd : ((3 ^ Drift2.q a b s : ℕ) : ℤ) ∣ (b : ℤ) * (Drift2.S a b s : ℤ) :=
      ⟨-a, by push_cast; linarith⟩
    have h4 := (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right hdvd
    have h5 := Int.le_of_dvd hbpos h4
    exact_mod_cast h5


/-! ### Even bases that are not powers of 2 (that case of the induction of the written proof) -/

/-- For even bases that are not powers of 2, long times do not occur (independently of `C`). A copy of the second half of `autoWF_even`,
with the pumping replaced by `pump4` and the family lemma by `family_even_tv`. -/
lemma no_long_even {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e)
    {R : ℕ × ℕ → ℕ × ℕ → Prop} {A : DFA (ℕ × ℕ × ℕ × ℕ) σ} (hA : RelRecognized4 k R A)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hdesc : ∀ t x, 2 < x → R (t + 1, T x) (t, x))
    {C t x : ℕ} (ih : ∀ τ' z, R (τ', z) (t, x) → PC C τ' z) {τ y : ℕ} (hy : R (τ, y) (t, x))
    (hτ : (Nat.digits k τ).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length)
    (ht : (Nat.digits k t).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length)
    (hx : (Nat.digits k x).length + Fintype.card σ + 1 ≤ (Nat.digits k y).length) : False := by
  obtain ⟨f, l, p, P, Bv, Cv, hp, -, -, hCv, hacc, -, hval, -⟩ :=
    pump4 hk A ((hA τ y t x).mpr hy) hτ ht hx
  obtain ⟨β, hβ, hrec⟩ := pump_rec hk hp hCv hval
  have hfR : ∀ s, R (τ, f s) (t, x) := fun s => (hA τ (f s) t x).mp (hacc s)
  have hB : ∀ s J, (∀ m < J, 2 < T^[m] (f (s + 1))) →
      ∀ i, T^[i] (T^[J] (f (s + 1))) ≤ C * (max (T^[J] (f (s + 1))) (τ + J + i) + 1) :=
    fun s J hJ => fam_bound_of_PC htrans hdesc ih (hfR (s + 1)) J hJ
  -- decomposition of the base k = 2^a k'
  obtain ⟨ea, k', hk'odd, hkeq⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  have hk'1 : k' % 2 = 1 := Nat.odd_iff.mp hk'odd
  have hea : 1 ≤ ea := by
    by_contra h0
    have : ea = 0 := by omega
    rw [this, pow_zero, one_mul] at hkeq
    omega
  have hk'3 : 3 ≤ k' := by
    by_contra hlt
    have : k' = 1 := by omega
    exact hnp ⟨ea, by rw [hkeq, this, mul_one]⟩
  -- b = k^p - 1 is odd
  have hkp2 : 2 ≤ k ^ p := by
    calc 2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ p := Nat.pow_le_pow_right (by omega) hp
  have hkpev : k ^ p % 2 = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
    rw [hj, pow_succ, Nat.mul_mod, hev]; simp
  obtain ⟨b, hb⟩ : ∃ b, k ^ p - 1 = b := ⟨_, rfl⟩
  have hbodd : b % 2 = 1 := by omega
  have hbz : (b : ℤ) = (k : ℤ) ^ p - 1 := by
    rw [← hb]; push_cast [show 1 ≤ k ^ p by omega]; ring
  -- the linear expression for the values: b f t = b f 0 + β (k^(p t) - 1)
  have hlin : ∀ t, (b : ℤ) * (f t : ℤ) = b * f 0 + β * ((k : ℤ) ^ (p * t) - 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hrec]
      push_cast
      rw [mul_add, ih, hbz, show p * (t + 1) = p * t + p by ring, pow_add]
      ring
  set h := ea * p with hh
  have hh1 : 1 ≤ h := Nat.mul_pos hea hp
  set w := k' ^ p with hw
  have hw3 : 3 ≤ w := by
    calc 3 ≤ k' := hk'3
      _ = k' ^ 1 := (pow_one k').symm
      _ ≤ k' ^ p := Nat.pow_le_pow_right (by omega) hp
  have hwodd : w % 2 = 1 := by rw [hw, Nat.pow_mod, hk'1]; simp
  have hkpow : ∀ n, (k : ℤ) ^ (p * n) = 2 ^ (h * n) * (w : ℤ) ^ n := by
    intro n
    rw [hkeq, hh, hw]
    push_cast
    rw [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
  have hfam : ∀ t, (b : ℤ) * (f (t + 1) : ℤ) =
      ((b : ℤ) * f 0 - β) + 2 ^ (h * t) * (((β * 2 ^ h * w : ℕ) : ℤ) * (w : ℤ) ^ t) := by
    intro t
    rw [hlin, hkpow]
    push_cast
    rw [show h * (t + 1) = h * t + h by ring, pow_add, pow_succ]
    ring
  have hlow : ∀ t, 2 ^ (h * t) ≤ f (t + 1) := by
    intro t
    rw [hrec]
    have h1 : k ^ (p * t) = 2 ^ (h * t) * w ^ t := by
      have := hkpow t
      exact_mod_cast this
    have h2 : 1 ≤ w ^ t := Nat.one_le_pow _ _ (by omega)
    have h3 : 2 ^ (h * t) ≤ k ^ (p * t) := by rw [h1]; exact Nat.le_mul_of_pos_right _ h2
    have h4 : k ^ (p * t) ≤ β * k ^ (p * t) := Nat.le_mul_of_pos_left _ hβ
    omega
  exact family_even_tv C b hbodd ((b : ℤ) * f 0 - β) (β * 2 ^ h * w) w
    (by positivity) hw3 hwodd h hh1 (fun t => f (t + 1)) hfam hlow τ hB


/-! ### Bases `2^e` (that case of the induction of the written proof): the key lemma and the orbits of long points -/

/-- **Key lemma** (a copy of `key`): from `P_C` of the lower point, the number `o` of odd steps among the first `e (|y| - |σ| - 1)` steps of the long point `y`
satisfies `3^o < k^|σ|`. The pumping is replaced by `pump4` and the family lemma by `family_bound_tv` (`τ0 = τ`). -/
theorem key_tv {σ : Type*} [Fintype σ] {e : ℕ} (he : 1 ≤ e) {R : ℕ × ℕ → ℕ × ℕ → Prop}
    {A : DFA (ℕ × ℕ × ℕ × ℕ) σ} (hA : RelRecognized4 (2 ^ e) R A)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hdesc : ∀ t x, 2 < x → R (t + 1, T x) (t, x))
    (C t x : ℕ) (ih : ∀ τ' z, R (τ', z) (t, x) → PC C τ' z) (τ y : ℕ) (hy : R (τ, y) (t, x))
    (hτ : (Nat.digits (2 ^ e) τ).length + Fintype.card σ + 1 ≤ (Nat.digits (2 ^ e) y).length)
    (ht : (Nat.digits (2 ^ e) t).length + Fintype.card σ + 1 ≤ (Nat.digits (2 ^ e) y).length)
    (hx : (Nat.digits (2 ^ e) x).length + Fintype.card σ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card σ + 1))) <
      (2 ^ e) ^ Fintype.card σ := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨f, l, p, P, Bv, Cv, hp1, hpc, hl, hCv, hacc, hf1, hval, hlow⟩ :=
    pump4 hk A ((hA τ y t x).mpr hy) hτ ht hx
  have hfR : ∀ s, R (τ, f s) (t, x) := fun s => (hA τ (f s) t x).mp (hacc s)
  have hpow : ∀ n, (2 ^ e) ^ n = 2 ^ (e * n) := fun n => by rw [← pow_mul]
  have hep : 1 ≤ e * p := Nat.mul_pos he hp1
  have hkp : 2 ≤ (2 ^ e) ^ p := by
    rw [hpow]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (e * p) := Nat.pow_le_pow_right (by norm_num) hep
  obtain ⟨bN, hbN⟩ : ∃ bN, (2 ^ e) ^ p - 1 = bN := ⟨_, rfl⟩
  rw [hbN] at hval
  have hbN1 : bN + 1 = (2 ^ e) ^ p := by omega
  have hbodd : bN % 2 = 1 := by
    have : (2 ^ e) ^ p % 2 = 0 := by
      rw [hpow]
      obtain ⟨j, hj⟩ : ∃ j, e * p = j + 1 := ⟨e * p - 1, by omega⟩
      rw [hj, pow_succ]; simp
    omega
  have hbz : (bN : ℤ) % 2 = 1 := by omega
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, Bv + bN * Cv = β₀ := ⟨_, rfl⟩
  rw [hβ₀] at hval
  have hβ : 0 < β₀ := by
    rw [← hβ₀]
    have : 1 ≤ bN := by omega
    have : 1 ≤ bN * Cv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  set a : ℤ := (bN : ℤ) * P - 2 ^ (e * l) * Bv with ha
  have hfam : ∀ t, (bN : ℤ) * (f t : ℤ) = a + 2 ^ (e * l + e * p * t) * (β₀ : ℤ) := by
    intro t
    have h1 := hval t
    rw [hpow, hpow] at h1
    have h2 : ((bN * f t + 2 ^ (e * l) * Bv : ℕ) : ℤ) =
        ((bN * P + 2 ^ (e * (l + p * t)) * β₀ : ℕ) : ℤ) := by rw [h1]
    push_cast at h2
    rw [ha, show e * l + e * p * t = e * (l + p * t) by ring]
    linarith
  have hlow' : ∀ t, 2 ^ (e * l + e * p * t) ≤ f t := by
    intro t
    have := hlow t
    rwa [hpow, show e * (l + p * t) = e * l + e * p * t by ring] at this
  have hB : ∀ s J, (∀ m < J, 2 < T^[m] (f s)) →
      ∀ i, T^[i] (T^[J] (f s)) ≤ C * (max (T^[J] (f s)) (τ + J + i) + 1) :=
    fun s J hJ => fam_bound_of_PC htrans hdesc ih (hfR s) J hJ
  obtain ⟨Q, hQ3, hQle⟩ :=
    family_bound_tv C bN hbodd a β₀ hβ (e * l) (e * p) hep f hfam hlow' τ hB
  have hqy : ∀ m, m ≤ e * l + e * p * 1 → Drift2.q (f 1 : ℤ) 1 m = Drift2.q a bN m := by
    intro m hm
    rw [← Drift2.q_mul (bN : ℤ) hbz (f 1) m, hfam 1]
    exact Drift2.q_agree _ hbz _ _ _ _ hm
  rw [hf1] at hqy
  have hm : e * ((Nat.digits (2 ^ e) y).length - (Fintype.card σ + 1)) ≤ e * l + e * p * 1 := by
    have h1 : (Nat.digits (2 ^ e) y).length - (Fintype.card σ + 1) ≤ l := by omega
    have h2 := Nat.mul_le_mul_left e h1
    omega
  rw [hqy _ hm]
  calc 3 ^ Drift2.q a bN (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card σ + 1)))
      ≤ 3 ^ Q := Nat.pow_le_pow_right (by norm_num) (hQle _)
    _ ≤ bN := hQ3
    _ < (2 ^ e) ^ p := by omega
    _ ≤ (2 ^ e) ^ Fintype.card σ := Nat.pow_le_pow_right (by omega) hpc


/-- An upper bound on the orbits of long points (a copy of the arithmetic of `long_orbit` after the conclusion of the key lemma is received). -/
theorem long_orbit_of_key {e : ℕ} (he : 1 ≤ e) {N : ℕ} (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ N * ((2 ^ e) ^ (N + 1) + 1) → ∀ m, T^[m] z ≤ KM)
    (y : ℕ) (hlen : N + 1 ≤ (Nat.digits (2 ^ e) y).length)
    (hkey : 3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (N + 1))) < (2 ^ e) ^ N) :
    ∀ m, T^[m] y ≤ (2 ^ e) ^ N * (y + 1) + KM := by
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨L0, hL0⟩ : ∃ L0, e * ((Nat.digits (2 ^ e) y).length - (N + 1)) = L0 :=
    ⟨_, rfl⟩
  rw [hL0] at hkey
  obtain ⟨Q, hQ⟩ : ∃ Q, Drift2.q (y : ℤ) 1 L0 = Q := ⟨_, rfl⟩
  rw [hQ] at hkey
  have hm_le : ∀ m, m ≤ L0 → 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := by
    intro m hm
    have hid := Drift2.identity (y : ℤ) 1 (by norm_num) m
    rw [Drift2.num_nat] at hid
    have hS := Drift2.S_le (y : ℤ) 1 m
    have h3 : 3 ^ Drift2.q (y : ℤ) 1 m ≤ 3 ^ Q := by
      rw [← hQ]; exact Nat.pow_le_pow_right (by norm_num) (Drift2.q_mono _ _ hm)
    have heq : 2 ^ m * T^[m] y = 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m := by
      have : ((2 ^ m * T^[m] y : ℕ) : ℤ) =
          ((3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    rw [heq]
    calc 3 ^ Drift2.q (y : ℤ) 1 m * y + Drift2.S (y : ℤ) 1 m
        ≤ 3 ^ Drift2.q (y : ℤ) 1 m * y + 3 ^ Drift2.q (y : ℤ) 1 m * 2 ^ m := by omega
      _ = 3 ^ Drift2.q (y : ℤ) 1 m * (y + 2 ^ m) := by ring
      _ ≤ 3 ^ Q * (y + 2 ^ m) := Nat.mul_le_mul_right _ h3
  intro m
  by_cases hm : m ≤ L0
  · have h1 := hm_le m hm
    have h2 : y + 2 ^ m ≤ 2 ^ m * (y + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      nlinarith
    have h3 : 2 ^ m * T^[m] y ≤ 2 ^ m * (3 ^ Q * (y + 1)) := by
      calc 2 ^ m * T^[m] y ≤ 3 ^ Q * (y + 2 ^ m) := h1
        _ ≤ 3 ^ Q * (2 ^ m * (y + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ m * (3 ^ Q * (y + 1)) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    have h5 : 3 ^ Q * (y + 1) ≤ (2 ^ e) ^ N * (y + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    omega
  · have h1 := hm_le L0 le_rfl
    have hy_lt : y < 2 ^ L0 * (2 ^ e) ^ (N + 1) := by
      have h := Nat.lt_base_pow_length_digits (b := 2 ^ e) (m := y) (by omega)
      have : (2 ^ e) ^ (Nat.digits (2 ^ e) y).length = 2 ^ L0 * (2 ^ e) ^ (N + 1) := by
        rw [← hL0, pow_mul, ← pow_add]; congr 1; omega
      omega
    have h2 : 3 ^ Q * (y + 2 ^ L0) < 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (N + 1) + 1)) := by
      have : y + 2 ^ L0 < 2 ^ L0 * ((2 ^ e) ^ (N + 1) + 1) := by
        rw [mul_add, mul_one]; omega
      calc 3 ^ Q * (y + 2 ^ L0) < 3 ^ Q * (2 ^ L0 * ((2 ^ e) ^ (N + 1) + 1)) :=
            Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = 2 ^ L0 * (3 ^ Q * ((2 ^ e) ^ (N + 1) + 1)) := by ring
    have h3 : T^[L0] y < 3 ^ Q * ((2 ^ e) ^ (N + 1) + 1) :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
    have h4 : 3 ^ Q * ((2 ^ e) ^ (N + 1) + 1) ≤
        (2 ^ e) ^ N * ((2 ^ e) ^ (N + 1) + 1) :=
      Nat.mul_le_mul_right _ hkey.le
    have := hKM (T^[L0] y) (by omega) (m - L0)
    rw [← Function.iterate_add_apply, show m - L0 + L0 = m by omega] at this
    omega


/-! ### Boundedness of orbits (from well-foundedness on `ℕ²`) -/

lemma orbit_hits4 {R : ℕ × ℕ → ℕ × ℕ → Prop} (hwf : WellFounded R)
    (hdesc : ∀ t x, 2 < x → R (t + 1, T x) (t, x)) : ∀ z, ∃ j, T^[j] z ≤ 2 := by
  intro z
  have key : ∀ p : ℕ × ℕ, ∃ j, T^[j] p.2 ≤ 2 := by
    intro p
    refine WellFounded.induction hwf (C := fun p : ℕ × ℕ => ∃ j, T^[j] p.2 ≤ 2) p ?_
    intro p ih
    by_cases hz : p.2 ≤ 2
    · exact ⟨0, hz⟩
    · obtain ⟨j, hj⟩ := ih (p.1 + 1, T p.2) (hdesc p.1 p.2 (by omega))
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩
  exact key (0, z)

/-- A copy of `orbit_bdd` (with the hypothesis replaced by "every orbit reaches a value at most 2"). -/
lemma orbit_bdd_tv (hhit : ∀ z, ∃ j, T^[j] z ≤ 2) : ∀ z, ∃ B, ∀ m, T^[m] z ≤ B := by
  intro z
  obtain ⟨j, hj⟩ := hhit z
  refine ⟨(Finset.range (j + 1)).sup (fun i => T^[i] z) + 2, fun m => ?_⟩
  by_cases hm : m ≤ j
  · have : T^[m] z ≤ (Finset.range (j + 1)).sup (fun i => T^[i] z) :=
      Finset.le_sup (f := fun i => T^[i] z) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    omega
  · have := iter_small _ hj (m - j)
    rw [← Function.iterate_add_apply, show m - j + j = m by omega] at this
    omega

/-- A copy of `orbit_bdd_upto`. -/
lemma orbit_bdd_upto_tv (hhit : ∀ z, ∃ j, T^[j] z ≤ 2) :
    ∀ M, ∃ K, ∀ z, z ≤ M → ∀ m, T^[m] z ≤ K := by
  intro M
  induction M with
  | zero =>
    obtain ⟨B, hB⟩ := orbit_bdd_tv hhit 0
    exact ⟨B, fun z hz m => by obtain rfl : z = 0 := by omega
                               exact hB m⟩
  | succ M ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨B, hB⟩ := orbit_bdd_tv hhit (M + 1)
    refine ⟨max K B, fun z hz m => ?_⟩
    rcases Nat.lt_or_ge z (M + 1) with h | h
    · exact le_trans (hK z (by omega) m) (le_max_left _ _)
    · obtain rfl : z = M + 1 := by omega
      exact le_trans (hB m) (le_max_right _ _)


/-- The induction step for bases `2^e` (the induction of the written proof, `C = 2 k^(2N+2) + K_M`). -/
lemma step_pow2 {σ : Type*} [Fintype σ] {e : ℕ} (he : 1 ≤ e) {R : ℕ × ℕ → ℕ × ℕ → Prop}
    {A : DFA (ℕ × ℕ × ℕ × ℕ) σ} (hA : RelRecognized4 (2 ^ e) R A)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hdesc : ∀ t x, 2 < x → R (t + 1, T x) (t, x))
    (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card σ * ((2 ^ e) ^ (Fintype.card σ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    {t x : ℕ}
    (ih : ∀ τ' z, R (τ', z) (t, x) → PC (2 * (2 ^ e) ^ (2 * Fintype.card σ + 2) + KM) τ' z) :
    PC (2 * (2 ^ e) ^ (2 * Fintype.card σ + 2) + KM) t x := by
  set N := Fintype.card σ with hN
  set C := 2 * (2 ^ e) ^ (2 * N + 2) + KM with hC
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hCk : (2 ^ e) ^ (N + 2) ≤ C := by
    have : (2 ^ e) ^ (N + 2) ≤ (2 ^ e) ^ (2 * N + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine step_generic (N := N) hk hCk ?_
  intro j0 hj0 hgt hmin hlong i hi
  obtain ⟨hrel, hτ, ht, hx⟩ := long_point (k := 2 ^ e) (N := N) htrans hdesc hj0 hgt hlong
  have hkey := key_tv he hA htrans hdesc C t x ih (t + j0) (T^[j0] x) hrel hτ ht hx
  have hlo := long_orbit_of_key he KM hKM (T^[j0] x) (by omega) hkey (i - j0)
  rw [← Function.iterate_add_apply, show i - j0 + j0 = i by omega] at hlo
  set W := max x (t + i) with hW
  have hW' : max x (t + (j0 - 1)) ≤ W := max_le_max le_rfl (by omega)
  have hprev := lt_of_len_le hk (show (Nat.digits (2 ^ e) (T^[j0 - 1] x)).length ≤
    (Nat.digits (2 ^ e) (max x (t + (j0 - 1)))).length + (N + 1) by
      have := hmin (j0 - 1) (by omega); omega)
  have hstep : T^[j0] x ≤ 2 * T^[j0 - 1] x := by
    have : T^[j0] x = T (T^[j0 - 1] x) := by
      rw [← Function.iterate_succ_apply' T (j0 - 1) x]; congr 1; omega
    rw [this]; unfold T; split_ifs <;> omega
  have hkx : 2 ^ e * max x (t + (j0 - 1)) + 1 ≤ 2 ^ e * (W + 1) := by
    have := Nat.mul_le_mul_left (2 ^ e) hW'
    nlinarith
  have hy1 : T^[j0] x + 1 ≤ 2 * ((2 ^ e) ^ (N + 1) * (2 ^ e * (W + 1))) := by
    have := Nat.mul_le_mul_left ((2 ^ e) ^ (N + 1)) hkx
    omega
  have hfin : (2 ^ e) ^ N * (T^[j0] x + 1) ≤ 2 * (2 ^ e) ^ (2 * N + 2) * (W + 1) := by
    calc (2 ^ e) ^ N * (T^[j0] x + 1)
        ≤ (2 ^ e) ^ N * (2 * ((2 ^ e) ^ (N + 1) * (2 ^ e * (W + 1)))) := Nat.mul_le_mul_left _ hy1
      _ = 2 * (2 ^ e) ^ (2 * N + 2) * (W + 1) := by ring
  have hKMW : KM ≤ KM * (W + 1) := Nat.le_mul_of_pos_right _ (by omega)
  calc T^[i] x ≤ (2 ^ e) ^ N * (T^[j0] x + 1) + KM := hlo
    _ ≤ 2 * (2 ^ e) ^ (2 * N + 2) * (W + 1) + KM * (W + 1) := by omega
    _ = C * (W + 1) := by rw [hC]; ring


/-! ### Main theorem (`z16_tv`) -/

/-- There is `C` such that `P_C` holds at every point (well-founded induction on `ℕ²` whose step is the induction step of the written proof). -/
lemma exists_PC {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ × ℕ → ℕ × ℕ → Prop} {A : DFA (ℕ × ℕ × ℕ × ℕ) σ} (hA : RelRecognized4 k R A)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hwf : WellFounded R)
    (hdesc : ∀ t x, 2 < x → R (t + 1, T x) (t, x)) :
    ∃ C, ∀ p : ℕ × ℕ, PC C p.1 p.2 := by
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · by_cases hp2 : ∃ e, k = 2 ^ e
    · -- base 2^e
      obtain ⟨e, rfl⟩ := hp2
      have he : 1 ≤ e := by
        by_contra h
        have : e = 0 := by omega
        subst this; simp at hk
      obtain ⟨KM, hKM⟩ := orbit_bdd_upto_tv (orbit_hits4 hwf hdesc)
        ((2 ^ e) ^ Fintype.card σ * ((2 ^ e) ^ (Fintype.card σ + 1) + 1))
      refine ⟨2 * (2 ^ e) ^ (2 * Fintype.card σ + 2) + KM, fun p => ?_⟩
      refine WellFounded.induction hwf
        (C := fun p : ℕ × ℕ => PC (2 * (2 ^ e) ^ (2 * Fintype.card σ + 2) + KM) p.1 p.2) p ?_
      rintro ⟨t, x⟩ ih
      exact step_pow2 he hA htrans hdesc KM hKM (fun τ' z hz => ih (τ', z) hz)
    · -- even bases that are not powers of 2
      refine ⟨k ^ (Fintype.card σ + 2), fun p => ?_⟩
      refine WellFounded.induction hwf
        (C := fun p : ℕ × ℕ => PC (k ^ (Fintype.card σ + 2)) p.1 p.2) p ?_
      rintro ⟨t, x⟩ ih
      refine step_generic (N := Fintype.card σ) hk le_rfl ?_
      intro j0 hj0 hgt hmin hlong
      obtain ⟨hrel, hτ, ht, hx⟩ := long_point htrans hdesc hj0 hgt hlong
      exact (no_long_even hk hev hp2 hA htrans hdesc (fun τ' z hz => ih (τ', z) hz)
        hrel hτ ht hx).elim
  · -- odd bases
    have hk3 : 3 ≤ k := by omega
    refine ⟨k ^ (Fintype.card σ + 2), fun p => ?_⟩
    refine WellFounded.induction hwf
      (C := fun p : ℕ × ℕ => PC (k ^ (Fintype.card σ + 2)) p.1 p.2) p ?_
    rintro ⟨t, x⟩ ih
    refine step_generic (N := Fintype.card σ) hk le_rfl ?_
    intro j0 hj0 hgt hmin hlong
    obtain ⟨hrel, hτ, ht, hx⟩ := long_point htrans hdesc hj0 hgt hlong
    exact (no_long_odd hk3 hodd hA (fun τ' z hz => ih (τ', z) hz) hrel hτ ht hx).elim

/-- **Theorem `z16_tv`**: for every base `k ≥ 2`, for every relation `R` on `ℕ²` (`R (τ, y) (t, x)` means `(τ, y) ≺ (t, x)`) that is recognized by a
deterministic finite automaton on the word of 4 tracks `(τ, y, t, x)` with least-significant-digit alignment, is transitive, and is well-founded on `ℕ²`,
it is not the case that `(t + 1, T x) ≺ (t, x)` for all `t` and all `x > 2`. -/
theorem z16_tv {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ × ℕ → ℕ × ℕ → Prop} {A : DFA (ℕ × ℕ × ℕ × ℕ) σ} (hA : RelRecognized4 k R A)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hwf : WellFounded R) :
    ¬ ∀ t x, 2 < x → R (t + 1, T x) (t, x) := by
  intro hdesc
  obtain ⟨C, hC⟩ := exists_PC hk hA htrans hwf hdesc
  obtain ⟨a, ha2, hbig⟩ := exists_three_pow_gt C
  have h := hC (0, 2 ^ a - 1) a
  change T^[a] (2 ^ a - 1) ≤ C * (max (2 ^ a - 1) (0 + a) + 1) at h
  rw [T_iter_mersenne a a le_rfl] at h
  have hlt : a < 2 ^ a := Nat.lt_two_pow_self
  rw [max_eq_left (by omega)] at h
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rw [Nat.sub_self, pow_zero, mul_one, Nat.sub_add_cancel h1] at h
  omega

end TimeVarying
end Collatz.Buchi
