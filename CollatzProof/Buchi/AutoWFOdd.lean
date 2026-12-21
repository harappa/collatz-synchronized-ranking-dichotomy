/-
Lean proof that, in an odd base `k ≥ 3`, no automatic transitive well-founded relation represents the descent of `T`.

If `k ≥ 3` is odd, there is no transitive well-founded relation `R` that is automatic in base `k` (its pair words are recognized
by a finite automaton in the sense of `RelRecognizedBy`) such that `R (T n) n` for all `n > 2`.

Structure of the proof (the recognizability of projected sets is not used):
1. Let `G := {x | {y | R y x} is infinite}`. If `G = ∅`, `lemmaB_order` (`Φ = id`) gives a contradiction.
2. If `G ≠ ∅`, take an `R`-minimal element `x0` of `G` by well-foundedness. Every `y` with `R y x0` has a finite down-set.
3. The down-set of `x0` is infinite, so there is `y ≺ x0` with more than `|x0| + |τ|` digits. Pump in the segment where the `x0` side is
   padded with zeros to obtain a family `f (t+1) = f t + β k^(p t)` (`β > 0`, `p ≥ 1`) with `f t ≺ x0` for all `t`
   (`pump_pad_val`).
4. Restricted to even `t`: `f (2 s) = f 0 + γ (1 + u + ⋯ + u^(s-1))`, `u = k^(2p) ≡ 1 (mod 4)`,
   `γ = β (1 + k^p) = 2^ρ γ'` (`γ'` odd).
5. Translation property of Terras (`T_iter_add`): `T^ρ (f 0 + 2^ρ m) = T^ρ (f 0) + 3^e m`. By the 2-adic covering (`cover`),
   taking `s` large we can make `T^ρ (f (2 s)) ≡ -1 (mod 2^K)`.
6. `z = f (2 s)` has a finite down-set, so transitivity and pumping give `T^(K+ρ) z < k^|τ| (k z + 1)`.
   On the other hand `T^(K+ρ) z = 3^K q - 1` and `z < 2^(ρ+K) q`, a contradiction for large `K`.
-/
import CollatzProof.Buchi.Order
import CollatzProof.Buchi.NonVacuous
import Mathlib.Data.Nat.Factorization.Basic

namespace Collatz.Buchi
namespace AutoWF

/-! ### Translation property of Terras, and the climb of `2^a q - 1` -/

/-- One-step translation: `T (n + 2^(j+1) m) = T n + 2^j (3^(n % 2) m)`. -/
lemma T_add_two_pow (n j m : ℕ) :
    T (n + 2 ^ (j + 1) * m) = T n + 2 ^ j * (3 ^ (n % 2) * m) := by
  have h2 : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
  rw [h2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h, pow_zero, one_mul]
    set P := 2 ^ j * m
    unfold T
    split_ifs <;> omega
  · rw [h, pow_one]
    have h3 : 2 ^ j * (3 * m) = 3 * (2 ^ j * m) := by ring
    rw [h3]
    set P := 2 ^ j * m
    unfold T
    split_ifs <;> omega

/-- Terras: adding `2^j m` to `n` adds `3^e m` after `j` steps (`e` does not depend on `m`). -/
lemma T_iter_add (j : ℕ) : ∀ n, ∃ e, ∀ m, T^[j] (n + 2 ^ j * m) = T^[j] n + 3 ^ e * m := by
  induction j with
  | zero => intro n; exact ⟨0, fun m => by simp⟩
  | succ j ih =>
    intro n
    obtain ⟨e, he⟩ := ih (T n)
    refine ⟨e + n % 2, fun m => ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_add_two_pow, he, pow_add]
    ring

/-- Iteration of `n ≤ 2 T n`. -/
lemma le_two_pow_T_iter (i : ℕ) : ∀ n, n ≤ 2 ^ i * T^[i] n := by
  induction i with
  | zero => intro n; simp
  | succ i ih =>
    intro n
    rw [Function.iterate_succ_apply]
    have h1 : n ≤ 2 * T n := by unfold T; split_ifs <;> omega
    have h2 := ih (T n)
    calc n ≤ 2 * T n := h1
      _ ≤ 2 * (2 ^ i * T^[i] (T n)) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (i + 1) * T^[i] (T n) := by ring

/-- The orbit of `2^a q - 1` (`q ≥ 1`): after `j ≤ a` steps it is `3^j 2^(a-j) q - 1`. -/
lemma T_iter_mersenne_mul (a q : ℕ) (hq : 1 ≤ q) :
    ∀ j, j ≤ a → T^[j] (2 ^ a * q - 1) = 3 ^ j * 2 ^ (a - j) * q - 1 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hP : 1 ≤ 3 ^ j * 2 ^ (a - (j + 1)) * q := by
      have : 0 < 3 ^ j * 2 ^ (a - (j + 1)) * q := by positivity
      omega
    have hsplit : 3 ^ j * 2 ^ (a - j) * q = 2 * (3 ^ j * 2 ^ (a - (j + 1)) * q) := by
      have : a - j = (a - (j + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    have hgoal : 3 ^ (j + 1) * 2 ^ (a - (j + 1)) * q = 3 * (3 ^ j * 2 ^ (a - (j + 1)) * q) := by
      ring
    rw [hsplit, hgoal]
    set P := 3 ^ j * 2 ^ (a - (j + 1)) * q
    unfold T
    split_ifs <;> omega

/-! ### 2-adic properties of geometric sums -/

/-- `gs u s = 1 + u + ⋯ + u^(s-1)`. -/
def gs (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => gs u s + u ^ s

lemma gs_add (u s : ℕ) : ∀ r, gs u (s + r) = gs u s + u ^ s * gs u r := by
  intro r
  induction r with
  | zero => simp [gs]
  | succ r ih =>
    rw [← Nat.add_assoc, gs, ih, gs, pow_add]; ring

lemma le_gs (u : ℕ) (hu : 1 ≤ u) : ∀ s, s ≤ gs u s := by
  intro s
  induction s with
  | zero => simp [gs]
  | succ s ih =>
    rw [gs]
    have : 1 ≤ u ^ s := Nat.one_le_pow _ _ hu
    omega

lemma pow_mod_four (u : ℕ) (hu : u % 4 = 1) (n : ℕ) : u ^ n % 4 = 1 := by
  rw [Nat.pow_mod, hu]; simp

/-- `gs u (2^j) = 2^j w` with `w` odd (`u ≡ 1 mod 4`). -/
lemma gs_two_pow (u : ℕ) (hu : u % 4 = 1) :
    ∀ j, ∃ w, w % 2 = 1 ∧ gs u (2 ^ j) = 2 ^ j * w := by
  intro j
  induction j with
  | zero => exact ⟨1, rfl, by simp [gs]⟩
  | succ j ih =>
    obtain ⟨w, hw, hg⟩ := ih
    have h4 := pow_mod_four u hu (2 ^ j)
    obtain ⟨v, hv⟩ : ∃ v, u ^ 2 ^ j = 4 * v + 1 := ⟨u ^ 2 ^ j / 4, by omega⟩
    refine ⟨(2 * v + 1) * w, ?_, ?_⟩
    · rw [Nat.mul_mod, hw]; omega
    · rw [pow_succ, mul_two, gs_add, hg, hv]; ring

/-- Covering: if `a` is odd and `u ≡ 1 mod 4`, then for any `b`, `M` and lower bound `S0` there is `s ≥ S0` with
`2^M ∣ a gs u s + b`. -/
lemma cover (u : ℕ) (hu : u % 4 = 1) (a b : ℕ) (ha : a % 2 = 1) :
    ∀ M S0, ∃ s, S0 ≤ s ∧ 2 ^ M ∣ a * gs u s + b := by
  intro M
  induction M with
  | zero => intro S0; exact ⟨S0, le_rfl, by simp⟩
  | succ M ih =>
    intro S0
    obtain ⟨s, hs, q, hq⟩ := ih S0
    rcases Nat.even_or_odd q with ⟨q', hq'⟩ | ⟨q', hq'⟩
    · refine ⟨s, hs, q', ?_⟩
      rw [hq, hq', pow_succ]; ring
    · obtain ⟨w, hw, hg⟩ := gs_two_pow u hu M
      have huodd : (u ^ s) % 2 = 1 := by
        rw [Nat.pow_mod]
        have : u % 2 = 1 := by omega
        rw [this]; simp
      have hodd : (a * u ^ s * w) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.mul_mod a, ha, huodd, hw]
      obtain ⟨c, hc⟩ : ∃ c, a * u ^ s * w = 2 * c + 1 := ⟨a * u ^ s * w / 2, by omega⟩
      refine ⟨s + 2 ^ M, le_trans hs (Nat.le_add_right _ _), q' + c + 1, ?_⟩
      rw [gs_add, hg]
      have : a * (gs u s + u ^ s * (2 ^ M * w)) + b = (a * gs u s + b) + 2 ^ M * (a * u ^ s * w) := by
        ring
      rw [this, hq, hc, hq', pow_succ]; ring

/-! ### Pumping with the value formula -/

open List

/-- Recurrence for the values of the pumped digit sequences. -/
lemma ofDigits_pump (k : ℕ) (hk : 1 ≤ k) (P B C : List ℕ) (t : ℕ) :
    Nat.ofDigits k (P ++ (List.flatten (List.replicate (t + 1) B) ++ C)) =
      Nat.ofDigits k (P ++ (List.flatten (List.replicate t B) ++ C)) +
        k ^ P.length * (Nat.ofDigits k B + (k ^ B.length - 1) * Nat.ofDigits k C) *
          k ^ (B.length * t) := by
  have hlen : (List.flatten (List.replicate t B)).length = B.length * t := by
    simp [List.length_flatten, List.map_replicate, mul_comm]
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
  simp only [Nat.ofDigits_append, List.length_append, hlen]
  obtain ⟨d, hd⟩ : ∃ d, k ^ B.length = d + 1 :=
    ⟨k ^ B.length - 1, by have := Nat.one_le_pow B.length k hk; omega⟩
  simp only [pow_add, hd, Nat.add_sub_cancel]
  ring

lemma ofDigits_pos_of_last (k : ℕ) (hk : 1 ≤ k) (l : List ℕ) (d : ℕ) (hd : d ≠ 0) :
    0 < Nat.ofDigits k (l ++ [d]) := by
  rw [Nat.ofDigits_append]
  have : 0 < k ^ l.length * Nat.ofDigits k [d] := by
    apply Nat.mul_pos (by positivity)
    simp [Nat.ofDigits]; omega
  omega

/-- A version of `pump_pad` with the value formula: pumping in a segment where only the `X` side is long and the `Y` side is padded with 0
gives a family `f (t+1) = f t + β k^(p t)` (`β > 0`, `p ≥ 1`). -/
lemma pump_pad_val {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (M : DFA (ℕ × ℕ) σ) {X Y : ℕ}
    (hacc : encPair k X Y ∈ M.accepts)
    (hlen : (Nat.digits k Y).length + Fintype.card σ < (Nat.digits k X).length) :
    ∃ f : ℕ → ℕ, ∃ β p : ℕ, 0 < β ∧ 1 ≤ p ∧ (∀ t, encPair k (f t) Y ∈ M.accepts) ∧
      ∀ t, f (t + 1) = f t + β * k ^ (p * t) := by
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
  set u := w.take lamY with hu
  set v := w.drop lamY with hv
  have huv : u ++ v = w := List.take_append_drop _ _
  have hvlen : v.length = lX - lamY := by simp [hv, hwlen]
  obtain ⟨a, b, c, r, hvsplit, hbne, hrne, hpump⟩ :=
    pump_region M (u := u) (v := v) (by rw [huv]; exact hacc) (by omega)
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
  -- values
  set PL := (u ++ a).map Prod.fst with hPL
  set BL := b.map Prod.fst with hBL
  set CL := (c ++ r).map Prod.fst with hCL
  have hval : ∀ t, (wt t).map Prod.fst = PL ++ (List.flatten (List.replicate t BL) ++ CL) := by
    intro t
    simp [wt, hPL, hBL, hCL, List.map_flatten, List.map_replicate]
  have hCpos : 0 < Nat.ofDigits k CL := by
    have : CL = (c ++ r').map Prod.fst ++ [e.1] := by
      rw [hCL, hre]; simp
    rw [this]
    exact ofDigits_pos_of_last k (by omega) _ _ hlastX
  have hpl : 1 ≤ BL.length := by
    rw [hBL, List.length_map]; exact List.length_pos_iff.mpr hbne
  refine ⟨fun t => Nat.ofDigits k ((wt t).map Prod.fst),
    k ^ PL.length * (Nat.ofDigits k BL + (k ^ BL.length - 1) * Nat.ofDigits k CL),
    BL.length, ?_, hpl, ?_, ?_⟩
  · apply Nat.mul_pos (Nat.pow_pos (by omega))
    have h2 : 2 ≤ k ^ BL.length := by
      calc 2 ≤ k := hk
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ BL.length := Nat.pow_le_pow_right (by omega) hpl
    have : 1 ≤ (k ^ BL.length - 1) * Nat.ofDigits k CL :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  · intro t
    have hdig := digits_ofDigits_of_last hk (D t) e.1 (hD_lt t) (hfstw e he_mem) hlastX
    have hft : Nat.ofDigits k ((wt t).map Prod.fst) = Nat.ofDigits k (D t ++ [e.1]) := by
      rw [hfst_t]
    show encPair k (Nat.ofDigits k ((wt t).map Prod.fst)) Y ∈ M.accepts
    rw [hft]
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
    simp only
    rw [hval, hval, ofDigits_pump k (by omega)]

/-! ### Digit bound using only the down-set of one point, and transitivity along orbits -/

/-- One-point version of `len_lt_of_rel`: if only the down-set of `x` is known to be finite, every `y` with `R y x` has its number of digits bounded in terms of `x`. -/
lemma len_le_of_rel_fin {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) {x : ℕ} (hfin : {y | R y x}.Finite)
    {y : ℕ} (hyx : R y x) :
    (Nat.digits k y).length ≤ (Nat.digits k x).length + Fintype.card τ := by
  by_contra hcon
  replace hcon := Nat.lt_of_not_le hcon
  obtain ⟨f, hf, hflen, -⟩ := pump_pad hk N ((hN y x).mpr hyx) hcon
  apply not_finite_of_len f hflen
  apply hfin.subset
  rintro _ ⟨t, rfl⟩
  exact (hN (f t) x).mp (hf t)

/-- While the orbit stays above 2, transitivity gives `T^[j] z ≺ z`. -/
lemma rel_iter_chain {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, 2 < n → R (T n) n) (z J : ℕ) (hJ : ∀ i, i < J → 2 < T^[i] z) :
    ∀ j, 1 ≤ j → j ≤ J → R (T^[j] z) z := by
  intro j hj1 hjJ
  induction j with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hstep := hdesc _ (hJ j (by omega))
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simpa using hstep
    · exact htrans _ _ _ hstep (ih hpos (by omega))

end AutoWF

open AutoWF in
/-- **Theorem 5.12 (odd bases)**: if `k ≥ 3` is odd, there is no transitive well-founded relation `R`, automatic in base `k`,
such that `R (T n) n` for all `n > 2`. -/
theorem autoWF_odd {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hodd : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n := by
  intro hdesc
  have hk : 2 ≤ k := by omega
  by_cases hG : ∀ x, {y | R y x}.Finite
  · -- all down-sets finite: the order form, Theorem 3.7 (Φ = id)
    exact lemmaB_order hk (id_graphRecognized hk) hN
      (fun x hx => @WellFounded.asymmetric _ _ hwf x x hx hx) htrans hG
      (fun n hn => hdesc n hn)
  · -- an R-minimal element among those with an infinite down-set
    push Not at hG
    obtain ⟨x0, hx0G, hmin⟩ := hwf.has_min {x | ¬ {y | R y x}.Finite} hG
    have hbelow : ∀ y, R y x0 → {w | R w y}.Finite := by
      intro y hy
      by_contra h
      exact hmin y h hy
    have hinf : {y | R y x0}.Infinite := hx0G
    -- an element of the down-set with many digits
    obtain ⟨y, hy, hybig⟩ :=
      hinf.exists_gt (k ^ ((Nat.digits k x0).length + Fintype.card τ))
    have hylen : (Nat.digits k x0).length + Fintype.card τ < (Nat.digits k y).length := by
      by_contra h
      push Not at h
      have h1 := Nat.lt_base_pow_length_digits (b := k) (m := y) (by omega)
      have h2 := Nat.pow_le_pow_right (n := k) (by omega) h
      omega
    -- pumping with the value formula
    obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := pump_pad_val hk N ((hN y x0).mpr hy) hylen
    have hfR : ∀ t, R (f t) x0 := fun t => (hN (f t) x0).mp (hf t)
    -- restrict to even t: f (2 s) = f 0 + γ gs u s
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
    -- γ = 2^ρ γ'
    have hγ0 : γ ≠ 0 := by
      rw [hγ]; exact Nat.mul_ne_zero (by omega) (by positivity)
    obtain ⟨ρ, γ', hγ'odd, hγeq⟩ := Nat.exists_eq_two_pow_mul_odd hγ0
    have hγ'1 : γ' % 2 = 1 := Nat.odd_iff.mp hγ'odd
    obtain ⟨e, he⟩ := T_iter_add ρ (f 0)
    -- length K of the climb
    set c := Fintype.card τ
    obtain ⟨K, hK2, hKbig⟩ := exists_three_pow_gt (k ^ c * k * 2 ^ ρ)
    -- by the 2-adic covering, a point that is -1 mod 2^K after ρ steps
    have ha : (3 ^ e * γ') % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hγ'1]; simp
    obtain ⟨s, hs, q, hq⟩ :=
      cover u hu4 (3 ^ e * γ') (T^[ρ] (f 0) + 1) ha K (3 * 2 ^ (K + ρ) + 1)
    set z := f (2 * s) with hzdef
    have hzR : R z x0 := hfR _
    have hzfin := hbelow z hzR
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
    -- z is large
    have hzs : s ≤ z := by
      have h1 := le_gs u hu1 s
      have h2 : gs u s ≤ γ * gs u s := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hγ0)
      rw [hzdef, hz]; omega
    have hzbig : 3 * 2 ^ (K + ρ) + 1 ≤ z := le_trans hs hzs
    have horbit : ∀ i, i < K + ρ → 2 < T^[i] z := by
      intro i hi
      by_contra h
      push Not at h
      have h1 := le_two_pow_T_iter i z
      have h2 : 2 ^ i * T^[i] z ≤ 2 ^ i * 2 := Nat.mul_le_mul_left _ h
      have h3 : 2 ^ i ≤ 2 ^ (K + ρ) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hrel : R (T^[K + ρ] z) z := rel_iter_chain htrans hdesc z (K + ρ) horbit (K + ρ)
      (by omega) le_rfl
    have hval := lt_of_len_le hk (len_le_of_rel_fin hk hN hzfin hrel)
    -- arithmetic contradiction
    rw [hTK] at hval
    replace hval : 3 ^ K * q - 1 < k ^ c * (k * z + 1) := hval
    have hzle := le_two_pow_T_iter ρ z
    have hz1 : z + 1 ≤ 2 ^ ρ * (2 ^ K * q) := by
      have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
      calc z + 1 ≤ 2 ^ ρ * T^[ρ] z + 2 ^ ρ := by omega
        _ = 2 ^ ρ * (T^[ρ] z + 1) := by ring
        _ = 2 ^ ρ * (2 ^ K * q) := by rw [hm]
    have hb1 : k ^ c * (k * z + 1) ≤ k ^ c * k * 2 ^ ρ * 2 ^ K * q := by
      have : k * z + 1 ≤ k * (2 ^ ρ * (2 ^ K * q)) := by
        have := Nat.mul_le_mul_left k hz1
        nlinarith
      calc k ^ c * (k * z + 1) ≤ k ^ c * (k * (2 ^ ρ * (2 ^ K * q))) := Nat.mul_le_mul_left _ this
        _ = k ^ c * k * 2 ^ ρ * 2 ^ K * q := by ring
    have hb2 : k ^ c * k * 2 ^ ρ * 2 ^ K * q < (3 ^ K - 1) * q :=
      Nat.mul_lt_mul_of_pos_right hKbig (by omega)
    have hb3 : (3 ^ K - 1) * q = 3 ^ K * q - q := by rw [Nat.sub_mul, one_mul]
    omega

end Collatz.Buchi
