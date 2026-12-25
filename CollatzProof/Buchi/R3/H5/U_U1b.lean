/-
Module `U_U1b` of H5 (the transfer form of the exclusion lemma, the family (E′), factors of windows). Proves the lemmas of this module
without `sorry`. Upstream: `U_U1a` (`typ_append`, `guard`). Auxiliary lemmas are in the namespace
`Collatz.Buchi.R3.H5.U1b`.
Written proof: the exclusion lemma, step 1 ($x^*$ by well-foundedness) and the window of step 3, and (E′).

Outline of the proof:
* `excl_transfer`: the number of digits of `y` exceeds that of `x`, so `encPair k y x` splits into the first $\ell(x)$ columns
  (`(y_i, x_i)`) and the remaining columns (`(γ_i, 0)`). The state reached after the first part is moved, by agreement of types, to a word `α'` of length $\ell(x_s)$
  on the `xs` side, and with `y' := [α'γ]`, `encPair k y' xs` also reaches the same state and is accepted.
* `exclFamily`: `u` of `guard` and a minimal element $x^*$ of $\mathcal F_u$ (`WellFounded.has_min`), `dig x* = l u f`.
  From $\mu(l\,u\,v\,\zeta\,f) = \mu(l\,u\,f)$ and `excl_transfer`. Transitivity is not used.
* `factor_of_window`: the `i`-th letter of the window is the digit of `y` at position `g + i` (`Nat.getD_digits`). The last letter of `u` is
  not 0, so the end of an occurrence lies within the actual digits.
-/
import CollatzProof.Buchi.R3.H5.U_U1a

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort

namespace U1b

variable {τ : Type*}

/-- Congruence from the right. -/
lemma typ_congr_left (N : DFA (ℕ × ℕ) τ) (k : ℕ) {a a' : List ℕ} (h : typ N k a = typ N k a')
    (c : List ℕ) : typ N k (a ++ c) = typ N k (a' ++ c) := by
  rw [typ_append, typ_append, h]

/-- Congruence from the left. -/
lemma typ_congr_right (N : DFA (ℕ × ℕ) τ) (k : ℕ) {a a' : List ℕ} (h : typ N k a = typ N k a')
    (c : List ℕ) : typ N k (c ++ a) = typ N k (c ++ a') := by
  rw [typ_append, typ_append, h]

/-- A canonical digit word is the digit sequence of its value. -/
lemma digits_ofDigits_of_canon {k : ℕ} (hk : 2 ≤ k) {L : List ℕ} (hd : Dig k L) (hc : Canon L) :
    Nat.digits k (Nat.ofDigits k L) = L := by
  apply Nat.digits_ofDigits k (by omega) L hd
  intro h
  exact hc _ (List.getLast?_eq_some_getLast h)

lemma dig_digits {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : Dig k (Nat.digits k n) :=
  fun _ hd => Nat.digits_lt_base (by omega) hd

lemma canon_digits (k n : ℕ) : Canon (Nat.digits k n) := by
  intro d hd
  by_cases hn : n = 0
  · subst hn; simp at hd
  · have hne : Nat.digits k n ≠ [] := by
      intro h; exact hn (Nat.digits_eq_nil_iff_eq_zero.mp h)
    rw [List.getLast?_eq_some_getLast hne] at hd
    cases hd
    exact Nat.getLast_digit_ne_zero k hn

/-- A suffix of a canonical word is canonical. -/
lemma canon_of_suffix {s t : List ℕ} (h : Canon (s ++ t)) : Canon t := by
  intro d hd
  apply h d
  rw [List.getLast?_append, hd]
  rfl

lemma canon_append_ne_nil {s t : List ℕ} (ht : Canon t) (hne : t ≠ []) : Canon (s ++ t) := by
  intro d hd
  rw [List.getLast?_append, List.getLast?_eq_some_getLast hne] at hd
  exact ht d (by rw [List.getLast?_eq_some_getLast hne]; exact hd)

lemma canon_append {s t : List ℕ} (hs : Canon s) (ht : Canon t) : Canon (s ++ t) := by
  intro d hd
  rw [List.getLast?_append] at hd
  cases h : t.getLast? with
  | none => rw [h] at hd; exact hs d hd
  | some e => rw [h] at hd; cases hd; exact ht _ h

/-- The shape of `encPair k y x` when the number of digits of `x` is at most that of `y`. -/
lemma encPair_of_le (k y x : ℕ) (h : (Nat.digits k x).length ≤ (Nat.digits k y).length) :
    encPair k y x = List.zip (Nat.digits k y)
      (Nat.digits k x ++ List.replicate ((Nat.digits k y).length - (Nat.digits k x).length) 0) := by
  unfold encPair padTo
  rw [max_eq_left h, Nat.sub_self, List.replicate_zero, List.append_nil]

end U1b

section Auto

variable {τ : Type*}

open U1b in
/-- Transfer form of **The exclusion lemma** ($\mathcal F = \mathcal F_u$): if $R(x, y)$, then $R(x^*, y')$ with $y' \in \mathcal F_u$. -/
lemma excl_transfer {N : DFA (ℕ × ℕ) τ} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    (hN : RelRecognizedBy k R N) {u : List ℕ} (hu : u ≠ []) (hcan : Canon u) {x xs y : ℕ}
    {α β : List ℕ} (htyp : typ N k (Nat.digits k x) = typ N k (Nat.digits k xs))
    (hy : Nat.digits k y = α ++ u ++ β) (hα : (Nat.digits k x).length ≤ α.length) (hR : R y x) :
    ∃ y' ∈ Fu k u, R y' xs := by
  have hulen : 0 < u.length := List.length_pos_of_ne_nil hu
  have hylen : (Nat.digits k y).length = α.length + u.length + β.length := by
    rw [hy]; simp only [List.length_append]
  have hxy : (Nat.digits k x).length ≤ (Nat.digits k y).length := by omega
  -- The first $\ell(x)$ columns and the remaining columns.
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (Nat.digits k y).drop (Nat.digits k x).length := ⟨_, rfl⟩
  have hγlen : γ.length = (Nat.digits k y).length - (Nat.digits k x).length := by
    simp [hγ]
  have hsplit : encPair k y x = List.zip ((Nat.digits k y).take (Nat.digits k x).length)
      (Nat.digits k x) ++
      List.zip γ (List.replicate ((Nat.digits k y).length - (Nat.digits k x).length) 0) := by
    rw [encPair_of_le k y x hxy, ← List.zip_append (by simp [List.length_take]; omega), hγ,
      List.take_append_drop]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = N.evalFrom N.start
      (List.zip ((Nat.digits k y).take (Nat.digits k x).length) (Nat.digits k x)) := ⟨_, rfl⟩
  have hmem : (N.start, σ) ∈ typ N k (Nat.digits k x) :=
    ⟨(Nat.digits k y).take (Nat.digits k x).length, by simp [List.length_take]; omega,
      fun d hd => dig_digits hk y d (List.mem_of_mem_take hd), hσ.symm⟩
  rw [htyp] at hmem
  obtain ⟨α', hα'len, hα'dig, hα'ev⟩ := hmem
  -- `γ` is nonempty, and its last letter is not 0.
  have hγne : γ ≠ [] := by
    intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
  have hγdig : Dig k γ := fun d hd => dig_digits hk y d (List.mem_of_mem_drop (hγ ▸ hd))
  have hγcan : Canon γ := by
    have := canon_digits k y
    rw [← List.take_append_drop (Nat.digits k x).length (Nat.digits k y)] at this
    rw [hγ]; exact canon_of_suffix this
  have hDy' : Nat.digits k (Nat.ofDigits k (α' ++ γ)) = α' ++ γ :=
    digits_ofDigits_of_canon hk (Dig.append hα'dig hγdig) (canon_append_ne_nil hγcan hγne)
  refine ⟨Nat.ofDigits k (α' ++ γ), ⟨?_, ?_⟩, ?_⟩
  · -- The value is positive.
    by_contra h0
    have h0' : Nat.ofDigits k (α' ++ γ) = 0 := by omega
    rw [h0', Nat.digits_zero] at hDy'
    exact hγne (List.append_eq_nil_iff.mp hDy'.symm).2
  · -- It has `u` as a factor.
    rw [hDy', hγ, hy, List.append_assoc, List.drop_append_of_le_length hα]
    exact ⟨α' ++ α.drop (Nat.digits k x).length, β, by simp only [List.append_assoc]⟩
  · -- `encPair k y' xs` also reaches the same state.
    have hle : (Nat.digits k xs).length ≤ (Nat.digits k (Nat.ofDigits k (α' ++ γ))).length := by
      rw [hDy']; simp only [List.length_append]; omega
    have hsub : (Nat.digits k (Nat.ofDigits k (α' ++ γ))).length - (Nat.digits k xs).length
        = (Nat.digits k y).length - (Nat.digits k x).length := by
      rw [hDy']; simp only [List.length_append]; omega
    have hacc := (hN y x).mpr hR
    apply (hN _ xs).mp
    rw [DFA.mem_accepts] at hacc ⊢
    rw [encPair_of_le k _ xs hle, hsub, hDy', List.zip_append hα'len, DFA.eval,
      DFA.evalFrom_of_append, hα'ev]
    rw [hsplit, DFA.eval, DFA.evalFrom_of_append, ← hσ] at hacc
    exact hacc

open U1b in
/-- **The family (E′)**: take $x^*$ by well-foundedness, and exclude the family with the guard complements $\zeta(v)$ attached.
`l ++ u` is $lu$ of the written proof ($X = [lu]$, $a = \lvert lu\rvert$), and `Bp` is $B' = C_u + \lvert f\rvert$ of the written proof. Transitivity is not used. -/
lemma exclFamily [Fintype τ] {N : DFA (ℕ × ℕ) τ} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    (hN : RelRecognizedBy k R N) (hwf : WellFounded R) :
    ∃ (u l f : List ℕ) (Bp : ℕ) (ζ : List ℕ → List ℕ),
      u ≠ [] ∧ Dig k u ∧ Canon u ∧ Dig k l ∧ Dig k f ∧
      (∀ v, Dig k v → Dig k (ζ v) ∧ ζ v ≠ [] ∧ Canon (ζ v ++ f) ∧ (ζ v ++ f).length ≤ Bp) ∧
      ∀ v, Dig k v → ∀ (y : ℕ) (α β : List ℕ), Nat.digits k y = α ++ u ++ β →
        (l ++ u ++ v ++ ζ v ++ f).length ≤ α.length →
          ¬ R y (Nat.ofDigits k (l ++ u ++ v ++ ζ v ++ f)) := by
  classical
  obtain ⟨u, hu0, hud, huc, Cu, hG⟩ := guard N hk
  -- The guard complement (anything for `v` that is not a digit word).
  let ζ : List ℕ → List ℕ := fun v => if h : Dig k v then Classical.choose (hG v h) else [1]
  have hζ : ∀ v (hv : Dig k v), ζ v ≠ [] ∧ Dig k (ζ v) ∧ Canon (ζ v) ∧ (ζ v).length ≤ Cu ∧
      typ N k (u ++ v ++ ζ v) = typ N k u := by
    intro v hv
    simp only [ζ, hv, ↓reduceDIte]
    exact Classical.choose_spec (hG v hv)
  -- A minimal element $x^*$ of $\mathcal F_u$.
  have hne : (Fu k u).Nonempty := by
    refine ⟨Nat.ofDigits k u, ?_, ?_⟩
    · by_contra h0
      have h0' : Nat.ofDigits k u = 0 := by omega
      have := digits_ofDigits_of_canon hk hud huc
      rw [h0', Nat.digits_zero] at this
      exact hu0 this.symm
    · rw [digits_ofDigits_of_canon hk hud huc]
  obtain ⟨xs, ⟨_, hxsF⟩, hmin⟩ := hwf.has_min (Fu k u) hne
  obtain ⟨l, f, hlf⟩ := hxsF
  have hld : Dig k l := fun d hd => dig_digits hk xs d (hlf ▸ by simp [hd])
  have hfd : Dig k f := fun d hd => dig_digits hk xs d (hlf ▸ by simp [hd])
  have hfc : Canon f := by
    have := canon_digits k xs
    rw [← hlf] at this
    exact canon_of_suffix this
  refine ⟨u, l, f, Cu + f.length, ζ, hu0, hud, huc, hld, hfd, ?_, ?_⟩
  · intro v hv
    obtain ⟨h1, h2, h3, h4, -⟩ := hζ v hv
    refine ⟨h2, h1, canon_append h3 hfc, ?_⟩
    simp only [List.length_append]; omega
  · intro v hv y α β hy hlen hR
    obtain ⟨h1, h2, h3, -, h5⟩ := hζ v hv
    have hW : Nat.digits k (Nat.ofDigits k (l ++ u ++ v ++ ζ v ++ f)) = l ++ u ++ v ++ ζ v ++ f := by
      apply digits_ofDigits_of_canon hk
      · exact Dig.append (Dig.append (Dig.append (Dig.append hld hud) hv) h2) hfd
      · have : l ++ u ++ v ++ ζ v ++ f = (l ++ u ++ v) ++ (ζ v ++ f) := by
          simp only [List.append_assoc]
        rw [this]
        exact canon_append_ne_nil (canon_append h3 hfc) (by simp [h1])
    have htyp : typ N k (Nat.digits k (Nat.ofDigits k (l ++ u ++ v ++ ζ v ++ f)))
        = typ N k (Nat.digits k xs) := by
      rw [hW, ← hlf]
      have : l ++ u ++ v ++ ζ v ++ f = l ++ (u ++ v ++ ζ v) ++ f := by simp only [List.append_assoc]
      rw [this, typ_congr_left N k (typ_congr_right N k h5 l) f]
    obtain ⟨y', hy'F, hy'R⟩ := excl_transfer hk hN hu0 huc htyp hy (by rw [hW]; exact hlen) hR
    exact hmin y' hy'F hy'R

end Auto

namespace U1b

/-- The `i`-th letter of the window word is the digit at position `g + i`. -/
lemma wd_getElem {k : ℕ} (hk : 2 ≤ k) (y g w i : ℕ) (hi : i < w) :
    (wd k w (y / k ^ g % k ^ w))[i]'(by simp [wd]; exact hi) = (Nat.digits k y).getD (g + i) 0 := by
  rw [Nat.getD_digits _ _ hk]
  simp only [wd, List.getElem_map, List.getElem_range]
  -- $(y / k^g \bmod k^w) / k^i \bmod k = y / k^{g+i} \bmod k$ ($i < w$).
  have hw : k ^ w = k ^ i * k ^ (w - i) := by rw [← pow_add]; congr 1; omega
  have hdvd : k ∣ k ^ (w - i) := dvd_pow_self k (by omega)
  rw [hw, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdvd, Nat.div_div_eq_div_mul, ← pow_add]

end U1b

open U1b in
/-- If the window $[g, g+w)$ contains $u$, the occurrence lies within the actual digits, at a position $\ge g$. -/
lemma factor_of_window {k : ℕ} (hk : 2 ≤ k) {u : List ℕ} (hu : u ≠ []) (hcan : Canon u) {y g w : ℕ}
    (h : HasFactor u (wd k w (y / k ^ g % k ^ w))) :
    ∃ α β, Nat.digits k y = α ++ u ++ β ∧ g ≤ α.length := by
  obtain ⟨s, t, hst⟩ := h
  have hWlen : (wd k w (y / k ^ g % k ^ w)).length = w := by simp [wd]
  have hlen : s.length + u.length + t.length = w := by
    rw [← hWlen, ← hst]; simp only [List.length_append]
  have hulen : 0 < u.length := List.length_pos_of_ne_nil hu
  -- the `i`-th letter of `u` is the digit of `y` at position `g + |s| + i`.
  have hui : ∀ i (hi : i < u.length), u[i] = (Nat.digits k y).getD (g + s.length + i) 0 := by
    intro i hi
    have h1 : s.length + i < w := by omega
    rw [add_assoc, ← wd_getElem hk y g w (s.length + i) h1]
    simp only [← hst, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hi]
  -- the last letter is not 0, so the end of the occurrence lies within the actual digits.
  set D := Nat.digits k y with hD
  have hlast : u[u.length - 1] ≠ 0 := by
    apply hcan
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hin : g + s.length + (u.length - 1) < D.length := by
    by_contra hcon
    apply hlast
    rw [hui _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  refine ⟨D.take (g + s.length), (D.drop (g + s.length)).drop u.length, ?_, ?_⟩
  · have htake : (D.drop (g + s.length)).take u.length = u := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]; omega
      · intro i h1 h2
        rw [List.getElem_take, List.getElem_drop, hui i h2, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem]
        rfl
    conv_lhs => rw [← List.take_append_drop (g + s.length) D,
      ← List.take_append_drop u.length (D.drop (g + s.length)), htake]
    simp only [List.append_assoc]
  · simp only [List.length_take]; omega

end Collatz.Buchi.R3.H5
