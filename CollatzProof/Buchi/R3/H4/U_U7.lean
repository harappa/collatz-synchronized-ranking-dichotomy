import CollatzProof.Buchi.R3.H4.Defs

/-!
# Implementation `U_U7` of `R3/H4`: bounded families for leading-digit alignment, and from a landing with waiting to a good point

Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H4.UU7`.
`famB_univ` is `TopShort.fam_univ` with complement length 0 and `Lp = Dig k` added.
`famB_of_goodPt` is `TopShort.fam_of_goodPt` with the complement chosen anew for each `Sb A (w0 ++ z)`
(`Sb_append_congr`; `Set σ` is finite, so the length is bounded). `wait_chain` and `goodPt_of_ascent_wait` are proved as before.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

namespace UU7

/-- Choosing complements anew: starting from `w0`, if every `z` has a complement returning `Sb` to `w0`, then
complements of uniformly bounded length can be chosen (the complement is determined by `Sb A (w0 ++ z)` only). -/
theorem bounded_compl {σ : Type u} [Finite σ] {k : ℕ} {A : DFA (Option ℕ × Option ℕ) σ}
    {w0 : List ℕ}
    (hrec : ∀ z, Dig k z → ∃ c, Dig k c ∧ Sb A (w0 ++ z ++ c) = Sb A w0) :
    ∃ (c : List ℕ → List ℕ) (B : ℕ), ∀ z, Dig k z →
      Dig k (c z) ∧ (c z).length ≤ B ∧ Sb A (w0 ++ z ++ c z) = Sb A w0 := by
  classical
  -- For each `S : Set σ`, if some `z` has `Sb A (w0 ++ z) = S`, choose one complement for it
  have hS : ∀ S : Set σ, ∃ c : List ℕ, ∀ z, Dig k z → Sb A (w0 ++ z) = S →
      Dig k c ∧ Sb A (w0 ++ z ++ c) = Sb A w0 := by
    intro S
    by_cases h : ∃ z0, Dig k z0 ∧ Sb A (w0 ++ z0) = S
    · obtain ⟨z0, hz0, hS0⟩ := h
      obtain ⟨c, hc, hcS⟩ := hrec z0 hz0
      refine ⟨c, fun z _ hSz => ⟨hc, ?_⟩⟩
      rw [Sb_append_congr (hSz.trans hS0.symm) c]
      exact hcS
    · exact ⟨[], fun z hz hSz => absurd ⟨z, hz, hSz⟩ h⟩
  choose C hC using hS
  obtain ⟨B, hB⟩ := (Set.finite_range (fun S : Set σ => (C S).length)).bddAbove
  refine ⟨fun z => C (Sb A (w0 ++ z)), B, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hC (Sb A (w0 ++ z)) z hz rfl
  exact ⟨h1, hB ⟨_, rfl⟩, h2⟩

/-- The core of the families (the bounded version of `TopShort.fam_of_loops`). -/
theorem famB_of_loops {σ : Type u} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A) {x : ℕ}
    {ωL : List ℕ} (hω : Dig k ωL) (hlen : ωL.length = (Nat.digits k x).length) (hne : ωL ≠ [])
    (hlast : ωL.getLast hne ≠ 0) {w0 : List ℕ} (hw0 : Dig k w0)
    (hacc : acc A (A.evalFrom A.start (headW k ωL x)) w0)
    (c : List ℕ → List ℕ) (Bc : ℕ)
    (hc : ∀ z, Dig k z → Dig k (c z) ∧ (c z).length ≤ Bc ∧ Sb A (w0 ++ z ++ c z) = Sb A w0)
    {β₁ β₂ : List ℕ} (h₁ : Dig k β₁) (h₂ : Dig k β₂) (hl : β₁.length = β₂.length)
    (hlt : Nat.ofDigits k β₁ < Nat.ofDigits k β₂)
    (hloop₁ : ∀ u, Sb A u = Sb A w0 → Sb A (u ++ β₁) = Sb A w0)
    (hloop₂ : ∀ u, Sb A u = Sb A w0 → Sb A (u ++ β₂) = Sb A w0) :
    FamB k (fun y => R y x) := by
  let Lp : List ℕ → Prop := fun β => Dig k β ∧ ∀ u, Sb A u = Sb A w0 → Sb A (u ++ β) = Sb A w0
  refine ⟨Bc, w0, c, Lp, β₁, β₂, Nat.ofDigits k ωL, hw0,
    fun z hz => ⟨(hc z hz).1, (hc z hz).2.1⟩,
    ⟨Dig.nil k, fun u hu => by rw [List.append_nil]; exact hu⟩, ?_, ⟨h₁, hloop₁⟩, ⟨h₂, hloop₂⟩,
    hl, hlt, ofDigits_pos_of_getLast hk hne hlast, fun β hβ => hβ.1, ?_⟩
  · rintro β β' ⟨hd, hb⟩ ⟨hd', hb'⟩
    exact ⟨hd.append hd', fun u hu => by rw [← List.append_assoc]; exact hb' _ (hb u hu)⟩
  intro z hz β ⟨hβd, hβ⟩
  set W := w0 ++ z ++ c z ++ β with hW
  have hWd : Dig k W := ((hw0.append hz).append (hc z hz).1).append hβd
  have hSW : Sb A W = Sb A w0 := hβ _ (hc z hz).2.2
  have hmem : acc A (A.evalFrom A.start (headW k ωL x)) W := by
    have : A.evalFrom A.start (headW k ωL x) ∈ Sb A W := by rw [hSW]; exact hacc
    exact this
  have hR := (rel_iff_acc hk hA hω hlen hne hlast hWd).mpr hmem
  rw [Nat.ofDigits_append] at hR
  exact hR

end UU7

open Collatz.Buchi.AutoWF

theorem famB_univ {k : ℕ} (hk : 2 ≤ k) : FamB k (fun _ => True) := by
  have hd0 : Dig k [0] := by intro d hd; simp at hd; omega
  have hd1 : Dig k [1] := by intro d hd; simp at hd; omega
  refine ⟨0, [], fun _ => [], Dig k, [0], [1], 1, Dig.nil k,
    fun _ _ => ⟨Dig.nil k, le_rfl⟩, Dig.nil k, fun _ _ h h' => h.append h', hd0, hd1, rfl, ?_,
    le_rfl, fun _ h => h, fun _ _ _ _ => trivial⟩
  simp [Nat.ofDigits]

/-- `TopShort.fam_of_goodPt` with the complement chosen anew for each `Sb A (w0 ++ z)`, making the length bounded. -/
theorem famB_of_goodPt {σ : Type u} [Finite σ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A) {x : ℕ}
    (hx : GoodPt k A x) : FamB k (fun y => R y x) := by
  obtain ⟨ωL, hω, hlen, ⟨hne, hlast⟩, hgood⟩ := hx
  obtain ⟨w0, hw0, hacc, hrec⟩ := good_rec hgood
  obtain ⟨c, Bc, hc⟩ := UU7.bounded_compl hrec
  have hd0 : Dig k [0] := by intro d hd; simp at hd; omega
  have hd1 : Dig k [1] := by intro d hd; simp at hd; omega
  set L₁ := [0] ++ c [0] with hL₁
  set L₂ := [1] ++ c [1] with hL₂
  have hL₁d : Dig k L₁ := hd0.append (hc [0] hd0).1
  have hL₂d : Dig k L₂ := hd1.append (hc [1] hd1).1
  have hloopL : ∀ L, (L = L₁ ∨ L = L₂) → ∀ u, Sb A u = Sb A w0 → Sb A (u ++ L) = Sb A w0 := by
    intro L hL u hu
    rw [Sb_append_congr hu L]
    rcases hL with rfl | rfl
    · rw [hL₁, ← List.append_assoc]; exact (hc [0] hd0).2.2
    · rw [hL₂, ← List.append_assoc]; exact (hc [1] hd1).2.2
  have hloop2 : ∀ L L', (L = L₁ ∨ L = L₂) → (L' = L₁ ∨ L' = L₂) →
      ∀ u, Sb A u = Sb A w0 → Sb A (u ++ (L ++ L')) = Sb A w0 := by
    intro L L' hL hL' u hu
    rw [← List.append_assoc]
    exact hloopL L' hL' _ (hloopL L hL u hu)
  have hmod1 : Nat.ofDigits k (L₁ ++ L₂) % k = 0 := by
    have e : Nat.ofDigits k (L₁ ++ L₂) = 0 + k * Nat.ofDigits k (c [0] ++ L₂) := by
      rw [hL₁]; exact Nat.ofDigits_cons
    rw [e, Nat.add_mul_mod_self_left, Nat.zero_mod]
  have hmod2 : Nat.ofDigits k (L₂ ++ L₁) % k = 1 := by
    have e : Nat.ofDigits k (L₂ ++ L₁) = 1 + k * Nat.ofDigits k (c [1] ++ L₁) := by
      rw [hL₂]; exact Nat.ofDigits_cons
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hne' : Nat.ofDigits k (L₁ ++ L₂) ≠ Nat.ofDigits k (L₂ ++ L₁) := by
    intro h; rw [h] at hmod1; omega
  have hlen' : (L₁ ++ L₂).length = (L₂ ++ L₁).length := by simp; omega
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact UU7.famB_of_loops hk hA hω hlen hne hlast hw0 hacc c Bc hc (hL₁d.append hL₂d)
      (hL₂d.append hL₁d) hlen' hlt (hloop2 _ _ (Or.inl rfl) (Or.inr rfl))
      (hloop2 _ _ (Or.inr rfl) (Or.inl rfl))
  · exact UU7.famB_of_loops hk hA hω hlen hne hlast hw0 hacc c Bc hc (hL₂d.append hL₁d)
      (hL₁d.append hL₂d) hlen'.symm hlt (hloop2 _ _ (Or.inr rfl) (Or.inl rfl))
      (hloop2 _ _ (Or.inl rfl) (Or.inr rfl))

/-- The chain with waiting: advancing by `(D_K)` while `t ≤ M - K`, one gets a time `t*` in `(M-K, M]` with `T^[t*] y ≺ y`. -/
theorem wait_chain {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    {K : ℕ} {E : Set ℕ} (hD : DescWaitOff R K E) (y M : ℕ) (hKM : K ≤ M)
    (hgood : ∀ i, i + K ≤ M → 2 < T^[i] y ∧ T^[i] y ∉ E) :
    ∃ t, M < t + K ∧ t ≤ M ∧ R (T^[t] y) y := by
  -- Strong induction: proceeding from "at time s (s + K ≤ M), T^[s] y ≺ y or s = 0"
  have key : ∀ n, ∀ s, M - s = n → s + K ≤ M → (s = 0 ∨ R (T^[s] y) y) →
      ∃ t, M < t + K ∧ t ≤ M ∧ R (T^[t] y) y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs hsK hR
      obtain ⟨h2, hE⟩ := hgood s hsK
      obtain ⟨j, hj1, hjK, hRj⟩ := hD _ h2 hE
      have hRj' : R (T^[s + j] y) (T^[s] y) := by
        rw [Nat.add_comm, Function.iterate_add_apply]; exact hRj
      have hR' : R (T^[s + j] y) y := by
        rcases hR with rfl | hR
        · simpa using hRj'
        · exact htrans _ _ _ hRj' hR
      by_cases hlt : s + j + K ≤ M
      · exact ih (M - (s + j)) (by omega) (s + j) rfl hlt (Or.inr hR')
      · exact ⟨s + j, by omega, by omega, hR'⟩
  exact key (M - 0) 0 rfl (by omega) (Or.inl rfl)

/-- `goodPt_of_ascent_E` with waiting. If the last `d ≥ K` steps are even and, for every `j < K`,
the lower `Λ` digits of `2^j T^M y` form a killing word, then `y` is a good point. -/
theorem goodPt_of_ascent_wait {σ : Type u} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A)
    (htrans : ∀ x y z, R x y → R y z → R x z) {K : ℕ} (hK1 : 1 ≤ K) {E : Set ℕ}
    (hD : DescWaitOff R K E) {y M Λ d : ℕ} (hKd : K ≤ d) (hdM : d ≤ M) (hy : 3 * 2 ^ M ≤ y)
    (hgrow : k ^ (Λ + 1) * y ≤ T^[M] y)
    (heven : ∀ i, M - d ≤ i → i ≤ M → T^[i] y = 2 ^ (M - i) * T^[M] y)
    (hKill : ∀ j, j < K → KillAll k A (lw k Λ (2 ^ j * T^[M] y)))
    (hEy : ∀ i, i < M → T^[i] y ∉ E) : GoodPt k A y := by
  have hgood : ∀ i, i + K ≤ M → 2 < T^[i] y ∧ T^[i] y ∉ E := by
    intro i hi
    refine ⟨?_, hEy i (by omega)⟩
    have h1 := le_two_pow_T_iter i y
    have h2 : 2 ^ i ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_contra hc
    push Not at hc
    have : 2 ^ i * T^[i] y ≤ 2 ^ M * 2 := Nat.mul_le_mul h2 hc
    have := Nat.one_le_two_pow (n := M)
    omega
  obtain ⟨t, ht1, ht2, hRt⟩ := wait_chain htrans hD y M (by omega) hgood
  have hYeq : T^[t] y = 2 ^ (M - t) * T^[M] y := heven t (by omega) ht2
  have hjK : M - t < K := by omega
  set Y := T^[t] y with hY
  have hgrowY : k ^ (Λ + 1) * y ≤ Y := by
    rw [hYeq]
    exact hgrow.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow))
  have hKY : KillAll k A (lw k Λ Y) := by rw [hYeq]; exact hKill _ hjK
  have hy0 : y ≠ 0 := by have := Nat.one_le_two_pow (n := M); omega
  have hlen := len_add_le hk hy0 hgrowY
  obtain ⟨hw, hω, hωlen, ⟨hne, hlast⟩, hYeq'⟩ := decomp hk (y := Y) (x := y) hy0 (by omega)
  set H := (Nat.digits k Y).length - (Nat.digits k y).length with hH
  set w := (Nat.digits k Y).take H with hwdef
  set ωL := (Nat.digits k Y).drop H with hωdef
  have hR : R (Nat.ofDigits k (w ++ ωL)) y := by rw [← hYeq']; exact hRt
  have hacc := (rel_iff_acc hk hA hω hωlen hne hlast hw).mp hR
  refine ⟨ωL, hω, hωlen, ⟨hne, hlast⟩, ?_⟩
  by_contra hng
  have hkill := hKY _ hng
  have hΛH : Λ ≤ H := by omega
  have hwsplit : w = lw k Λ Y ++ w.drop Λ := by
    have e1 : w.take Λ = lw k Λ Y := by
      rw [hwdef, List.take_take, min_eq_left hΛH]
      exact take_digits_eq_lw hk (by omega)
    rw [← e1, List.take_append_drop]
  have := hkill (w.drop Λ) (hw.drop Λ)
  rw [← hwsplit] at this
  exact this hacc

end Collatz.Buchi.R3.H4
