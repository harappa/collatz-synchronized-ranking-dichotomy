import CollatzProof.Buchi.R3.H4.Defs

/-!
# Implementation `U_U3` of `R3/H4`: tail machines for least-significant-digit alignment

No `sorry`. Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H4.UU3`.

* `killL_ext`: kill the states that are not good one at a time (`TopShort.kill_ext_finset` rewritten to work from the least significant digit;
  killing words are added below, and killing is preserved by adding below).
* `lrich_of_goodPtL`: after a good state `q`, fix the upper part `v`, and for each middle part `z` choose one lower complement for each
  "set of states that reach acceptance after reading `z ++ v`" (the sets of states are finitely many, so the length is bounded).
* `goodPtL_of_top`: the digits of `y` = the lower `m` digits + `K'`. If the state after reading the lower `|x|` digits aligned with `x` is not good,
  `K'` kills it, contradicting acceptance.
* `no_wf_of_lrich`: `{x | {y | R y x} is rich}` is nonempty; if the relation is well-founded it has a minimal element, contradicting the hypothesis.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

namespace UU3

/-- Adding a word below preserves killing. -/
lemma killsL_mono {τ : Type u} {k : ℕ} (N : DFA (ℕ × ℕ) τ) {q : τ} {w z : List ℕ}
    (h : killsL k N q w) (hz : Dig k z) : killsL k N q (z ++ w) := by
  intro φ hφ hacc
  exact h (φ ++ z) (hφ.append hz) (by simpa [List.append_assoc] using hacc)

/-- Adding a word below keeps the most significant digit nonzero. -/
lemma nzLast_append {z w : List ℕ} (h : NzLast w) : NzLast (z ++ w) := by
  obtain ⟨hne, hl⟩ := h
  have hne' : z ++ w ≠ [] := by simp [hne]
  exact ⟨hne', by rw [List.getLast_append_of_ne_nil hne' hne]; exact hl⟩

lemma nzLast_one : NzLast [1] := ⟨by simp, by simp⟩

lemma dig_one {k : ℕ} (hk : 2 ≤ k) : Dig k [1] := by
  intro d hd; simp at hd; omega

/-- An extension downward that kills finitely many states that are not good at once. -/
lemma killL_ext_finset {τ : Type u} {k : ℕ} (N : DFA (ℕ × ℕ) τ) (s : Finset τ)
    (hs : ∀ q ∈ s, ¬ goodL k N q) :
    ∀ w, Dig k w → NzLast w → ∃ z, Dig k z ∧ ∀ q ∈ s, killsL k N q (z ++ w) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro w _ _; exact ⟨[], Dig.nil k, by simp⟩
  | insert q s hqs ih =>
    intro w hw hnz
    obtain ⟨z1, hz1, hK1⟩ := ih (fun q' hq' => hs q' (Finset.mem_insert_of_mem hq')) w hw hnz
    have hng := hs q (Finset.mem_insert_self q s)
    unfold goodL at hng
    push Not at hng
    obtain ⟨z2, hz2, hK2⟩ := hng (z1 ++ w) (hz1.append hw) (nzLast_append hnz)
    refine ⟨z2 ++ z1, hz2.append hz1, ?_⟩
    intro q' hq'
    rcases Finset.mem_insert.mp hq' with rfl | hq'
    · intro φ hφ hacc
      exact hK2 φ hφ (by simpa [List.append_assoc] using hacc)
    · simpa [List.append_assoc] using killsL_mono N (hK1 q' hq') hz2

/-- A digit word (most significant digit nonzero) is recovered as the digit sequence of its value. -/
lemma digits_ofDigits_nz {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hw : Dig k w) (hnz : NzLast w) :
    Nat.digits k (Nat.ofDigits k w) = w := by
  apply Nat.digits_ofDigits k (by omega) w hw
  intro h
  obtain ⟨h', hl⟩ := hnz
  exact hl

/-- If the digits of `y` are `u ++ r` (`u` of the same length as `x`), the pair word is `zip u (the digits of x)` followed by a sequence of `(d, 0)`. -/
lemma encPair_split {k : ℕ} {y x : ℕ} {u r : List ℕ} (hy : Nat.digits k y = u ++ r)
    (hu : u.length = (Nat.digits k x).length) :
    encPair k y x = List.zip u (Nat.digits k x) ++ r.map (fun d => (d, 0)) := by
  symm
  apply eq_encPair_of_tracks (i := 0) (j := r.length) _ _ (Or.inl rfl)
  · rw [List.map_append, List.map_fst_zip (by omega), List.map_map, hy]
    simp [Function.comp_def]
  · rw [List.map_append, List.map_snd_zip (by omega), List.map_map]
    simp [Function.comp_def]

/-- Splitting acceptance: acceptance of the pair word `zip u (the digits of x) ++ r.map (·,0)` is acceptance of the tail from the state after reading. -/
lemma accepts_split {τ : Type u} (N : DFA (ℕ × ℕ) τ) (a : List (ℕ × ℕ)) (r : List ℕ) :
    a ++ r.map (fun d => (d, 0)) ∈ N.accepts ↔ accL N (N.evalFrom N.start a) r := by
  rw [DFA.mem_accepts]
  unfold DFA.eval accL
  rw [DFA.evalFrom_of_append]

end UU3

open UU3

/-- A word with nonzero top digit extends upward to a word killing every state that is not good (the least-significant-digit form of `TopShort.kill_ext_finset`). -/
theorem killL_ext {τ : Type u} [Fintype τ] {k : ℕ} (N : DFA (ℕ × ℕ) τ) :
    ∀ w, Dig k w → NzLast w → ∃ z, Dig k z ∧ KillAllL k N (z ++ w) := by
  classical
  intro w hw hnz
  obtain ⟨z, hz, hK⟩ := killL_ext_finset N (Finset.univ.filter (fun q => ¬ goodL k N q))
    (fun q hq => (Finset.mem_filter.mp hq).2) w hw hnz
  exact ⟨z, hz, fun q hq => hK q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)⟩

theorem lrich_univ {k : ℕ} (hk : 2 ≤ k) : LRich k (Set.univ : Set ℕ) :=
  ⟨fun _ => [], [1], 0, dig_one hk, nzLast_one, fun _ _ => ⟨Dig.nil k, le_rfl⟩,
    fun _ _ => Set.mem_univ _⟩

/-- The set below a good point is rich (the length of the complement is made bounded by choosing it for each set of states). -/
theorem lrich_of_goodPtL {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) {x : ℕ} (hx : GoodPtL k N x) :
    LRich k {y | R y x} := by
  classical
  obtain ⟨u, hu, hul, hgood⟩ := hx
  set q := N.evalFrom N.start (List.zip u (Nat.digits k x)) with hq
  obtain ⟨v, hv, hvnz, hgv⟩ := hgood
  -- For each set of states `S`, choose one lower word that leads from `q` into `S`
  have hS : ∀ S : Set τ, ∃ φ : List ℕ, Dig k φ ∧
      ((∃ φ' : List ℕ, Dig k φ' ∧ N.evalFrom q (φ'.map (fun d => (d, 0))) ∈ S) →
        N.evalFrom q (φ.map (fun d => (d, 0))) ∈ S) := by
    intro S
    by_cases h : ∃ φ' : List ℕ, Dig k φ' ∧ N.evalFrom q (φ'.map (fun d => (d, 0))) ∈ S
    · obtain ⟨φ', hφ', hS'⟩ := h
      exact ⟨φ', hφ', fun _ => hS'⟩
    · exact ⟨[], Dig.nil k, fun h' => absurd h' h⟩
  choose ψ hψd hψ using hS
  obtain ⟨Bψ, hB⟩ := (Set.finite_range (fun S => (ψ S).length)).bddAbove
  let Sz : List ℕ → Set τ := fun z => {p | accL N p (z ++ v)}
  refine ⟨fun z => u ++ ψ (Sz z), v, u.length + Bψ, hv, hvnz, ?_, ?_⟩
  · intro z _
    refine ⟨hu.append (hψd _), ?_⟩
    have : (ψ (Sz z)).length ≤ Bψ := hB ⟨Sz z, rfl⟩
    simp only [List.length_append]; omega
  · intro z hz
    obtain ⟨φ, hφ, hacc⟩ := hgv z hz
    have hin : N.evalFrom q ((ψ (Sz z)).map (fun d => (d, 0))) ∈ Sz z := by
      apply hψ
      refine ⟨φ, hφ, ?_⟩
      show accL N _ (z ++ v)
      unfold accL at hacc ⊢
      rw [List.append_assoc, List.map_append, DFA.evalFrom_of_append] at hacc
      exact hacc
    have hacc2 : accL N q (ψ (Sz z) ++ z ++ v) := by
      unfold accL
      rw [List.append_assoc, List.map_append, DFA.evalFrom_of_append]
      exact hin
    -- The digits of `y`
    have hdig : Dig k (u ++ ψ (Sz z) ++ z ++ v) :=
      ((hu.append (hψd _)).append hz).append hv
    have hnz' : NzLast (u ++ ψ (Sz z) ++ z ++ v) := by
      have := nzLast_append (z := u ++ ψ (Sz z) ++ z) hvnz
      simpa [List.append_assoc] using this
    have hdy := digits_ofDigits_nz hk hdig hnz'
    have hdy' : Nat.digits k (Nat.ofDigits k (u ++ ψ (Sz z) ++ z ++ v)) =
        u ++ (ψ (Sz z) ++ z ++ v) := by rw [hdy]; simp [List.append_assoc]
    show R (Nat.ofDigits k (u ++ ψ (Sz z) ++ z ++ v)) x
    apply (hN _ x).mp
    rw [encPair_split hdy' hul, accepts_split, ← hq]
    simpa [List.append_assoc] using hacc2

/-- If the upper digits are exactly a killing word `K'` and its window lies in the part not aligned with `x` (`m ≥ |x|`), then `x` is a good point. -/
theorem goodPtL_of_top {τ : Type u} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) {K' : List ℕ} (hK : KillAllL k N K')
    (hKd : Dig k K') (hnz : NzLast K') {x y m : ℕ} (hm : (Nat.digits k x).length ≤ m)
    (hy1 : Nat.ofDigits k K' * k ^ m ≤ y) (hy2 : y < (Nat.ofDigits k K' + 1) * k ^ m)
    (hR : R y x) : GoodPtL k N x := by
  have hdiv : y / k ^ m = Nat.ofDigits k K' := Nat.div_eq_of_lt_le hy1 hy2
  set w := lw k m y ++ K' with hw
  have hwd : Dig k w := (lw_dig (by omega) m y).append hKd
  have hwv : Nat.ofDigits k w = y := by
    rw [hw, Nat.ofDigits_append, ofDigits_lw hk, lw_length, ← hdiv, Nat.mod_add_div]
  have hdy : Nat.digits k y = w := by
    rw [← hwv]; exact digits_ofDigits_nz hk hwd (nzLast_append hnz)
  set ℓ := (Nat.digits k x).length with hℓ
  have hwl : ℓ ≤ w.length := by
    rw [hw, List.length_append, lw_length]; omega
  have hsplit : Nat.digits k y = w.take ℓ ++ w.drop ℓ := by rw [hdy, List.take_append_drop]
  have hul : (w.take ℓ).length = ℓ := by rw [List.length_take]; omega
  have hdrop : w.drop ℓ = (lw k m y).drop ℓ ++ K' := by
    rw [hw, List.drop_append_of_le_length (by rw [lw_length]; exact hm)]
  refine ⟨w.take ℓ, hwd.take ℓ, hul, ?_⟩
  by_contra hng
  have hacc := (hN y x).mpr hR
  rw [encPair_split hsplit hul, accepts_split, hdrop] at hacc
  exact hK _ hng _ ((lw_dig (by omega) m y).drop ℓ) hacc

/-- In the form written from the least significant digit: if every rich set contains a point whose set below is rich, the relation is not well-founded. -/
theorem no_wf_of_lrich {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    (h : ∀ D, LRich k D → ∃ x ∈ D, LRich k {y | R y x}) : ¬ WellFounded R := by
  intro hwf
  obtain ⟨x0, -, hx0⟩ := h _ (lrich_univ hk)
  obtain ⟨x, hxS, hmin⟩ := hwf.has_min {x | LRich k {y | R y x}} ⟨x0, hx0⟩
  obtain ⟨y, hy, hyr⟩ := h _ hxS
  exact hmin y hyr hy

end Collatz.Buchi.R3.H4
