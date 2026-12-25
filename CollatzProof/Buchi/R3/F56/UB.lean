import CollatzProof.Buchi.R3.F56.Statements

/-!
# `restrict_top`, `fam_class`, and `goodPt_of_rel`

Proves `restrict_top`, `fam_class`, and `goodPt_of_rel`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi

/-! ### Parts for `restrict_top`: a component counting the residue modulo `2^c` by Horner from the top (stopping at blanks) -/

/-- Update the residue by a letter of one track (unchanged on a blank `none`). -/
private def f56b_upd (k c : ℕ) (a : Fin (2 ^ c)) : Option ℕ → Fin (2 ^ c)
  | none => a
  | some d => ⟨(k * a.val + d) % 2 ^ c, Nat.mod_lt _ (Nat.two_pow_pos c)⟩

/-- The restricted machine: the state of `A` and the Horner residues from the top of the left and right tracks. -/
private def f56b_dfa {σ : Type*} (k c : ℕ) (A : DFA (Option ℕ × Option ℕ) σ) (D : Set ℕ) :
    DFA (Option ℕ × Option ℕ) (σ × Fin (2 ^ c) × Fin (2 ^ c)) where
  step s ab := (A.step s.1 ab, f56b_upd k c s.2.1 ab.1, f56b_upd k c s.2.2 ab.2)
  start := (A.start, ⟨0, Nat.two_pow_pos c⟩, ⟨0, Nat.two_pow_pos c⟩)
  accept := {s | s.1 ∈ A.accept ∧ s.2.1.val ∈ D ∧ s.2.2.val ∈ D}

private lemma f56b_evalFrom {σ : Type*} (k c : ℕ) (A : DFA (Option ℕ × Option ℕ) σ) (D : Set ℕ)
    (w : List (Option ℕ × Option ℕ)) (s : σ × Fin (2 ^ c) × Fin (2 ^ c)) :
    (f56b_dfa k c A D).evalFrom s w =
      (A.evalFrom s.1 w, (w.map Prod.fst).foldl (f56b_upd k c) s.2.1,
        (w.map Prod.snd).foldl (f56b_upd k c) s.2.2) := by
  induction w generalizing s with
  | nil => rfl
  | cons ab w ih =>
    rw [DFA.evalFrom_cons, ih]
    rfl

private lemma f56b_foldl_none (k c n : ℕ) (a : Fin (2 ^ c)) :
    (List.replicate n (none : Option ℕ)).foldl (f56b_upd k c) a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons]; exact ih

/-- Reducing modulo first and then continuing gives the same final residue. -/
private lemma f56b_foldl_mod (k c : ℕ) : ∀ (L : List ℕ) (x y : ℕ), x % 2 ^ c = y % 2 ^ c →
    (L.foldl (fun x d => k * x + d) x) % 2 ^ c = (L.foldl (fun x d => k * x + d) y) % 2 ^ c := by
  intro L
  induction L with
  | nil => intro x y h; exact h
  | cons e L ihL =>
    intro x y h
    rw [List.foldl_cons, List.foldl_cons]
    apply ihL
    exact Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ h)

private lemma f56b_foldl_some (k c : ℕ) (L : List ℕ) (a : Fin (2 ^ c)) :
    ((L.map some).foldl (f56b_upd k c) a).val =
      (L.foldl (fun x d => k * x + d) a.val) % 2 ^ c := by
  induction L generalizing a with
  | nil => simp [Nat.mod_eq_of_lt a.isLt]
  | cons d L ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.foldl_cons]
    exact f56b_foldl_mod k c L _ _ (Nat.mod_mod _ _)

private lemma f56b_horner (k : ℕ) (L : List ℕ) :
    (L.reverse.foldl (fun x d => k * x + d) 0) = Nat.ofDigits k L := by
  rw [List.foldl_reverse, Nat.ofDigits_eq_foldr]
  congr 1
  funext x y
  rw [Nat.cast_id]
  ring

private lemma f56b_band (k c n y : ℕ) :
    (((TopShort.digUp k y).map some ++ List.replicate n none).foldl (f56b_upd k c)
      ⟨0, Nat.two_pow_pos c⟩).val = y % 2 ^ c := by
  rw [List.foldl_append, f56b_foldl_none, f56b_foldl_some, TopShort.digUp, f56b_horner,
    Nat.ofDigits_digits]

private lemma f56b_fst (k y x : ℕ) :
    (TopShort.encTop k y x).map Prod.fst =
      (TopShort.digUp k y).map some ++
        List.replicate (max (TopShort.digUp k y).length (TopShort.digUp k x).length -
          (TopShort.digUp k y).length) none := by
  unfold TopShort.encTop
  apply List.map_fst_zip
  simp only [List.length_append, List.length_map, List.length_replicate]
  omega

private lemma f56b_snd (k y x : ℕ) :
    (TopShort.encTop k y x).map Prod.snd =
      (TopShort.digUp k x).map some ++
        List.replicate (max (TopShort.digUp k y).length (TopShort.digUp k x).length -
          (TopShort.digUp k x).length) none := by
  unfold TopShort.encTop
  apply List.map_snd_zip
  simp only [List.length_append, List.length_map, List.length_replicate]
  omega

/-- **`restrict_top`**: restricting a relation recognized with most-significant-digit alignment to `D × D`, for a union `D` of classes modulo `2^c`,
still gives a relation recognized by a machine with states `σ × (ℤ/2^c)^2` (Horner from the top, stopping at blanks). -/
theorem restrict_top {σ : Type*} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : TopShort.RelRecognizedTop k R A)
    {D : Set ℕ} {c : ℕ} (hper : ClassUnion D c) :
    ∃ A' : DFA (Option ℕ × Option ℕ) (σ × Fin (2 ^ c) × Fin (2 ^ c)),
      TopShort.RelRecognizedTop k (fun y x => R y x ∧ y ∈ D ∧ x ∈ D) A' := by
  -- The condition on the base is not needed in this construction (accepted in the type)
  have _ : 2 ≤ k := hk
  refine ⟨f56b_dfa k c A D, fun y x => ?_⟩
  rw [DFA.mem_accepts, DFA.eval, f56b_evalFrom]
  show (A.evalFrom A.start (TopShort.encTop k y x) ∈ A.accept ∧
      (((TopShort.encTop k y x).map Prod.fst).foldl (f56b_upd k c)
        ⟨0, Nat.two_pow_pos c⟩).val ∈ D ∧
      (((TopShort.encTop k y x).map Prod.snd).foldl (f56b_upd k c)
        ⟨0, Nat.two_pow_pos c⟩).val ∈ D) ↔ _
  rw [f56b_fst, f56b_snd, f56b_band, f56b_band, ← hper y, ← hper x]
  show _ ↔ R y x ∧ y ∈ D ∧ x ∈ D
  rw [← hA y x, DFA.mem_accepts]
  rfl

/-! ### U2 -/

/-- Even bases: take the fixed lower word to be the low `c` digits of `d0`. -/
private lemma f56b_fam_even {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0) (c d0 : ℕ) :
    TopShort.Fam k (fun y => y % 2 ^ c = d0 % 2 ^ c) := by
  have hd0 : TopShort.Dig k [0] := by intro d hd; simp at hd; omega
  have hd1 : TopShort.Dig k [1] := by intro d hd; simp at hd; omega
  refine ⟨TopShort.lw k c d0, fun _ => [], fun _ => True, [0], [1], 1,
    TopShort.lw_dig (by omega) _ _, fun _ _ => TopShort.Dig.nil k, trivial,
    fun _ _ _ _ => trivial, trivial, trivial, rfl, by simp [Nat.ofDigits], le_rfl, ?_⟩
  intro z _ β _
  have hdvd : 2 ^ c ∣ k ^ c := pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero heven) c
  obtain ⟨r, hr⟩ := hdvd
  have e1 : TopShort.lw k c d0 ++ z ++ [] ++ β = TopShort.lw k c d0 ++ (z ++ β) := by simp
  rw [e1, Nat.ofDigits_append, List.length_append, TopShort.lw_length, TopShort.ofDigits_lw hk,
    pow_add, hr]
  have e2 : d0 % (2 ^ c * r) + 2 ^ c * r * Nat.ofDigits k (z ++ β) + 2 ^ c * r * k ^ (z ++ β).length * 1
      = d0 % (2 ^ c * r) + 2 ^ c * (r * Nat.ofDigits k (z ++ β) + r * k ^ (z ++ β).length) := by ring
  rw [e2, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd d0 (Dvd.intro r rfl)]

/-- Odd bases: a cycle has `k^ℓ ≡ 1` in length and `≡ 0` in value (modulo `2^c`). A connecting word adjusts to `d0`. -/
private lemma f56b_fam_odd {k : ℕ} (hk : 2 ≤ k) (hodd : k % 2 = 1) (c d0 : ℕ) :
    TopShort.Fam k (fun y => y % 2 ^ c = d0 % 2 ^ c) := by
  have : NeZero (2 ^ c) := ⟨by positivity⟩
  have hcop : Nat.Coprime k (2 ^ c) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hodd
  set φ := Nat.totient (2 ^ c) with hφ
  have hφ1 : 1 ≤ φ := Nat.totient_pos.mpr (by positivity)
  set ℓ := φ * (c + 1) with hℓ
  have hkφ : ((k : ZMod (2 ^ c))) ^ φ = 1 := by
    have h := Nat.ModEq.pow_totient hcop
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    simpa using h'
  have hkℓ : ((k : ZMod (2 ^ c))) ^ ℓ = 1 := by rw [hℓ, pow_mul, hkφ, one_pow]
  have h2ℓ : 2 ^ c < k ^ ℓ := by
    calc 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ k ^ (c + 1) := Nat.pow_le_pow_left hk _
      _ ≤ k ^ ℓ := Nat.pow_le_pow_right (by omega) (by rw [hℓ]; nlinarith)
  let u : (ZMod (2 ^ c))ˣ := ZMod.unitOfCoprime k hcop
  have hu : ((u : ZMod (2 ^ c))) = (k : ZMod (2 ^ c)) := ZMod.coe_unitOfCoprime k hcop
  let tgt : List ℕ → ZMod (2 ^ c) := fun z =>
    ((u ^ z.length)⁻¹ : (ZMod (2 ^ c))ˣ) * ((d0 : ZMod (2 ^ c)) - (Nat.ofDigits k z : ℕ)) - 1
  let Lp : List ℕ → Prop := fun β =>
    ((k : ZMod (2 ^ c))) ^ β.length = 1 ∧ ((Nat.ofDigits k β : ℕ) : ZMod (2 ^ c)) = 0
  refine ⟨[], fun z => TopShort.lw k ℓ (tgt z).val, Lp, TopShort.lw k ℓ 0, TopShort.lw k ℓ (2 ^ c),
    1, TopShort.Dig.nil k, fun _ _ => TopShort.lw_dig (by omega) _ _, ?_, ?_, ?_, ?_,
    by simp [TopShort.lw_length], ?_, le_rfl, ?_⟩
  · simp [Lp]
  · rintro β β' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨by rw [List.length_append, pow_add, h1, h1', one_mul], ?_⟩
    rw [Nat.ofDigits_append]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, h2, h2']
    ring
  · refine ⟨by rw [TopShort.lw_length, hkℓ], ?_⟩
    rw [TopShort.ofDigits_lw hk, Nat.zero_mod, Nat.cast_zero]
  · refine ⟨by rw [TopShort.lw_length, hkℓ], ?_⟩
    rw [TopShort.ofDigits_lw hk, Nat.mod_eq_of_lt h2ℓ]
    exact ZMod.natCast_self _
  · rw [TopShort.ofDigits_lw hk, TopShort.ofDigits_lw hk, Nat.zero_mod, Nat.mod_eq_of_lt h2ℓ]
    positivity
  intro z _ β ⟨hβ1, hβ0⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  have e1 : [] ++ z ++ TopShort.lw k ℓ (tgt z).val ++ β =
      z ++ (TopShort.lw k ℓ (tgt z).val ++ β) := by simp
  have ht : (tgt z).val < k ^ ℓ := lt_trans (ZMod.val_lt _) h2ℓ
  rw [e1, Nat.ofDigits_append, Nat.ofDigits_append, TopShort.ofDigits_lw hk,
    Nat.mod_eq_of_lt ht]
  simp only [List.length_append, TopShort.lw_length, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_one, pow_add, hkℓ, hβ1, hβ0, ZMod.natCast_zmod_val]
  have hinv : (((u ^ z.length)⁻¹ : (ZMod (2 ^ c))ˣ) : ZMod (2 ^ c)) *
      ((k : ZMod (2 ^ c))) ^ z.length = 1 := by
    rw [← hu, ← Units.val_pow_eq_pow_val, Units.inv_mul]
  simp only [tgt]
  linear_combination ((d0 : ZMod (2 ^ c)) - (Nat.ofDigits k z : ℕ)) * hinv

/-- **`fam_class`**: a single class modulo `2^c` contains a family (`TopShort.Fam`) (every base `k ≥ 2`). -/
theorem fam_class {k : ℕ} (hk : 2 ≤ k) (c d0 : ℕ) :
    TopShort.Fam k (fun y => y % 2 ^ c = d0 % 2 ^ c) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact f56b_fam_even hk h c d0
  · exact f56b_fam_odd hk h c d0

/-- **`goodPt_of_rel`**: the form of `goodPt_of_ascent` without the descent line (`rel_iter_chain`). -/
theorem goodPt_of_rel {σ : Type*} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : TopShort.RelRecognizedTop k R A)
    {y Y Λ : ℕ} (hy : y ≠ 0) (hgrow : k ^ (Λ + 1) * y ≤ Y)
    (hK : TopShort.KillAll k A (TopShort.lw k Λ Y)) (hR : R Y y) : TopShort.GoodPt k A y := by
  have hlen := TopShort.len_add_le hk hy hgrow
  obtain ⟨hw, hω, hωlen, ⟨hne, hlast⟩, hYeq⟩ :=
    TopShort.decomp hk (y := Y) (x := y) hy (by omega)
  set H := (Nat.digits k Y).length - (Nat.digits k y).length with hH
  set w := (Nat.digits k Y).take H with hwdef
  set ωL := (Nat.digits k Y).drop H with hωdef
  have hR' : R (Nat.ofDigits k (w ++ ωL)) y := by rw [← hYeq]; exact hR
  have hacc := (TopShort.rel_iff_acc hk hA hω hωlen hne hlast hw).mp hR'
  refine ⟨ωL, hω, hωlen, ⟨hne, hlast⟩, ?_⟩
  by_contra hng
  have hkill := hK _ hng
  have hΛH : Λ ≤ H := by omega
  have hwsplit : w = TopShort.lw k Λ Y ++ w.drop Λ := by
    have e1 : w.take Λ = TopShort.lw k Λ Y := by
      rw [hwdef, List.take_take, min_eq_left hΛH]
      exact TopShort.take_digits_eq_lw hk (by omega)
    rw [← e1, List.take_append_drop]
  have := hkill (w.drop Λ) (hw.drop Λ)
  rw [← hwsplit] at this
  exact this hacc


end Collatz.Buchi.R3.F56
