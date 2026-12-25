/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_A1a`: encodings and residual languages (the Myhill–Nerode frame of `LexMax.aff_lb1`).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UA1a`.

* `encPair_lift`: for low `L` digits `(r, s)` (`r, s < 2^L`) and high part `(y, x) ≠ (0, 0)`, the pair word is the low word (length `L`) then that of `(y, x)`.
* `residual_eq`: two prefixes reaching the same state on the low words give the same answer for every high part `(y, x) ≠ (0, 0)`.
* `distinguish_card`: the size of a set of prefixes pairwise separated by high words is at most the number of states.
-/
import CollatzProof.Buchi.R3.LexMax.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

namespace UA1a

/-- The digit sequence of a number whose low `L` digits are `r` (`r < 2^L`) and whose high part is `y ≠ 0`. -/
theorem digits_lift (L r y : ℕ) (hr : r < 2 ^ L) (hy : y ≠ 0) :
    Nat.digits 2 (r + 2 ^ L * y) = padTo L (Nat.digits 2 r) ++ Nat.digits 2 y := by
  have hlen : (Nat.digits 2 r).length ≤ L := (Nat.digits_length_le_iff (by norm_num) r).2 hr
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (k := L - (Nat.digits 2 r).length)
    (m := y) (n := r) (by norm_num) (Nat.pos_of_ne_zero hy)
  rw [show (Nat.digits 2 r).length + (L - (Nat.digits 2 r).length) = L by omega] at h
  rw [← h, padTo]

/-- One track: the low digits padded to length `L`, followed by the digits of `y` padded with `i` zeros, are the 0-padded digits of `r + 2^L y`. -/
theorem track_lift (L r y i : ℕ) (hr : r < 2 ^ L) :
    padTo L (Nat.digits 2 r) ++ (Nat.digits 2 y ++ List.replicate i 0) =
      Nat.digits 2 (r + 2 ^ L * y) ++
        List.replicate (if y = 0 then L - (Nat.digits 2 r).length + i else i) 0 := by
  by_cases hy : y = 0
  · subst hy
    simp only [Nat.digits_zero, List.nil_append, mul_zero, add_zero, ↓reduceIte, padTo,
      List.append_assoc, List.replicate_add]
  · simp only [hy, ↓reduceIte]
    rw [digits_lift L r y hr hy, List.append_assoc]

theorem lowWord_fst (L r s : ℕ) (hr : r < 2 ^ L) (hs : s < 2 ^ L) :
    (lowWord L r s).map Prod.fst = padTo L (Nat.digits 2 r) := by
  have h1 := (Nat.digits_length_le_iff (by norm_num) r).2 hr
  have h2 := (Nat.digits_length_le_iff (by norm_num) s).2 hs
  unfold lowWord
  rw [List.map_fst_zip]
  simp only [length_padTo]
  omega

theorem lowWord_snd (L r s : ℕ) (hr : r < 2 ^ L) (hs : s < 2 ^ L) :
    (lowWord L r s).map Prod.snd = padTo L (Nat.digits 2 s) := by
  have h1 := (Nat.digits_length_le_iff (by norm_num) r).2 hr
  have h2 := (Nat.digits_length_le_iff (by norm_num) s).2 hs
  unfold lowWord
  rw [List.map_snd_zip]
  simp only [length_padTo]
  omega

end UA1a

open UA1a in
theorem encPair_lift (L r s y x : ℕ) (hr : r < 2 ^ L) (hs : s < 2 ^ L) (h : y ≠ 0 ∨ x ≠ 0) :
    encPair 2 (r + 2 ^ L * y) (s + 2 ^ L * x) = lowWord L r s ++ encPair 2 y x := by
  set i := max (Nat.digits 2 y).length (Nat.digits 2 x).length - (Nat.digits 2 y).length with hi
  set j := max (Nat.digits 2 y).length (Nat.digits 2 x).length - (Nat.digits 2 x).length with hj
  have h1 : (lowWord L r s ++ encPair 2 y x).map Prod.fst =
      Nat.digits 2 (r + 2 ^ L * y) ++
        List.replicate (if y = 0 then L - (Nat.digits 2 r).length + i else i) 0 := by
    rw [List.map_append, lowWord_fst L r s hr hs, map_fst_encPair, track_lift L r y i hr]
  have h2 : (lowWord L r s ++ encPair 2 y x).map Prod.snd =
      Nat.digits 2 (s + 2 ^ L * x) ++
        List.replicate (if x = 0 then L - (Nat.digits 2 s).length + j else j) 0 := by
    rw [List.map_append, lowWord_snd L r s hr hs, map_snd_encPair, track_lift L s x j hs]
  refine (eq_encPair_of_tracks h1 h2 ?_).symm
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by tauto
    right
    simp only [hx, ↓reduceIte, hj, hy, Nat.digits_zero, List.length_nil]
    omega
  · by_cases hx : x = 0
    · left
      simp only [hy, ↓reduceIte, hi, hx, Nat.digits_zero, List.length_nil]
      omega
    · simp only [hy, hx, ↓reduceIte]
      omega

theorem residual_eq {σ : Type*} (M : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop) (hM : RelRecognizedBy 2 R M)
    (L r s r' s' : ℕ) (hr : r < 2 ^ L) (hs : s < 2 ^ L) (hr' : r' < 2 ^ L) (hs' : s' < 2 ^ L)
    (heq : M.eval (lowWord L r s) = M.eval (lowWord L r' s')) (y x : ℕ) (h : y ≠ 0 ∨ x ≠ 0) :
    R (r + 2 ^ L * y) (s + 2 ^ L * x) ↔ R (r' + 2 ^ L * y) (s' + 2 ^ L * x) := by
  rw [← hM (r + 2 ^ L * y), ← hM (r' + 2 ^ L * y), encPair_lift L r s y x hr hs h,
    encPair_lift L r' s' y x hr' hs' h, DFA.mem_accepts, DFA.mem_accepts]
  unfold DFA.eval at heq ⊢
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, heq]

theorem distinguish_card {σ : Type*} [Fintype σ] (M : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop)
    (hM : RelRecognizedBy 2 R M) (L : ℕ) (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, p.1 < 2 ^ L ∧ p.2 < 2 ^ L)
    (hdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃ y x : ℕ, (y ≠ 0 ∨ x ≠ 0) ∧
      ¬ (R (p.1 + 2 ^ L * y) (p.2 + 2 ^ L * x) ↔ R (q.1 + 2 ^ L * y) (q.2 + 2 ^ L * x))) :
    P.card ≤ Fintype.card σ := by
  classical
  calc P.card ≤ (Finset.univ : Finset σ).card := by
        apply Finset.card_le_card_of_injOn (fun p => M.eval (lowWord L p.1 p.2))
        · intro p _
          exact Finset.mem_coe.2 (Finset.mem_univ _)
        · intro p hp q hq hpq
          by_contra hne
          obtain ⟨y, x, hyx, hn⟩ := hdist p hp q hq hne
          exact hn (residual_eq M R hM L p.1 p.2 q.1 q.2 (hP p hp).1 (hP p hp).2 (hP q hq).1
            (hP q hq).2 hpq y x hyx)
    _ = Fintype.card σ := Finset.card_univ

end Collatz.Buchi.R3.LexMax
