import CollatzProof.Buchi.R3.H4.Defs
import CollatzProof.Buchi.R3.H4.U_U11s

/-!
# Implementation `U_U11a` of `R3/H4`: the machine for $E_\prec$ in least-significant-digit alignment

Shows `eprec_machine_low_even` and `eprec_machine_low` without `sorry`.
Upstream it imports and uses `U_U11s` (`tTrans_even`, `tTrans_odd`). Auxiliary lemmas are in `…H4.UU11a`.

Construction: read the digits of `n` from the least significant digit; for each branch keep the state of the transducer (`PairTrans`) and the state of
`padClose N` reading its output (the machine that reads while dropping trailing `(0,0)`, with states `σ × Bool`). In addition, track "`n > 2`"
(`Option (Fin 4 × Bool)`, 9 values: the value capped at 3, distinguishing whether the position is 0, 1, or at least 2). Acceptance is
"`n > 2`" and "on some branch `fin` succeeds and the bit of `padClose N` after flushing is false".
The cardinality of the state type is `(card ρ · 2N)^b · 9` (`b` is the number of branches).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

namespace UU11a

/-! ## Tracking "`n > 2`" -/

/-- The tracking state: `none` means nothing has been read. `some (v, false)` means one digit has been read (`v` is the value capped at 3),
`some (v, true)` means two or more digits have been read. -/
abbrev GtSt := Option (Fin 4 × Bool)

/-- The tracking machine (reading from the least significant digit). -/
def gtDFA (k : ℕ) : DFA ℕ GtSt where
  step s d := match s with
    | none => some (⟨min d 3, by omega⟩, false)
    | some (v, false) => some (⟨min (v.val + k * d) 3, by omega⟩, true)
    | some (v, true) => some (if d = 0 then v else 3, true)
  start := none
  accept := {s | ∃ b, s = some (3, b)}

lemma gt_from_true {k : ℕ} (hk : 0 < k) (v : Fin 4) :
    ∀ w : List ℕ, (gtDFA k).evalFrom (some (v, true)) w =
      some (if Nat.ofDigits k w = 0 then v else 3, true)
  | [] => by simp
  | d :: w => by
    rw [DFA.evalFrom_cons]
    show (gtDFA k).evalFrom (some (if d = 0 then v else 3, true)) w = _
    rw [gt_from_true hk _ w, Nat.ofDigits_cons]
    have hk' : k ≠ 0 := by omega
    by_cases hd : d = 0 <;> by_cases hw : Nat.ofDigits k w = 0
    · simp [hd, hw]
    · simp [hd, hw, hk']
    · simp [hd, hw]
    · simp [hd, hw]

/-- Correctness of tracking: accepted ↔ `n > 2`. -/
lemma gt_correct {k : ℕ} (hk : 2 ≤ k) (w : List ℕ) :
    (gtDFA k).eval w ∈ (gtDFA k).accept ↔ 2 < Nat.ofDigits k w := by
  have hmem : ∀ s : GtSt, s ∈ (gtDFA k).accept ↔ ∃ b, s = some (3, b) := fun _ => Iff.rfl
  match w with
  | [] => simp [DFA.eval, gtDFA]
  | [d] =>
    rw [hmem]
    show (∃ b, some ((⟨min d 3, by omega⟩ : Fin 4), false) = some (3, b)) ↔ _
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Nat.ofDigits_singleton]
    constructor
    · rintro ⟨b, h, -⟩; simp at h; omega
    · intro h; exact ⟨false, by simp; omega, rfl⟩
  | d0 :: d1 :: r =>
    rw [hmem, DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_cons]
    show (∃ b, (gtDFA k).evalFrom (some (⟨min (min d0 3 + k * d1) 3, by omega⟩, true)) r =
      some (3, b)) ↔ _
    rw [gt_from_true (by omega), Nat.ofDigits_cons, Nat.ofDigits_cons]
    by_cases hr : Nat.ofDigits k r = 0
    · simp only [hr, ↓reduceIte, mul_zero, add_zero]
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      generalize k * d1 = P
      constructor
      · rintro ⟨b, h, -⟩; simp at h; omega
      · intro h; exact ⟨true, by simp; omega, rfl⟩
    · simp only [hr, ↓reduceIte]
      have h1 : 1 ≤ Nat.ofDigits k r := Nat.one_le_iff_ne_zero.mpr hr
      have : k * k ≤ k * (d1 + k * Nat.ofDigits k r) := by
        apply Nat.mul_le_mul_left; nlinarith
      constructor
      · intro _; nlinarith
      · intro _; exact ⟨true, rfl⟩

/-! ## The machine that reads while dropping trailing `(0,0)` -/

section Pad

variable {σ : Type u} (N : DFA (ℕ × ℕ) σ)

lemma padClose_fst : ∀ (q : σ × Bool) (l : List (ℕ × ℕ)),
    ((padClose N).evalFrom q l).1 = N.evalFrom q.1 l
  | _, [] => rfl
  | q, x :: l => by
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons, padClose_fst _ l]
    congr 1
    simp only [padClose]
    split_ifs <;> rfl

lemma padClose_zeros : ∀ (q : σ × Bool) (p : ℕ),
    ((padClose N).evalFrom q (List.replicate p (0, 0))).2 = q.2
  | _, 0 => rfl
  | q, p + 1 => by
    rw [List.replicate_succ, DFA.evalFrom_cons, padClose_zeros _ p]
    simp [padClose]

/-- On a word whose last letter is not `(0,0)` (or the empty word), the bit is acceptance by `N`. -/
lemma padClose_snd_last (l : List (ℕ × ℕ)) (z : ℕ × ℕ) (hz : z ≠ (0, 0)) :
    ((padClose N).eval (l ++ [z])).2 = true ↔ N.eval (l ++ [z]) ∈ N.accept := by
  rw [DFA.eval_append_singleton, DFA.eval_append_singleton]
  have h1 : ((padClose N).eval l).1 = N.eval l := padClose_fst N _ l
  have hstep : ∀ q, ((padClose N).step q z).2 = true ↔ N.step q.1 z ∈ N.accept := by
    intro q; simp [padClose, hz]
  rw [hstep, h1]

end Pad

/-- `encPair` is empty, or its last letter is not `(0,0)`. -/
lemma encPair_last (k y x : ℕ) :
    encPair k y x = [] ∨ ∃ l z, encPair k y x = l ++ [z] ∧ z ≠ (0, 0) := by
  rcases List.eq_nil_or_concat (encPair k y x) with h | ⟨l, z, h⟩
  · exact Or.inl h
  · rw [List.concat_eq_append] at h
    refine Or.inr ⟨l, z, h, ?_⟩
    rintro rfl
    have h1 := map_fst_encPair k y x
    have h2 := map_snd_encPair k y x
    rw [h, List.map_append] at h1 h2
    simp only [List.map_cons, List.map_nil] at h1 h2
    -- The longer band is not padded
    have key : ∀ m : ℕ, ∀ L : List ℕ, ∀ i : ℕ, L ++ [0] = Nat.digits k m ++ List.replicate i 0 →
        i = 0 → False := by
      intro m L i hL hi
      subst hi
      rw [List.replicate_zero, List.append_nil] at hL
      have hm : m ≠ 0 := by
        rintro rfl; simp at hL
      have := Nat.getLast_digit_ne_zero k hm
      simp [← hL] at this
    rcases le_total (Nat.digits k x).length (Nat.digits k y).length with hle | hle
    · exact key y _ _ h1 (by omega)
    · exact key x _ _ h2 (by omega)

/-- `padClose N` recognizes `R y x` on `encPair y x` followed by `(0,0)` letters. -/
lemma padClose_rel {σ : Type u} {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}
    (hN : RelRecognizedBy k R N) (y x p : ℕ) :
    ((padClose N).eval (encPair k y x ++ List.replicate p (0, 0))).2 = true ↔ R y x := by
  rw [DFA.eval, DFA.evalFrom_of_append, padClose_zeros]
  rw [← hN y x, DFA.mem_accepts]
  rcases encPair_last k y x with h | ⟨l, z, h, hz⟩
  · rw [h]; simp [padClose, DFA.eval]
  · rw [h]
    exact padClose_snd_last N l z hz

/-! ## The assembled machine -/

section Machine

variable {σ : Type u} {ρ : Type} {b : ℕ} (k : ℕ) (tr : Fin b → PairTrans ρ) (N : DFA (ℕ × ℕ) σ)

/-- The state type. -/
abbrev MSt (σ : Type u) (ρ : Type) (b : ℕ) := (Fin b → ρ × (σ × Bool)) × GtSt

/-- The machine that runs a transducer and `padClose N` for each branch and tracks "`n > 2`". -/
noncomputable def machine : DFA ℕ (MSt σ ρ b) where
  step s d := (fun i => (((tr i).step (s.1 i).1 d).1,
      (padClose N).evalFrom (s.1 i).2 ((tr i).step (s.1 i).1 d).2), (gtDFA k).step s.2 d)
  start := (fun i => ((tr i).start, (padClose N).start), (gtDFA k).start)
  accept := {s | s.2 ∈ (gtDFA k).accept ∧
    ∃ i t, (tr i).fin (s.1 i).1 = some t ∧ ((padClose N).evalFrom (s.1 i).2 t).2 = false}

lemma machine_evalFrom : ∀ (w : List ℕ) (s : MSt σ ρ b), (machine k tr N).evalFrom s w =
    (fun i => (((tr i).run (s.1 i).1 w).1, (padClose N).evalFrom (s.1 i).2 ((tr i).run (s.1 i).1 w).2),
      (gtDFA k).evalFrom s.2 w)
  | [], s => by simp [PairTrans.run]
  | d :: w, s => by
    rw [DFA.evalFrom_cons, machine_evalFrom w]
    simp only [DFA.evalFrom_cons]
    congr 1
    funext i
    show (((tr i).run ((tr i).step (s.1 i).1 d).1 w).1,
        (padClose N).evalFrom ((padClose N).evalFrom (s.1 i).2 ((tr i).step (s.1 i).1 d).2)
          ((tr i).run ((tr i).step (s.1 i).1 d).1 w).2) = _
    rw [← DFA.evalFrom_of_append]
    rfl

/-- A reformulation of acceptance. -/
lemma machine_accepts (w : List ℕ) : w ∈ (machine k tr N).accepts ↔
    (gtDFA k).eval w ∈ (gtDFA k).accept ∧
      ∃ i o, (tr i).out w = some o ∧ ((padClose N).eval o).2 = false := by
  rw [DFA.mem_accepts, DFA.eval, machine_evalFrom]
  show (gtDFA k).evalFrom (gtDFA k).start w ∈ (gtDFA k).accept ∧
      (∃ i t, (tr i).fin ((tr i).run (tr i).start w).1 = some t ∧ ((padClose N).evalFrom
        ((padClose N).evalFrom (padClose N).start ((tr i).run (tr i).start w).2) t).2 = false) ↔ _
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨i, t, ht, hf⟩
    refine ⟨i, ((tr i).run (tr i).start w).2 ++ t, ?_, ?_⟩
    · unfold PairTrans.out; rw [ht]; rfl
    · rw [DFA.eval, DFA.evalFrom_of_append]; exact hf
  · rintro ⟨i, o, ho, hf⟩
    unfold PairTrans.out at ho
    rcases ht : (tr i).fin ((tr i).run (tr i).start w).1 with _ | t
    · rw [ht] at ho; simp at ho
    · rw [ht] at ho
      simp only [Option.map_some, Option.some.injEq] at ho
      refine ⟨i, t, ht, ?_⟩
      rw [← ho, DFA.eval, DFA.evalFrom_of_append] at hf
      exact hf

/-- Correctness: under `TransSpec` and `RelRecognizedBy`, the machine recognizes `E_≺`. -/
lemma machine_correct (hk : 2 ≤ k) (hT : TransSpec k tr) {R : ℕ → ℕ → Prop}
    (hN : RelRecognizedBy k R N) : RegRecognized k (EPrec R) (machine k tr N) := by
  intro w hw
  rw [machine_accepts, gt_correct hk]
  show _ ↔ 2 < Nat.ofDigits k w ∧ ¬ R (T (Nat.ofDigits k w)) (Nat.ofDigits k w)
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨i, o, ho, hf⟩
    obtain ⟨p, rfl⟩ := hT.2 w hw i o ho
    rw [← padClose_rel hN _ _ p, hf]; simp
  · intro hR
    obtain ⟨i, hi⟩ := hT.1 w hw
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hi
    refine ⟨i, o, ho, ?_⟩
    obtain ⟨p, rfl⟩ := hT.2 w hw i o ho
    rw [← padClose_rel hN] at hR
    simpa using hR

lemma card_MSt [Fintype σ] [Fintype ρ] :
    Fintype.card (MSt σ ρ b) = (Fintype.card ρ * (Fintype.card σ * 2)) ^ b * 9 := by
  simp [MSt, GtSt, Fintype.card_prod, Fintype.card_option]

/-- Move the machine onto `Fin n`. -/
lemma exists_fin [Fintype σ] [Fintype ρ] (hk : 2 ≤ k) (hT : TransSpec k tr) {R : ℕ → ℕ → Prop}
    (hN : RelRecognizedBy k R N) :
    ∃ D : DFA ℕ (Fin (Fintype.card (MSt σ ρ b))), RegRecognized k (EPrec R) D := by
  refine ⟨DFA.reindex (Fintype.equivFin (MSt σ ρ b)) (machine k tr N), ?_⟩
  intro w hw
  rw [DFA.accepts_reindex]
  exact machine_correct k tr N hk hT hN w hw

end Machine

lemma card_pos_of_dfa {σ : Type u} [Fintype σ] (N : DFA (ℕ × ℕ) σ) : 1 ≤ Fintype.card σ :=
  Fintype.card_pos_iff.mpr ⟨N.start⟩

end UU11a

open UU11a in
/-- Even bases: the number of states is proportional to the number of states of `N` (`(σ × Bool) × ρ × tracking of "n > 2" (at most 10)`, giving
`2N (6k^2+1) · 10 ≤ 128 k^2 N`). Used for the written proof's quantitative form. -/
theorem eprec_machine_low_even {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ} (hN : RelRecognizedBy k R N) :
    ∃ n : ℕ, ∃ D : DFA ℕ (Fin n), n ≤ 128 * k ^ 2 * Fintype.card σ ∧ RegRecognized k (EPrec R) D := by
  obtain ⟨ρ, _, tr, hcard, hT⟩ := tTrans_even hk heven
  obtain ⟨D, hD⟩ := exists_fin k tr N hk hT hN
  refine ⟨_, D, ?_, hD⟩
  rw [card_MSt, pow_one]
  have h1 := card_pos_of_dfa N
  have h4 : 4 ≤ k ^ 2 := by nlinarith
  calc Fintype.card ρ * (Fintype.card σ * 2) * 9 ≤ (6 * k ^ 2 + 1) * (Fintype.card σ * 2) * 9 := by
        gcongr
    _ ≤ 128 * k ^ 2 * Fintype.card σ := by nlinarith

open UU11a in
/-- Main theorem: at most `fLow k N = 1024 k^2 N^2` in every base $k \ge 2$ (for odd bases, the product of two branches,
`(12 · 2N)^2 · 10 ≤ 1024 k^2 N^2`, `k ≥ 3`). -/
theorem eprec_machine_low : eprec_machine_low_stmt.{u} := by
  intro σ _ k hk R N hN
  have h1 := card_pos_of_dfa N
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · obtain ⟨n, D, hn, hD⟩ := eprec_machine_low_even hk he hN
    refine ⟨n, D, le_trans hn ?_, hD⟩
    unfold fLow
    have : Fintype.card σ ≤ Fintype.card σ ^ 2 := by nlinarith
    calc 128 * k ^ 2 * Fintype.card σ ≤ 1024 * k ^ 2 * Fintype.card σ := by gcongr; norm_num
      _ ≤ 1024 * k ^ 2 * Fintype.card σ ^ 2 := by gcongr
  · obtain ⟨ρ, _, tr, hcard, hT⟩ := tTrans_odd hk ho
    obtain ⟨D, hD⟩ := exists_fin k tr N hk hT hN
    refine ⟨_, D, ?_, hD⟩
    rw [card_MSt]
    unfold fLow
    have hk3 : 3 ≤ k := by omega
    have h9 : 9 ≤ k ^ 2 := by nlinarith
    calc (Fintype.card ρ * (Fintype.card σ * 2)) ^ 2 * 9 ≤ (12 * (Fintype.card σ * 2)) ^ 2 * 9 := by
          gcongr
      _ = 576 * 9 * Fintype.card σ ^ 2 := by ring
      _ ≤ 1024 * k ^ 2 * Fintype.card σ ^ 2 := by nlinarith

end Collatz.Buchi.R3.H4
