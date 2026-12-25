/-
An implementation of module `U_P3R`.
-/
import CollatzProof.Buchi.R3.Z01b.Defs
import CollatzProof.Buchi.R3.Z01b.U_DMC
import CollatzProof.Buchi.R3.Z01.U_Runs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-! ## Module `U_P3R` -/

namespace UP3R

lemma len_pos_of_mem {Q : Type u} (M : LTrans Q Unit) (n : ℕ) (x : RunVal Unit) (hx : x ∈ F M false n) :
    1 ≤ x.len :=
  runs_len_pos _ x (Multiset.mem_coe.mp hx)

lemma eq_of_len_eq (x y : RunVal Unit) (h : x.len = y.len) : x = y :=
  Prod.ext (Subsingleton.elim (α := Unit) _ _) h

/-- The number of a code (the inverse of `codeOf`). -/
def encode (c : Code 2) : ℕ :=
  ((c.1 0 false).val + 3 * (c.1 0 true).val + 9 * (c.1 1 false).val + 27 * (c.1 1 true).val +
    81 * (c.1 2 false).val + 243 * (c.1 2 true).val) +
  729 * ((c.2 0 false).toNat + 2 * (c.2 0 true).toNat + 4 * (c.2 1 false).toNat +
    8 * (c.2 1 true).toNat + 16 * (c.2 2 false).toNat + 32 * (c.2 2 true).toNat)

end UP3R

open UP3R in
/-- Every `Code 2` is `codeOf i` for some number `i < 46656`. -/
theorem codeOf_surj (c : Code 2) : ∃ i, i < 46656 ∧ codeOf i = c := by
  refine ⟨encode c, ?_, ?_⟩
  · unfold encode
    have := (c.1 0 false).isLt; have := (c.1 0 true).isLt; have := (c.1 1 false).isLt
    have := (c.1 1 true).isLt; have := (c.1 2 false).isLt; have := (c.1 2 true).isLt
    have := Bool.toNat_le (c.2 0 false); have := Bool.toNat_le (c.2 0 true)
    have := Bool.toNat_le (c.2 1 false); have := Bool.toNat_le (c.2 1 true)
    have := Bool.toNat_le (c.2 2 false); have := Bool.toNat_le (c.2 2 true)
    omega
  · obtain ⟨d, o⟩ := c
    have hd := fun s b => (d s b).isLt
    have ho := fun s b => Bool.toNat_le (o s b)
    refine Prod.ext (funext fun s => funext fun b => ?_) (funext fun s => funext fun b => ?_)
    · apply Fin.ext
      have h00 := hd 0 false; have h01 := hd 0 true; have h10 := hd 1 false
      have h11 := hd 1 true; have h20 := hd 2 false; have h21 := hd 2 true
      have g00 := ho 0 false; have g01 := ho 0 true; have g10 := ho 1 false
      have g11 := ho 1 true; have g20 := ho 2 false; have g21 := ho 2 true
      simp only [codeOf, ndl, encode]
      fin_cases s <;> cases b <;> simp <;> omega
    · show nol (encode (d, o)) s.val b = o s b
      have g00 := ho 0 false; have g01 := ho 0 true; have g10 := ho 1 false
      have g11 := ho 1 true; have g20 := ho 2 false; have g21 := ho 2 true
      have h00 := hd 0 false; have h01 := hd 0 true; have h10 := hd 1 false
      have h11 := hd 1 true; have h20 := hd 2 false; have h21 := hd 2 true
      have key : encode (d, o) / 729 / 2 ^ (2 * s.val + b.toNat) % 2 = (o s b).toNat := by
        simp only [encode]
        fin_cases s <;> cases b <;> simp <;> omega
      unfold nol
      rw [key]
      cases o s b <;> rfl

/-- For one counted letter, an order on values satisfying (L) is the length order on values of length at least 1. -/
theorem lenFirst_unit [Preorder (RunVal Unit)] (hL : LenFirst Unit) (x y : RunVal Unit)
    (hx : 1 ≤ x.len) (hy : 1 ≤ y.len) : x < y ↔ x.len < y.len := by
  constructor
  · intro hxy
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact lt_irrefl _ (hxy.trans (hL y x hy hlt))
    · rw [UP3R.eq_of_len_eq y x heq] at hxy
      exact lt_irrefl _ hxy
  · exact hL x y hx

open UP3R in
/-- Values of separators have length at least 1, so the DM comparison of values of $F$ is the same as for the length order under any order on values satisfying (L). -/
theorem dmle_unit_iff [P : Preorder (RunVal Unit)] (hL : LenFirst Unit) {Q : Type u}
    (M : LTrans Q Unit) (n' n : ℕ) :
    DMle (F M false n') (F M false n) ↔ @DMle _ (lenPre Unit) (F M false n') (F M false n) := by
  rw [dmle_iff_count, @dmle_iff_count _ (lenPre Unit) _]
  have hy : ∀ y, (F M false n).count y < (F M false n').count y → 1 ≤ y.len := fun y h =>
    len_pos_of_mem M n' y (Multiset.count_pos.mp (by omega))
  have hx : ∀ x, (F M false n').count x < (F M false n).count x → 1 ≤ x.len := fun x h =>
    len_pos_of_mem M n x (Multiset.count_pos.mp (by omega))
  constructor
  · intro h y hyc
    obtain ⟨x, hyx, hxc⟩ := h y hyc
    exact ⟨x, (lenFirst_unit hL y x (hy y hyc) (hx x hxc)).mp hyx, hxc⟩
  · intro h y hyc
    obtain ⟨x, hyx, hxc⟩ := h y hyc
    exact ⟨x, (lenFirst_unit hL y x (hy y hyc) (hx x hxc)).mpr hyx, hxc⟩

open UP3R in
/-- Boundedness of maximal values does not depend on the order on values either. -/
theorem maxBdd_unit_iff [P : Preorder (RunVal Unit)] (hL : LenFirst Unit) {Q : Type u}
    (M : LTrans Q Unit) : MaxBdd M ↔ @MaxBdd _ _ _ (lenPre Unit) M := by
  have hv : ∀ v, v ∈ Vals M → 1 ≤ v.len := fun v ⟨n, hn⟩ => len_pos_of_mem M n v hn
  have key : ∀ v, v ∈ Vals M → ∀ w, w ∈ Vals M → (v < w ↔ @LT.lt _ (lenPre Unit).toLT v w) :=
    fun v hvV w hwV => lenFirst_unit hL v w (hv v hvV) (hv w hwV)
  constructor
  · intro h v hvV hmax
    exact h v hvV (fun w hwV hlt => hmax w hwV ((key v hvV w hwV).mp hlt))
  · intro h v hvV hmax
    exact h v hvV (fun w hwV hlt => hmax w hwV ((key v hvV w hwV).mpr hlt))

/-- For transducers with equal $F$, boundedness of runs, boundedness of counts, and boundedness of maximal values are the same. -/
theorem transfer_F {Q : Type u} {Q' : Type v} [Preorder (RunVal Unit)] (M : LTrans Q Unit)
    (M' : LTrans Q' Unit) (h : ∀ n, F M false n = F M' false n) :
    (RunsBounded M ↔ RunsBounded M') ∧ (AllBdd M ↔ AllBdd M') ∧ (MaxBdd M ↔ MaxBdd M') := by
  have hlam : ∀ n, lam M false n = lam M' false n := fun n => by
    rw [lam_eq_sup, lam_eq_sup, h n]
  have hV : Vals M = Vals M' := by
    ext v
    simp only [Vals, Set.mem_setOf_eq, Occurs, h]
  have hC : ∀ v, CountBdd M v ↔ CountBdd M' v := fun v => by
    simp only [CountBdd, h]
  refine ⟨?_, ?_, ?_⟩
  · simp only [RunsBounded, hlam]
  · simp only [AllBdd, hC]
  · simp only [MaxBdd, hV, hC]

namespace UP3R

variable {Q : Type u} [Fintype Q] (hQ : Fintype.card Q ≤ 3) (M : LTrans Q Unit)

/-- Numbering of states (with the start state as 0). -/
noncomputable def idx : Q ≃ Fin (Fintype.card Q) :=
  (Fintype.equivFin Q).trans
    (Equiv.swap ((Fintype.equivFin Q) M.start) ⟨0, Fintype.card_pos_iff.mpr ⟨M.start⟩⟩)

lemma idx_start : (idx M M.start).val = 0 := by
  simp [idx, Equiv.swap_apply_left]

/-- The embedding into `Fin 3`. -/
noncomputable def emb (q : Q) : Fin 3 := Fin.castLE hQ (idx M q)

/-- The inverse of the embedding (`none` outside the range). -/
noncomputable def back (s : Fin 3) : Option Q :=
  if h : s.val < Fintype.card Q then some ((idx M).symm ⟨s.val, h⟩) else none

lemma back_emb (q : Q) : back M (emb hQ M q) = some q := by
  unfold back emb
  have h : (Fin.castLE hQ (idx M q)).val < Fintype.card Q := (idx M q).isLt
  rw [dif_pos h]
  congr 1
  rw [Equiv.symm_apply_eq]
  rfl

/-- The code. -/
noncomputable def code : Code 2 :=
  (fun s b => match back M s with
    | some q => emb hQ M (M.step q b)
    | none => s,
   fun s b => match back M s with
    | some q => (M.out q b).isSome
    | none => false)

lemma outFrom_code (w : List Bool) : ∀ q, (code hQ M).toL.outFrom (emb hQ M q) w = M.outFrom q w := by
  induction w with
  | nil => intro q; rfl
  | cons b w ih =>
    intro q
    have h1 : (code hQ M).1 (emb hQ M q) b = emb hQ M (M.step q b) := by
      simp only [code, back_emb]
    have h2 : (code hQ M).2 (emb hQ M q) b = (M.out q b).isSome := by
      simp only [code, back_emb]
    simp only [LTrans.outFrom]
    refine congrArg₂ _ ?_ ?_
    · show (if (code hQ M).2 (emb hQ M q) b then some () else none) = M.out q b
      rw [h2]
      rcases M.out q b with _ | ⟨⟩ <;> rfl
    · show (code hQ M).toL.outFrom ((code hQ M).1 (emb hQ M q) b) w = M.outFrom (M.step q b) w
      rw [h1]; exact ih _

lemma emb_start : emb hQ M M.start = 0 := Fin.ext (idx_start M)

end UP3R

open UP3R in
/-- A transducer with at most 3 states (arbitrary start state) has the same $F$ as some `Code 2` (start state 0, with unreachable states added). -/
theorem exists_code_F {Q : Type u} [Fintype Q] (hQ : Fintype.card Q ≤ 3) (M : LTrans Q Unit) :
    ∃ c : Code 2, ∀ n, F M false n = F c.toL false n := by
  refine ⟨code hQ M, fun n => ?_⟩
  unfold F outWord
  have : (code hQ M).toL.start = emb hQ M M.start := (emb_start hQ M).symm
  rw [this, outFrom_code]

end Collatz.Buchi.R3.Z01b
