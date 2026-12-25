/-
Implementation of module `U_DECb`.
It proves `dec : dec_stmt` of proposition `Z01b.dec` in the written proof.

Route: keep the transitions of the machine `pair_aut` of `U_DECa` (the state function `g` gives $(\Phi(Tm), \Phi(m))$, `last1` gives "the last digit is 1",
and the weight sum gives $c_v(Tm) - c_v(m)$), and change it to
(a) weights 0, final weights 1, acceptance "the last letter is 1 and $\neg$ `DMle` $\Phi(Tm)\,\Phi(m)$",
(b) the same weights, acceptance "the last letter is 1 and $\Phi(Tm) = \Phi(m)$".
The second clause of `RepZ` holds because an accepted word ends with 1 and is therefore the word of a number (`bits_numOf`).
In (a), when the type of values `RunVal Γ` is empty, there is no value to pass to `pair_aut`; in this case $F$ is always 0 and (A) is empty.
-/
import CollatzProof.Buchi.R3.Z01b.Statements
import CollatzProof.Buchi.R3.Z01b.U_DECa
import CollatzProof.Buchi.R3.Z01b.U_DMC
import CollatzProof.Buchi.R3.Z01b.U_RUNS
import CollatzProof.Buchi.R3.Z01b.U_ZA

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

namespace UDECb

/-- The machine obtained by changing the transition weights, final weights, and acceptance while keeping the transitions (start and step). -/
def reweight {α : Type u} {σ : Type v} (A : ZAut α σ) (wt : σ → α → ℤ) (fin : σ → ℤ)
    (acc : σ → Prop) : ZAut α σ :=
  { start := A.start, step := A.step, wt := wt, fin := fin, acc := acc }

theorem runFrom_reweight {α : Type u} {σ : Type v} (A : ZAut α σ) (wt : σ → α → ℤ)
    (fin : σ → ℤ) (acc : σ → Prop) (s : σ) (w : List α) :
    (reweight A wt fin acc).runFrom s w = A.runFrom s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [ZAut.runFrom]
    exact ih (A.step s a)

/-- If the transition weights are 0, the weight sum is 0. -/
theorem wsum_reweight_zero {α : Type u} {σ : Type v} (A : ZAut α σ) (fin : σ → ℤ)
    (acc : σ → Prop) (s : σ) (w : List α) :
    (reweight A (fun _ _ => 0) fin acc).wsum s w = 0 := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [ZAut.wsum]
    rw [ih]
    rfl

/-- If the transition weights are not changed, the weight sum is the same. -/
theorem wsum_reweight_same {α : Type u} {σ : Type v} (A : ZAut α σ) (acc : σ → Prop) (s : σ)
    (w : List α) : (reweight A A.wt A.fin acc).wsum s w = A.wsum s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [ZAut.wsum]
    rw [ih]
    rfl

/-- The accepted words of the machine of (a). -/
theorem mem_pos_A {σ : Type v} (A : ZAut Bool σ) (P : σ → Prop) (w : List Bool) :
    w ∈ (reweight A (fun _ _ => 0) (fun _ => 1) P).Pos ↔ P (A.runFrom A.start w) := by
  show P ((reweight A (fun _ _ => 0) (fun _ => 1) P).runFrom A.start w) ∧
      0 < (reweight A (fun _ _ => 0) (fun _ => 1) P).wsum A.start w + 1 ↔ _
  rw [runFrom_reweight, wsum_reweight_zero]
  simp

/-- The accepted words of the machine of (b). -/
theorem mem_pos_B {σ : Type v} (A : ZAut Bool σ) (P : σ → Prop) (w : List Bool) :
    w ∈ (reweight A A.wt A.fin P).Pos ↔ P (A.runFrom A.start w) ∧ 0 < A.total w := by
  show P ((reweight A A.wt A.fin P).runFrom A.start w) ∧
      0 < (reweight A A.wt A.fin P).wsum A.start w +
        A.fin ((reweight A A.wt A.fin P).runFrom A.start w) ↔ _
  rw [runFrom_reweight, wsum_reweight_same]
  rfl

/-- The last digit of the word (from the least significant digit) of $m \ge 1$ is 1. -/
theorem bits_getLast (m : ℕ) (hm : m ≠ 0) : (Nat.bits m).getLast? = some true := by
  induction m using Nat.binaryRec' with
  | zero => exact absurd rfl hm
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    by_cases hn : n = 0
    · subst hn
      rw [h rfl, Nat.zero_bits]
      rfl
    · rw [List.getLast?_cons, ih hn]
      rfl

/-- A word ending with 1 is the word of a number. -/
theorem exists_num_of_last (w : List Bool) (hl : w.getLast? = some true) :
    ∃ m, 1 ≤ m ∧ Nat.bits m = w := by
  have hb := bits_numOf w hl
  refine ⟨numOf w, ?_, hb⟩
  rcases Nat.eq_zero_or_pos (numOf w) with h0 | h0
  · rw [h0, Nat.zero_bits] at hb
    subst hb
    simp at hl
  · exact h0

/-- If the type of values is empty, (A) is empty and is represented by a machine with no acceptance. -/
theorem repA_empty {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ)
    [Preorder (RunVal Γ)] (U : Set (RunVal Γ)) (hE : IsEmpty (RunVal Γ)) : RepZ (setA M U) := by
  refine ⟨Unit, inferInstance,
    { start := (), step := fun _ _ => (), wt := fun _ _ => 0, fin := fun _ => 0,
      acc := fun _ => False }, fun m => ?_, fun w hw => hw.1.elim⟩
  constructor
  · rintro ⟨_, hd⟩
    exfalso
    apply hd
    right
    ext x
    exact hE.elim x
  · rintro ⟨_, hp⟩
    exact hp.1.elim

/-- Proposition `Z01b.dec` (a): if there is at least one value, (A) is represented by the machine `pair_aut`. -/
theorem repA {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    [Preorder (RunVal Γ)] (U : Set (RunVal Γ)) (hR : RunsBounded M)
    (hU : ∀ x, x ∈ U → CountBdd M x) (v : RunVal Γ) : RepZ (setA M U) := by
  obtain ⟨σ, inst, A, g, last1, hlast, hg⟩ := pair_aut M U hR hU v
  refine ⟨σ, inst,
    reweight A (fun _ _ => 0) (fun _ => 1) (fun s => last1 s ∧ ¬ DMle (g s).1 (g s).2),
    fun m => ?_, fun w hw => ?_⟩
  · rw [mem_pos_A]
    constructor
    · rintro ⟨hm, hd⟩
      refine ⟨hm, ?_, ?_⟩
      · exact (hlast _).2 (bits_getLast m (by omega))
      · rw [(hg m hm).1]
        exact hd
    · rintro ⟨hm, _, hd⟩
      refine ⟨hm, ?_⟩
      rw [(hg m hm).1] at hd
      exact hd
  · rw [mem_pos_A] at hw
    exact exists_num_of_last w ((hlast w).1 hw.1)

/-- Proposition `Z01b.dec` (b): keep the weights of the machine `pair_aut` and change the acceptance to "the last letter is 1 and $\Phi(Tm) = \Phi(m)$". -/
theorem repB {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    (U : Set (RunVal Γ)) (hR : RunsBounded M) (hU : ∀ x, x ∈ U → CountBdd M x)
    (v : RunVal Γ) : RepZ (setB M U v) := by
  obtain ⟨σ, inst, A, g, last1, hlast, hg⟩ := pair_aut M U hR hU v
  refine ⟨σ, inst, reweight A A.wt A.fin (fun s => last1 s ∧ (g s).1 = (g s).2),
    fun m => ?_, fun w hw => ?_⟩
  · rw [mem_pos_B]
    constructor
    · rintro ⟨hm, he, hc⟩
      refine ⟨hm, ⟨(hlast _).2 (bits_getLast m (by omega)), ?_⟩, ?_⟩
      · rw [(hg m hm).1]
        exact he
      · rw [(hg m hm).2]
        omega
    · rintro ⟨hm, ⟨_, he⟩, hc⟩
      rw [(hg m hm).1] at he
      rw [(hg m hm).2] at hc
      exact ⟨hm, he, by omega⟩
  · rw [mem_pos_B] at hw
    exact exists_num_of_last w ((hlast w).1 hw.1.1)

end UDECb

/-- **Proposition `Z01b.dec`**. If the number of states is finite, runs are bounded, and the numbers of all values of $U$ are bounded, then (A) and each $(\mathrm B_v)$ are
`RepZ`. -/
theorem dec : dec_stmt.{u, v} := by
  intro Q Γ _ _ M _ U hR hU
  refine ⟨?_, fun v => UDECb.repB M U hR hU v⟩
  rcases isEmpty_or_nonempty (RunVal Γ) with hE | ⟨⟨v0⟩⟩
  · exact UDECb.repA_empty M U hE
  · exact UDECb.repA M U hR hU v0

end Collatz.Buchi.R3.Z01b
