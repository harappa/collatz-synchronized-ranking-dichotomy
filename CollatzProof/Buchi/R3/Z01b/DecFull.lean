/-
Proposition `Z01b.dec` in the strength of the written proof (adjustment (needed) found in an independent check of the statement).

The conclusion `RepZ (setA M U) ∧ ∀ v, RepZ (setB M U v)` of `dec_stmt` (`Statements.lean`) only says "represented as the positive set of some machine with integer weights",
which is weaker than the written proof's "(A) is regular (weights 0, final weights 1)" and "the weight of $(\mathrm B_v)$ is exactly
$c_v(Tm) - c_v(m)$". `dec_stmt` is not changed; the strong form `dec_full_stmt` is added and proved (`dec_full`), and the present form is made its corollary
(`dec_of_dec_full`).

The route is as in `U_DECb.lean`: keep the transitions of the machine `pair_aut` of `U_DECa` and change the weights and acceptance (`UDECb.reweight`).
-/
import CollatzProof.Buchi.R3.Z01b.Statements
import CollatzProof.Buchi.R3.Z01b.U_DECa
import CollatzProof.Buchi.R3.Z01b.U_DMC
import CollatzProof.Buchi.R3.Z01b.U_RUNS
import CollatzProof.Buchi.R3.Z01b.U_ZA
import CollatzProof.Buchi.R3.Z01b.U_DECb

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

/-- A set $S \subseteq \mathbb N_{\ge 1}$ is regular: it is represented exactly by the accepted words of a deterministic finite automaton with all transition weights 0 and all final weights 1
(read from the least significant digit) (the sum of weights is always 1, so $P$ is the set of accepted words). -/
def RepReg (S : Set ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (A : ZAut Bool σ), (∀ s a, A.wt s a = 0) ∧ (∀ s, A.fin s = 1) ∧
    (∀ m, m ∈ S ↔ 1 ≤ m ∧ Nat.bits m ∈ A.Pos) ∧ ∀ w, w ∈ A.Pos → ∃ m, 1 ≤ m ∧ Nat.bits m = w

/-- The representation of $(\mathrm B_v)$ in the written proof: the acceptance of a deterministic finite automaton is, on the words of $m \ge 1$, exactly
$\Phi(Tm) = \Phi(m)$ ($\Phi = F\vert_U$), and the weight of a word (the sum of transition weights and the final weight) is exactly $c_v(Tm) - c_v(m)$.
Every accepted word is a word of a number. -/
def RepB {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ) (U : Set (RunVal Γ))
    (v : RunVal Γ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (A : ZAut Bool σ),
    (∀ m, 1 ≤ m → ((A.acc (A.runFrom A.start (Nat.bits m)) ↔
        restr U (F M false (T m)) = restr U (F M false m)) ∧
      A.total (Nat.bits m) = ((F M false (T m)).count v : ℤ) - (F M false m).count v)) ∧
    ∀ w, A.acc (A.runFrom A.start w) → ∃ m, 1 ≤ m ∧ Nat.bits m = w

/-- **Proposition `Z01b.dec` in the strength of the written proof**.

Statement in the written proof: "Assume that at stage $j$ the numbers of values of $U = U_{j-1}$ are all bounded. (a) (A) is a regular language (the words of $m$ from the least significant digit, with most significant
digit 1), and whether it is infinite can be determined. (b) $(\mathrm B_v)$ is 'the words of the regular language $\{m : \Phi(Tm) = \Phi(m)\}$ for which the value $D(m) := c_v(Tm) - c_v(m)$ of a
deterministic automaton with integer weights is positive', and whether it is infinite can be determined."

The hypotheses are those of `dec_stmt` (finitely many states, bounded runs, all numbers of values of $U$ bounded; $U$ and $v$ arbitrary; upward closure is not used).

Differences from `dec_stmt` (before, after, reason):
* (a) Before: `RepZ (setA M U)` (the positive set of some machine with integer weights). After: `RepReg (setA M U)` (a machine with transition weights 0 and final weights
  1, i.e. a regular language). Reason: the written proof's (a) says "regular", and `RepZ` is weaker (a set where a sum of weights is positive is not regular in general).
* (b) Before: `∀ v, RepZ (setB M U v)`. After: `∀ v, RepB M U v` (the acceptance of one machine is exactly $\Phi(Tm) = \Phi(m)$ on $m \ge 1$,
  and the weight is exactly $c_v(Tm) - c_v(m)$). Reason: the written proof's (b) names both the accepted language and the weight.
  `RepZ` only says that the positive set agrees with $(\mathrm B_v)$.
* In neither form is "whether it is infinite can be determined" written in the statement (as in remark 4 at the beginning of `Statements.lean`, it is given by the fact that the criterion of lemma `Z01b.mp`
  is a condition on finite machines).

The present form `dec_stmt` is its corollary (`dec_of_dec_full`). -/
def dec_full_stmt.{w₁, w₂} : Prop :=
  ∀ {Q : Type w₁} {Γ : Type w₂} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ) [Preorder (RunVal Γ)]
    (U : Set (RunVal Γ)), RunsBounded M → (∀ x, x ∈ U → CountBdd M x) →
      RepReg (setA M U) ∧ ∀ v : RunVal Γ, RepB M U v

namespace UDecFull

/-- `RepReg` implies `RepZ`. -/
theorem repZ_of_repReg (S : Set ℕ) (h : RepReg S) : RepZ S := by
  obtain ⟨σ, inst, A, _, _, hS, hP⟩ := h
  exact ⟨σ, inst, A, hS, hP⟩

/-- `RepB` implies that $(\mathrm B_v)$ is `RepZ` (with the same machine). -/
theorem repZ_of_repB {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ)
    (U : Set (RunVal Γ)) (v : RunVal Γ) (h : RepB M U v) : RepZ (setB M U v) := by
  obtain ⟨σ, inst, A, hA, hW⟩ := h
  refine ⟨σ, inst, A, fun m => ?_, fun w hw => hW w hw.1⟩
  show (1 ≤ m ∧ restr U (F M false (T m)) = restr U (F M false m) ∧
      (F M false m).count v < (F M false (T m)).count v) ↔
    1 ≤ m ∧ (A.acc (A.runFrom A.start (Nat.bits m)) ∧ 0 < A.total (Nat.bits m))
  constructor
  · rintro ⟨hm, he, hc⟩
    refine ⟨hm, (hA m hm).1.2 he, ?_⟩
    rw [(hA m hm).2]
    omega
  · rintro ⟨hm, ha, hc⟩
    rw [(hA m hm).2] at hc
    exact ⟨hm, (hA m hm).1.1 ha, by omega⟩

/-- If the type of values is empty, (A) is empty and is represented by a one-state machine with no acceptance (weights 0, final weight 1). -/
theorem repRegA_empty {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ)
    [Preorder (RunVal Γ)] (U : Set (RunVal Γ)) (hE : IsEmpty (RunVal Γ)) :
    RepReg (setA M U) := by
  refine ⟨Unit, inferInstance,
    { start := (), step := fun _ _ => (), wt := fun _ _ => 0, fin := fun _ => 1,
      acc := fun _ => False }, fun _ _ => rfl, fun _ => rfl, fun m => ?_, fun w hw => hw.1.elim⟩
  constructor
  · rintro ⟨_, hd⟩
    exfalso
    apply hd
    right
    ext x
    exact hE.elim x
  · rintro ⟨_, hp⟩
    exact hp.1.elim

/-- The strong form of proposition `Z01b.dec` (a): if there is at least one value, use the transitions of the machine `pair_aut`, weights 0, final weights 1, and acceptance
"the last letter is 1 and $\neg$ `DMle` $\Phi(Tm)\,\Phi(m)$". -/
theorem repRegA {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    [Preorder (RunVal Γ)] (U : Set (RunVal Γ)) (hR : RunsBounded M)
    (hU : ∀ x, x ∈ U → CountBdd M x) (v : RunVal Γ) : RepReg (setA M U) := by
  obtain ⟨σ, inst, A, g, last1, hlast, hg⟩ := pair_aut M U hR hU v
  refine ⟨σ, inst,
    UDECb.reweight A (fun _ _ => 0) (fun _ => 1) (fun s => last1 s ∧ ¬ DMle (g s).1 (g s).2),
    fun _ _ => rfl, fun _ => rfl, fun m => ?_, fun w hw => ?_⟩
  · rw [UDECb.mem_pos_A]
    constructor
    · rintro ⟨hm, hd⟩
      refine ⟨hm, ?_, ?_⟩
      · exact (hlast _).2 (UDECb.bits_getLast m (by omega))
      · rw [(hg m hm).1]
        exact hd
    · rintro ⟨hm, _, hd⟩
      refine ⟨hm, ?_⟩
      rw [(hg m hm).1] at hd
      exact hd
  · rw [UDECb.mem_pos_A] at hw
    exact UDECb.exists_num_of_last w ((hlast w).1 hw.1)

/-- The strong form of proposition `Z01b.dec` (b): keep the weights of the machine `pair_aut` and change the acceptance to "the last letter is 1 and $\Phi(Tm) = \Phi(m)$". -/
theorem repB {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    (U : Set (RunVal Γ)) (hR : RunsBounded M) (hU : ∀ x, x ∈ U → CountBdd M x)
    (v : RunVal Γ) : RepB M U v := by
  obtain ⟨σ, inst, A, g, last1, hlast, hg⟩ := pair_aut M U hR hU v
  refine ⟨σ, inst, UDECb.reweight A A.wt A.fin (fun s => last1 s ∧ (g s).1 = (g s).2),
    fun m hm => ⟨?_, ?_⟩, fun w hw => ?_⟩
  · show last1 ((UDECb.reweight A A.wt A.fin _).runFrom A.start (Nat.bits m)) ∧
        (g ((UDECb.reweight A A.wt A.fin _).runFrom A.start (Nat.bits m))).1 =
          (g ((UDECb.reweight A A.wt A.fin _).runFrom A.start (Nat.bits m))).2 ↔ _
    rw [UDECb.runFrom_reweight, (hg m hm).1]
    exact ⟨fun h => h.2, fun h => ⟨(hlast _).2 (UDECb.bits_getLast m (by omega)), h⟩⟩
  · show (UDECb.reweight A A.wt A.fin _).wsum A.start (Nat.bits m) +
        A.fin ((UDECb.reweight A A.wt A.fin _).runFrom A.start (Nat.bits m)) = _
    rw [UDECb.runFrom_reweight, UDECb.wsum_reweight_same]
    exact (hg m hm).2
  · have hw' : last1 ((UDECb.reweight A A.wt A.fin _).runFrom A.start w) ∧ _ := hw
    rw [UDECb.runFrom_reweight] at hw'
    exact UDECb.exists_num_of_last w ((hlast w).1 hw'.1)

end UDecFull

/-- Proof of **proposition `Z01b.dec` in the strength of the written proof**. -/
theorem dec_full : dec_full_stmt.{u, v} := by
  intro Q Γ _ _ M _ U hR hU
  refine ⟨?_, fun v => UDecFull.repB M U hR hU v⟩
  rcases isEmpty_or_nonempty (RunVal Γ) with hE | ⟨⟨v0⟩⟩
  · exact UDecFull.repRegA_empty M U hE
  · exact UDecFull.repRegA M U hR hU v0

/-- The present form `dec_stmt` is a corollary of the strong form (`RepReg → RepZ`, `RepB → RepZ (setB …)`). -/
theorem dec_of_dec_full : dec_full_stmt.{u, v} → dec_stmt.{u, v} := by
  intro h Q Γ _ _ M _ U hR hU
  obtain ⟨ha, hb⟩ := h M U hR hU
  exact ⟨UDecFull.repZ_of_repReg _ ha, fun v => UDecFull.repZ_of_repB M U v (hb v)⟩

example : dec_stmt.{u, v} := dec_of_dec_full dec_full

end Collatz.Buchi.R3.Z01b
