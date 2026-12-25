import CollatzProof.Buchi.R3.H1.Main

/-!
# A stronger statement of the example `t2_stmt`, in the form of the written proof (no `sorry`)

In `Statements.lean`, `t2_stmt` states the following two of the written proof's claims about this example
weakly or omits them:

* Informal: "all cycles of $\Gamma(R)$ are contracting". `t2_stmt` has only `gR.CondC` (no expanding cycle, $\prod A \le \prod D$).
* Informal: "(The cycle $1 \to 0 \to 1$ is neutral.) However, no point realizes this whole walk (an odd $n$ goes to $2n + 2 \mapsto n + 1$, and
  $n + 1$ is even)". Not in `t2_stmt`.

`t2_full_stmt` adds these two (the remaining conjuncts of `t2_stmt` are unchanged). Correspondence between the written proof's wording and the Lean formulation:

| Informal | Lean | |---|---| | all cycles of $\Gamma(R)$ are contracting | `gR.CondC ∧ gR.NoNeutral` (on every closed walk `gR.ClosedWalk`
of `SyncDicho`, $\prod A \le \prod D$ and $\ne$); the equivalent single formula `∀ L q, gR.ClosedWalk L q → gR.prodA L q < gR.prodD L q`
is the lemma `UT2F.strict_iff` | | the neutral cycle $1 \to 0 \to 1$ | the same `q` as in `t2_stmt` (`G.FineClosedWalk 1 2 q`, $q_0 = 1$,
$q_1 = 0$, $A = D = 2$) | | no point realizes this whole walk | (b1) `¬ ∃ x, 1 ≤ x ∧ ∀ i ≤ 2, G.clsJ 1 (G.step^[i] x) = q i`: no positive
$x$ has $x, g(x), g^2(x)$ in the classes $q_0, q_1, q_2$ modulo 2 | | (the infinite periodic reading) no point whose class sequence repeats
$q$ periodically for all $m$ | (b2) `¬ ∃ x, 1 ≤ x ∧ ∀ m, G.clsJ 1 (G.step^[m] x) = q (m % 2)` (follows from (b1); (b1) is the stronger) |

Formulations not equivalent to the written proof: none. (b1) reads "a point realizing the whole walk" of the written proof literally, as the
realization of a finite walk (length 2, vertices $q_0, q_1, q_2$). (b2) is the infinite periodic reading; it is weaker than (b1), so both are stated.
Points are restricted to positive ones ($x \ge 1$), as in `RealEdge` (the value of `step` at $x = 0$ is not used).

Scope (the same as the header of `Statements.lean`): all classes active, `PMap 2 1` with $K = 1$, bases in (a′) every $k \ge 2$ (both bases that are
powers of 2 and bases that are not; no case split), least-significant-digit alignment, the rank is a function $\Phi$, every step, finitely many exceptions.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

/-- The statement of the example `t2_stmt` in the form of the written proof: `t2_stmt` plus (a) $\Gamma(R)$ also has no neutral cycle
(`gR.NoNeutral`; together with `gR.CondC`, "all cycles are contracting"), (b1) no positive point realizes the whole neutral closed walk
$q = (1, 0, 1)$, (b2) no positive point has a class sequence repeating $q$ with period 2. The correspondence is the table at the top of the file. -/
def t2_full_stmt : Prop :=
  ∃ G : PMap 2 1, (∀ s, G.br s = t2Br s) ∧ IsPow2Mult G ∧
    (∃ q : ℕ → Fin (2 ^ 1), G.FineClosedWalk 1 2 q ∧ q 0 = ⟨1, by norm_num⟩ ∧ q 1 = ⟨0, by norm_num⟩ ∧
      G.finePA 1 2 q = 2 ∧ G.finePD 1 2 q = 2 ∧
      (¬ ∃ x, 1 ≤ x ∧ ∀ i ≤ 2, G.clsJ 1 (G.step^[i] x) = q i) ∧
      (¬ ∃ x, 1 ≤ x ∧ ∀ m, G.clsJ 1 (G.step^[m] x) = q (m % 2))) ∧
    G.sig ⟨0, by norm_num⟩ = 1 ∧ G.sig ⟨1, by norm_num⟩ = 3 ∧ G.AllSigmaFin ∧
    (∃ gR : FMap (2 ^ 1), (∀ s, gR.br s = some (t2RBr s)) ∧ G.IsReturnMap gR ∧ gR.CondC ∧ gR.NoNeutral) ∧
    G.FineContracting 2 ∧ G.CondA' ∧ G.CondA''At 2

namespace UT2F

/-- The equivalence of the two formulations of "all cycles are contracting" (for a general map of $\mathcal F(M)$). -/
lemma strict_iff {M : ℕ} (g : FMap M) :
    (g.CondC ∧ g.NoNeutral) ↔ ∀ L q, g.ClosedWalk L q → g.prodA L q < g.prodD L q := by
  constructor
  · rintro ⟨hC, hN⟩ L q hw
    exact lt_of_le_of_ne (hC L q hw) (hN L q hw)
  · intro h
    exact ⟨fun L q hw => (h L q hw).le, fun L q hw => (h L q hw).ne⟩

/-- A map whose return-map branches are `t2RBr` has no neutral cycle ($\prod A = 1$, $\prod D = 2^L$, $L \ge 1$). -/
lemma noNeutral_of_t2R (gR : FMap (2 ^ 1)) (hbr : ∀ s, gR.br s = some (t2RBr s)) : gR.NoNeutral := by
  intro L q hw
  have hA : gR.prodA L q = 1 := by
    unfold FMap.prodA
    apply Finset.prod_eq_one
    intro i _
    unfold FMap.coefA
    rw [hbr]
    unfold t2RBr
    split_ifs <;> rfl
  have hD : gR.prodD L q = 2 ^ L := by
    unfold FMap.prodD
    rw [show (2 : ℕ) ^ L = ∏ _i ∈ Finset.range L, 2 by rw [Finset.prod_const, Finset.card_range]]
    apply Finset.prod_congr rfl
    intro i _
    unfold FMap.coefD
    rw [hbr]
    unfold t2RBr
    split_ifs <;> rfl
  rw [hA, hD]
  have h1 : 1 ≤ L := hw.1
  have : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h1
  omega

/-- (b1): an odd positive point $x$ goes $x \mapsto 2x + 2 \mapsto x + 1$, and $x + 1$ is even. Hence no positive point realizes the sequence of classes
$1, 0, 1$ modulo 2. -/
lemma no_realize (G : PMap 2 1) (hG : ∀ s, G.br s = t2Br s) (q : ℕ → Fin (2 ^ 1))
    (h0 : q 0 = ⟨1, by norm_num⟩) (hL : q 2 = q 0) :
    ¬ ∃ x, 1 ≤ x ∧ ∀ i ≤ 2, G.clsJ 1 (G.step^[i] x) = q i := by
  rintro ⟨x, -, hx⟩
  have hx0 := hx 0 (by norm_num)
  have hx2 := hx 2 le_rfl
  rw [hL, h0] at hx2
  rw [h0] at hx0
  have hodd : x % 2 = 1 := by
    have := congrArg Fin.val hx0
    simpa [PMap.clsJ] using this
  have e1 : G.step x = 2 * x + 2 := by rw [UU11.t2_step G hG, if_neg (by omega)]
  have e2 : G.step (2 * x + 2) = x + 1 := by rw [UU11.t2_step G hG, if_pos (by omega)]; omega
  have hit : G.step^[2] x = x + 1 := by
    show G.step (G.step x) = x + 1
    rw [e1, e2]
  rw [hit] at hx2
  have := congrArg Fin.val hx2
  simp [PMap.clsJ] at this
  omega

/-- (b1) ⇒ (b2): a point repeating periodically realizes, in particular, $q_0, q_1, q_2$ in its first three terms ($q_2 = q_0$). -/
lemma no_periodic (G : PMap 2 1) (q : ℕ → Fin (2 ^ 1)) (hL : q 2 = q 0)
    (h : ¬ ∃ x, 1 ≤ x ∧ ∀ i ≤ 2, G.clsJ 1 (G.step^[i] x) = q i) :
    ¬ ∃ x, 1 ≤ x ∧ ∀ m, G.clsJ 1 (G.step^[m] x) = q (m % 2) := by
  rintro ⟨x, hx1, hx⟩
  refine h ⟨x, hx1, fun i hi => ?_⟩
  interval_cases i
  · simpa using hx 0
  · simpa using hx 1
  · rw [hx 2, hL]

end UT2F

/-- The example `t2_stmt` (in the form of the written proof). Uses the existing `t2` and proves only the added (a), (b1), (b2). -/
theorem t2_full : t2_full_stmt := by
  obtain ⟨G, hG, hP, ⟨q, hw, hq0, hq1, hA, hD⟩, hs0, hs1, hall, ⟨gR, hbr, hret, hC⟩, hfine, hA', hA''⟩ := t2
  have hL : q 2 = q 0 := hw.2.1
  have hb1 := UT2F.no_realize G hG q hq0 hL
  exact ⟨G, hG, hP, ⟨q, hw, hq0, hq1, hA, hD, hb1, UT2F.no_periodic G q hL hb1⟩, hs0, hs1, hall,
    ⟨gR, hbr, hret, hC, UT2F.noNeutral_of_t2R gR hbr⟩, hfine, hA', hA''⟩

/-- Check of strength: `t2_stmt` follows from the statement in the form of the written proof. -/
theorem t2_full_imp : t2_full_stmt → t2_stmt := by
  rintro ⟨G, hG, hP, ⟨q, hw, hq0, hq1, hA, hD, -, -⟩, hs0, hs1, hall, ⟨gR, hbr, hret, hC, -⟩, hfine, hA', hA''⟩
  exact ⟨G, hG, hP, ⟨q, hw, hq0, hq1, hA, hD⟩, hs0, hs1, hall, ⟨gR, hbr, hret, hC⟩, hfine, hA', hA''⟩

end Collatz.Buchi.R3.H1
