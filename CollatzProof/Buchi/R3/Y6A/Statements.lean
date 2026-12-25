/-
Statements of Theorem `Y6A.y6a`. The body of the proof is not written here (only the statements).
However, the consequences between statements (the splitting of bases, the range of `B`) and the calibration of the hypotheses (an example showing that
the statement becomes false when well-foundedness is dropped, the first calibration in the written proof) are proved here as `theorem`s (no `sorry`).

Written proof: the setting, the theorem and the calibrations for the map $\lfloor4x/3\rfloor$.


Reused existing definitions:
* `RelRecognizedBy` (`Order.lean`, least-significant-digit alignment, the pair word with minimal padding `encPair`),
* `ltDFA`, `lt_relRecognized` (`Order.lean`), `encPair_swap` (`LemmaB.lean`).
Only `T4` and the descent predicate `Desc4` are newly defined (no earlier file defines `⌊4x/3⌋`).
-/
import CollatzProof.Buchi.Order

set_option autoImplicit false

namespace Collatz.Buchi.R3.Y6A

open Collatz.Buchi

/-- The written proof's $T_4(x) = \lfloor 4x/3\rfloor$. Division of natural numbers rounds down, so `4 * x / 3` is exactly this.
For `x = 3m + r` (`r < 3`), `T4 x = 4m + r = x + x / 3`. The halting class `3 ∣ x` is not built into the map;
it is expressed on the side of the descent predicate `Desc4` as "it descends only at points with `3 ∤ x`" (as the written proof's (iii) reads). -/
def T4 (x : ℕ) : ℕ := 4 * x / 3

/-- The written proof's (iii) (every step, no waiting): `T4 x ≺ x` for **every** `x > B` with `3 ∤ x`.
`R y x` is read as `y ≺ x` (the direction of `RelRecognizedBy`: `encPair k y x ∈ N.accepts ↔ R y x`).
Note: "does not halt" means "does not stop at that step (`3 ∤ x`)", not `h(x) = ∞`. -/
def Desc4 (B : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ x, B < x → ¬ 3 ∣ x → R (T4 x) x

/-- **Theorem `Y6A.y6a`**. The written proof's statement:
"Let $k \ge 2$ with $3 \nmid k$, and let $B \ge 2$. There is no relation $\prec$ on $\mathbb N$ satisfying the following three conditions at once:
(i) $\prec$ is $k$-automatic (least-significant-digit alignment, a deterministic machine with $N$ states). (ii) $\prec$ is transitive and well-founded.
(iii) $T_4(x) \prec x$ for every $x > B$ with $3 \nmid x$ (at every step)."

Range of bases: **every** base with `2 ≤ k` and `¬ 3 ∣ k`. It includes both base 2 and the bases $2^e$ (`y6a_pow2_stmt`) and the bases not divisible by 3
that are not powers of 2 (5, 7, 10 and so on; `y6a_nonpow2_stmt`). Nothing is claimed for $3 \mid k$ (a dead end in the written proof).
(i) is `RelRecognizedBy k R N` (the state type `τ` of `N` is finite, the number of states is `Fintype.card τ`). Well-foundedness in (ii) is
`WellFounded R` (every nonempty subset has a minimal element; irreflexivity follows from this). No total or partial order is assumed.
Equivalent to the written proof (no difference in either direction). -/
def y6a_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → ¬ 3 ∣ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, 2 ≤ B → ¬ Desc4 B R

/-- The form of Theorem `Y6A.y6a` without the lower bound on `B` (the written proof's `B ≥ 2` is not needed, since descent above `B < 2` includes descent above `B = 2`;
one direction of the equivalence is shown by `y6a_anyB_of_y6a`. Not weaker than the written proof). -/
def y6a_anyB_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → ¬ 3 ∣ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, ¬ Desc4 B R

/-- The part of Theorem `Y6A.y6a` for the bases $2^e$ (`e ≥ 1`) (including base 2). `3 ∤ 2^e` holds automatically. -/
def y6a_pow2_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {e : ℕ}, 1 ≤ e →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy (2 ^ e) R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, 2 ≤ B → ¬ Desc4 B R

/-- The part of Theorem `Y6A.y6a` for the bases that are not powers of 2 (`3 ∤ k`; for example 5, 7, 10, 11, 14). -/
def y6a_nonpow2_stmt.{u} : Prop :=
  ∀ {τ : Type u} [Fintype τ] {k : ℕ}, 2 ≤ k → (¬ ∃ e, k = 2 ^ e) → ¬ 3 ∣ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) → WellFounded R →
      ∀ B : ℕ, 2 ≤ B → ¬ Desc4 B R

/-- Descent is preserved when `B` is increased: `Desc4 B R → Desc4 B' R` for `B ≤ B'`. -/
theorem desc4_mono {B B' : ℕ} (h : B ≤ B') {R : ℕ → ℕ → Prop} (hd : Desc4 B R) : Desc4 B' R :=
  fun x hx h3 => hd x (by omega) h3

theorem y6a_anyB_of_y6a.{u} : y6a_stmt.{u} → y6a_anyB_stmt.{u} := by
  intro h τ _ k hk hk3 R N hN htr hwf B hd
  exact h hk hk3 hN htr hwf (max B 2) (le_max_right _ _) (desc4_mono (le_max_left _ _) hd)

theorem y6a_of_anyB.{u} : y6a_anyB_stmt.{u} → y6a_stmt.{u} := by
  intro h τ _ k hk hk3 R N hN htr hwf B _ hd
  exact h hk hk3 hN htr hwf B hd

lemma not_three_dvd_two_pow (e : ℕ) : ¬ 3 ∣ 2 ^ e := by
  have key : ∀ e : ℕ, 2 ^ e % 3 = 1 ∨ 2 ^ e % 3 = 2 := by
    intro e
    induction e with
    | zero => left; rfl
    | succ e ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide
  intro h
  rcases key e with h1 | h1 <;> omega

theorem y6a_pow2_of_y6a.{u} : y6a_stmt.{u} → y6a_pow2_stmt.{u} := by
  intro h τ _ e he R N hN htr hwf B hB
  have hk : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  exact h hk (not_three_dvd_two_pow e) hN htr hwf B hB

theorem y6a_nonpow2_of_y6a.{u} : y6a_stmt.{u} → y6a_nonpow2_stmt.{u} := by
  intro h τ _ k hk _ hk3 R N hN htr hwf B hB
  exact h hk hk3 hN htr hwf B hB

/-- From the two parts to the whole (the splitting of bases covers everything: `k` is either `2^e` or not). -/
theorem y6a_of_parts.{u} : y6a_pow2_stmt.{u} → y6a_nonpow2_stmt.{u} → y6a_stmt.{u} := by
  intro h2 hn τ _ k hk hk3 R N hN htr hwf B hB
  by_cases hp : ∃ e, k = 2 ^ e
  · obtain ⟨e, rfl⟩ := hp
    have he : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; simp at hk
      · exact h0
    exact h2 he hN htr hwf B hB
  · exact hn hk hp hk3 hN htr hwf B hB

/-! ## Calibration (the first calibration in the written proof, proved): well-foundedness cannot be dropped

$y \prec x :\iff y > x$ is recognized in every base by a two-state machine, is transitive and irreflexive, and satisfies
(iii) since `T4 x > x` for `x ≥ 3` (it is only not well-founded). `wf_needed` below shows this. The version that drops transitivity (the second
calibration in the written proof, on the one-step relation `y = T4 x`) needs machinery for automaticity of
Presburger relations, so it is not written here (it is outside the claimed statement). -/

/-- The machine recognizing `y > x` (`ltDFA` with the two components of each letter exchanged). -/
def gtDFA : DFA (ℕ × ℕ) (Fin 2) := ltDFA.comap Prod.swap

theorem gt_relRecognized {k : ℕ} (hk : 2 ≤ k) : RelRecognizedBy k (fun y x => x < y) gtDFA := by
  intro y x
  have h1 : encPair k y x ∈ gtDFA.accepts ↔ (encPair k y x).map Prod.swap ∈ ltDFA.accepts := by
    unfold gtDFA
    rw [DFA.accepts_comap]
    rfl
  rw [h1, encPair_swap]
  exact lt_relRecognized hk x y

lemma lt_T4 {x : ℕ} (hx : 3 ≤ x) : x < T4 x := by
  unfold T4; omega

/-- The Lean form of the statement of the first calibration in the written proof: for every base `k ≥ 2` there is a relation satisfying (i)
(`gtDFA`), transitivity, irreflexivity and (iii) (`B = 2`). Hence the `WellFounded R` of y6a_stmt cannot be dropped. However, the state
type of `gtDFA` is `Fin 2` (universe 0), so what this shows is only that `y6a_stmt.{0}` becomes false when well-foundedness is dropped.


**Weak form**. A form that does not state "not well-founded" in the conclusion; it is kept as a corollary of `wf_needed_stmt` below
(the form "it is only not well-founded" of the written proof). -/
def wf_needed_weak_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∃ R : ℕ → ℕ → Prop, RelRecognizedBy k R gtDFA ∧
    (∀ x y z, R x y → R y z → R x z) ∧ (∀ x, ¬ R x x) ∧ Desc4 2 R

/-- `y ≺ x :⟺ x < y` is not well-founded (below each `m` there is always `m + 1`). -/
theorem not_wellFounded_gt : ¬ WellFounded (fun y x : ℕ => x < y) := by
  intro hwf
  obtain ⟨m, -, hm⟩ := hwf.has_min Set.univ ⟨0, Set.mem_univ 0⟩
  exact hm (m + 1) (Set.mem_univ _) (Nat.lt_succ_self m)

/-- The statement of the first calibration in the written proof (the form "it is only not well-founded"): for
every base `k ≥ 2` there is a relation satisfying (i) (`gtDFA`), transitivity, irreflexivity and (iii) (`B = 2`) that
is **not well-founded**. It is an example satisfying hypothesis (i), transitivity from (ii), and (iii), lacking only
well-foundedness, so the `WellFounded R` of `y6a_stmt` cannot be dropped (the remark on universe 0 is the same as for
the weak form above). Earlier this was in the form `wf_needed_weak_stmt`; "not well-founded" was added as a conjunct. -/
def wf_needed_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∃ R : ℕ → ℕ → Prop, RelRecognizedBy k R gtDFA ∧
    (∀ x y z, R x y → R y z → R x z) ∧ (∀ x, ¬ R x x) ∧ Desc4 2 R ∧ ¬ WellFounded R

theorem wf_needed : wf_needed_stmt := by
  intro k hk
  refine ⟨fun y x => x < y, gt_relRecognized hk, ?_, ?_, ?_, not_wellFounded_gt⟩
  · intro x y z h1 h2; exact lt_trans h2 h1
  · intro x; exact lt_irrefl x
  · intro x hx _; exact lt_T4 (by omega)

/-- The weak form is a corollary of `wf_needed`. -/
theorem wf_needed_weak : wf_needed_weak_stmt := by
  intro k hk
  obtain ⟨R, h1, h2, h3, h4, -⟩ := wf_needed hk
  exact ⟨R, h1, h2, h3, h4⟩

end Collatz.Buchi.R3.Y6A
