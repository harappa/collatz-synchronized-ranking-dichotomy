/-
**Proof of proposition `H3.lexpre` (preorder form)** (`H3.lexpre_stmt`).

Source: (1), (2), and the first half of (3) of the proof of `H3.lexpre` in the written proof. The statement is
`lexpre_stmt` in `R3/H3/Statements.lean`.


It does not follow from `H2.lexPre` (the strict weak order form): if the preorder $\preceq_j$ is not total, "incomparable in the strict part"
($y \not\prec_j x$ and $x \not\prec_j y$) and "equivalent" ($y \preceq_j x$ and $x \preceq_j y$) differ, and the lexicographic product
becomes a different relation (the strict part need not be a strict weak order). So it is shown directly.

* Recognition: move the component machines (universe `u`) to universe 0 by `DFA.reindex`, build the product with the closure lemmas (`F34.l4_rec_*`), and move back to universe `u`.

* Transitivity and irreflexivity: only the transitivity of the components is used (reflexivity is not used).
* Well-foundedness: suppose there is an infinite descending sequence $f$. Let $P(i)$ be "from some $N$ on, at every step, the components with index $j < i$ are equivalent",
  and show $P(i) \Rightarrow P(i+1)$: from $N$ on, $f$ keeps decreasing for $\preceq_i$, so by the well-foundedness of $\prec_i$,
  $\{f(n) \mid n \ge N\}$ has a $\prec_i$-minimal element $f(n_0)$; a strict descent in component $i$ at a step $n \ge n_0$ would give
  $f(n+1) \prec_i f(n_0)$, contradicting minimality. $P(m)$ says that the index of a step is at least $m$, a contradiction. Reflexivity is used.
* (3): `AutoWFWindow.autoWF_X0_all` (every base).
-/
import CollatzProof.Buchi.R3.H3.Defs
import CollatzProof.Buchi.R3.H2.U_F

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi Collatz.Buchi.R3.F34

universe u

namespace LexPre

/-- From a machine in universe `u` to a machine in universe 0 (states relabeled by `Fin (card σ)`). -/
lemma rec_down {k : ℕ} {R : ℕ → ℕ → Prop}
    (h : ∃ (σ : Type u) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ), RelRecognizedBy k R N) :
    l4_Rec k R := by
  obtain ⟨σ, hσ, N, hN⟩ := h
  refine ⟨Fin (Fintype.card σ), inferInstance, DFA.reindex (Fintype.equivFin σ) N, fun y x => ?_⟩
  rw [DFA.accepts_reindex]
  exact hN y x

/-- From a machine in universe 0 to a machine in universe `u` (states relabeled by `ULift`). -/
lemma rec_up {k : ℕ} {R : ℕ → ℕ → Prop} (h : l4_Rec k R) :
    ∃ (σ : Type u) (_ : Fintype σ) (N : DFA (ℕ × ℕ) σ), RelRecognizedBy k R N := by
  obtain ⟨σ, hσ, N, hN⟩ := h
  refine ⟨ULift.{u} σ, inferInstance, DFA.reindex Equiv.ulift.symm N, fun y x => ?_⟩
  rw [DFA.accepts_reindex]
  exact hN y x

/-- Recognition of the product (least-significant-digit alignment, base `k`). -/
theorem lexProd_rec {k m : ℕ} (pre : Fin m → ℕ → ℕ → Prop) (h : ∀ j, l4_Rec k (pre j)) :
    l4_Rec k (lexProd pre) := by
  classical
  let p' : ℕ → ℕ → ℕ → Prop := fun s y x => if hs : s < m then pre ⟨s, hs⟩ y x else False
  have hp' : ∀ s, s < m → l4_Rec k (p' s) := fun s hs =>
    l4_rec_congr (fun y x => by simp [p', hs]) (h ⟨s, hs⟩)
  let P : ℕ → ℕ → ℕ → Prop := fun s y x =>
    (p' s y x ∧ ¬ p' s x y) ∧ ∀ j, j < s → p' j y x ∧ p' j x y
  have hP : ∀ s, s < m → l4_Rec k (P s) := by
    intro s hs
    refine l4_rec_and (l4_rec_and (hp' s hs) (l4_rec_not (Collatz.Buchi.R3.H2.l4_rec_swap (hp' s hs))))
      (Collatz.Buchi.R3.H2.UF.l4_rec_bigand (fun j y x => p' j y x ∧ p' j x y) s ?_)
    intro j hj
    exact l4_rec_and (hp' j (by omega)) (Collatz.Buchi.R3.H2.l4_rec_swap (hp' j (by omega)))
  refine l4_rec_congr (fun y x => ?_) (l4_rec_bigor P m hP)
  constructor
  · rintro ⟨s, hs, ⟨h1, h2⟩, h3⟩
    refine ⟨⟨s, hs⟩, fun j hj => ?_, by simpa [p', hs] using h1, by simpa [p', hs] using h2⟩
    have hj' : (j : ℕ) < s := hj
    simpa [p', j.isLt] using h3 j hj'
  · rintro ⟨i, h1, h2, h3⟩
    refine ⟨i, i.isLt, ⟨by simpa [p', i.isLt] using h2, by simpa [p', i.isLt] using h3⟩,
      fun j hj => ?_⟩
    have hjm : j < m := by omega
    simpa [p', hjm] using h1 ⟨j, hjm⟩ hj

/-- Transitivity of the product (only the transitivity of the components is used). -/
theorem lexProd_trans {m : ℕ} (pre : Fin m → ℕ → ℕ → Prop)
    (htr : ∀ j x y z, pre j x y → pre j y z → pre j x z) :
    ∀ x y z, lexProd pre x y → lexProd pre y z → lexProd pre x z := by
  intro x y z ⟨i, hi, hs1, hs2⟩ ⟨i', hi', ht1, ht2⟩
  rcases lt_trichotomy i i' with hlt | rfl | hlt
  · refine ⟨i, fun j hj => ?_, htr i x y z hs1 (hi' i hlt).1, fun hzx => ?_⟩
    · exact ⟨htr j x y z (hi j hj).1 (hi' j (hj.trans hlt)).1,
        htr j z y x (hi' j (hj.trans hlt)).2 (hi j hj).2⟩
    · exact hs2 (htr i y z x (hi' i hlt).1 hzx)
  · refine ⟨i, fun j hj => ?_, htr i x y z hs1 ht1, fun hzx => ?_⟩
    · exact ⟨htr j x y z (hi j hj).1 (hi' j hj).1, htr j z y x (hi' j hj).2 (hi j hj).2⟩
    · exact ht2 (htr i z x y hzx hs1)
  · refine ⟨i', fun j hj => ?_, htr i' x y z (hi i' hlt).1 ht1, fun hzx => ?_⟩
    · exact ⟨htr j x y z (hi j (hj.trans hlt)).1 (hi' j hj).1,
        htr j z y x (hi' j hj).2 (hi j (hj.trans hlt)).2⟩
    · exact ht2 (htr i' z x y hzx (hi i' hlt).1)

/-- Irreflexivity of the product. -/
theorem lexProd_irrefl {m : ℕ} (pre : Fin m → ℕ → ℕ → Prop) : ∀ x, ¬ lexProd pre x x := by
  rintro x ⟨i, -, h1, h2⟩
  exact h2 h1

/-- The core of well-foundedness: if the components are reflexive and transitive with well-founded strict parts, the product has no infinite descending sequence. -/
theorem no_desc {m : ℕ} (pre : Fin m → ℕ → ℕ → Prop) (hrefl : ∀ j x, pre j x x)
    (htr : ∀ j x y z, pre j x y → pre j y z → pre j x z)
    (hwf : ∀ j, WellFounded (fun y x => pre j y x ∧ ¬ pre j x y))
    (f : ℕ → ℕ) (hf : ∀ n, lexProd pre (f (n + 1)) (f n)) : False := by
  -- P i: from some N on, at every step, the components with index j < i are equivalent.
  let P : ℕ → Prop := fun i => ∃ N, ∀ n, N ≤ n → ∀ j : Fin m, (j : ℕ) < i →
    pre j (f (n + 1)) (f n) ∧ pre j (f n) (f (n + 1))
  -- under P i, the index of each step is at least i.
  have wit : ∀ i N, (∀ n, N ≤ n → ∀ j : Fin m, (j : ℕ) < i →
      pre j (f (n + 1)) (f n) ∧ pre j (f n) (f (n + 1))) →
      ∀ n, N ≤ n → ∀ i' : Fin m, pre i' (f (n + 1)) (f n) → ¬ pre i' (f n) (f (n + 1)) →
        i ≤ (i' : ℕ) := by
    intro i N hN n hn i' _ h2
    by_contra hlt
    exact h2 (hN n hn i' (by omega)).2
  have step : ∀ i, i < m → P i → P (i + 1) := by
    intro i hi ⟨N, hN⟩
    let ii : Fin m := ⟨i, hi⟩
    -- (a) from N on, f decreases for ⪯_i.
    have hdown : ∀ n, N ≤ n → pre ii (f (n + 1)) (f n) := by
      intro n hn
      obtain ⟨i', hE, hS1, hS2⟩ := hf n
      have hge := wit i N hN n hn i' hS1 hS2
      rcases Nat.lt_or_ge i (i' : ℕ) with hlt | hle
      · exact (hE ii hlt).1
      · have : i' = ii := Fin.ext (by simp [ii]; omega)
        rw [← this]; exact hS1
    -- (b) chain: if n0 ≤ n, then f n ⪯_i f n0.
    have hchain : ∀ n0, N ≤ n0 → ∀ n, n0 ≤ n → pre ii (f n) (f n0) := by
      intro n0 hn0 n hn
      induction n, hn using Nat.le_induction with
      | base => exact hrefl ii (f n0)
      | succ n hn ih => exact htr ii _ _ _ (hdown n (hn0.trans hn)) ih
    -- (c) a minimal element for the strict part of ⪯_i.
    obtain ⟨a, ⟨n0, hn0, rfl⟩, hmin⟩ := (hwf ii).has_min {y | ∃ n, N ≤ n ∧ f n = y}
      ⟨f N, N, le_rfl, rfl⟩
    -- (d) from n0 on, the index of each step is greater than i, so component i is equivalent.
    refine ⟨n0, fun n hn j hj => ?_⟩
    obtain ⟨i', hE, hS1, hS2⟩ := hf n
    have hNn : N ≤ n := hn0.trans hn
    have hge := wit i N hN n hNn i' hS1 hS2
    have hne : (i' : ℕ) ≠ i := by
      intro heq
      have hi' : i' = ii := Fin.ext (by simp [ii, heq])
      rw [hi'] at hS1 hS2
      apply hmin (f (n + 1)) ⟨n + 1, by omega, rfl⟩
      refine ⟨htr ii _ _ _ hS1 (hchain n0 hn0 n hn), fun h => hS2 ?_⟩
      exact htr ii _ _ _ (hchain n0 hn0 n hn) h
    rcases Nat.lt_or_ge (j : ℕ) i with hji | hji
    · exact hN n hNn j hji
    · have hj' : j = ii := Fin.ext (by simp [ii]; omega)
      rw [hj']
      exact hE ii (by simp [ii]; omega)
  have hall : ∀ i, i ≤ m → P i := by
    intro i
    induction i with
    | zero => intro _; exact ⟨0, fun n _ j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ i ih => intro hi; exact step i (by omega) (ih (by omega))
  obtain ⟨N, hN⟩ := hall m le_rfl
  obtain ⟨i', _, hS1, hS2⟩ := hf N
  have := wit m N hN N le_rfl i' hS1 hS2
  exact absurd i'.isLt (by omega)

/-- Well-foundedness of the product. -/
theorem lexProd_wf {m : ℕ} (pre : Fin m → ℕ → ℕ → Prop) (hrefl : ∀ j x, pre j x x)
    (htr : ∀ j x y z, pre j x y → pre j y z → pre j x z)
    (hwf : ∀ j, WellFounded (fun y x => pre j y x ∧ ¬ pre j x y)) :
    WellFounded (lexProd pre) := by
  refine ⟨fun x => ?_⟩
  by_contra hx
  obtain ⟨f, -, hf⟩ := not_acc_iff_exists_descending_chain.mp hx
  exact no_desc pre hrefl htr hwf f hf

end LexPre

open LexPre in
/-- **Proposition `H3.lexpre`** (preorder form, `lexpre_stmt`). For every base `k ≥ 2` (bases that are not powers of 2 and bases `2^e`; for (3),
`autoWF_X0_all` covers every base), any number `m` of components, least-significant-digit alignment. -/
theorem lexpre : lexpre_stmt.{u} := by
  intro k hk m pre hrec hrefl htr
  have hrec0 : l4_Rec k (lexProd pre) := lexProd_rec pre (fun j => rec_down (hrec j))
  refine ⟨⟨rec_up hrec0, lexProd_trans pre htr, lexProd_irrefl pre⟩, fun hwf => ?_⟩
  have hwf' := lexProd_wf pre hrefl htr hwf
  refine ⟨hwf', fun X0 => ?_⟩
  obtain ⟨σ, hσ, N, hN⟩ := hrec0
  exact Collatz.Buchi.AutoWFWindow.autoWF_X0_all hk hN (lexProd_trans pre htr) hwf' X0

/-! ## Check: the hypotheses are not vacuous (the preorder `≤` with one component; its strict part `<` is well-founded) -/

open LexPre in
example : ∃ pre : Fin 1 → ℕ → ℕ → Prop,
    (∀ j, l4_Rec 2 (pre j)) ∧ (∀ j x, pre j x x) ∧ (∀ j x y z, pre j x y → pre j y z → pre j x z) ∧
    (∀ j, WellFounded (fun y x => pre j y x ∧ ¬ pre j x y)) := by
  refine ⟨fun _ y x => y ≤ x, fun _ => ?_, fun _ x => le_rfl, fun _ x y z h1 h2 => h1.trans h2, fun _ => ?_⟩
  · have h : l4_Rec 2 (fun y x => y < x) := ⟨Fin 2, inferInstance, ltDFA, lt_relRecognized le_rfl⟩
    exact l4_rec_congr (fun y x => by simp only [not_lt]) (l4_rec_not (Collatz.Buchi.R3.H2.l4_rec_swap h))
  · refine Subrelation.wf (fun {y x} h => ?_) (wellFounded_lt (α := ℕ))
    exact lt_of_le_not_ge h.1 h.2

end Collatz.Buchi.R3.H3
