/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_LEVA`.
Written proof: the proof of proposition `LevL.lev_stmt` (a).

* `levA_classes`: $C_j := \{c(u', v') : u' \in D,\ \lvert v'\rvert = \lvert u'\rvert,\ \mathrm{ht}(X^{u'}_{v'}) \ge \omega^j\}$.
  ($\Leftarrow$) moves the height of the piece to $(u, v)$ by `U_LEV0` (`piece_ht_congr`), then R2 (`htOn_mono`) and R3 (`rk_eq_htOn_below`).
  ($\Rightarrow$) is by contraposition: if every piece has $\mathrm{ht} < \omega^j$, then the decomposition (`below_subset_pieces`), finiteness of the short
  elements (`below_short_finite`, `htOn_finite_lt`) and `U_UNION` (`htOn_union_lt`, with the index set extended by `Option` to add the set of short elements) give
  $\mathrm{ht}(\downarrow u) < \omega^j$.
* `nfa_pieceCls`: states $S_{\mathcal D} \times Q \times Q$; on reading a letter $\sigma$, guess $\tau$ and move
  $(q_D, q_1, q_2) \mapsto (\delta_{\mathcal D}(q_D, \tau), \delta_{\mathcal A}(q_1, f(\tau, \sigma)), \delta_{\mathcal A}(q_2, f(\tau, \tau)))$.
  The form of the set of reachable states (`ULEVA.mem_evalFrom`) is by induction on words.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_LEV0
import CollatzProof.Buchi.R3.LevL.U_UNION

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace ULEVA

/-- The first letter of the convolution of words of equal length. -/
theorem convL_cons {X Γ : Type} (f : Option X × Option X → Γ) (a b : X) (as bs : List X) :
    convL f (a :: as) (b :: bs) = f (some a, some b) :: convL f as bs := by
  simp [convL, zipPad]

/-- The machine of the classes of pieces (as in the written proof). -/
def pieceNFA {X Γ SD Q : Type} (f : Option X × Option X → Γ) (𝒟 : DFA X SD) (𝒜 : DFA Γ Q)
    (C : Set (SD × Q × Q)) : NFA X (SD × Q × Q) where
  step s σ := Set.range fun τ : X =>
    (𝒟.step s.1 τ, 𝒜.step s.2.1 (f (some τ, some σ)), 𝒜.step s.2.2 (f (some τ, some τ)))
  start := {(𝒟.start, 𝒜.start, 𝒜.start)}
  accept := C

/-- The state after reading $u$ from the initial state `s`, guessing $v$ (of length $\lvert u\rvert$). -/
def runFrom {X Γ SD Q : Type} (f : Option X × Option X → Γ) (𝒟 : DFA X SD) (𝒜 : DFA Γ Q)
    (s : SD × Q × Q) (v u : List X) : SD × Q × Q :=
  (𝒟.evalFrom s.1 v, 𝒜.evalFrom s.2.1 (convL f v u), 𝒜.evalFrom s.2.2 (convL f v v))

/-- The form of the set of reachable states. -/
theorem mem_evalFrom {X Γ SD Q : Type} (f : Option X × Option X → Γ) (𝒟 : DFA X SD) (𝒜 : DFA Γ Q)
    (C : Set (SD × Q × Q)) (u : List X) (S : Set (SD × Q × Q)) (p : SD × Q × Q) :
    p ∈ (pieceNFA f 𝒟 𝒜 C).evalFrom S u ↔
      ∃ s ∈ S, ∃ v : List X, v.length = u.length ∧ p = runFrom f 𝒟 𝒜 s v u := by
  induction u generalizing S with
  | nil =>
    simp only [NFA.evalFrom_nil, List.length_nil, List.length_eq_zero_iff]
    constructor
    · intro hp
      exact ⟨p, hp, [], rfl, by simp [runFrom, convL, zipPad]⟩
    · rintro ⟨s, hs, v, rfl, rfl⟩
      simpa [runFrom, convL, zipPad] using hs
  | cons σ u ih =>
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨s', hs', v, hv, rfl⟩
      rw [NFA.mem_stepSet] at hs'
      obtain ⟨s, hs, hst⟩ := hs'
      obtain ⟨τ, rfl⟩ := hst
      refine ⟨s, hs, τ :: v, by simp [hv], ?_⟩
      simp [runFrom, convL_cons, DFA.evalFrom_cons]
    · rintro ⟨s, hs, v, hv, rfl⟩
      cases v with
      | nil => simp at hv
      | cons τ v =>
        refine ⟨(𝒟.step s.1 τ, 𝒜.step s.2.1 (f (some τ, some σ)), 𝒜.step s.2.2 (f (some τ, some τ))),
          ?_, v, by simpa using hv, ?_⟩
        · rw [NFA.mem_stepSet]
          exact ⟨s, hs, τ, rfl⟩
        · simp [runFrom, convL_cons, DFA.evalFrom_cons]

/-- The type of words of length `n` is finite. -/
theorem finite_len {X : Type} [Fintype X] (n : ℕ) : Finite {v : List X // v.length = n} :=
  (List.finite_length_eq X n).to_subtype

end ULEVA

/-- The claim in the written proof: for $j \ge 1$ there is a set of classes $C_j$ with $\mathrm{rk}(u) \ge \omega^j \iff$ there is $v$ of length $\lvert u\rvert$
with $c(u, v) \in C_j$. -/
theorem levA_classes {X Γ SD Q : Type} [Fintype X] [Fintype SD] [Fintype Q] (f : Option X × Option X → Γ)
    (𝒟 : DFA X SD) (𝒜 : DFA Γ Q) (R : List X → List X → Prop) (hA : AutoStruct f 𝒟 𝒜 R)
    (hwf : WellFounded (RD 𝒟.accepts R)) (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : Set (SD × Q × Q), ∀ (u : List X) (hu : u ∈ 𝒟.accepts),
      (Ordinal.omega0 ^ (j : Ordinal.{0}) ≤ rk (RD 𝒟.accepts R) hwf ⟨u, hu⟩ ↔
        ∃ v : List X, v.length = u.length ∧ pieceCls f 𝒟 𝒜 u v ∈ C) := by
  have htr : ∀ a b c : {u // u ∈ 𝒟.accepts}, RD 𝒟.accepts R a b → RD 𝒟.accepts R b c →
      RD 𝒟.accepts R a c :=
    fun a b c h1 h2 => hA.2.1 a.1 b.1 c.1 a.2 b.2 c.2 h1 h2
  refine ⟨{c | ∃ (u' : List X) (_ : u' ∈ 𝒟.accepts) (v' : List X), v'.length = u'.length ∧
      pieceCls f 𝒟 𝒜 u' v' = c ∧
      Ordinal.omega0 ^ (j : Ordinal.{0}) ≤ htOn (RD 𝒟.accepts R) hwf (piece 𝒟.accepts R u' v')}, ?_⟩
  intro u hu
  have hrk : rk (RD 𝒟.accepts R) hwf ⟨u, hu⟩ =
      htOn (RD 𝒟.accepts R) hwf {x : {x // x ∈ 𝒟.accepts} | R x.1 u} :=
    rk_eq_htOn_below (RD 𝒟.accepts R) hwf htr ⟨u, hu⟩
  constructor
  · intro h
    by_contra hn
    have hlt : ∀ v : {v : List X // v.length = u.length},
        htOn (RD 𝒟.accepts R) hwf (piece 𝒟.accepts R u v.1) < Ordinal.omega0 ^ (j : Ordinal.{0}) := by
      intro v
      by_contra hv
      exact hn ⟨v.1, v.2, u, hu, v.1, v.2, rfl, not_lt.mp hv⟩
    have : Finite {v : List X // v.length = u.length} := ULEVA.finite_len u.length
    let T : Option {v : List X // v.length = u.length} → Set {x // x ∈ 𝒟.accepts} := fun i =>
      match i with
      | none => {x : {x // x ∈ 𝒟.accepts} | R x.1 u ∧ x.1.length < u.length}
      | some v => piece 𝒟.accepts R u v.1
    have hS : {x : {x // x ∈ 𝒟.accepts} | R x.1 u} ⊆ ⋃ i, T i := by
      intro x hx
      rcases below_subset_pieces 𝒟.accepts R u hx with hx' | hx'
      · exact Set.mem_iUnion.mpr ⟨none, hx'⟩
      · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx'
        exact Set.mem_iUnion.mpr ⟨some v, hv⟩
    have hT : ∀ i, htOn (RD 𝒟.accepts R) hwf (T i) < Ordinal.omega0 ^ (j : Ordinal.{0}) := by
      intro i
      cases i with
      | none =>
        refine lt_of_lt_of_le
          (htOn_finite_lt (RD 𝒟.accepts R) hwf _ (below_short_finite 𝒟.accepts R u)) ?_
        exact Ordinal.left_le_opow _ (by exact_mod_cast hj)
      | some v => exact hlt v
    have := htOn_union_lt (RD 𝒟.accepts R) hwf htr (Option {v : List X // v.length = u.length}) T
      {x : {x // x ∈ 𝒟.accepts} | R x.1 u} hS j hj hT
    rw [← hrk] at this
    exact absurd h (not_le.mpr this)
  · rintro ⟨v, hv, u', hu', v', hv', hc, hht⟩
    have heq := piece_ht_congr f 𝒟 𝒜 R hA hwf u v u' v' hu hu' hv hv' hc.symm
    rw [hrk]
    refine le_trans (heq ▸ hht) (htOn_mono (RD 𝒟.accepts R) hwf ?_)
    intro x hx
    exact hx.2

/-- The machine in the written proof: $\{u : \exists v,\ \lvert v\rvert = \lvert u\rvert,\ c(u,v) \in C\}$ is
recognized by a nondeterministic machine with $\lvert S_{\mathcal D}\rvert N^2$ states. -/
theorem nfa_pieceCls {X Γ SD Q : Type} [Fintype SD] [Fintype Q] (f : Option X × Option X → Γ)
    (𝒟 : DFA X SD) (𝒜 : DFA Γ Q) (C : Set (SD × Q × Q)) :
    ∃ (S : Type) (_ : Fintype S) (𝒩 : NFA X S), Fintype.card S ≤ Fintype.card SD * Fintype.card Q ^ 2 ∧
      ∀ u : List X, u ∈ 𝒩.accepts ↔ ∃ v : List X, v.length = u.length ∧ pieceCls f 𝒟 𝒜 u v ∈ C := by
  refine ⟨SD × Q × Q, inferInstance, ULEVA.pieceNFA f 𝒟 𝒜 C, ?_, ?_⟩
  · simp [Fintype.card_prod, sq]
  · intro u
    rw [NFA.mem_accepts]
    constructor
    · rintro ⟨p, hpC, hp⟩
      rw [ULEVA.mem_evalFrom] at hp
      obtain ⟨s, hs, v, hv, rfl⟩ := hp
      have hs' : s = (𝒟.start, 𝒜.start, 𝒜.start) := hs
      subst hs'
      exact ⟨v, hv, hpC⟩
    · rintro ⟨v, hv, hvC⟩
      refine ⟨pieceCls f 𝒟 𝒜 u v, hvC, ?_⟩
      rw [ULEVA.mem_evalFrom]
      exact ⟨(𝒟.start, 𝒜.start, 𝒜.start), rfl, v, hv, rfl⟩

end Collatz.Buchi.R3.LevL
