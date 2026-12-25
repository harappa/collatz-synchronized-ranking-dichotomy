/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_PROJ`.


The lemma of module `U_PROJ` (as in the written proof): if $G \subseteq D$ is regular, then $\{y \in G : \exists z \in G,\ z \prec y\}$ is regular. The written proof proves it by closure under
images of letter maps and right quotients; here a nondeterministic machine `UPROJ.projNFA` that reads $y$ while guessing $z$ is built directly, and made
deterministic by the subset construction (Mathlib's `NFA.toDFA`). The convolution is letter-by-letter padding `convL f` (`f` arbitrary, not necessarily
injective), so the letter read at position $i$ is determined by $(z_i?, y_i?)$ alone, and the letters of $z$ can be guessed one at a time. The state is
$(b, s_z, q, s_y)$: $b$ records whether $z$ is exhausted, $s_z$ is the state of the machine of $G$ on $z$ (fixed after exhaustion), $q$ is the state of
$\mathcal A$ on the convolution, and $s_y$ is the state of the machine of $G$ on $y$. If $z$ is not exhausted when $y$ has been read, the remaining tail $w$ of
$z$ is fed to $\mathcal A$ as letters $(w_i, \text{absent})$ only (the acceptance condition says "there is such a $w$").
-/
import CollatzProof.Buchi.R3.LevL.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UPROJ

/-! ## Concatenation of letter-by-letter pairs -/

theorem convL_nil_nil {X Γ : Type} (f : Option X × Option X → Γ) : convL f [] [] = [] := by
  simp only [convL, zipPad.eq_1, List.map_nil]

theorem convL_cons_cons {X Γ : Type} (f : Option X × Option X → Γ) (a b : X) (as bs : List X) :
    convL f (a :: as) (b :: bs) = f (some a, some b) :: convL f as bs := by
  simp only [convL, zipPad.eq_4, List.map_cons]

theorem convL_nil_cons {X Γ : Type} (f : Option X × Option X → Γ) (b : X) (bs : List X) :
    convL f [] (b :: bs) = f (none, some b) :: convL f [] bs := by
  simp only [convL, zipPad.eq_3, List.map_cons]

/-- Appending a tail after words of equal length makes the letter-by-letter pairs a concatenation. -/
theorem zipPad_append_left {X : Type} (z w y : List X) (h : z.length = y.length) :
    zipPad (z ++ w) y = zipPad z y ++ zipPad w [] := by
  induction z generalizing y with
  | nil =>
    cases y with
    | nil => rw [List.nil_append, zipPad.eq_1, List.nil_append]
    | cons b bs => simp at h
  | cons a as ih =>
    cases y with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [List.cons_append, zipPad.eq_4, zipPad.eq_4, ih bs h, List.cons_append]

theorem convL_append_left {X Γ : Type} (f : Option X × Option X → Γ) (z w y : List X)
    (h : z.length = y.length) : convL f (z ++ w) y = convL f z y ++ convL f w [] := by
  unfold convL
  rw [zipPad_append_left z w y h, List.map_append]

/-! ## The machine reading $y$ while guessing $z$ -/

/-- The nondeterministic machine with states $(b, s_z, q, s_y)$. When not exhausted ($b$ = `false`), it either guesses the next letter $x$ of $z$ and
reads $(x, c)$, or assumes $z$ is exhausted here and reads $(\text{absent}, c)$. After exhaustion, only $(\text{absent}, c)$. -/
def projNFA {X Γ σ Q : Type} (f : Option X × Option X → Γ) (𝒢 : DFA X σ) (𝒜 : DFA Γ Q) :
    NFA X (Bool × σ × Q × σ) where
  step s c := {t | (s.1 = false ∧ ∃ x, t = (false, 𝒢.step s.2.1 x, 𝒜.step s.2.2.1 (f (some x, some c)),
      𝒢.step s.2.2.2 c)) ∨ t = (true, s.2.1, 𝒜.step s.2.2.1 (f (none, some c)), 𝒢.step s.2.2.2 c)}
  start := {(false, 𝒢.start, 𝒜.start, 𝒢.start)}
  accept := {s | s.2.2.2 ∈ 𝒢.accept ∧ ((s.1 = true ∧ s.2.1 ∈ 𝒢.accept ∧ s.2.2.1 ∈ 𝒜.accept) ∨
      (s.1 = false ∧ ∃ w : List X, 𝒢.evalFrom s.2.1 w ∈ 𝒢.accept ∧
        𝒜.evalFrom s.2.2.1 (convL f w []) ∈ 𝒜.accept))}

/-- The run after exhaustion: the state is uniquely determined. -/
theorem evalFrom_ended {X Γ σ Q : Type} (f : Option X × Option X → Γ) (𝒢 : DFA X σ) (𝒜 : DFA Γ Q)
    (y : List X) (sz : σ) (qa : Q) (sy : σ) :
    (projNFA f 𝒢 𝒜).evalFrom {(true, sz, qa, sy)} y =
      {(true, sz, 𝒜.evalFrom qa (convL f [] y), 𝒢.evalFrom sy y)} := by
  induction y generalizing qa sy with
  | nil =>
    rw [convL_nil_nil]
    rfl
  | cons c y ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton]
    have hstep : (projNFA f 𝒢 𝒜).step (true, sz, qa, sy) c =
        {(true, sz, 𝒜.step qa (f (none, some c)), 𝒢.step sy c)} := by
      ext t
      simp [projNFA]
    rw [hstep, ih, convL_nil_cons]
    rfl

/-- Characterization of the runs from a non-exhausted state: the states reached are only those of the form with a guessed $z$ with
$\lvert z\rvert = \lvert y\rvert$ (not yet exhausted) or $\lvert z\rvert < \lvert y\rvert$ (exhausted). -/
theorem mem_evalFrom_live {X Γ σ Q : Type} (f : Option X × Option X → Γ) (𝒢 : DFA X σ) (𝒜 : DFA Γ Q)
    (y : List X) (sz : σ) (qa : Q) (sy : σ) (s : Bool × σ × Q × σ) :
    s ∈ (projNFA f 𝒢 𝒜).evalFrom {(false, sz, qa, sy)} y ↔
      (∃ z : List X, z.length = y.length ∧
          s = (false, 𝒢.evalFrom sz z, 𝒜.evalFrom qa (convL f z y), 𝒢.evalFrom sy y)) ∨
        (∃ z : List X, z.length < y.length ∧
          s = (true, 𝒢.evalFrom sz z, 𝒜.evalFrom qa (convL f z y), 𝒢.evalFrom sy y)) := by
  induction y generalizing sz qa sy s with
  | nil =>
    constructor
    · intro hs
      left
      refine ⟨[], rfl, ?_⟩
      rw [convL_nil_nil]
      exact hs
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, -⟩)
      · rw [List.length_nil, List.length_eq_zero_iff] at hz
        subst hz
        rw [convL_nil_nil]
        rfl
      · simp at hz
  | cons c y ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨t, ht, hs⟩
      rcases ht with ⟨-, x, rfl⟩ | rfl
      · rw [ih] at hs
        rcases hs with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
        · left
          refine ⟨x :: z, by simp [hz], ?_⟩
          rw [convL_cons_cons]
          rfl
        · right
          refine ⟨x :: z, ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · rw [convL_cons_cons]
            rfl
      · rw [evalFrom_ended, Set.mem_singleton_iff] at hs
        right
        refine ⟨[], by simp, ?_⟩
        rw [hs, convL_nil_cons]
        rfl
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · cases z with
        | nil => simp at hz
        | cons x z =>
          refine ⟨(false, 𝒢.step sz x, 𝒜.step qa (f (some x, some c)), 𝒢.step sy c), ?_, ?_⟩
          · exact Or.inl ⟨rfl, x, rfl⟩
          · rw [ih]
            left
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hz
            refine ⟨z, hz, ?_⟩
            rw [convL_cons_cons]
            rfl
      · cases z with
        | nil =>
          refine ⟨(true, sz, 𝒜.step qa (f (none, some c)), 𝒢.step sy c), ?_, ?_⟩
          · exact Or.inr rfl
          · rw [evalFrom_ended, Set.mem_singleton_iff, convL_nil_cons]
            rfl
        | cons x z =>
          refine ⟨(false, 𝒢.step sz x, 𝒜.step qa (f (some x, some c)), 𝒢.step sy c), ?_, ?_⟩
          · exact Or.inl ⟨rfl, x, rfl⟩
          · rw [ih]
            right
            simp only [List.length_cons] at hz
            refine ⟨z, by omega, ?_⟩
            rw [convL_cons_cons]
            rfl

/-- Characterization of the words accepted by the machine: $y \in L(\mathcal G)$ and $z \otimes y \in L(\mathcal A)$ for some $z \in L(\mathcal G)$. -/
theorem projNFA_accepts {X Γ σ Q : Type} (f : Option X × Option X → Γ) (𝒢 : DFA X σ) (𝒜 : DFA Γ Q)
    (y : List X) :
    y ∈ (projNFA f 𝒢 𝒜).accepts ↔ y ∈ 𝒢.accepts ∧ ∃ z, z ∈ 𝒢.accepts ∧ convL f z y ∈ 𝒜.accepts := by
  show (∃ s ∈ (projNFA f 𝒢 𝒜).accept, s ∈ (projNFA f 𝒢 𝒜).evalFrom {(false, 𝒢.start, 𝒜.start, 𝒢.start)} y) ↔
    𝒢.evalFrom 𝒢.start y ∈ 𝒢.accept ∧
      ∃ z, 𝒢.evalFrom 𝒢.start z ∈ 𝒢.accept ∧ 𝒜.evalFrom 𝒜.start (convL f z y) ∈ 𝒜.accept
  constructor
  · rintro ⟨s, hacc, hs⟩
    rw [mem_evalFrom_live] at hs
    rcases hs with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · obtain ⟨hy, h | ⟨-, w, hw1, hw2⟩⟩ := hacc
      · exact absurd h.1 Bool.false_ne_true
      refine ⟨hy, z ++ w, ?_, ?_⟩
      · rw [DFA.evalFrom_of_append]
        exact hw1
      · rw [convL_append_left f z w y hz, DFA.evalFrom_of_append]
        exact hw2
    · obtain ⟨hy, ⟨-, hz1, hq⟩ | ⟨h, -⟩⟩ := hacc
      · exact ⟨hy, z, hz1, hq⟩
      · exact absurd h (by simp)
  · rintro ⟨hy, z, hzG, hc⟩
    by_cases hlen : y.length ≤ z.length
    · have hz1 : (z.take y.length).length = y.length := by
        rw [List.length_take]
        omega
      have hsplit : z.take y.length ++ z.drop y.length = z := List.take_append_drop _ _
      refine ⟨(false, 𝒢.evalFrom 𝒢.start (z.take y.length),
        𝒜.evalFrom 𝒜.start (convL f (z.take y.length) y), 𝒢.evalFrom 𝒢.start y), ?_, ?_⟩
      · refine ⟨hy, Or.inr ⟨rfl, z.drop y.length, ?_, ?_⟩⟩
        · show 𝒢.evalFrom (𝒢.evalFrom 𝒢.start (z.take y.length)) (z.drop y.length) ∈ 𝒢.accept
          rw [← DFA.evalFrom_of_append, hsplit]
          exact hzG
        · show 𝒜.evalFrom (𝒜.evalFrom 𝒜.start (convL f (z.take y.length) y))
            (convL f (z.drop y.length) []) ∈ 𝒜.accept
          rw [← DFA.evalFrom_of_append, ← convL_append_left f _ _ y hz1, hsplit]
          exact hc
      · rw [mem_evalFrom_live]
        left
        exact ⟨z.take y.length, hz1, rfl⟩
    · refine ⟨(true, 𝒢.evalFrom 𝒢.start z, 𝒜.evalFrom 𝒜.start (convL f z y), 𝒢.evalFrom 𝒢.start y),
        ⟨hy, Or.inl ⟨rfl, hzG, hc⟩⟩, ?_⟩
      rw [mem_evalFrom_live]
      right
      exact ⟨z, by omega, rfl⟩

end UPROJ

/-- The lemma of module `U_PROJ`: if $G \subseteq D$ is regular, then $\{y \in G : \exists z \in G,\ z \prec y\}$ is regular (for convolutions by letter-by-letter
padding). -/
theorem proj_regular {X Γ SD Q : Type} [Fintype X] [Fintype SD] [Fintype Q] (f : Option X × Option X → Γ)
    (𝒟 : DFA X SD) (𝒜 : DFA Γ Q) (R : List X → List X → Prop) (hA : AutoStruct f 𝒟 𝒜 R)
    (G : Language X) (hG : G.IsRegular) (hGD : ∀ y, y ∈ G → y ∈ 𝒟.accepts) :
    Language.IsRegular {y : List X | y ∈ G ∧ ∃ z, z ∈ G ∧ R z y} := by
  classical
  obtain ⟨σ, hσ, 𝒢, rfl⟩ := hG
  refine ⟨Set (Bool × σ × Q × σ), inferInstance, (UPROJ.projNFA f 𝒢 𝒜).toDFA, ?_⟩
  rw [NFA.toDFA_correct]
  ext y
  rw [UPROJ.projNFA_accepts]
  show _ ↔ (y ∈ 𝒢.accepts ∧ ∃ z, z ∈ 𝒢.accepts ∧ R z y)
  constructor
  · rintro ⟨hy, z, hz, hc⟩
    exact ⟨hy, z, hz, (hA.1 z y (hGD z hz) (hGD y hy)).1 hc⟩
  · rintro ⟨hy, z, hz, hR⟩
    exact ⟨hy, z, hz, (hA.1 z y (hGD z hz) (hGD y hy)).2 hR⟩

end Collatz.Buchi.R3.LevL
