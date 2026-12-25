import CollatzProof.Buchi.R3.Paper2

/-! # Statement checks for H1–H4: hypotheses whose removal gives a false statement

The declarations are in the namespace `Collatz.Buchi.R3.Sanity2.VA1Nec`.

These are finite checks and counterexamples, not proofs of the main theorems. -/

/-! Checks that dropping a hypothesis gives a false statement (the hypothesis is really needed). -/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Sanity2.VA1Nec

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3 Collatz.Buchi.R3.F7 Collatz.Buchi.TopShort

/-! ## The full relation (automatic, transitive, not well-founded): the well-foundedness hypothesis cannot be dropped -/

def allDFA : DFA (ℕ × ℕ) Unit := ⟨fun _ _ => (), (), Set.univ⟩
def allDFATop : DFA (Option ℕ × Option ℕ) Unit := ⟨fun _ _ => (), (), Set.univ⟩

lemma all_rec (k : ℕ) : RelRecognizedBy k (fun _ _ => True) allDFA := by
  intro y x; simp [DFA.mem_accepts, allDFA]
lemma all_recTop (k : ℕ) : TopShort.RelRecognizedTop k (fun _ _ => True) allDFATop := by
  intro y x; simp [DFA.mem_accepts, allDFATop]

/-- `H4.densS_stmt` without well-foundedness is false. -/
theorem densS_needs_wf : ¬ ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) σ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) →
      ∀ E : Set ℕ, H4.UDZero E → ¬ H4.DescOff R E :=
  fun h => h (k := 2) le_rfl (all_rec 2) (fun _ _ _ _ _ => trivial) ∅ H4.udzero_empty (fun _ _ _ => trivial)

theorem densSUp_needs_wf : ¬ ∀ {σ : Type} [Fintype σ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}, TopShort.RelRecognizedTop k R A →
      (∀ x y z, R x y → R y z → R x z) →
      ∀ E : Set ℕ, H4.UDZero E → ¬ H4.DescOff R E :=
  fun h => h (k := 2) le_rfl (all_recTop 2) (fun _ _ _ _ _ => trivial) ∅ H4.udzero_empty
    (fun _ _ _ => trivial)

/-- `H3.r6blk_stmt` without well-foundedness is false (with F constant). -/
theorem r6blk_needs_wf : ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k →
    ∀ {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}, RelRecognizedBy k R N →
      (∀ x y z, R x y → R y z → R x z) →
      ∀ {P : Type} [PartialOrder P] (F : ℕ → P) (X0 : ℕ),
        ¬ ∀ x, X0 < x →
          (F (H3.runs (T x)) < F (H3.runs x) ∨ (F (H3.runs (T x)) = F (H3.runs x) ∧ R (T x) x)) :=
  fun h => h (k := 2) le_rfl (all_rec 2) (fun _ _ _ _ _ => trivial) (P := ℕ) (fun _ => 0) 0
    (fun _ _ => Or.inr ⟨rfl, trivial⟩)

/-- `H2.F5_stmt` without well-foundedness is false (m = 1, the component is the full relation, a strict weak order in the sense of `H2.IsStrictWeak`). -/
theorem F5_needs_wf : ¬ ∀ (k m : ℕ), 2 ≤ k → ∀ R : Fin m → ℕ → ℕ → Prop,
    (∀ i, R3.F34.l4_Rec k (R i)) → (∀ i, H2.IsStrictWeak (R i)) →
      ¬ ∀ n : ℕ, 2 < n → H2.lexProd R (T n) n := by
  intro h
  refine h 2 1 le_rfl (fun _ _ _ => True) (fun _ => ⟨Unit, inferInstance, allDFA, all_rec 2⟩)
    (fun _ => ⟨fun _ _ _ _ _ => trivial, fun _ _ _ h1 _ _ _ => absurd trivial h1⟩) ?_
  intro n _
  exact ⟨0, trivial, fun j hj => absurd hj (by omega)⟩

/-! ## H4, `lemma1_cyl` and `lemma1_density`: the hypothesis `¬ UDZero S` cannot be dropped ($S = \varnothing$) -/

def noDFA1 : DFA ℕ Unit := ⟨fun _ _ => (), (), ∅⟩

lemma empty_reg (k : ℕ) : H4.RegRecognized k (∅ : Set ℕ) noDFA1 := by
  intro w _; simp [DFA.mem_accepts, noDFA1]

theorem lemma1_cyl_needs_pos : ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ (D : DFA ℕ τ) (S : Set ℕ),
    H4.RegRecognized k S D →
    ∃ (v : List ℕ) (φ : List ℕ → List ℕ) (b : ℕ),
      Dig k v ∧ v.length < Fintype.card τ ∧ b < Fintype.card τ ∧
      ∀ z, Dig k z → Dig k (φ z) ∧ (φ z).length ≤ b ∧ Nat.ofDigits k (v ++ z ++ φ z) ∈ S := by
  intro h
  obtain ⟨v, φ, b, -, -, -, hz⟩ := h (k := 2) le_rfl noDFA1 ∅ (empty_reg 2)
  exact (hz [] (by simp [Dig])).2.2

theorem lemma1_density_needs_pos : ¬ ∀ {τ : Type} [Fintype τ] {k : ℕ}, 2 ≤ k → ∀ (D : DFA ℕ τ) (S : Set ℕ),
    H4.RegRecognized k S D → H4.LDGe S (k - 1) (k ^ (2 * Fintype.card τ + 2)) := by
  intro h
  obtain ⟨X0, hX⟩ := h (k := 2) le_rfl noDFA1 ∅ (empty_reg 2)
  have := hX (X0 + 1) (by omega)
  simp [H4.cnt] at this

/-! ## H1: `AllSigmaFin` in `lemma2` cannot be dropped (the identity map) -/

def idG : H1.PMap 2 1 where
  br := fun _ => ⟨1, 0, 1⟩
  prime := Nat.prime_two
  one_le_K := le_rfl
  G1 _ := ⟨le_rfl, by simp⟩
  F2 _ := ⟨le_rfl, by simp⟩
  F3 _ := by simp
  F4 _ x hx _ := by simp; omega

lemma idG_lev (u i : ℕ) : idG.lev u i = 0 := by
  simp [H1.PMap.lev, H1.PMap.iota, idG]

theorem lemma2_needs_all : ¬ ∀ (p K : ℕ) (G : H1.PMap p K),
    ∃ gR : FMap (p ^ K), G.IsReturnMap gR ∧
      (∀ c, ∃ β, gR.br c = some β ∧
        (β.A : ℚ) / (β.d : ℚ) = G.lam (G.rep c) (G.sig c) ∧ Nat.Coprime β.A β.d ∧ ¬ p ∣ β.A ∧
        1 ≤ -(G.lev (G.rep c) (G.sig c)) ∧ -(G.lev (G.rep c) (G.sig c)) ≤ K ∧
        β.d = p ^ (-(G.lev (G.rep c) (G.sig c))).toNat) ∧
      gR.NoNeutral := by
  intro h
  obtain ⟨gR, -, hc, -⟩ := h 2 1 idG
  obtain ⟨β, -, -, -, -, h1, -⟩ := hc 0
  rw [idG_lev] at h1
  omega

/-! ## H1: `IsPow2Mult` in `y5_2` cannot be dropped (the identity on even numbers, $(n+1)/2$ on odd numbers) -/

def hG : H1.PMap 2 1 where
  br := fun s => if (s : ℕ) = 0 then ⟨1, 0, 1⟩ else ⟨1, 1, 2⟩
  prime := Nat.prime_two
  one_le_K := le_rfl
  G1 s := by split_ifs <;> exact ⟨le_rfl, by norm_num⟩
  F2 s := by split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  F3 s := by
    split_ifs with h
    · simp
    · have : (s : ℕ) = 1 := by have := s.isLt; simp at this; omega
      simp [this]
  F4 s x hx _ := by split_ifs <;> simp <;> omega

lemma hG_iota0 : hG.iota (⟨0, by norm_num⟩ : Fin (2 ^ 1)) = 0 := by
  simp [H1.PMap.iota, hG]

lemma hG_iota1 : hG.iota (⟨1, by norm_num⟩ : Fin (2 ^ 1)) = -1 := by
  simp [H1.PMap.iota, hG]

lemma hG_step2 : hG.step 2 = 2 := by
  simp [H1.PMap.step, H1.PMap.cls, H1.PMap.clsJ, hG, brApp]

lemma hG_lev2 (i : ℕ) : hG.lev 2 i = 0 := by
  unfold H1.PMap.lev
  apply Finset.sum_eq_zero
  intro l _
  rw [Function.iterate_fixed hG_step2]
  have : hG.cls 2 = (⟨0, by norm_num⟩ : Fin (2 ^ 1)) := rfl
  rw [this, hG_iota0]

lemma hG_not_all : ¬ hG.AllSigmaFin := by
  intro h
  obtain ⟨s, _, hs⟩ := h ⟨0, by norm_num⟩
  have hr : hG.rep (⟨0, by norm_num⟩ : Fin (2 ^ 1)) = 2 := by simp [H1.PMap.rep]
  rw [hr, hG_lev2] at hs
  exact lt_irrefl _ hs

lemma hG_odd_noloop : ∀ c : Fin (2 ^ 1), (c : ℕ) % 2 = 1 → ∀ t, ¬ hG.NonnegLoop c t := by
  rintro c hc t ⟨ht, hl, -⟩
  have hc1 : c = ⟨1, by norm_num⟩ := by ext; have := c.isLt; simp at this ⊢; omega
  subst hc1
  have := hl 1 le_rfl ht
  have hr : hG.rep (⟨1, by norm_num⟩ : Fin (2 ^ 1)) = 1 := by simp [H1.PMap.rep]
  have hcl : hG.cls 1 = (⟨1, by norm_num⟩ : Fin (2 ^ 1)) := rfl
  simp only [H1.PMap.lev, Finset.sum_range_one, Function.iterate_zero, id, hr, hcl, hG_iota1] at this
  omega

theorem y5_2_needs_pow2 : ¬ ∀ (K : ℕ) (G : H1.PMap 2 K),
    (G.AllSigmaFin ↔ ∀ c : Fin (2 ^ K), (c : ℕ) % 2 = 1 → ∀ t, ¬ G.NonnegLoop c t) :=
  fun h => hG_not_all ((h 1 hG).2 hG_odd_noloop)

/-! ## H1: `AllSigmaFin` in `y5_2_J` cannot be dropped (the example `H1.e1` and `y5_2`) -/

theorem y5_2_J_needs_all : ¬ ∀ (K : ℕ) (G : H1.PMap 2 K), H1.IsPow2Mult G →
    H1.CondPropAt G (K + 2 * H1.Eomega G) := by
  intro h
  obtain ⟨G, -, hP, -, -, -, hns, -⟩ := H1.e1
  have hy := H1.y5_2 1 G hP
  exact hns ((hy.2.2.2.1.mp (hy.2.2.1.mp ⟨_, h 1 G hP⟩)) _)


end Collatz.Buchi.R3.Sanity2.VA1Nec
