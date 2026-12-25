import CollatzProof.Buchi.R3.H1.U_U2
import CollatzProof.Buchi.R3.H1.U_U4
import CollatzProof.Buchi.R3.H1.U_U6b
import CollatzProof.Buchi.R3.H1.U_U7

/-!
# `R3/H1`, module `U_U8`

Assembly (parts 2–4 of the theorem, `y5_1_2_stmt`–`y5_1_4_stmt`; the chain of the written proof).
Upstream: `U_U2.lean` (components of part 1), `U_U4.lean` (the easy links; used via `lemma2` of `U_U3.lean`),
`U_U6b.lean` (`condC_R_to_fine`), and `U_U7.lean` (`fine_to_condA''`).

Outline of proof:
* `noExpanding_bounded`: a closed walk of length $L > M$ has, by pigeonhole on the vertices $q_0, \dots, q_{L-1}$, a repeated vertex
  $q_i = q_j$ ($i < j < L$), and splits into a cycle of length $j - i$ and a closed walk of length $L - (j - i)$. The product of weights is
  the product of the two products, so strong induction on the length.
* `y5_1_2`: (a)⇒(b)⇒(c$_R$)⇒(for some $J$, (a″))⇒(a′)⇒(a).
* `y5_1_3`: (a)⇒(R)⇒ no nonnegative loop ⇒ every $\sigma < \infty$ (part 1 of the theorem). A return map exists (`lemma2`), and
  every one satisfies (c$_R$) ((a)⇒(b)⇒(c$_R$)). (c$_R$)⇒ contracting for some $J \ge K$ ⇒ (a″) ⇒ (a′) ⇒ (a).
* `y5_1_4`: (i) if every $\sigma < \infty$, take $T$ to be the maximum of the first return times over the classes; otherwise
  take $T$ to be the length of a loop. (ii) $\sigma = \infty$ at the class of a loop. (iii) is `noExpanding_bounded`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU8

variable {M : ℕ} (g : FMap M)

/-- Cut a closed walk into two at a repeated vertex $q_i = q_j$ ($i < j < L$). -/
lemma split_walk (L : ℕ) (q : ℕ → Fin M) (hq : g.ClosedWalk L q) (i j : ℕ) (hij : i < j) (hjL : j < L)
    (heq : q i = q j) :
    g.ClosedWalk (j - i) (fun k => q (i + k)) ∧
    g.ClosedWalk (L - (j - i)) (fun k => if k < i then q k else q (k + (j - i))) ∧
    g.prodA L q = g.prodA (j - i) (fun k => q (i + k)) *
      g.prodA (L - (j - i)) (fun k => if k < i then q k else q (k + (j - i))) ∧
    g.prodD L q = g.prodD (j - i) (fun k => q (i + k)) *
      g.prodD (L - (j - i)) (fun k => if k < i then q k else q (k + (j - i))) := by
  obtain ⟨hL, hcl, hw⟩ := hq
  set q' : ℕ → Fin M := fun k => if k < i then q k else q (k + (j - i)) with hq'
  have hcyc : g.ClosedWalk (j - i) (fun k => q (i + k)) := by
    refine ⟨by omega, ?_, ?_⟩
    · show q (i + (j - i)) = q (i + 0)
      rw [Nat.add_sub_cancel' hij.le, add_zero, heq]
    · intro k hk
      show g.Edge (q (i + k)) (q (i + (k + 1)))
      exact hw (i + k) (by omega)
  have hrest : g.ClosedWalk (L - (j - i)) q' := by
    refine ⟨by omega, ?_, ?_⟩
    · show (if L - (j - i) < i then q (L - (j - i)) else q (L - (j - i) + (j - i))) =
        (if 0 < i then q 0 else q (0 + (j - i)))
      rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega), hcl]
      split_ifs with h0
      · rfl
      · have : i = 0 := by omega
        subst this
        simp [heq]
    · intro k hk
      show g.Edge (q' k) (q' (k + 1))
      simp only [hq']
      by_cases h1 : k + 1 < i
      · rw [ite_eq_left (by omega), ite_eq_left h1]
        exact hw k (by omega)
      · by_cases h2 : k < i
        · have hk1 : k + 1 = i := by omega
          rw [ite_eq_left h2, ite_eq_right h1, hk1, Nat.add_sub_cancel' hij.le, ← heq]
          have := hw k (by omega)
          rw [hk1] at this
          exact this
        · rw [ite_eq_right h2, ite_eq_right h1]
          have := hw (k + (j - i)) (by omega)
          rw [show k + (j - i) + 1 = k + 1 + (j - i) by omega] at this
          exact this
  -- Decomposition of the product
  have hprod : ∀ f : Fin M → ℕ, ∏ k ∈ Finset.range L, f (q k) =
      (∏ k ∈ Finset.range (j - i), f (q (i + k))) *
        ∏ k ∈ Finset.range (L - (j - i)), f (q' k) := by
    intro f
    have e1 : ∏ k ∈ Finset.range L, f (q k) = (∏ k ∈ Finset.range i, f (q k)) *
        ((∏ k ∈ Finset.range (j - i), f (q (i + k))) *
          ∏ k ∈ Finset.range (L - j), f (q (j + k))) := by
      rw [← Finset.prod_range_mul_prod_Ico _ (show i ≤ L by omega),
        Finset.prod_Ico_eq_prod_range]
      congr 1
      rw [show L - i = (j - i) + (L - j) by omega, Finset.prod_range_add]
      congr 1
      apply Finset.prod_congr rfl
      intro k _
      rw [show i + (j - i + k) = j + k by omega]
    have e2 : ∏ k ∈ Finset.range (L - (j - i)), f (q' k) = (∏ k ∈ Finset.range i, f (q k)) *
        ∏ k ∈ Finset.range (L - j), f (q (j + k)) := by
      rw [show L - (j - i) = i + (L - j) by omega, Finset.prod_range_add]
      congr 1
      · apply Finset.prod_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        simp only [hq', ite_eq_left hk]
      · apply Finset.prod_congr rfl
        intro k _
        simp only [hq']
        rw [ite_eq_right (by omega), show i + k + (j - i) = j + k by omega]
    rw [e1, e2]
    ring
  exact ⟨hcyc, hrest, hprod g.coefA, hprod g.coefD⟩

end UU8

/-- Bounding the check for expanding cycles (cut closed walks into simple cycles). -/
lemma noExpanding_bounded {M : ℕ} (g : FMap M) :
    g.NoExpanding ↔ ∀ L, L ≤ M → ∀ q, g.ClosedWalk L q → g.prodA L q ≤ g.prodD L q := by
  constructor
  · intro h L _ q hq
    exact h L q hq
  · intro h L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      intro q hq
      by_cases hLM : L ≤ M
      · exact h L hLM q hq
      · push Not at hLM
        -- Pigeonhole: the vertices q 0, …, q (L-1)
        obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun k : Fin L => q (k : ℕ)) (by simpa using hLM)
        have hab' : (a : ℕ) ≠ (b : ℕ) := fun e => hab (Fin.ext e)
        have key : ∀ i j : ℕ, i < j → j < L → q i = q j → g.prodA L q ≤ g.prodD L q := by
          intro i j hij hjL heq
          obtain ⟨h1, h2, h3, h4⟩ := UU8.split_walk g L q hq i j hij hjL heq
          rw [h3, h4]
          exact Nat.mul_le_mul (ih (j - i) (by omega) _ h1) (ih (L - (j - i)) (by omega) _ h2)
        rcases lt_or_gt_of_ne hab' with hlt | hlt
        · exact key a b hlt b.isLt hfab
        · exact key b a hlt a.isLt hfab.symm

/-- Part 2 of the theorem (`y5_1_2_stmt`). -/
theorem y5_1_2 : y5_1_2_stmt := by
  intro p K G hall gR hR
  have hAB : G.CondA → G.CondB := G.condA_to_condB
  have hBC : G.CondB → gR.CondC := G.condB_to_condC_R hall gR hR
  have hCA'' : gR.CondC → G.CondA'' := fun hc => by
    obtain ⟨J, _, hJ, _⟩ := G.condC_R_to_fine hall gR hR hc
    exact ⟨J, hJ⟩
  have hA''A' : G.CondA'' → G.CondA' := fun ⟨J, hJ⟩ => G.condA''At_to_condA' J hJ
  have hA'A : G.CondA' → G.CondA := G.condA'_to_condA
  exact ⟨⟨fun h => hA''A' (hCA'' (hBC (hAB h))), hA'A⟩,
    ⟨fun h => hCA'' (hBC (hAB h)), fun h => hA'A (hA''A' h)⟩,
    ⟨hAB, fun h => hA'A (hA''A' (hCA'' (hBC h)))⟩,
    ⟨fun h => hBC (hAB h), fun h => hA'A (hA''A' (hCA'' h))⟩⟩

/-- Part 3 of the theorem (`y5_1_3_stmt`). -/
theorem y5_1_3 : y5_1_3_stmt := by
  intro p K G
  -- No nonnegative loop ⟺ every σ < ∞
  have hNL_all : (∀ c t, ¬ G.NonnegLoop c t) → G.AllSigmaFin := by
    intro hnl c
    by_contra hc
    obtain ⟨c', t, h⟩ := G.loop_of_not_sigmaFin c hc
    exact hnl c' t h
  have hA_NL : G.CondA → ∀ c t, ¬ G.NonnegLoop c t := by
    intro hA c t h
    exact G.not_condR_of_not_sigmaFin c (G.loop_not_sigmaFin c t h) (G.condA_to_condR hA)
  -- (a) ⇒ no loop ∧ (c_R) for every return map
  have hA_all : G.CondA → (∀ c t, ¬ G.NonnegLoop c t) ∧
      ∀ gR : FMap (p ^ K), G.IsReturnMap gR → gR.CondC := by
    intro hA
    have hnl := hA_NL hA
    exact ⟨hnl, fun gR hR => G.condB_to_condC_R (hNL_all hnl) gR hR (G.condA_to_condB hA)⟩
  -- no loop ∧ for every one ⇒ no loop ∧ one exists
  have hall_ex : ((∀ c t, ¬ G.NonnegLoop c t) ∧ ∀ gR : FMap (p ^ K), G.IsReturnMap gR → gR.CondC) →
      ((∀ c t, ¬ G.NonnegLoop c t) ∧ ∃ gR : FMap (p ^ K), G.IsReturnMap gR ∧ gR.CondC) := by
    rintro ⟨hnl, hC⟩
    obtain ⟨gR, hR, _⟩ := lemma2 p K G (hNL_all hnl)
    exact ⟨hnl, gR, hR, hC gR hR⟩
  -- no loop ∧ one exists ⇒ for some J ≥ K, contracting and (a″)
  have hex_fine : ((∀ c t, ¬ G.NonnegLoop c t) ∧ ∃ gR : FMap (p ^ K), G.IsReturnMap gR ∧ gR.CondC) →
      ∃ J, K ≤ J ∧ G.CondA''At J ∧ G.FineContracting J := by
    rintro ⟨hnl, gR, hR, hc⟩
    exact G.condC_R_to_fine (hNL_all hnl) gR hR hc
  have hfine_A : (∃ J, K ≤ J ∧ G.FineContracting J) → G.CondA := by
    rintro ⟨J, hJ, hf⟩
    exact G.condA'_to_condA (G.condA''At_to_condA' J (G.fine_to_condA'' J hJ hf))
  have hA''A : G.CondA'' → G.CondA := fun ⟨J, hJ⟩ => G.condA'_to_condA (G.condA''At_to_condA' J hJ)
  have hA_fine : G.CondA → ∃ J, K ≤ J ∧ G.CondA''At J ∧ G.FineContracting J :=
    fun hA => hex_fine (hall_ex (hA_all hA))
  refine ⟨⟨fun hA => ?_, G.condA'_to_condA⟩, ⟨fun hA => ?_, hA''A⟩, ⟨fun hA => ?_, hfine_A⟩,
    ⟨fun hA => hall_ex (hA_all hA), fun h => ?_⟩, ⟨hA_all, fun h => ?_⟩⟩
  · obtain ⟨J, _, hJ, _⟩ := hA_fine hA
    exact G.condA''At_to_condA' J hJ
  · obtain ⟨J, _, hJ, _⟩ := hA_fine hA
    exact ⟨J, hJ⟩
  · obtain ⟨J, hKJ, _, hJ⟩ := hA_fine hA
    exact ⟨J, hKJ, hJ⟩
  · obtain ⟨J, _, hJ, _⟩ := hex_fine h
    exact hA''A ⟨J, hJ⟩
  · obtain ⟨J, _, hJ, _⟩ := hex_fine (hall_ex h)
    exact hA''A ⟨J, hJ⟩

/-- Part 4 of the theorem (`y5_1_4_stmt`). -/
theorem y5_1_4 : y5_1_4_stmt := by
  intro p K G
  refine ⟨?_, ?_, fun gR => noExpanding_bounded gR⟩
  · by_cases hall : G.AllSigmaFin
    · classical
      refine ⟨Finset.univ.sup fun c => Classical.choose (hall c), Or.inl fun c => ?_⟩
      obtain ⟨h1, h2⟩ := Classical.choose_spec (hall c)
      exact ⟨Classical.choose (hall c), h1,
        Finset.le_sup (f := fun c => Classical.choose (hall c)) (Finset.mem_univ c), h2⟩
    · unfold PMap.AllSigmaFin at hall
      push Not at hall
      obtain ⟨c, hc⟩ := hall
      obtain ⟨c', t, h⟩ := G.loop_of_not_sigmaFin c hc
      exact ⟨t, Or.inr ⟨c', t, le_rfl, h⟩⟩
  · rintro ⟨hall, c, t, h⟩
    exact G.loop_not_sigmaFin c t h (hall c)

end Collatz.Buchi.R3.H1
