import CollatzProof.Buchi.R3.F7.U2

/-!
# Module `F7.U4` of `R3/F7`

Proofs of the lemmas of module `F7.U4`.

Outline of the proof (a rewriting of the existing `FMap.noNeutral_of_allHalt` and `FMap.norank_of_neutral`): every label of a neutral cycle `(L, p, q)`
has `A = d = 1` (`coef_one_of_neutral`), so all prefix products of the repeated label sequence are 1. Hence the modulus of the cylinder is `M`, and
`p 0 + M` and `p 0 + M + t M` follow the cycle for any number of rounds (`cyl`). The former gives an infinite branch path (contradicting (H∀));
the latter gives orbits keeping the difference `t M` (`follow_diff`), along which `Φ` keeps decreasing outside `F` more than `Φ x` times, a contradiction.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

namespace NDMap

variable (G : NDMap M)

/-- For the label sequence of a repeated neutral cycle, every prefix product is 1. -/
lemma u24_prod_rep_eq_one (hcop : G.CopF1) {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (hc : G.ClosedWalk L p q) (heq : lprodA L q = lprodD L q) (n : ℕ) :
    lprodA n (fun i => q (i % L)) = 1 ∧ lprodD n (fun i => q (i % L)) = 1 := by
  have hL : 1 ≤ L := hc.1
  have h := fun i => G.coef_one_of_neutral hcop hc heq (i := i % L) (Nat.mod_lt _ (by omega))
  constructor
  · unfold lprodA; exact Finset.prod_eq_one (fun i _ => (h i).1)
  · unfold lprodD; exact Finset.prod_eq_one (fun i _ => (h i).2)

/-- Every positive integer congruent to `p 0` modulo `M` follows the repetition of a neutral cycle for any number of rounds. -/
lemma u24_follow_rep (hcop : G.CopF1) {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch}
    (hc : G.ClosedWalk L p q) (heq : lprodA L q = lprodD L q) (K : ℕ) {x : ℕ} (hx : 1 ≤ x)
    (hxm : (x : ℤ) ≡ ((p 0 : ℕ) : ℤ) [ZMOD (M : ℤ)]) :
    ∀ i ≤ K * L, G.cls (lorb (fun i => q (i % L)) x i) = p (i % L) := by
  have hwq := G.walk_rep hc K
  obtain ⟨r, hr0, hr⟩ := G.cyl hcop (K * L) _ _ hwq
  rw [(G.u24_prod_rep_eq_one hcop hc heq (K * L)).2, mul_one] at hr
  simp only [Nat.zero_mod] at hr0
  exact hr x hx (hxm.trans hr0.symm)

/-- [`F7.U4`] The neutral-cycle lemma, (i): under (H∀) there is no neutral cycle. -/
lemma noNeutral_of_haltsAll (hcop : G.CopF1) : G.HaltsAll → G.NoNeutral := by
  intro hh L p q hc heq
  have hL : 1 ≤ L := hc.1
  have hM := G.two_le
  set x0 : ℕ := (p 0 : ℕ) + M with hx0
  have hx01 : 1 ≤ x0 := by omega
  have hx0m : (x0 : ℤ) ≡ ((p 0 : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by rw [hx0]; push_cast; ring⟩
  apply hh
  refine ⟨lorb (fun i => q (i % L)) x0, by simpa [lorb] using hx01, ?_⟩
  intro i
  have hiK : i + 1 ≤ (i + 1) * L := Nat.le_mul_of_pos_right _ (by omega)
  have hf := G.u24_follow_rep hcop hc heq (i + 1) hx01 hx0m
  obtain ⟨⟨-, hpath⟩, -⟩ := G.follow_path (G.walk_rep hc (i + 1)) hx01 hf
  exact hpath i (by omega)

/-- [`F7.U4`] The neutral-cycle lemma: if there is a neutral cycle, there is no pair of a `Φ` decreasing along every branch and a finite set `F`. -/
lemma norank_of_neutral (hcop : G.CopF1) (h : ¬ G.NoNeutral) :
    ¬ ∃ (Φ : ℕ → ℕ) (F : Finset ℕ), ∀ n y, n ∉ F → G.Next n y → Φ y < Φ n := by
  rintro ⟨Φ, F, hdesc⟩
  have hex : ∃ L p q, G.ClosedWalk L p q ∧ lprodA L q = lprodD L q := by
    by_contra hno
    exact h fun L p q hcw heq => hno ⟨L, p, q, hcw, heq⟩
  obtain ⟨L, p, q, hc, heq⟩ := hex
  have hL : 1 ≤ L := hc.1
  have hM := G.two_le
  obtain ⟨t, ht⟩ : ∃ t, t = F.sup id + 1 := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℕ, x0 = (p 0 : ℕ) + M := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = x0 + t * M := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Φ x + 1 := ⟨_, rfl⟩
  have hwq := G.walk_rep hc K
  have hprod := G.u24_prod_rep_eq_one hcop hc heq
  have hx0m : (x0 : ℤ) ≡ ((p 0 : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by rw [hx0]; push_cast; ring⟩
  have hxm : (x : ℤ) ≡ ((p 0 : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-((t : ℤ) + 1), by rw [hx, hx0]; push_cast; ring⟩
  have hx01 : 1 ≤ x0 := by omega
  have hx1 : 1 ≤ x := by omega
  have hf0 := G.u24_follow_rep hcop hc heq K hx01 hx0m
  have hf := G.u24_follow_rep hcop hc heq K hx1 hxm
  have hdiff := G.follow_diff hwq hx01 hx1 hf0 hf
  obtain ⟨⟨-, hpath⟩, -⟩ := G.follow_path hwq hx1 hf
  set y := lorb (fun i => q (i % L)) x with hy
  set y0 := lorb (fun i => q (i % L)) x0 with hy0
  have hlow : ∀ n ≤ K * L, t * M ≤ y n := by
    intro n hn
    have e := hdiff n hn
    rw [(hprod n).1, (hprod n).2] at e
    have hxx : (x : ℤ) - (x0 : ℤ) = (t : ℤ) * M := by rw [hx]; push_cast; ring
    have e' : ((y n : ℕ) : ℤ) = (y0 n : ℤ) + (t : ℤ) * M := by
      push_cast at e; linear_combination e + hxx
    have : ((t * M : ℕ) : ℤ) ≤ ((y n : ℕ) : ℤ) := by
      push_cast; rw [e']; have := Int.natCast_nonneg (y0 n); linarith
    exact_mod_cast this
  have hnotF : ∀ z, t * M ≤ z → z ∉ F := by
    intro z hz hmem
    have h1 : z ≤ F.sup id := Finset.le_sup (f := id) hmem
    have h2 : t ≤ t * M := Nat.le_mul_of_pos_right t (by omega)
    omega
  have hdec : ∀ n ≤ K * L, Φ (y n) + n ≤ Φ x := by
    intro n
    induction n with
    | zero => intro _; simp [hy, lorb]
    | succ n ih =>
      intro hn
      have hlt := hdesc _ _ (hnotF _ (hlow n (by omega))) (hpath n (by omega))
      have ih' := ih (by omega)
      omega
  have hKL : K ≤ K * L := Nat.le_mul_of_pos_right K (by omega)
  have := hdec (K * L) le_rfl
  omega

end NDMap

end Collatz.Buchi.R3.F7
