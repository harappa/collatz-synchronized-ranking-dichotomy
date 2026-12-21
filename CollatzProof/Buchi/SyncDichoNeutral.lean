import CollatzProof.Buchi.SyncDichoPres

/-!
Neutral cycles exclude every ranking function (Proposition 4.5 of the paper), and the resulting criterion for all maps
of the family (Corollary 4.10).

The two statements were fixed in a separate file before the proofs were written.
-/

namespace Collatz.SyncDicho

namespace FMap

variable {M : ℕ} (g : FMap M)

/-! ## Auxiliary lemmas

Route taken in Lean for Proposition 4.5: on a neutral cycle every coefficient `A_s` and `d_s` equals 1, so by
`follow_diff` two points that follow the repeated cycle keep their difference. Taking `x₀ = p₀ + M` and
`x = x₀ + t M` with `t M` larger than every element of `F`, the orbit of `x` stays at least `t M`, hence outside `F`,
for as many steps as we like (Lemma 4.7(i): `x` follows the cycle `K` times since `D(w^(K)) = 1`). Along this orbit
`Φ` decreases strictly at every step, which is impossible for more than `Φ x` steps. The sum of the `b`'s is not used. -/

/-- On a neutral cycle every factor `A_{s_i}`, `d_{s_i}` equals 1 (the products are coprime and equal, hence 1). -/
lemma coef_eq_one_of_neutral {L : ℕ} {p : ℕ → Fin M} (heq : g.prodA L p = g.prodD L p) {i : ℕ}
    (hi : i < L) : g.coefA (p i) = 1 ∧ g.coefD (p i) = 1 := by
  have hD := g.prodD_eq_one_of_neutral heq
  have hA : g.prodA L p = 1 := heq.trans hD
  have hmem : i ∈ Finset.range L := Finset.mem_range.mpr hi
  refine ⟨Nat.dvd_one.mp ?_, Nat.dvd_one.mp ?_⟩
  · rw [← hA]; unfold prodA; exact Finset.dvd_prod_of_mem (fun j => g.coefA (p j)) hmem
  · rw [← hD]; unfold prodD; exact Finset.dvd_prod_of_mem (fun j => g.coefD (p j)) hmem

/-- Along the repeated neutral cycle, every prefix product of the `A`'s and of the `d`'s equals 1. -/
lemma prod_rep_eq_one_of_neutral {L : ℕ} {p : ℕ → Fin M} (hL : 1 ≤ L)
    (heq : g.prodA L p = g.prodD L p) (n : ℕ) :
    g.prodA n (fun i => p (i % L)) = 1 ∧ g.prodD n (fun i => p (i % L)) = 1 := by
  have h := fun i => g.coef_eq_one_of_neutral heq (i := i % L) (Nat.mod_lt _ (by omega))
  constructor
  · unfold prodA; exact Finset.prod_eq_one (fun i _ => (h i).1)
  · unfold prodD; exact Finset.prod_eq_one (fun i _ => (h i).2)

/-- **Proposition 4.5**: if the abstraction graph has a neutral cycle, there are no function `Φ : ℕ → ℕ` and finite set
`F` with `Φ (g n) < Φ n` for every active point `n ∉ F` (no automaticity or finiteness of fibres is assumed). -/
theorem norank_of_neutral (h : ¬ g.NoNeutral) :
    ¬ ∃ (Φ : ℕ → ℕ) (F : Finset ℕ), ∀ n, g.Active n → n ∉ F → Φ (g.step n) < Φ n := by
  rintro ⟨Φ, F, hdesc⟩
  -- a neutral cycle `(L, p)`
  have hex : ∃ L p, g.ClosedWalk L p ∧ g.prodA L p = g.prodD L p := by
    by_contra hno
    exact h fun L p hcw heq => hno ⟨L, p, hcw, heq⟩
  obtain ⟨L, p, hcw, heq⟩ := hex
  have hL : 1 ≤ L := hcw.1
  have hM := g.two_le
  -- the starting points `x₀ = p₀ + M` and `x = x₀ + t M`, with `t M` above every element of `F`
  obtain ⟨t, ht⟩ : ∃ t, t = F.sup id + 1 := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℕ, x0 = (p 0 : ℕ) + M := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = x0 + t * M := ⟨_, rfl⟩
  -- the number of rounds: more steps than `Φ x`
  obtain ⟨K, hK⟩ : ∃ K, K = Φ x + 1 := ⟨_, rfl⟩
  have hwq := g.walk_rep hcw K
  have hprod := g.prod_rep_eq_one_of_neutral hL heq
  -- Lemma 4.7(i): both points follow the cycle `K` times (the modulus is `M · D(w^(K)) = M`)
  obtain ⟨r, hr0, hr⟩ := g.cyl (K * L) _ hwq
  rw [(hprod (K * L)).2, mul_one] at hr
  simp only [Nat.zero_mod] at hr0
  have hx0mod : (x0 : ℤ) ≡ r [ZMOD ((M : ℕ) : ℤ)] := by
    refine Int.ModEq.trans ?_ hr0.symm
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by rw [hx0]; push_cast; ring⟩
  have hxmod : (x : ℤ) ≡ r [ZMOD ((M : ℕ) : ℤ)] := by
    refine Int.ModEq.trans ?_ hr0.symm
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-((t : ℤ) + 1), by rw [hx, hx0]; push_cast; ring⟩
  have hx01 : 1 ≤ x0 := by omega
  have hx1 : 1 ≤ x := by omega
  have hf0 := hr x0 hx01 hx0mod
  have hf := hr x hx1 hxmod
  -- the difference `t M` is kept along the orbit
  have hdiff := g.follow_diff hwq hx01 hx1 hf0 hf
  have hlow : ∀ n ≤ K * L, t * M ≤ g.step^[n] x := by
    intro n hn
    have e := hdiff n hn
    rw [(hprod n).1, (hprod n).2] at e
    have hxx : (x : ℤ) - (x0 : ℤ) = (t : ℤ) * M := by rw [hx]; push_cast; ring
    have e' : ((g.step^[n] x : ℕ) : ℤ) = (g.step^[n] x0 : ℤ) + (t : ℤ) * M := by
      push_cast at e; linear_combination e + hxx
    have : ((t * M : ℕ) : ℤ) ≤ ((g.step^[n] x : ℕ) : ℤ) := by
      push_cast; rw [e']; have := Int.natCast_nonneg (g.step^[n] x0); linarith
    exact_mod_cast this
  -- points at least `t M` lie outside `F`
  have hnotF : ∀ y, t * M ≤ y → y ∉ F := by
    intro y hy hmem
    have h1 : y ≤ F.sup id := Finset.le_sup (f := id) hmem
    have h2 : t ≤ t * M := Nat.le_mul_of_pos_right t (by omega)
    omega
  -- `Φ` decreases strictly at each of the first `K L` steps
  have hdec : ∀ n ≤ K * L, Φ (g.step^[n] x) + n ≤ Φ x := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hact := g.follow_active hwq hx1 hf n (by omega)
      have hlt := hdesc _ hact (hnotF _ (hlow n (by omega)))
      have ih' := ih (by omega)
      rw [Function.iterate_succ_apply']
      omega
  have hKL : K ≤ K * L := Nat.le_mul_of_pos_right K (by omega)
  have := hdec (K * L) le_rfl
  omega

/-- **Corollary 4.10**: for every map of the family, conditions (a), (a′), (a″) and the Presburger form are each
equivalent to the absence of expanding and of neutral cycles. -/
theorem dicho_all :
    (g.CondA ↔ g.NoExpanding ∧ g.NoNeutral) ∧ (g.CondA' ↔ g.NoExpanding ∧ g.NoNeutral) ∧
      (g.CondA'' ↔ g.NoExpanding ∧ g.NoNeutral) ∧ (g.CondAPres ↔ g.NoExpanding ∧ g.NoNeutral) := by
  by_cases hn : g.NoNeutral
  · -- no neutral cycle: the dichotomy (Theorem `sync_dicho_strong`) and its Presburger form
    obtain ⟨hab, hbc, haa', haa''⟩ := g.sync_dicho_strong hn
    have hac : g.CondA ↔ g.NoExpanding := hab.trans hbc
    have hap := g.sync_dicho_pres hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨fun h => ⟨hac.1 h, hn⟩, fun h => hac.2 h.1⟩
    · exact ⟨fun h => ⟨hac.1 (haa'.2 h), hn⟩, fun h => haa'.1 (hac.2 h.1)⟩
    · exact ⟨fun h => ⟨hac.1 (haa''.2 h), hn⟩, fun h => haa''.1 (hac.2 h.1)⟩
    · exact ⟨fun h => ⟨hac.1 (hap.2 h), hn⟩, fun h => hap.1 (hac.2 h.1)⟩
  · -- a neutral cycle: no ranking function at all (Proposition 4.5)
    have hno := g.norank_of_neutral hn
    refine ⟨⟨?_, fun h => absurd h.2 hn⟩, ⟨?_, fun h => absurd h.2 hn⟩,
      ⟨?_, fun h => absurd h.2 hn⟩, ⟨?_, fun h => absurd h.2 hn⟩⟩
    · rintro ⟨k, -, Φ, -, -, F, hdesc⟩
      exact absurd ⟨Φ, F, hdesc⟩ hno
    · intro h
      obtain ⟨Φ, -, -, F, hdesc⟩ := h 2 le_rfl
      exact absurd ⟨Φ, F, hdesc⟩ hno
    · rintro ⟨a, c, -, F, hdesc⟩
      exact absurd ⟨g.classAffine a c, F, hdesc⟩ hno
    · rintro ⟨Φ, -, -, F, hdesc⟩
      exact absurd ⟨Φ, F, hdesc⟩ hno

end FMap

end Collatz.SyncDicho
