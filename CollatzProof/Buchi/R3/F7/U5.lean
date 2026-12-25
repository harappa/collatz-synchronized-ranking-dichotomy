import CollatzProof.Buchi.R3.F7.U0

/-!
# Module `F7.U5` of `R3/F7`

Proofs of the lemmas of module `F7.U5`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

namespace NDMap

variable (G : NDMap M)

/-! ## `F7.U5` Potentials (without the gcd; the rate `ρ` is an argument, giving the strong and the weak form at once) -/

/-! ### Auxiliary: weights, finitely many values, the slopes `λ` -/

/-- The weight `(A/d)/ρ` of a branch. -/
noncomputable def u567_w (ρ : ℚ) (β : Branch) : ℚ := ((β.A : ℚ) / (β.d : ℚ)) / ρ

/-- The product of the weights of a label sequence. -/
noncomputable def u567_wprod (ρ : ℚ) (L : ℕ) (q : ℕ → Branch) : ℚ :=
  ∏ i ∈ Finset.range L, u567_w ρ (q i)

lemma u567_wprod_eq (ρ : ℚ) (L : ℕ) (q : ℕ → Branch) :
    u567_wprod ρ L q = ((lprodA L q : ℚ) / (lprodD L q : ℚ)) / ρ ^ L := by
  unfold u567_wprod u567_w lprodA lprodD
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  push_cast
  rfl

lemma u567_w_nonneg (ρ : ℚ) (hρ0 : 0 < ρ) (β : Branch) : 0 ≤ u567_w ρ β := by
  unfold u567_w; positivity

lemma u567_wprod_nonneg (ρ : ℚ) (hρ0 : 0 < ρ) (L : ℕ) (q : ℕ → Branch) :
    0 ≤ u567_wprod ρ L q :=
  Finset.prod_nonneg (fun _ _ => u567_w_nonneg ρ hρ0 _)

lemma u567_M_pos (G : NDMap M) : 0 < M := by have := G.two_le; omega

lemma u567_mem_allBr {s : Fin M} {β : Branch} (h : β ∈ G.br s) : β ∈ G.allBr := by
  classical
  unfold allBr
  exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, h⟩

/-- The default branch (fills values that are not used). -/
def u567_dflt : Branch := ⟨1, 0, 1⟩

/-- The set of the weight products of the labelled walks of length `< M` starting at `s`. -/
def u567_V (ρ : ℚ) (s : Fin M) : Set ℚ :=
  {r | ∃ L p q, L < M ∧ p 0 = s ∧ G.Walk L p q ∧ r = u567_wprod ρ L q}

/-- Builds a label sequence from a code (`w i` for `i < M`, the default branch otherwise). -/
noncomputable def u567_dec (w : Fin M → Option {β // β ∈ G.allBr}) (i : ℕ) : Branch :=
  if h : i < M then ((w ⟨i, h⟩).map Subtype.val).getD u567_dflt else u567_dflt

lemma u567_V_finite (ρ : ℚ) (s : Fin M) : (G.u567_V ρ s).Finite := by
  classical
  apply (Set.finite_range
    (fun Lw : Fin M × (Fin M → Option {β // β ∈ G.allBr}) =>
      u567_wprod ρ (Lw.1 : ℕ) (G.u567_dec Lw.2))).subset
  rintro r ⟨L, p, q, hL, -, hw, rfl⟩
  refine ⟨(⟨L, hL⟩, fun j => if h : (j : ℕ) < L then
      some ⟨q j, G.u567_mem_allBr (hw j h).1⟩ else none), ?_⟩
  simp only
  unfold u567_wprod
  apply Finset.prod_congr rfl
  intro i hi
  have hiL : i < L := Finset.mem_range.mp hi
  congr 1
  unfold u567_dec
  rw [dite_eq_left (by omega)]
  simp [hiL]

lemma u567_one_mem (ρ : ℚ) (s : Fin M) : (1 : ℚ) ∈ G.u567_V ρ s :=
  ⟨0, fun _ => s, fun _ => u567_dflt, G.u567_M_pos, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
    by simp [u567_wprod]⟩

/-- The slope `λ_s`: the maximum of the weight products of the labelled walks of length `< M` starting at `s`. -/
noncomputable def u567_lam (ρ : ℚ) (s : Fin M) : ℚ :=
  (G.u567_V_finite ρ s).toFinset.max'
    ⟨1, (Set.Finite.mem_toFinset _).mpr (G.u567_one_mem ρ s)⟩

lemma u567_le_lam (ρ : ℚ) (s : Fin M) {r : ℚ} (hr : r ∈ G.u567_V ρ s) : r ≤ G.u567_lam ρ s :=
  Finset.le_max' _ _ ((Set.Finite.mem_toFinset _).mpr hr)

lemma u567_lam_mem (ρ : ℚ) (s : Fin M) : G.u567_lam ρ s ∈ G.u567_V ρ s :=
  (Set.Finite.mem_toFinset _).mp (Finset.max'_mem _ _)

lemma u567_one_le_lam (ρ : ℚ) (s : Fin M) : 1 ≤ G.u567_lam ρ s :=
  G.u567_le_lam ρ s (G.u567_one_mem ρ s)

/-- The key lemma: whatever the length, the weight product of every labelled walk is at most `λ` (cut out cycles by the pigeonhole principle). -/
theorem u567_wprod_le_lam (ρ : ℚ) (hρ0 : 0 < ρ)
    (hcyc : ∀ ℓ p q, G.ClosedWalk ℓ p q → ℓ ≤ M →
      ((lprodA ℓ q : ℚ) / (lprodD ℓ q : ℚ)) / ρ ^ ℓ ≤ 1) :
    ∀ L (p : ℕ → Fin M) (q : ℕ → Branch), G.Walk L p q →
      u567_wprod ρ L q ≤ G.u567_lam ρ (p 0) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro p q hw
    rcases Nat.lt_or_ge L M with hLM | hLM
    · exact G.u567_le_lam ρ (p 0) ⟨L, p, q, hLM, rfl, hw, rfl⟩
    · obtain ⟨i, j, hij, hpij⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (M + 1) => p i) (by simp)
      obtain ⟨a, b, hab, hbM, hpab⟩ : ∃ a b : ℕ, a < b ∧ b ≤ M ∧ p a = p b := by
        rcases Nat.lt_or_ge (i : ℕ) (j : ℕ) with h | h
        · exact ⟨i, j, h, by omega, hpij⟩
        · have : (i : ℕ) ≠ (j : ℕ) := fun h' => hij (Fin.ext h')
          exact ⟨j, i, by omega, by omega, hpij.symm⟩
      set ℓ := b - a with hℓ
      have hcw : G.ClosedWalk ℓ (fun k => p (a + k)) (fun k => q (a + k)) := by
        refine ⟨by omega, ?_, ?_⟩
        · show p (a + ℓ) = p (a + 0)
          rw [show a + ℓ = b by omega, add_zero]; exact hpab.symm
        · intro k hk
          have := hw (a + k) (by omega)
          rw [show a + k + 1 = a + (k + 1) by omega] at this
          exact this
      have hc1 : u567_wprod ρ ℓ (fun k => q (a + k)) ≤ 1 := by
        rw [u567_wprod_eq]; exact hcyc _ _ _ hcw (by omega)
      set p' : ℕ → Fin M := fun k => if k ≤ a then p k else p (k + ℓ) with hp'
      set q' : ℕ → Branch := fun k => if k < a then q k else q (k + ℓ) with hq'
      have hp'0 : p' 0 = p 0 := by simp [hp']
      have hw' : G.Walk (L - ℓ) p' q' := by
        intro k hk
        by_cases h1 : k + 1 ≤ a
        · have e1 : p' k = p k := ite_eq_left (by omega)
          have e2 : p' (k + 1) = p (k + 1) := ite_eq_left h1
          have e3 : q' k = q k := ite_eq_left (by omega)
          rw [e1, e2, e3]; exact hw k (by omega)
        · by_cases h2 : k = a
          · have e1 : p' k = p b := by
              rw [hp']; simp only; rw [ite_eq_left (by omega), h2, hpab]
            have e2 : p' (k + 1) = p (b + 1) := by
              rw [hp']; simp only; rw [ite_eq_right (by omega)]; congr 1; omega
            have e3 : q' k = q b := by
              rw [hq']; simp only; rw [ite_eq_right (by omega)]; congr 1; omega
            rw [e1, e2, e3]; exact hw b (by omega)
          · have e1 : p' k = p (k + ℓ) := ite_eq_right (by omega)
            have e2 : p' (k + 1) = p (k + ℓ + 1) := by
              rw [hp']; simp only; rw [ite_eq_right (by omega)]; congr 1; omega
            have e3 : q' k = q (k + ℓ) := ite_eq_right (by omega)
            rw [e1, e2, e3]; exact hw (k + ℓ) (by omega)
      have hsplit : u567_wprod ρ L q =
          u567_wprod ρ (L - ℓ) q' * u567_wprod ρ ℓ (fun k => q (a + k)) := by
        unfold u567_wprod
        have hL1 : L = a + (ℓ + (L - b)) := by omega
        have hL2 : L - ℓ = a + (L - b) := by omega
        rw [hL2]
        conv_lhs => rw [hL1]
        rw [Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add]
        have c1 : ∏ x ∈ Finset.range a, u567_w ρ (q x) =
            ∏ x ∈ Finset.range a, u567_w ρ (q' x) := by
          apply Finset.prod_congr rfl
          intro x hx
          have : x < a := Finset.mem_range.mp hx
          rw [hq']; simp only; rw [ite_eq_left this]
        have c2 : ∏ x ∈ Finset.range (L - b), u567_w ρ (q (a + (ℓ + x))) =
            ∏ x ∈ Finset.range (L - b), u567_w ρ (q' (a + x)) := by
          apply Finset.prod_congr rfl
          intro x _
          rw [hq']; simp only; rw [ite_eq_right (by omega)]; congr 2; omega
        rw [c1, c2]; ring
      have hle : u567_wprod ρ L q ≤ u567_wprod ρ (L - ℓ) q' := by
        rw [hsplit]
        have := u567_wprod_nonneg ρ hρ0 (L - ℓ) q'
        nlinarith
      have := ih (L - ℓ) (by omega) p' q' hw'
      rw [hp'0] at this
      linarith

/-- On a labelled edge, `w_β λ_t ≤ λ_s` (put the edge in front of a walk giving `λ_t`). -/
lemma u567_edge_le (ρ : ℚ) (hρ0 : 0 < ρ)
    (hcyc : ∀ ℓ p q, G.ClosedWalk ℓ p q → ℓ ≤ M →
      ((lprodA ℓ q : ℚ) / (lprodD ℓ q : ℚ)) / ρ ^ ℓ ≤ 1)
    {s t : Fin M} {β : Branch} (he : G.Edge s β t) :
    u567_w ρ β * G.u567_lam ρ t ≤ G.u567_lam ρ s := by
  obtain ⟨L, p, q, -, hp0, hw, hr⟩ := G.u567_lam_mem ρ t
  set p'' : ℕ → Fin M := fun k => if k = 0 then s else p (k - 1) with hp''
  set q'' : ℕ → Branch := fun k => if k = 0 then β else q (k - 1) with hq''
  have hw'' : G.Walk (L + 1) p'' q'' := by
    intro k hk
    rcases k with _ | k
    · have e1 : p'' 0 = s := by simp [hp'']
      have e2 : q'' 0 = β := by simp [hq'']
      have e3 : p'' (0 + 1) = t := by simp [hp'', hp0]
      rw [e1, e2, e3]; exact he
    · have e1 : p'' (k + 1) = p k := by simp [hp'']
      have e2 : q'' (k + 1) = q k := by simp [hq'']
      have e3 : p'' (k + 1 + 1) = p (k + 1) := by simp [hp'']
      rw [e1, e2, e3]; exact hw k (by omega)
  have hk := G.u567_wprod_le_lam ρ hρ0 hcyc (L + 1) p'' q'' hw''
  have hp''0 : p'' 0 = s := by simp [hp'']
  rw [hp''0] at hk
  have hsplit : u567_wprod ρ (L + 1) q'' = u567_wprod ρ L q * u567_w ρ β := by
    unfold u567_wprod
    rw [Finset.prod_range_succ']
    simp [hq'']
  rw [hsplit, ← hr, mul_comm] at hk
  exact hk

/-- `D(w) ≥ 1` for a labelled walk. -/
lemma u567_one_le_lprodD {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (hw : G.Walk L p q) :
    1 ≤ lprodD L q := by
  unfold lprodD
  exact Finset.one_le_prod (fun i hi => (G.F2 _ _ (hw i (Finset.mem_range.mp hi)).1).1)

/-- `D(w) ≤ M^L` for a labelled walk. -/
lemma u567_lprodD_le_pow {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (hw : G.Walk L p q) :
    lprodD L q ≤ M ^ L := by
  unfold lprodD
  have := Finset.prod_le_pow_card (Finset.range L) (fun i => (q i).d) M
    (fun i hi => Nat.le_of_dvd G.u567_M_pos (G.F2 _ _ (hw i (Finset.mem_range.mp hi)).1).2)
  simpa using this

/-- [`F7.U5`] With the weight `(A/d)/ρ` for a rate `ρ ∈ (0, 1]`, if the weight product of every cycle of length `≤ M` is at most 1, then
each class `s` has a rational `λ_s ≥ 1` with `(A/d)/ρ · λ_t ≤ λ_s` on every labelled edge. -/
lemma lam_exists (ρ : ℚ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hcyc : ∀ ℓ p q, G.ClosedWalk ℓ p q → ℓ ≤ M →
      ((lprodA ℓ q : ℚ) / (lprodD ℓ q : ℚ)) / ρ ^ ℓ ≤ 1) :
    ∃ lam : Fin M → ℚ, (∀ s, 1 ≤ lam s) ∧
      ∀ s β t, G.Edge s β t → ((β.A : ℚ) / (β.d : ℚ)) / ρ * lam t ≤ lam s := by
  have _ := hρ1  -- the upper bound on the rate is not used (the type is kept as it is)
  refine ⟨G.u567_lam ρ, G.u567_one_le_lam ρ, ?_⟩
  intro s β t he
  exact G.u567_edge_le ρ hρ0 hcyc he

/-- [`F7.U5`] The potential lemma (without the gcd): with neither expanding nor neutral cycles, there are natural numbers `h_s ≥ 1` with `A h_t < d h_s`. -/
lemma potential (hc : G.NoExpanding) (hn : G.NoNeutral) :
    ∃ h : Fin M → ℕ, (∀ s, 1 ≤ h s) ∧ ∀ s β t, G.Edge s β t → β.A * h t < β.d * h s := by
  have hM := G.two_le
  obtain ⟨hρ0, hρ1⟩ := FMap.rho_pos (haltFMap M G.two_le)
  have hρM := FMap.rho_pow_M (haltFMap M G.two_le)
  have hcyc : ∀ ℓ p q, G.ClosedWalk ℓ p q → ℓ ≤ M →
      ((lprodA ℓ q : ℚ) / (lprodD ℓ q : ℚ)) / FMap.rho M ^ ℓ ≤ 1 := by
    intro ℓ p q hq hℓ
    have hlt : lprodA ℓ q < lprodD ℓ q := lt_of_le_of_ne (hc ℓ p q hq) (hn ℓ p q hq)
    have hD1 : 1 ≤ lprodD ℓ q := G.u567_one_le_lprodD hq.2.2
    have hDle : lprodD ℓ q ≤ M ^ M :=
      le_trans (G.u567_lprodD_le_pow hq.2.2) (Nat.pow_le_pow_right (by omega) hℓ)
    have hρℓ : FMap.rho M ^ M ≤ FMap.rho M ^ ℓ := pow_le_pow_of_le_one hρ0.le hρ1.le hℓ
    have hMM : (0 : ℚ) < (M : ℚ) ^ M := by
      have : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
      positivity
    have hDq : (0 : ℚ) < (lprodD ℓ q : ℚ) := by exact_mod_cast hD1
    have hAD : (lprodA ℓ q : ℚ) / (lprodD ℓ q : ℚ) ≤ 1 - 1 / ((M : ℚ) ^ M) := by
      rw [div_le_iff₀ hDq]
      have h1 : (lprodA ℓ q : ℚ) + 1 ≤ (lprodD ℓ q : ℚ) := by exact_mod_cast hlt
      have h2 : (lprodD ℓ q : ℚ) ≤ (M : ℚ) ^ M := by exact_mod_cast hDle
      have h3 : (lprodD ℓ q : ℚ) / ((M : ℚ) ^ M) ≤ 1 := by rw [div_le_one hMM]; exact h2
      have : (1 - 1 / ((M : ℚ) ^ M)) * (lprodD ℓ q : ℚ) =
          (lprodD ℓ q : ℚ) - (lprodD ℓ q : ℚ) / ((M : ℚ) ^ M) := by ring
      rw [this]; linarith
    rw [div_le_one (pow_pos hρ0 _)]
    linarith
  obtain ⟨lam, hlam1, hedge⟩ := G.lam_exists (FMap.rho M) hρ0 hρ1.le hcyc
  obtain ⟨N, hN, hscale⟩ := FMap.exists_nat_scale lam (fun s => by linarith [hlam1 s])
  choose h hh using hscale
  refine ⟨h, ?_, ?_⟩
  · intro s
    have h1 : (1 : ℚ) ≤ (h s : ℚ) := by
      rw [hh s]
      have := hlam1 s
      have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
      nlinarith
    exact_mod_cast h1
  · intro s β t he
    have hle := hedge s β t he
    have hA : (1 : ℚ) ≤ β.A := by exact_mod_cast G.F1 s β he.1
    have hd : (1 : ℚ) ≤ β.d := by exact_mod_cast (G.F2 s β he.1).1
    have hlt := hlam1 t
    have hpos : (0 : ℚ) < (β.A : ℚ) / (β.d : ℚ) * lam t := by positivity
    have h2 : (β.A : ℚ) / (β.d : ℚ) * lam t < (β.A : ℚ) / (β.d : ℚ) / FMap.rho M * lam t := by
      have : (β.A : ℚ) / (β.d : ℚ) / FMap.rho M * lam t =
          ((β.A : ℚ) / (β.d : ℚ) * lam t) / FMap.rho M := by ring
      rw [this, lt_div_iff₀ hρ0]
      nlinarith
    have h3 : (β.A : ℚ) / (β.d : ℚ) * lam t < lam s := lt_of_lt_of_le h2 hle
    have h4 : (β.A : ℚ) / (β.d : ℚ) * lam t = ((β.A : ℚ) * lam t) / (β.d : ℚ) := by ring
    rw [h4, div_lt_iff₀ (by linarith)] at h3
    have hN' : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
    have : ((β.A * h t : ℕ) : ℚ) < ((β.d * h s : ℕ) : ℚ) := by
      push_cast; rw [hh s, hh t]; nlinarith
    exact_mod_cast this

/-- [`F7.U5`] The weak potential ((i) of `F7.z44_B*`, `ρ = 1`): with no expanding cycle, `A h_t ≤ d h_s`. -/
lemma weak_potential (hc : G.NoExpanding) :
    ∃ h : Fin M → ℕ, (∀ s, 1 ≤ h s) ∧ ∀ s β t, G.Edge s β t → β.A * h t ≤ β.d * h s := by
  have hcyc : ∀ ℓ p q, G.ClosedWalk ℓ p q → ℓ ≤ M →
      ((lprodA ℓ q : ℚ) / (lprodD ℓ q : ℚ)) / (1 : ℚ) ^ ℓ ≤ 1 := by
    intro ℓ p q hq _
    have hD1 : 1 ≤ lprodD ℓ q := G.u567_one_le_lprodD hq.2.2
    have hDq : (0 : ℚ) < (lprodD ℓ q : ℚ) := by exact_mod_cast hD1
    have hle : (lprodA ℓ q : ℚ) ≤ (lprodD ℓ q : ℚ) := by exact_mod_cast hc ℓ p q hq
    rw [one_pow, div_one, div_le_one hDq]
    exact hle
  obtain ⟨lam, hlam1, hedge⟩ := G.lam_exists 1 one_pos le_rfl hcyc
  obtain ⟨N, hN, hscale⟩ := FMap.exists_nat_scale lam (fun s => by linarith [hlam1 s])
  choose h hh using hscale
  refine ⟨h, ?_, ?_⟩
  · intro s
    have h1 : (1 : ℚ) ≤ (h s : ℚ) := by
      rw [hh s]
      have := hlam1 s
      have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
      nlinarith
    exact_mod_cast h1
  · intro s β t he
    have hle := hedge s β t he
    have hd : (1 : ℚ) ≤ β.d := by exact_mod_cast (G.F2 s β he.1).1
    rw [div_one] at hle
    have h4 : (β.A : ℚ) / (β.d : ℚ) * lam t = ((β.A : ℚ) * lam t) / (β.d : ℚ) := by ring
    rw [h4, div_le_iff₀ (by linarith)] at hle
    have hN' : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
    have : ((β.A * h t : ℕ) : ℚ) ≤ ((β.d * h s : ℕ) : ℚ) := by
      push_cast; rw [hh s, hh t]; nlinarith
    exact_mod_cast this


end NDMap

end Collatz.Buchi.R3.F7
