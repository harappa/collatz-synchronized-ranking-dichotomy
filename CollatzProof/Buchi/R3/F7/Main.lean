import CollatzProof.Buchi.R3.F7.U3
import CollatzProof.Buchi.R3.F7.U4
import CollatzProof.Buchi.R3.F7.U7
import CollatzProof.Buchi.R3.F7.U8
import CollatzProof.Buchi.R3.F7.U9
import CollatzProof.Buchi.R3.F7.U10

/-!
# Module `F7.Main` of `R3/F7`: the final assembly

Of the statements in `Statements.lean`, those without a theorem in `F7.U0` to `F7.U10` (proposition `F7.ab_gen_stmt` (`ab_gen`, `ab_gen_exists`),
proposition `F7.ca_gen` (`ca_gen`, `ca_nd`), theorem `F7.z44_D` (`z44_D`, `z44_D_halt`), counterexample `F7.z44_cex` (`z44_cex_detail`, `z44_cex`))
are assembled from the lemmas of `F7.U1`, `F7.U3`, `F7.U4`, `F7.U5`, `F7.U6`, `F7.U7`. At the end, a list of all statements of `R3/F7` and their theorems.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

/-! ## §1 Proposition `F7.ab_gen_stmt` -/

/-- Proposition `F7.ab_gen_stmt` (with explicit constants). The core uses `rank_path_bound` of `F7.U1` with `R n y := n ∈ D ∧ y = g n`.
Neither $D \subseteq \mathbb N_{\ge1}$ nor the positivity of the values of $g$ is used. -/
theorem ab_gen.{u} : ab_gen_stmt.{u} := by
  classical
  intro D g k σ _ N Φ F hk hN hfib hdesc n j _ hdom
  set Bv : ℕ := (F.filter (· ∈ D)).sup (fun f => Φ (g f)) with hBv
  have hF : ∀ f ∈ F, ∀ y, (f ∈ D ∧ y = g f) → Φ y ≤ Bv := by
    rintro f hf y ⟨hfD, rfl⟩
    exact Finset.le_sup (f := fun f => Φ (g f)) (Finset.mem_filter.mpr ⟨hf, hfD⟩)
  have hdesc' : ∀ m y, m ∉ F → (m ∈ D ∧ y = g m) → Φ y < Φ m := by
    rintro m y hm ⟨hmD, rfl⟩
    exact hdesc m hmD hm
  have hpath : ∀ i < j, (g^[i] n ∈ D ∧ g^[i + 1] n = g (g^[i] n)) := fun i hi =>
    ⟨hdom i hi, Function.iterate_succ_apply' g i n⟩
  have h3 : Φ (g^[j] n) ≤ Φ n + Bv := by
    have := NDMap.rank_path_bound (fun m y => m ∈ D ∧ y = g m) Φ F Bv hF hdesc'
      (fun i => g^[i] n) j hpath
    simpa using this
  have h1 := lt_phi hk hN hfib (g^[j] n)
  have h2 := phi_lt hk hN n
  clear_value Bv
  generalize k ^ Fintype.card σ = S at h1 h2 ⊢
  generalize Φ (g^[j] n) = P at h1 h3
  generalize g^[j] n = y at h1 ⊢
  have h4 : P ≤ S * (k * n + 1) + Bv := by omega
  have h5 : y < S * (k * (S * (k * n + 1) + Bv) + 1) :=
    lt_of_lt_of_le h1 (Nat.mul_le_mul_left S (Nat.add_le_add_right (Nat.mul_le_mul_left k h4) 1))
  have e : S * (k * (S * (k * n + 1) + Bv) + 1) =
      S * S * k * k * n + (S * S * k + S * k * Bv + S) := by
    ring
  rw [e] at h5
  have h6 : S * S * k * k * n ≤ (S * S * k * k + S * S * k + S * k * Bv + S) * n :=
    Nat.mul_le_mul_right n (by omega)
  have h7 : S * S * k + S * k * Bv + S ≤ S * S * k * k + S * S * k + S * k * Bv + S := by omega
  omega

/-- The existence form of proposition `F7.ab_gen_stmt` (extract the state type from `KRecognizable` and pass it to `ab_gen`). -/
theorem ab_gen_exists : ab_gen_exists_stmt := by
  classical
  rintro D g k Φ F hk ⟨σ, hσ, N, hN⟩ hfib hdesc
  exact ⟨_, fun n j hn hdom => ab_gen D g k σ N Φ F hk hN hfib hdesc n j hn hdom⟩

/-! ## §2 Proposition `F7.ca_gen` and theorem `F7.z44_D` -/

namespace NDMap

variable {M : ℕ} (G : NDMap M)

/-- (a′) ⇒ (a) (take the base 2). -/
lemma u11_condA'_to_condA : G.CondA' → G.CondA := fun h => ⟨2, le_rfl, h 2 le_rfl⟩

/-- With neither an expanding nor a neutral cycle: (a″), (a′), (a), (b) (neither single-valuedness nor a gcd condition is imposed). -/
lemma u11_ca (hc : G.NoExpanding) (hn : G.NoNeutral) :
    G.CondA'' ∧ G.CondA' ∧ G.CondA ∧ G.CondB := by
  have h'' := G.condC_to_condA'' hn hc
  have h' := G.condA''_to_condA' h''
  have hA := G.u11_condA'_to_condA h'
  exact ⟨h'', h', hA, G.condA_to_condB hA⟩

/-- Under `CopF1` and the absence of neutral cycles, the equivalence of (a), (a′), (a″), (b), (c). -/
lemma u11_D (hcop : G.CopF1) (hn : G.NoNeutral) :
    (G.CondA ↔ G.CondB) ∧ (G.CondB ↔ G.CondC) ∧ (G.CondA ↔ G.CondA') ∧ (G.CondA ↔ G.CondA'') := by
  have hBC : G.CondB → G.CondC := G.condB_to_condC hcop
  have hCA'' : G.CondC → G.CondA'' := G.condC_to_condA'' hn
  have hA''A' : G.CondA'' → G.CondA' := G.condA''_to_condA'
  have hA'A : G.CondA' → G.CondA := G.u11_condA'_to_condA
  have hAB : G.CondA → G.CondB := G.condA_to_condB
  exact ⟨⟨hAB, fun h => hA'A (hA''A' (hCA'' (hBC h)))⟩,
    ⟨hBC, fun h => hAB (hA'A (hA''A' (hCA'' h)))⟩,
    ⟨fun h => hA''A' (hCA'' (hBC (hAB h))), hA'A⟩,
    ⟨fun h => hCA'' (hBC (hAB h)), fun h => hA'A (hA''A' h)⟩⟩

end NDMap

/-- The generalization of proposition `F7.ca_gen` to nondeterministic families (neither single-valuedness nor a gcd condition is imposed). -/
theorem ca_nd : ca_nd_stmt := fun _ G hc hn => G.u11_ca hc hn

/-- Proposition `F7.ca_gen` ($\mathcal F^-(M)$; the single-valuedness hypothesis is not used). -/
theorem ca_gen : ca_gen_stmt := fun _ G _ hc hn => G.u11_ca hc hn

/-- Theorem `F7.z44_D`. -/
theorem z44_D : z44_D_stmt := fun _ G hcop hn => G.u11_D hcop hn

/-- The halting version of theorem `F7.z44_D` ((H∀) ⇒ no neutral cycle; `F7.U4`). -/
theorem z44_D_halt : z44_D_halt_stmt := fun _ G hcop hh =>
  G.u11_D hcop (G.noNeutral_of_haltsAll hcop hh)

/-! ## §3 Counterexample `F7.z44_cex` -/

/-- The two branches of the counterexample. -/
def u11_bId : Branch := ⟨1, 0, 1⟩
def u11_bHalf : Branch := ⟨1, -1, 2⟩

open Classical in
lemma u11_cexBr_eq (s : Fin 4) :
    cexBr s = if (s : ℕ) = 3 then {u11_bId, u11_bHalf} else ∅ := by
  unfold cexBr u11_bId u11_bHalf
  congr

lemma u11_mem_cexBr {s : Fin 4} {β : Branch} (h : β ∈ cexBr s) :
    (s : ℕ) = 3 ∧ (β = u11_bId ∨ β = u11_bHalf) := by
  rw [u11_cexBr_eq] at h
  split_ifs at h with hs
  · refine ⟨hs, ?_⟩
    simpa using h
  · simp at h

/-- The map of the counterexample ($M = 4$; on class 3, $x \mapsto x$ and $x \mapsto (x-1)/2$). -/
noncomputable def u11_cexG : NDMap 4 where
  br := cexBr
  two_le := by norm_num
  F1 s β h := by
    obtain ⟨-, rfl | rfl⟩ := u11_mem_cexBr h <;> simp [u11_bId, u11_bHalf]
  F2 s β h := by
    obtain ⟨-, rfl | rfl⟩ := u11_mem_cexBr h <;> simp [u11_bId, u11_bHalf]
  F3 s β h := by
    obtain ⟨hs, rfl | rfl⟩ := u11_mem_cexBr h <;> simp [u11_bId, u11_bHalf, hs]
  F4 s β h := by
    obtain ⟨hs, rfl | rfl⟩ := u11_mem_cexBr h <;> intro x hx hxs <;>
      simp [u11_bId, u11_bHalf] <;> omega

lemma u11_cls (x : ℕ) : ((u11_cexG.cls x : Fin 4) : ℕ) = x % 4 := rfl

lemma u11_active_iff (x : ℕ) : u11_cexG.Active x ↔ 1 ≤ x ∧ x % 4 = 3 := by
  unfold NDMap.Active NDMap.ActiveClass
  rw [show u11_cexG.br = cexBr from rfl, u11_cexBr_eq, u11_cls]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h
    rw [ite_eq_right h] at h2
    simp at h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [ite_eq_left h2]
    exact ⟨u11_bId, by simp⟩

lemma u11_next_le {x y : ℕ} (h : u11_cexG.Next x y) : y ≤ x := by
  obtain ⟨hx, β, hβ, rfl⟩ := h
  obtain ⟨-, rfl | rfl⟩ := u11_mem_cexBr hβ
  · simp [brApp, u11_bId]
  · simp [brApp, u11_bHalf]; omega

lemma u11_cop : u11_cexG.CopF1 := by
  intro s β h
  obtain ⟨-, rfl | rfl⟩ := u11_mem_cexBr h <;> simp [u11_bId, u11_bHalf]

lemma u11_haltsSome : u11_cexG.HaltsSome := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h3 : n % 4 = 3
    · -- one step by the branch $(x - 1)/2$, then the induction hypothesis
      set y := (n - 1) / 2 with hy
      have hy1 : 1 ≤ y := by omega
      have hyn : y < n := by omega
      obtain ⟨j, x, ⟨hx0, hpath⟩, hend⟩ := ih y hyn hy1
      refine ⟨j + 1, fun i => if i = 0 then n else x (i - 1), ⟨by simp, ?_⟩, by simpa using hend⟩
      intro i hi
      rcases i with _ | i
      · show u11_cexG.Next n (x 0)
        rw [hx0]
        refine ⟨(u11_active_iff n).mpr ⟨hn, h3⟩, u11_bHalf, ?_, ?_⟩
        · show u11_bHalf ∈ cexBr (u11_cexG.cls n)
          rw [u11_cexBr_eq, ite_eq_left (by rw [u11_cls]; exact h3)]
          simp
        · simp only [brApp, u11_bHalf, hy]
          omega
      · simpa using hpath i (by omega)
    · refine ⟨0, fun _ => n, ⟨rfl, fun i hi => by omega⟩, ?_⟩
      show cexBr (u11_cexG.cls n) = ∅
      rw [u11_cexBr_eq, ite_eq_right (by rw [u11_cls]; exact h3)]

lemma u11_not_haltsAll : ¬ u11_cexG.HaltsAll := by
  intro h
  apply h
  refine ⟨fun _ => 3, by norm_num, fun i => ⟨(u11_active_iff 3).mpr ⟨by norm_num, by norm_num⟩,
    u11_bId, ?_, ?_⟩⟩
  · show u11_bId ∈ cexBr (u11_cexG.cls 3)
    rw [u11_cexBr_eq, ite_eq_left (by rw [u11_cls])]
    simp
  · simp [brApp, u11_bId]

lemma u11_not_noNeutral : ¬ u11_cexG.NoNeutral := by
  intro h
  apply h 1 (fun _ => (3 : Fin 4)) (fun _ => u11_bId) ⟨le_rfl, rfl, ?_⟩
  · simp [lprodA, lprodD, u11_bId]
  · intro i _
    refine ⟨?_, ?_, ?_⟩
    · show u11_bId ∈ cexBr 3
      rw [u11_cexBr_eq, ite_eq_left (show ((3 : Fin 4) : ℕ) = 3 from rfl)]
      simp
    · show (cexBr 3).Nonempty
      rw [u11_cexBr_eq, ite_eq_left (show ((3 : Fin 4) : ℕ) = 3 from rfl)]
      exact ⟨u11_bId, by simp⟩
    · simp [u11_bId]

lemma u11_condB : u11_cexG.CondB := by
  refine ⟨1, ?_⟩
  rintro n j x _ ⟨hx0, hpath⟩
  have : ∀ i ≤ j, x i ≤ n := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have := u11_next_le (hpath i (by omega))
      have := ih (by omega)
      omega
  have := this j le_rfl
  omega

lemma u11_condC : u11_cexG.CondC := by
  intro L p q hc
  have hA : lprodA L q = 1 := by
    unfold lprodA
    refine Finset.prod_eq_one (fun i hi => ?_)
    have hb := (hc.2.2 i (Finset.mem_range.mp hi)).1
    obtain ⟨-, h | h⟩ := u11_mem_cexBr hb <;> rw [h] <;> rfl
  rw [hA]
  exact u11_cexG.u567_one_le_lprodD hc.2.2

lemma u11_not_condA : ¬ u11_cexG.CondA := by
  rintro ⟨k, -, Φ, -, -, F, hdesc⟩
  exact u11_cexG.norank_of_neutral u11_cop u11_not_noNeutral ⟨Φ, F, hdesc⟩

/-- The concrete facts of counterexample `F7.z44_cex`. -/
theorem z44_cex_detail : z44_cex_detail_stmt :=
  ⟨u11_cexG, fun _ => rfl, u11_cop, u11_haltsSome, u11_not_haltsAll, u11_not_noNeutral,
    u11_condB, u11_condC, u11_not_condA⟩

/-- The consequence of counterexample `F7.z44_cex`: under the reading (H∃), the last sentence of theorem `F7.z44_D` is false. -/
theorem z44_cex : z44_cex_stmt := by
  intro h
  exact u11_not_condA ((h 4 u11_cexG u11_cop u11_haltsSome).mpr u11_condB)

/-! ## §4 List of the statements of `R3/F7` and their theorems (in the alias style of `Paper.lean`) -/

theorem paper_F7_bridge : bridge_stmt := bridge
theorem paper_F7_bridge_onto : bridge_onto_stmt := bridge_onto
theorem paper_F7_ab_gen.{u} : ab_gen_stmt.{u} := ab_gen
theorem paper_F7_ab_gen_exists : ab_gen_exists_stmt := ab_gen_exists
theorem paper_F7_ca_gen : ca_gen_stmt := ca_gen
theorem paper_F7_ca_nd : ca_nd_stmt := ca_nd
theorem paper_F7_rel_i : rel_i_stmt := rel_i
theorem paper_F7_rel_ii : rel_ii_stmt := rel_ii
theorem paper_F7_rel_iii : rel_iii_stmt := rel_iii
theorem paper_F7_rel_reading : rel_reading_stmt := rel_reading
theorem paper_F7_z44_B1 : z44_B1_stmt := z44_B1
theorem paper_F7_z44_B2 : z44_B2_stmt := z44_B2
theorem paper_F7_z44_B3 : z44_B3_stmt := z44_B3
theorem paper_F7_z44_D : z44_D_stmt := z44_D
theorem paper_F7_z44_D_halt : z44_D_halt_stmt := z44_D_halt
theorem paper_F7_z44_cex : z44_cex_stmt := z44_cex
theorem paper_F7_z44_cex_detail : z44_cex_detail_stmt := z44_cex_detail

end Collatz.Buchi.R3.F7
