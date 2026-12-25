/-
The method's limitation (`F28b.altChain`, `F28b.dicho*`, `F28b.noAbsorb`): implementation of the module `U_DichoB`.
Written proof: theorem `F28b.dicho*` (b), corollary `F28b.noAbsorb`, and the remark on the dichotomy.
Apart from `walk_of_cycle`, these are the logical joins between the modules.
-/
import CollatzProof.Buchi.R3.F28b.U_Basic
import CollatzProof.Buchi.R3.F28b.U_AltChainL
import CollatzProof.Buchi.R3.F28b.U_RunCount
import CollatzProof.Buchi.R3.F28b.U_RBBar
import CollatzProof.Buchi.R3.F28b.U_DichoA
import CollatzProof.Buchi.R3.TransCh.U_Count
import CollatzProof.Buchi.R3.TransCh.U_ChainA

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28b

open Collatz.Buchi

universe u v

namespace UDichoB

/-- Reading a closed walk of length $n \ge 1$ at index $k \bmod n$, consecutive indices are joined by edges (for $k \bmod n = n - 1$
use $w_n = w_0$). -/
theorem mod_edge {D n : ℕ} (hn : 1 ≤ n) {w : ℕ → ℕ} (hwE : ∀ i, i < n → WinEdge D (w i) (w (i + 1)))
    (hwn : w n = w 0) (k : ℕ) : WinEdge D (w (k % n)) (w ((k + 1) % n)) := by
  have hlt : k % n < n := Nat.mod_lt _ (by omega)
  have hE := hwE (k % n) hlt
  rw [← Nat.mod_add_mod k n 1]
  rcases lt_or_ge (k % n + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    exact hE
  · have heq : k % n + 1 = n := by omega
    rw [heq, Nat.mod_self, ← hwn]
    rw [heq] at hE
    exact hE

end UDichoB

open UDichoB

/-- The infinite walk repeating a cycle (the first sentence of the proof of (b) in the written proof). -/
theorem walk_of_cycle {D : ℕ} {Λ : Finset ℕ} (h : HasCycle D Λ) :
    ∃ w : ℕ → ℕ, (∀ k, w k ∈ Λ) ∧ ∀ k, WinEdge D (w k) (w (k + 1)) := by
  obtain ⟨n, hn, w, hwΛ, hwE, hwn⟩ := h
  exact ⟨fun k => w (k % n), fun k => hwΛ _ (Nat.mod_lt _ (by omega)).le,
    fun k => mod_edge hn hwE hwn k⟩

/-- If $\{\lambda, 3\lambda\} \subseteq \Lambda$, there is a cycle for every $D \ge 8$ (the first half of the proof of corollary `F28b.noAbsorb` in the written proof). -/
theorem hasCycle_pair {lam : ℕ} (hlam : lam % 2 = 1) {Λ : Finset ℕ} (h1 : lam ∈ Λ) (h3 : 3 * lam ∈ Λ)
    {D : ℕ} (hD : 8 ≤ D) : HasCycle D Λ := by
  have hl : 0 < lam := by omega
  obtain ⟨hc2, hc2h, hc1, -, -⟩ := c_bounds
  rcases le_total (Int.fract (Real.logb 2 (D : ℝ))) c2 with hα | hα
  · have e13 : WinEdge D lam (3 * lam) := by
      have := (winEdge_mul (D := D) (c := lam) (lam := 1) (lam' := 3) hl one_pos).mpr
        (winEdge_one_three (by omega) (le_trans hα (by linarith)))
      simpa [mul_comm] using this
    have e31 : WinEdge D (3 * lam) lam := by
      have := (winEdge_mul (D := D) (c := lam) (lam := 3) (lam' := 1) hl (by norm_num)).mpr
        (winEdge_three_one (by omega) hα)
      simpa [mul_comm] using this
    refine ⟨2, by norm_num, fun i => if i = 1 then 3 * lam else lam, ?_, ?_, ?_⟩
    · intro i _
      dsimp only
      split_ifs
      · exact h3
      · exact h1
    · intro i hi
      interval_cases i
      · simpa using e13
      · simpa using e31
    · simp
  · refine ⟨1, le_rfl, fun _ => lam, fun _ _ => h1, ?_, rfl⟩
    intro i _
    have := (winEdge_mul (D := D) (c := lam) (lam := 1) (lam' := 1) hl one_pos).mpr
      (winEdge_one_one (by omega) (Or.inl hα))
    simpa using this

/-- **Theorem `F28b.dicho*` (b)**. From `altChainL` and `walk_of_cycle`. -/
theorem dichoB : dichoB_stmt := by
  intro Λ hΛ D hD b hb hC
  obtain ⟨w, hwΛ, hwE⟩ := walk_of_cycle hC
  have part1 : ∀ t N : ℕ, ∃ x, N ≤ x ∧ ∃ y : ℕ → ℕ, TransCh.IsChain D x t y ∧
      ∀ k, 1 ≤ k → k ≤ t → RLam Λ b (y k) x := by
    intro t N
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      exact ⟨N, le_rfl, fun _ => N, ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩,
        fun k h1 h2 => absurd (lt_of_lt_of_le h1 h2) (by omega)⟩
    · obtain ⟨x, hx, y, hy, hclose⟩ :=
        altChainL D hD b hb t ht w (fun k _ _ => hΛ _ (hwΛ k)) (fun k _ _ => hwE k) N
      refine ⟨x, hx, y, hy, fun k h1 h2 => ⟨w k, hwΛ k, ?_⟩⟩
      obtain ⟨m, hm⟩ := hclose k h1 h2
      refine ⟨m, le_trans hm ?_⟩
      have : (0 : ℝ) ≤ (x : ℝ) + 1 := by positivity
      nlinarith
  refine ⟨part1, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨-, hlim, hcnt⟩ := hφ
    have hev : ∀ᶠ t : ℕ in Filter.atTop, φ t / (t : ℝ) < 1 := hlim.eventually (gt_mem_nhds one_pos)
    obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨x, -, y, hy, hall⟩ := part1 (T0 + 1) 0
    have hc := hcnt x (T0 + 1) y (by omega) hy (Finset.Icc 1 (T0 + 1)) (subset_refl _)
      (fun k hk => ⟨hall k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2,
        TransCh.isChain_FD hy k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2⟩)
    have h2 := hT0 (T0 + 1) (by omega)
    have hcard : ((Finset.Icc 1 (T0 + 1)).card : ℝ) = (T0 : ℝ) + 1 := by simp
    rw [hcard] at hc
    rw [div_lt_one (by positivity)] at h2
    push_cast at h2
    linarith
  · intro r k0 hRB
    obtain ⟨_, _, hRB⟩ := hRB
    obtain ⟨x, -, y, hy, hall⟩ := part1 (k0 + r) 0
    exact hRB x k0 y le_rfl hy (fun j hj1 hj2 =>
      ⟨hall j (by omega) hj2, TransCh.isChain_FD hy j (by omega) hj2⟩)

/-- A cell with a cycle is not absorbable (counting in the second half of the proof of `F28b.noAbsorb` in the written proof; contrapositive of $\Leftarrow$ of the dichotomy). -/
theorem not_absorbable_of_cycle {Λ : Finset ℕ} (hΛ : ∀ lam ∈ Λ, lam % 2 = 1) {D : ℕ} (hD : 8 ≤ D)
    {b : ℝ} (hb : 0 < b) (h : HasCycle D Λ) : ¬ Absorbable D (RLam Λ b) := by
  rintro ⟨ιH, ιF, iH, iF, H, φ, F, r, k0, ψ, X0, hH, hF, hψ, hcov⟩
  obtain ⟨_, hlimΦ, _⟩ := TransCh.chainSparse_sum H φ hH
  obtain ⟨hlimψ, hτ⟩ := hψ
  obtain ⟨B, hBlt⟩ := exists_B_lin (tendsto_runBound (rStar k0 : ℝ) (rStar r : ℝ) hlimΦ hlimψ)
  obtain ⟨x, hx, y, hy, hall⟩ := (dichoB Λ hΛ D hD b hb h).1 (B + 1) (X0.sup id + 1)
  have hxX : x ∉ X0 := by
    intro hm
    have := Finset.le_sup (f := id) hm
    simp only [id] at this
    omega
  have hcov' : ∀ k, 1 ≤ k → k ≤ B + 1 → (∃ i, H i (y k) x) ∨ (∃ j, F j (y k) x) := by
    intro k hk1 hk2
    rcases hcov (y k) x (hall k hk1 hk2) (TransCh.isChain_FD hy k hk1 hk2) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hxX
  have h1 := runCount D H φ hH F r k0 hF x (B + 1) y hy hcov'
  have h2 := hτ x (B + 1) y (by omega) hy
  have h3 : (0 : ℝ) ≤ rStar r := by positivity
  push_cast at h1 hBlt
  nlinarith

/-- Without a cycle, the cell is absorbable ($\Rightarrow$ in the dichotomy; by `dichoA` a single run-bounded cell, with no transitions). -/
theorem absorbable_of_acyclic {Λ : Finset ℕ} (hΛ : ∀ lam ∈ Λ, lam % 2 = 1) {D : ℕ} (hD : 8 ≤ D)
    {b : ℝ} (hb : 0 < b) (h : ¬ HasCycle D Λ) : Absorbable D (RLam Λ b) := by
  obtain ⟨k0, hk0⟩ := dichoA Λ hΛ D hD b hb h
  refine ⟨Empty, Unit, inferInstance, inferInstance, (fun e => e.elim), (fun e => e.elim),
    fun _ => RLam Λ b, fun _ => max 1 Λ.card, fun _ => k0, fun _ => 0, ∅, ?_, ?_, ?_, ?_⟩
  · intro i
    exact i.elim
  · intro _
    exact hk0
  · refine ⟨?_, ?_⟩
    · simp
    · intro x t y _ _
      rw [transCount_subsingleton]
      simp
  · intro y x hP _
    exact Or.inr (Or.inl ⟨(), hP⟩)

/-- **Corollary `F28b.noAbsorb`**. -/
theorem noAbsorb : noAbsorb_stmt := by
  intro lam hlam Λ hΛ h1 h3 D hD b hb
  exact not_absorbable_of_cycle hΛ hD hb (hasCycle_pair hlam h1 h3 hD)

theorem noAbsorb13 : noAbsorb13_stmt := by
  intro D hD b hb
  have hΛ : ∀ l ∈ ({1, 3} : Finset ℕ), l % 2 = 1 := by decide
  have h := noAbsorb 1 rfl {1, 3} hΛ (by decide) (by decide) D hD b hb
  have heq : (fun y x => Rab 1 b y x ∨ Rab 3 b y x) = RLam {1, 3} b := by
    funext y x
    simp [RLam]
  rw [heq]
  exact h

/-- **The dichotomy of the remark**. -/
theorem dichoIff : dichoIff_stmt := by
  intro Λ hΛ D hD b hb
  constructor
  · intro hA hC
    exact not_absorbable_of_cycle hΛ hD hb hC hA
  · intro h
    exact absorbable_of_acyclic hΛ hD hb h

end Collatz.Buchi.R3.F28b
