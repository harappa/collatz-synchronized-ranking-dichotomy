/-
Proofs of the statements of `PB/Statements.lean`.

Proof of (i): a good $x$ is fast, so there is a least $i$ with $T^i x = 1$ (`rank x`). If $B \ge 1$,
1 is not good ($B < 1$ is false), so a good $x$ has $x \ne 1$, hence `rank x ≥ 1` and
`rank (T x) < rank x`. The transition relation is contained in the pullback of `<` by `rank`, and is well-founded.
(ii) follows from the fact that the two ends of an eligible path of length $t \ge 1$ (`Eligible B 1 x t`) are in the transitive closure of the transitions
(`eligible_transGen`), and from the corollary `H7.cor3k_all` (every base, the forms with the union and with each relation, $K = 1$).
-/
import CollatzProof.Buchi.R3.PB.Statements
import CollatzProof.Buchi.R3.H7.Main

set_option autoImplicit false

namespace Collatz.Buchi.R3.PB

open Collatz.Buchi Collatz.Buchi.R3.F12

universe u

open Classical in
/-- The least $i$ with $T^i x = 1$ (0 if there is none). -/
noncomputable def rank (x : ℕ) : ℕ := if h : ∃ i, T^[i] x = 1 then Nat.find h else 0

theorem rank_lt {B : ℕ} (hB : 1 ≤ B) {y x : ℕ} (h : stepPB B y x) : rank y < rank x := by
  classical
  rcases h with ⟨⟨⟨_, i, -, hi⟩, hBx⟩, ⟨⟨_, j, -, hj⟩, -⟩, rfl⟩
  have hx : ∃ i, T^[i] x = 1 := ⟨i, hi⟩
  have hy : ∃ j, T^[j] (T x) = 1 := ⟨j, hj⟩
  unfold rank
  rw [dif_pos hx, dif_pos hy]
  have h0 : Nat.find hx ≠ 0 := by
    intro h
    have hs := Nat.find_spec hx
    rw [h] at hs
    simp only [Function.iterate_zero, id_eq] at hs
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hTn : T^[n] (T x) = 1 := by
    have hs := Nat.find_spec hx
    rw [hn, Function.iterate_succ_apply] at hs
    exact hs
  have hle : Nat.find hy ≤ n := Nat.find_min' hy hTn
  omega

/-- **(i) $P_B$ halts** ($B \ge 1$). -/
theorem halts : halts_stmt := fun B hB =>
  Subrelation.wf (fun h => rank_lt hB h) (InvImage.wf rank wellFounded_lt)

/-- Contrast: for $B = 0$ it does not halt (`1 → 2 → 1`; both 1 and 2 are good). The hypothesis $B \ge 1$ cannot be removed. -/
theorem not_halts_zero : ¬ WellFounded (stepPB 0) := by
  have g1 : Good 0 1 := ⟨⟨le_rfl, 0, Nat.zero_le _, rfl⟩, by norm_num⟩
  have g2 : Good 0 2 := ⟨⟨by norm_num, 1, by unfold ell; omega, by decide⟩, by norm_num⟩
  have h21 : stepPB 0 2 1 := ⟨g1, g2, by decide⟩
  have h12 : stepPB 0 1 2 := ⟨g2, g1, by decide⟩
  intro hwf
  have key : ∀ a, Acc (stepPB 0) a → a ≠ 1 ∧ a ≠ 2 := by
    intro a ha
    induction ha with
    | intro x _ ih =>
      constructor
      · rintro rfl
        exact (ih 2 h21).2 rfl
      · rintro rfl
        exact (ih 1 h12).1 rfl
  exact (key 1 (hwf.apply 1)).1 rfl

/-- Non-vacuity: $P_1$ has a transition (`4 → 2`). -/
theorem stepPB_one_four : stepPB 1 2 4 := by
  refine ⟨⟨⟨by norm_num, 2, ?_, by decide⟩, by norm_num⟩, ⟨⟨by norm_num, 1, ?_, by decide⟩, by norm_num⟩,
    by decide⟩
  · unfold ell; omega
  · unfold ell; omega

/-- The two ends of an eligible path of length $t \ge 1$ are in the transitive closure of the transitions of $P_B$. -/
theorem eligible_transGen {B : ℕ} : ∀ {t x : ℕ}, Eligible B 1 x t →
    Relation.TransGen (stepPB B) (T^[t] x) x := by
  intro t
  induction t with
  | zero => intro x h; exact absurd h.1 (by norm_num)
  | succ t ih =>
    intro x h
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact Relation.TransGen.single ⟨h.2 0 (Nat.zero_le _), h.2 1 le_rfl, rfl⟩
    · have h' : Eligible B 1 (T x) t := by
        refine ⟨ht, fun i hi => ?_⟩
        have := h.2 (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this
      have step : stepPB B (T x) x := ⟨h.2 0 (Nat.zero_le _), by
        have := h.2 1 (by omega); simpa using this, rfl⟩
      have := (ih h').tail step
      rwa [Function.iterate_succ_apply]

/-- **(ii) The form in which the union is automatic** (every base, $K = 1$ of the union form of `H7.cor3k_all`). -/
theorem noAutoTI : noAutoTI_stmt.{u} := by
  intro τ _ k hk B m W hW N hN hTI
  exact (H7.cor3k_all.{u}).2.1 (k := k) hk B 1 le_rfl m W hW hN
    (fun x t h => hTI _ _ (eligible_transGen h))

/-- **(ii) The form in which each $W_l$ is automatic** ($K = 1$ of the form of `H7.cor3k_all` for each relation). -/
theorem noAutoTI_each : noAutoTI_each_stmt.{u} := by
  intro k hk B m W hW τ _ N hN hTI
  exact (H7.cor3k_all.{u}).2.2.1 (k := k) hk B 1 le_rfl m W hW N hN
    (fun x t h => hTI _ _ (eligible_transGen h))

/-- **The combined form**: $\rho = $ `stepPB 1`. -/
theorem exists_halting_noAutoTI : exists_halting_noAutoTI_stmt.{u} :=
  ⟨stepPB 1, halts 1 le_rfl, fun {k} hk {τ} _ m W hW N hN => noAutoTI.{u} (τ := τ) hk 1 m W hW hN⟩

end Collatz.Buchi.R3.PB
