/-
Implementation of the module `U_MQ` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.LexMax.U_B4a
import CollatzProof.Buchi.R3.LexMax.U_B4b

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_MQ -/

/-- **Quotient machine** (general): if a map of states `f` is compatible with the transitions and with acceptance, there is a machine on the target type of `f` recognizing the same relation by values. -/
theorem dfa_congr_val {σ κ : Type} (M : DFA (ℕ × ℕ) σ) (R : ℕ → ℕ → Prop) (hM : ValRecognizedBy R M)
    (f : σ → κ) (hstep : ∀ s s' p, f s = f s' → f (M.step s p) = f (M.step s' p))
    (hacc : ∀ s s', f s = f s' → (s ∈ M.accept ↔ s' ∈ M.accept)) :
    ∃ M' : DFA (ℕ × ℕ) κ, ValRecognizedBy R M' := by
  classical
  let g : κ → σ := fun k => if h : ∃ s, f s = k then h.choose else M.start
  have hg : ∀ s, f (g (f s)) = f s := by
    intro s
    have h : ∃ s', f s' = f s := ⟨s, rfl⟩
    simp only [g, h, ↓reduceDIte]
    exact h.choose_spec
  let M' : DFA (ℕ × ℕ) κ :=
    { step := fun k p => f (M.step (g k) p)
      start := f M.start
      accept := {k | ∃ s, f s = k ∧ s ∈ M.accept} }
  have hrun : ∀ (w : List (ℕ × ℕ)) (s : σ), M'.evalFrom (f s) w = f (M.evalFrom s w) := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons p w ih =>
      intro s
      rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
      have : M'.step (f s) p = f (M.step s p) := hstep _ _ p (hg s)
      rw [this, ih]
  refine ⟨M', fun w hw => ?_⟩
  rw [← hM w hw, DFA.mem_accepts, DFA.mem_accepts]
  show M'.evalFrom (f M.start) w ∈ M'.accept ↔ _
  rw [hrun]
  constructor
  · rintro ⟨s, hs, hacc'⟩
    exact (hacc _ _ hs).1 hacc'
  · intro h
    exact ⟨_, rfl, h⟩

/-- Comparison after the window (the initial value $t = 0$ of stage 2 in the written proof). -/
theorem srRel_lift (m : ℕ) (δ : ℝ) (D r s y x : ℕ) (hr : r < 2 ^ m) (hs : s < 2 ^ m) :
    srRel m δ D (r + 2 ^ m * y) (s + 2 ^ m * x) ↔
      (alphaSR m δ D r : ℤ) * (y : ℤ) - (alphaSR m δ D s : ℤ) * (x : ℤ) < 0 := by
  have h2 : 0 < 2 ^ m := by positivity
  have e1 : (r + 2 ^ m * y) % 2 ^ m = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have e2 : (r + 2 ^ m * y) / 2 ^ m = y := by
    rw [Nat.add_mul_div_left _ _ h2, Nat.div_eq_of_lt hr, zero_add]
  have e3 : (s + 2 ^ m * x) % 2 ^ m = s := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  have e4 : (s + 2 ^ m * x) / 2 ^ m = x := by
    rw [Nat.add_mul_div_left _ _ h2, Nat.div_eq_of_lt hs, zero_add]
  unfold srRel PhiSR
  rw [e1, e2, e3, e4]
  constructor
  · intro h
    have : ((alphaSR m δ D r * y : ℕ) : ℤ) < ((alphaSR m δ D s * x : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at this
    linarith
  · intro h
    have : ((alphaSR m δ D r * y : ℕ) : ℤ) < ((alphaSR m δ D s * x : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this

theorem alphaSR_le_srH (m : ℕ) (δ : ℝ) (D r : ℕ) (hr : r < 2 ^ m) : alphaSR m δ D r ≤ srH m δ D :=
  Finset.le_sup (f := alphaSR m δ D) (Finset.mem_range.2 hr)

/-- `srFull` recognizes SR by values. -/
theorem srFull_val (m : ℕ) (δ : ℝ) (D : ℕ) (hm : 1 ≤ m) : ValRecognizedBy (srRel m δ D) (srFull m δ D hm) := by
  intro w hw
  rw [DFA.mem_accepts]
  by_cases hlen : w.length < m
  · obtain ⟨i, a, b, he, hi, ha, hb⟩ := UB4b.eval_stage1 m (srH m δ D) hm (SRIdx m δ D) (srIdx m δ D)
      (fun p => (p.1 : ℕ)) (fun p => (p.2 : ℕ)) (fun _ _ => 0) (srRel m δ D) w hw hlen
    show (srFull m δ D hm).evalFrom (srFull m δ D hm).start w ∈ (srFull m δ D hm).accept ↔ _
    unfold srFull
    rw [he]
    show srRel m δ D a b ↔ _
    rw [ha, hb]
  · rw [not_lt] at hlen
    obtain ⟨u, v, rfl, hul⟩ : ∃ u v : List (ℕ × ℕ), w = u ++ v ∧ u.length = m :=
      ⟨w.take m, w.drop m, (List.take_append_drop m w).symm, by simp [hlen]⟩
    have hu : BitWord u := fun q hq => hw q (List.mem_append_left _ hq)
    have hv : BitWord v := fun q hq => hw q (List.mem_append_right _ hq)
    have hr := UB4b.val1_lt u hu
    have hs := UB4b.val2_lt u hu
    rw [hul] at hr hs
    show (srFull m δ D hm).evalFrom (srFull m δ D hm).start (u ++ v) ∈ (srFull m δ D hm).accept ↔ _
    unfold srFull
    rw [DFA.evalFrom_of_append, UB4b.eval_stage_m _ _ hm _ _ _ _ _ _ u hu hul, UB4b.eval_stage2]
    have hmod1 : val1 u % 2 ^ m = val1 u := Nat.mod_eq_of_lt hr
    have hmod2 : val2 u % 2 ^ m = val2 u := Nat.mod_eq_of_lt hs
    have hA : alphaSR m δ D (val1 u % 2 ^ m) ≤ srH m δ D + 1 :=
      (alphaSR_le_srH m δ D _ (Nat.mod_lt _ (by positivity))).trans (Nat.le_succ _)
    have hB : alphaSR m δ D (val2 u % 2 ^ m) ≤ srH m δ D :=
      alphaSR_le_srH m δ D _ (Nat.mod_lt _ (by positivity))
    show (carryDFA (alphaSR m δ D (val1 u % 2 ^ m)) (alphaSR m δ D (val2 u % 2 ^ m)) (srH m δ D)).evalFrom
        (UB4b.clampI (srH m δ D) 0) v ∈
      (carryDFA (alphaSR m δ D (val1 u % 2 ^ m)) (alphaSR m δ D (val2 u % 2 ^ m)) (srH m δ D)).accept ↔ _
    rw [carry_run _ _ _ hA hB _ v hv, UB4b.clampI_val _ _ (by omega) (by omega),
      UB4b.val1_append, UB4b.val2_append, hul, hmod1, hmod2]
    exact (srRel_lift m δ D _ _ _ _ hr hs).symm

end Collatz.Buchi.R3.SRUp
