/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_RANK`.
Written proof: the facts on ranks
(six facts on ranks, chains, $\alpha + \omega$, the restatement of $\omega\cdot 3 \le \mathrm{ht}$, ranks on subsets).
The auxiliary lemmas are in the namespace `URANK`.
-/
import CollatzProof.Buchi.R3.LevL.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace URANK

theorem rk_eq' {X : Type} (R : X → X → Prop) (hwf : WellFounded R) (x : X) :
    rk R hwf x = ⨆ b : { b // R b x }, Order.succ (rk R hwf b.1) :=
  WellFounded.rank_eq (hwf := hwf) R x

/-- If $\beta < \alpha + \omega$, then $\beta \le \alpha + n$ for some $n$. -/
theorem exists_le_add_nat {α β : Ordinal.{0}} (h : β < α + Ordinal.omega0) :
    ∃ n : ℕ, β ≤ α + (n : Ordinal.{0}) := by
  rcases lt_or_ge β α with hβ | hβ
  · exact ⟨0, by simpa using hβ.le⟩
  · have hsub : α + (β - α) = β := Ordinal.add_sub_cancel_of_le hβ
    have hlt : β - α < Ordinal.omega0 := by
      rw [← hsub] at h
      exact (add_lt_add_iff_left α).1 h
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hlt
    exact ⟨n, by rw [← hn, hsub]⟩

theorem omega_mul_three : Ordinal.omega0.{0} * 3 = Ordinal.omega0 * 2 + Ordinal.omega0 := by
  have : (3 : Ordinal.{0}) = 2 + 1 := by norm_num
  rw [this, mul_add, mul_one]

end URANK

open URANK

theorem rk_lt_of_rel {X : Type} (R : X → X → Prop) (hwf : WellFounded R) {y x : X} (h : R y x) :
    rk R hwf y < rk R hwf x :=
  WellFounded.rank_lt_of_rel (hwf := hwf) h

theorem rk_chain {X : Type} (R : X → X → Prop) (hwf : WellFounded R) (f : ℕ → X) (n : ℕ)
    (h : ∀ i, i < n → R (f (i + 1)) (f i)) : rk R hwf (f n) + (n : Ordinal.{0}) ≤ rk R hwf (f 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 : rk R hwf (f (n + 1)) + 1 ≤ rk R hwf (f n) :=
      Order.add_one_le_of_lt (rk_lt_of_rel R hwf (h n (by omega)))
    calc rk R hwf (f (n + 1)) + ((n + 1 : ℕ) : Ordinal.{0})
        = (rk R hwf (f (n + 1)) + 1) + (n : Ordinal.{0}) := by
          rw [add_assoc]; congr 1; push_cast; exact Nat.cast_add_one_comm n
      _ ≤ rk R hwf (f n) + (n : Ordinal.{0}) := by gcongr
      _ ≤ rk R hwf (f 0) := h1

theorem add_omega_le_rk {X : Type} (R : X → X → Prop) (hwf : WellFounded R) (x : X) (α : Ordinal.{0})
    (h : ∀ k : ℕ, ∃ y, R y x ∧ α + (k : Ordinal.{0}) ≤ rk R hwf y) : α + Ordinal.omega0 ≤ rk R hwf x := by
  refine le_of_forall_lt fun β hβ => ?_
  obtain ⟨n, hn⟩ := exists_le_add_nat hβ
  obtain ⟨y, hy, hk⟩ := h n
  exact lt_of_le_of_lt (hn.trans hk) (rk_lt_of_rel R hwf hy)

theorem rk_lt_ht {X : Type} (R : X → X → Prop) (hwf : WellFounded R) (x : X) : rk R hwf x < ht R hwf :=
  lt_of_lt_of_le (Order.lt_succ _) (Ordinal.le_iSup (fun x => Order.succ (rk R hwf x)) x)

theorem omega_mul_three_le_ht_iff {X : Type} (R : X → X → Prop) (hwf : WellFounded R) :
    Ordinal.omega0 * 3 ≤ ht R hwf ↔ ∀ n : ℕ, ∃ x, Ordinal.omega0 * 2 + (n : Ordinal.{0}) ≤ rk R hwf x := by
  rw [omega_mul_three]
  constructor
  · intro hle n
    have hlt : Ordinal.omega0 * 2 + (n : Ordinal.{0}) < ht R hwf :=
      lt_of_lt_of_le ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 n)) hle
    obtain ⟨x, hx⟩ := (Ordinal.lt_iSup_iff).1 hlt
    exact ⟨x, Order.lt_succ_iff.1 hx⟩
  · intro h
    refine le_of_forall_lt fun β hβ => ?_
    obtain ⟨n, hn⟩ := exists_le_add_nat hβ
    obtain ⟨x, hx⟩ := h n
    exact lt_of_le_of_lt (hn.trans hx) (rk_lt_ht R hwf x)

theorem rk_le_of_strictMono {X : Type} (R : X → X → Prop) (hwf : WellFounded R) (ρ : X → Ordinal.{0})
    (hρ : ∀ y x, R y x → ρ y < ρ x) (x : X) : rk R hwf x ≤ ρ x := by
  induction x using hwf.induction with
  | _ x ih =>
    rw [rk_eq' R hwf x]
    exact Ordinal.iSup_le fun b => Order.succ_le_of_lt (lt_of_le_of_lt (ih b.1 b.2) (hρ _ _ b.2))

theorem wf_of_strictMono {X : Type} (R : X → X → Prop) (ρ : X → Ordinal.{0})
    (hρ : ∀ y x, R y x → ρ y < ρ x) : WellFounded R :=
  Subrelation.wf (fun {y x} h => hρ y x h) (InvImage.wf ρ wellFounded_lt)

theorem ht_le_of_rk_lt {X : Type} (R : X → X → Prop) (hwf : WellFounded R) (α : Ordinal.{0})
    (h : ∀ x, rk R hwf x < α) : ht R hwf ≤ α :=
  Ordinal.iSup_le fun x => Order.succ_le_of_lt (h x)

theorem rk_iso {X Y : Type} (R : X → X → Prop) (S : Y → Y → Prop) (hR : WellFounded R) (hS : WellFounded S)
    (e : X ≃ Y) (he : ∀ a b, R a b ↔ S (e a) (e b)) (x : X) : rk S hS (e x) = rk R hR x := by
  apply le_antisymm
  · have := rk_le_of_strictMono S hS (fun y => rk R hR (e.symm y))
      (fun y x h => rk_lt_of_rel R hR ((he _ _).2 (by simpa using h))) (e x)
    simpa using this
  · exact rk_le_of_strictMono R hR (fun x => rk S hS (e x))
      (fun y x h => rk_lt_of_rel S hS ((he y x).1 h)) x

theorem rk_mem_range {X : Type} (R : X → X → Prop) (hwf : WellFounded R) (x : X) (α : Ordinal.{0})
    (h : α ≤ rk R hwf x) : ∃ y, rk R hwf y = α :=
  WellFounded.mem_range_rank_of_le (hwf := hwf) h

theorem rkOn_le_rk {X : Type} (R : X → X → Prop) (hwf : WellFounded R) (Y : Set X) (y : Y) :
    rkOn R hwf Y y ≤ rk R hwf y.1 :=
  rk_le_of_strictMono (restr R Y) (InvImage.wf Subtype.val hwf) (fun y => rk R hwf y.1)
    (fun _ _ h => rk_lt_of_rel R hwf h) y

theorem htOn_mono {X : Type} (R : X → X → Prop) (hwf : WellFounded R) {Y Z : Set X} (h : Y ⊆ Z) :
    htOn R hwf Y ≤ htOn R hwf Z := by
  refine Ordinal.iSup_le fun y => Order.succ_le_of_lt ?_
  have h1 : rkOn R hwf Y y ≤ rkOn R hwf Z ⟨y.1, h y.2⟩ :=
    rk_le_of_strictMono (restr R Y) (InvImage.wf Subtype.val hwf)
      (fun y => rkOn R hwf Z ⟨y.1, h y.2⟩) (fun _ _ hr => rk_lt_of_rel (restr R Z) _ hr) y
  exact lt_of_le_of_lt h1 (rk_lt_ht (restr R Z) _ _)

theorem rk_eq_htOn_below {X : Type} (R : X → X → Prop) (hwf : WellFounded R)
    (htr : ∀ a b c, R a b → R b c → R a c) (x : X) : rk R hwf x = htOn R hwf {y | R y x} := by
  have key : ∀ y : X, ∀ hy : R y x, rk R hwf y ≤ rkOn R hwf {y | R y x} ⟨y, hy⟩ := by
    intro y
    induction y using hwf.induction with
    | _ y ih =>
      intro hy
      rw [rk_eq' R hwf y]
      refine Ordinal.iSup_le fun z => Order.succ_le_of_lt ?_
      exact lt_of_le_of_lt (ih z.1 z.2 (htr _ _ _ z.2 hy))
        (rk_lt_of_rel (restr R {y | R y x}) (InvImage.wf Subtype.val hwf)
          (show restr R {y | R y x} ⟨z.1, htr _ _ _ z.2 hy⟩ ⟨y, hy⟩ from z.2))
  apply le_antisymm
  · rw [rk_eq' R hwf x]
    refine Ordinal.iSup_le fun y => ?_
    exact (Order.succ_le_succ (key y.1 y.2)).trans
      (Ordinal.le_iSup (fun y : {y | R y x} => Order.succ (rkOn R hwf {y | R y x} y)) ⟨y.1, y.2⟩)
  · refine Ordinal.iSup_le fun y => ?_
    rw [rk_eq' R hwf x]
    exact (Order.succ_le_succ (rkOn_le_rk R hwf _ y)).trans
      (Ordinal.le_iSup (fun b : {b // R b x} => Order.succ (rk R hwf b.1)) ⟨y.1, y.2⟩)

end Collatz.Buchi.R3.LevL
