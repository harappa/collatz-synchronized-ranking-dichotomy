/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: the module `U_LEVC`, the proof of proposition `LevL.lev_stmt` (`lev_stmt`).
Written proof: the proofs of (a), (b) and (c) of proposition `LevL.lev_stmt`.

* (a)(b) are the assembly of the upstream modules `U_LEVA` (`levA_classes`, `nfa_pieceCls`) and `U_LEVB` (`levB`).
* (c) arranges the induction in the written proof in the following form. $G_\beta := \{u \in D : \mathrm{rk}(u) \ge \beta\}$.
  1. One step (`ULEVC.step_regular`): if $G_\gamma$ is regular, then $G_{\gamma + \omega^j}$ is regular for every $j \in \mathbb N$.
     For $j \ge 1$, apply (a) to the substructure $(G_\gamma, \prec)$ (the DFA of $G_\gamma$, the same $\mathcal A$, the same padding `f`), then
     the lemma of module `U_SHIFT` (`rk_shift`) gives $\mathrm{rk}(u) = \gamma + \mathrm{rk}_{G_\gamma}(u)$ and left cancellation. For $j = 0$,
     $\mathrm{rk}(u) \ge \gamma + 1 \iff$ there is an element of $\mathrm{rk} \ge \gamma$ below $u$, and the lemma of module `U_PROJ` (`proj_regular`).
  2. Induction on $c$ for $G_{\gamma + \omega^n c}$, and induction on $n$ for $G_{\gamma + \alpha}$ with $\alpha < \omega^n$
     ($\alpha = \omega^{n-1}(\alpha / \omega^{n-1}) + \alpha \bmod \omega^{n-1}$, the quotient is a natural number). This replaces the written proof's induction on the
     number of terms of the Cantor normal form.
  3. For $\beta < \omega^{M_0+1}$, apply 2 with $\gamma = 0$; for $\beta \ge \omega^{M_0+1}$, (b) gives $G_\beta = \emptyset$.
Use of the hypotheses: transitivity and well-foundedness are used upstream (`U_LEVA`, `U_LEVB`, `U_PROJ`). This module itself uses only well-foundedness (to define the rank).
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_LEVA
import CollatzProof.Buchi.R3.LevL.U_LEVB
import CollatzProof.Buchi.R3.LevL.U_SHIFT
import CollatzProof.Buchi.R3.LevL.U_PROJ

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace ULEVC

/-- $G_\beta := \{u \in D : \mathrm{rk}(u) \ge \beta\}$ (as in the written proof). -/
def Gset {X SD : Type} (𝒟 : DFA X SD) (R : List X → List X → Prop) (hwf : WellFounded (RD 𝒟.accepts R))
    (β : Ordinal.{0}) : Language X :=
  {u | ∃ hu : u ∈ 𝒟.accepts, β ≤ rk (RD 𝒟.accepts R) hwf ⟨u, hu⟩}

/-- The language of an NFA with finitely many states is regular (subset construction). -/
theorem nfa_regular {X S : Type} [Fintype S] (𝒩 : NFA X S) : 𝒩.accepts.IsRegular := by
  classical
  exact ⟨Set S, inferInstance, 𝒩.toDFA, NFA.toDFA_correct⟩

/-- A language with no elements is regular. -/
theorem regular_of_forall_not {X : Type} (L : Language X) (h : ∀ u, u ∉ L) : L.IsRegular := by
  refine ⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, ?_⟩
  refine Set.ext fun u => ?_
  constructor
  · intro hu
    exact absurd hu (Set.notMem_empty _)
  · intro hu
    exact absurd hu (h u)

/-- Unfolding the rank. -/
theorem rk_eq_sup {Y : Type} (R : Y → Y → Prop) (hwf : WellFounded R) (y : Y) :
    rk R hwf y = ⨆ b : { b // R b y }, Order.succ (rk R hwf b.1) :=
  WellFounded.rank_eq (hwf := hwf) R y

/-- $\mathrm{rk}(y) \ge \gamma + 1 \iff$ there is $z \prec y$ with $\mathrm{rk}(z) \ge \gamma$. -/
theorem add_one_le_rk_iff {Y : Type} (R : Y → Y → Prop) (hwf : WellFounded R) (γ : Ordinal.{0}) (y : Y) :
    γ + 1 ≤ rk R hwf y ↔ ∃ z, R z y ∧ γ ≤ rk R hwf z := by
  constructor
  · intro h
    have hlt : γ < rk R hwf y := Order.add_one_le_iff.1 h
    rw [rk_eq_sup, Ordinal.lt_iSup_iff] at hlt
    obtain ⟨⟨z, hz⟩, hz'⟩ := hlt
    exact ⟨z, hz, Order.lt_succ_iff.1 hz'⟩
  · rintro ⟨z, hz, hle⟩
    exact Order.add_one_le_of_lt (lt_of_le_of_lt hle (rk_lt_of_rel R hwf hz))

/-- The words accepted by the machine `𝒟'` of the substructure are words of $D$. -/
theorem sub_mem {X SD SD' : Type} {𝒟 : DFA X SD} {R : List X → List X → Prop}
    {hwf : WellFounded (RD 𝒟.accepts R)} {γ : Ordinal.{0}} {𝒟' : DFA X SD'}
    (h𝒟' : 𝒟'.accepts = Gset 𝒟 R hwf γ) {u : List X} (hu : u ∈ 𝒟'.accepts) : u ∈ 𝒟.accepts := by
  rw [h𝒟'] at hu
  exact hu.1

/-- The words accepted by the machine `𝒟'` of the substructure have rank at least $\gamma$. -/
theorem sub_le {X SD SD' : Type} {𝒟 : DFA X SD} {R : List X → List X → Prop}
    {hwf : WellFounded (RD 𝒟.accepts R)} {γ : Ordinal.{0}} {𝒟' : DFA X SD'}
    (h𝒟' : 𝒟'.accepts = Gset 𝒟 R hwf γ) {u : List X} (hu : u ∈ 𝒟'.accepts) :
    γ ≤ rk (RD 𝒟.accepts R) hwf ⟨u, sub_mem h𝒟' hu⟩ := by
  have hu2 := hu
  rw [h𝒟'] at hu2
  obtain ⟨_, h⟩ := hu2
  exact h

/-- The substructure $(G_\gamma, \prec)$ is an automatic structure with the same $\mathcal A$ and the same padding `f` (step 3 of the proof of (c) in the written proof). -/
theorem sub_auto {X Γ SD SD' Q : Type} {f : Option X × Option X → Γ} {𝒟 : DFA X SD} {𝒜 : DFA Γ Q}
    {R : List X → List X → Prop} (hA : AutoStruct f 𝒟 𝒜 R) {hwf : WellFounded (RD 𝒟.accepts R)}
    {γ : Ordinal.{0}} {𝒟' : DFA X SD'} (h𝒟' : 𝒟'.accepts = Gset 𝒟 R hwf γ) : AutoStruct f 𝒟' 𝒜 R :=
  ⟨fun a b ha hb => hA.1 a b (sub_mem h𝒟' ha) (sub_mem h𝒟' hb),
    fun a b c ha hb hc => hA.2.1 a b c (sub_mem h𝒟' ha) (sub_mem h𝒟' hb) (sub_mem h𝒟' hc),
    fun a ha => hA.2.2 a (sub_mem h𝒟' ha)⟩

/-- The relation on the substructure is well-founded. -/
theorem sub_wf {X SD SD' : Type} {𝒟 : DFA X SD} {R : List X → List X → Prop}
    {hwf : WellFounded (RD 𝒟.accepts R)} {γ : Ordinal.{0}} {𝒟' : DFA X SD'}
    (h𝒟' : 𝒟'.accepts = Gset 𝒟 R hwf γ) : WellFounded (RD 𝒟'.accepts R) :=
  InvImage.wf (fun u : {u // u ∈ 𝒟'.accepts} => (⟨u.1, sub_mem h𝒟' u.2⟩ : {u // u ∈ 𝒟.accepts})) hwf

/-- The lemma of module `U_SHIFT` read on the substructure: if $u \in G_\gamma$, then $\mathrm{rk}(u) = \gamma + \mathrm{rk}_{(G_\gamma, \prec)}(u)$. -/
theorem rk_sub {X SD SD' : Type} {𝒟 : DFA X SD} {R : List X → List X → Prop}
    {hwf : WellFounded (RD 𝒟.accepts R)} {γ : Ordinal.{0}} {𝒟' : DFA X SD'}
    (h𝒟' : 𝒟'.accepts = Gset 𝒟 R hwf γ) (hwf' : WellFounded (RD 𝒟'.accepts R)) (u : List X)
    (hu' : u ∈ 𝒟'.accepts) :
    rk (RD 𝒟.accepts R) hwf ⟨u, sub_mem h𝒟' hu'⟩ = γ + rk (RD 𝒟'.accepts R) hwf' ⟨u, hu'⟩ := by
  rw [rk_shift (RD 𝒟.accepts R) hwf γ _ (sub_le h𝒟' hu')]
  congr 1
  let Yγ : Set {u // u ∈ 𝒟.accepts} := {z | γ ≤ rk (RD 𝒟.accepts R) hwf z}
  let e : {u // u ∈ 𝒟'.accepts} ≃ Yγ :=
    { toFun := fun v => ⟨⟨v.1, sub_mem h𝒟' v.2⟩, sub_le h𝒟' v.2⟩
      invFun := fun w => ⟨w.1.1, by rw [h𝒟']; exact ⟨w.1.2, w.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact rk_iso (RD 𝒟'.accepts R) (restr (RD 𝒟.accepts R) Yγ) hwf' (InvImage.wf Subtype.val hwf) e
    (fun _ _ => Iff.rfl) ⟨u, hu'⟩

/-- One step of the proof of (c) in the written proof: if $G_\gamma$ is regular, so is $G_{\gamma + \omega^j}$ ((a) on the substructure for $j \ge 1$, `U_PROJ` for $j = 0$). -/
theorem step_regular {X Γ SD Q : Type} [Fintype X] [Fintype SD] [Fintype Q] (f : Option X × Option X → Γ)
    (𝒟 : DFA X SD) (𝒜 : DFA Γ Q) (R : List X → List X → Prop) (hA : AutoStruct f 𝒟 𝒜 R)
    (hwf : WellFounded (RD 𝒟.accepts R)) (γ : Ordinal.{0}) (hγ : (Gset 𝒟 R hwf γ).IsRegular) (j : ℕ) :
    (Gset 𝒟 R hwf (γ + Ordinal.omega0 ^ (j : Ordinal.{0}))).IsRegular := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hset : Gset 𝒟 R hwf (γ + Ordinal.omega0 ^ ((0 : ℕ) : Ordinal.{0})) =
        {y : List X | y ∈ Gset 𝒟 R hwf γ ∧ ∃ z, z ∈ Gset 𝒟 R hwf γ ∧ R z y} := by
      simp only [Nat.cast_zero, Ordinal.opow_zero]
      refine Set.ext fun u => ?_
      constructor
      · rintro ⟨hu, hle⟩
        obtain ⟨⟨z, hz⟩, hzy, hγz⟩ := (add_one_le_rk_iff _ hwf γ ⟨u, hu⟩).1 hle
        exact ⟨⟨hu, le_trans (le_add_right le_rfl) hle⟩, z, ⟨hz, hγz⟩, hzy⟩
      · rintro ⟨⟨hu, -⟩, z, ⟨hz, hγz⟩, hzy⟩
        exact ⟨hu, (add_one_le_rk_iff _ hwf γ ⟨u, hu⟩).2 ⟨⟨z, hz⟩, hzy, hγz⟩⟩
    rw [hset]
    exact proj_regular f 𝒟 𝒜 R hA _ hγ (fun y hy => hy.1)
  · obtain ⟨SD', hSD', 𝒟', h𝒟'⟩ := hγ
    have hA' : AutoStruct f 𝒟' 𝒜 R := sub_auto hA h𝒟'
    have hwf' : WellFounded (RD 𝒟'.accepts R) := sub_wf h𝒟'
    obtain ⟨C, hC⟩ := levA_classes f 𝒟' 𝒜 R hA' hwf' j hj
    obtain ⟨S, hS, 𝒩, -, h𝒩⟩ := nfa_pieceCls f 𝒟' 𝒜 C
    have hset : Gset 𝒟 R hwf (γ + Ordinal.omega0 ^ (j : Ordinal.{0})) = 𝒟'.accepts ⊓ 𝒩.accepts := by
      refine Language.ext fun u => ?_
      rw [Language.mem_inf]
      constructor
      · rintro ⟨hu, hle⟩
        have hu' : u ∈ 𝒟'.accepts := by
          rw [h𝒟']
          exact ⟨hu, le_trans (le_add_right le_rfl) hle⟩
        refine ⟨hu', (h𝒩 u).2 ((hC u hu').1 ?_)⟩
        have he := rk_sub h𝒟' hwf' u hu'
        have hle' : γ + Ordinal.omega0 ^ (j : Ordinal.{0}) ≤ rk (RD 𝒟.accepts R) hwf ⟨u, sub_mem h𝒟' hu'⟩ :=
          hle
        rw [he] at hle'
        exact (add_le_add_iff_left γ).1 hle'
      · rintro ⟨hu', hn⟩
        refine ⟨sub_mem h𝒟' hu', ?_⟩
        rw [rk_sub h𝒟' hwf' u hu']
        exact (add_le_add_iff_left γ).2 ((hC u hu').2 ((h𝒩 u).1 hn))
    rw [hset]
    exact Language.IsRegular.inf ⟨SD', hSD', 𝒟', rfl⟩ (nfa_regular 𝒩)

/-- Induction on $c$: if $G_\gamma$ is regular, so is $G_{\gamma + \omega^n c}$. -/
theorem mul_regular {X Γ SD Q : Type} [Fintype X] [Fintype SD] [Fintype Q] (f : Option X × Option X → Γ)
    (𝒟 : DFA X SD) (𝒜 : DFA Γ Q) (R : List X → List X → Prop) (hA : AutoStruct f 𝒟 𝒜 R)
    (hwf : WellFounded (RD 𝒟.accepts R)) (γ : Ordinal.{0}) (hγ : (Gset 𝒟 R hwf γ).IsRegular) (n c : ℕ) :
    (Gset 𝒟 R hwf (γ + Ordinal.omega0 ^ (n : Ordinal.{0}) * (c : Ordinal.{0}))).IsRegular := by
  induction c with
  | zero => simpa using hγ
  | succ c ih =>
    have hsplit : γ + Ordinal.omega0 ^ (n : Ordinal.{0}) * ((c + 1 : ℕ) : Ordinal.{0}) =
        (γ + Ordinal.omega0 ^ (n : Ordinal.{0}) * (c : Ordinal.{0})) + Ordinal.omega0 ^ (n : Ordinal.{0}) := by
      rw [Nat.cast_succ, mul_add_one, add_assoc]
    rw [hsplit]
    exact step_regular f 𝒟 𝒜 R hA hwf _ ih n

/-- Induction on $n$: if $\alpha < \omega^n$ and $G_\gamma$ is regular, so is $G_{\gamma + \alpha}$. -/
theorem lt_regular {X Γ SD Q : Type} [Fintype X] [Fintype SD] [Fintype Q] (f : Option X × Option X → Γ)
    (𝒟 : DFA X SD) (𝒜 : DFA Γ Q) (R : List X → List X → Prop) (hA : AutoStruct f 𝒟 𝒜 R)
    (hwf : WellFounded (RD 𝒟.accepts R)) (n : ℕ) :
    ∀ α : Ordinal.{0}, α < Ordinal.omega0 ^ (n : Ordinal.{0}) → ∀ γ : Ordinal.{0},
      (Gset 𝒟 R hwf γ).IsRegular → (Gset 𝒟 R hwf (γ + α)).IsRegular := by
  induction n with
  | zero =>
    intro α hα γ hγ
    have h0 : α = 0 := by simpa using hα
    subst h0
    simpa using hγ
  | succ n ih =>
    intro α hα γ hγ
    have hne : Ordinal.omega0 ^ (n : Ordinal.{0}) ≠ 0 := Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero
    have hα' : α < Ordinal.omega0 ^ (n : Ordinal.{0}) * Ordinal.omega0 := by
      rwa [Nat.cast_succ, Ordinal.opow_add_one] at hα
    have hq : α / Ordinal.omega0 ^ (n : Ordinal.{0}) < Ordinal.omega0 := (Ordinal.lt_mul_iff_div_lt hne).1 hα'
    obtain ⟨c, hc⟩ := Ordinal.lt_omega0.1 hq
    have hr : α % Ordinal.omega0 ^ (n : Ordinal.{0}) < Ordinal.omega0 ^ (n : Ordinal.{0}) := Ordinal.mod_lt α hne
    have hdec : γ + α = (γ + Ordinal.omega0 ^ (n : Ordinal.{0}) * (c : Ordinal.{0})) +
        α % Ordinal.omega0 ^ (n : Ordinal.{0}) := by
      rw [add_assoc, ← hc, Ordinal.div_add_mod]
    rw [hdec]
    exact ih _ hr _ (mul_regular f 𝒟 𝒜 R hA hwf γ hγ n c)

end ULEVC

open ULEVC

/-- Proposition `LevL.lev_stmt`. -/
theorem lev_holds : lev_stmt := by
  intro X Γ SD Q _ _ _ f 𝒟 𝒜 R hA hwf
  refine ⟨fun j hj => ?_, fun u => levB f 𝒟 𝒜 R hA hwf u, fun β => ?_⟩
  · obtain ⟨C, hC⟩ := levA_classes f 𝒟 𝒜 R hA hwf j hj
    obtain ⟨S, hS, 𝒩, hcard, h𝒩⟩ := nfa_pieceCls f 𝒟 𝒜 C
    exact ⟨S, hS, 𝒩, hcard, fun u hu => (hC u hu).trans (h𝒩 u).symm⟩
  · show (Gset 𝒟 R hwf β).IsRegular
    have h0 : (Gset 𝒟 R hwf 0).IsRegular := by
      have hG0 : Gset 𝒟 R hwf 0 = 𝒟.accepts :=
        Set.ext fun u => ⟨fun ⟨hu, _⟩ => hu, fun hu => ⟨hu, zero_le⟩⟩
      rw [hG0]
      exact ⟨SD, inferInstance, 𝒟, rfl⟩
    rcases lt_or_ge β (Ordinal.omega0 ^ ((Fintype.card SD * Fintype.card Q ^ 2 + 1 : ℕ) : Ordinal.{0}))
      with hβ | hβ
    · have h := lt_regular f 𝒟 𝒜 R hA hwf _ β hβ 0 h0
      rwa [zero_add] at h
    · refine regular_of_forall_not _ fun u hu => ?_
      obtain ⟨hu, hle⟩ := hu
      exact absurd (lt_of_lt_of_le (levB f 𝒟 𝒜 R hA hwf ⟨u, hu⟩) hβ) (not_lt.2 hle)

end Collatz.Buchi.R3.LevL
