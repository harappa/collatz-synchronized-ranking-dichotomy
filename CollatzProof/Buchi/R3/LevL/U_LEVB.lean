/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_LEVB`.
Written proof: the proof of proposition `LevL.lev_stmt` (b).

`levB`: assume $\mathrm{rk}(u) \ge \omega^{M_0+1}$ ($M_0 := \lvert S_{\mathcal D}\rvert N^2$). For each $i = 0, \ldots, M_0$,
take $u_i$ with $\mathrm{rk}(u_i) = \omega^{i+1}$ by R1 (`rk_mem_range`), and by `levA_classes` ($j = i + 1$, set of classes
$C_i$) take $v_i$ with $\lvert v_i\rvert = \lvert u_i\rvert$ and $c_i := c(u_i, v_i) \in C_i$. For $i < i'$,
$c_i \notin C_{i'}$ (otherwise `levA_classes` gives $\omega^{i'+1} \le \mathrm{rk}(u_i) = \omega^{i+1}$), so $c_i \ne c_{i'}$.
Then $i \mapsto c_i$ is an injection from $M_0 + 1$ elements into $\lvert S_{\mathcal D} \times Q \times Q\rvert = M_0$ elements, a contradiction. Instead
of the written proof's "by `U_LEV0`, the class determines the height of the piece", only the equivalence of `levA_classes` is used (heights of pieces do not appear).
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_LEVA

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace ULEVB

/-- $\omega^{a} < \omega^{b}$ (natural numbers $a < b$). -/
theorem omega_pow_lt {a b : ℕ} (h : a < b) :
    Ordinal.omega0 ^ (a : Ordinal.{0}) < Ordinal.omega0 ^ (b : Ordinal.{0}) :=
  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (by exact_mod_cast h)

/-- $\omega^{a} \le \omega^{b}$ (natural numbers $a \le b$). -/
theorem omega_pow_le {a b : ℕ} (h : a ≤ b) :
    Ordinal.omega0 ^ (a : Ordinal.{0}) ≤ Ordinal.omega0 ^ (b : Ordinal.{0}) :=
  Ordinal.opow_le_opow_right Ordinal.omega0_pos (by exact_mod_cast h)

end ULEVB

/-- Proposition `LevL.lev_stmt` (b). -/
theorem levB {X Γ SD Q : Type} [Fintype X] [Fintype SD] [Fintype Q] (f : Option X × Option X → Γ)
    (𝒟 : DFA X SD) (𝒜 : DFA Γ Q) (R : List X → List X → Prop) (hA : AutoStruct f 𝒟 𝒜 R)
    (hwf : WellFounded (RD 𝒟.accepts R)) (u : {u // u ∈ 𝒟.accepts}) :
    rk (RD 𝒟.accepts R) hwf u <
      Ordinal.omega0 ^ ((Fintype.card SD * Fintype.card Q ^ 2 + 1 : ℕ) : Ordinal.{0}) := by
  set M₀ := Fintype.card SD * Fintype.card Q ^ 2 with hM₀
  -- The set of classes $C_i$ ($j = i + 1$).
  have hcls := fun i : ℕ => levA_classes f 𝒟 𝒜 R hA hwf (i + 1) (Nat.le_add_left 1 i)
  choose C hC using hcls
  by_contra hcon
  have hge : Ordinal.omega0 ^ ((M₀ + 1 : ℕ) : Ordinal.{0}) ≤ rk (RD 𝒟.accepts R) hwf u := not_lt.mp hcon
  -- For each $i \le M_0$, an element of rank exactly $\omega^{i+1}$ and its class.
  have hpt : ∀ i : Fin (M₀ + 1), ∃ c : SD × Q × Q, c ∈ C i ∧
      ∃ y : {u // u ∈ 𝒟.accepts}, rk (RD 𝒟.accepts R) hwf y = Ordinal.omega0 ^ ((i.1 + 1 : ℕ) : Ordinal.{0}) ∧
        ∃ v : List X, v.length = y.1.length ∧ pieceCls f 𝒟 𝒜 y.1 v = c := by
    intro i
    obtain ⟨y, hy⟩ := rk_mem_range (RD 𝒟.accepts R) hwf u
      (Ordinal.omega0 ^ ((i.1 + 1 : ℕ) : Ordinal.{0}))
      (le_trans (ULEVB.omega_pow_le (by omega)) hge)
    obtain ⟨v, hv, hvC⟩ := (hC i y.1 y.2).mp (le_of_eq hy.symm)
    exact ⟨pieceCls f 𝒟 𝒜 y.1 v, hvC, y, hy, v, hv, rfl⟩
  choose c hcC y hy v hv hvc using hpt
  -- For $i < i'$, $c_i \notin C_{i'}$.
  have hnot : ∀ i i' : Fin (M₀ + 1), i < i' → c i ∉ C i' := by
    intro i i' hii' hmem
    have hle : Ordinal.omega0 ^ ((i'.1 + 1 : ℕ) : Ordinal.{0}) ≤ rk (RD 𝒟.accepts R) hwf (y i) :=
      (hC i' (y i).1 (y i).2).mpr ⟨v i, hv i, (hvc i).symm ▸ hmem⟩
    rw [hy i] at hle
    have hlt := ULEVB.omega_pow_lt (show i.1 + 1 < i'.1 + 1 by have := Fin.lt_def.mp hii'; omega)
    exact absurd hle (not_le.mpr hlt)
  have hinj : Function.Injective c := by
    intro i i' hii'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hnot i i' hlt (hii' ▸ hcC i')
    · exact hnot i' i hlt (hii'.symm ▸ hcC i)
  have hcard := Fintype.card_le_of_injective c hinj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  have : Fintype.card SD * (Fintype.card Q * Fintype.card Q) = M₀ := by rw [hM₀, sq]
  omega

end Collatz.Buchi.R3.LevL
