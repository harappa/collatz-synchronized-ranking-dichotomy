/-
Implementation of the module `U_DM` (no provisional proofs (markers of gaps in the proofs)).

* `dm_le_maxlen` ((D) of the written proof), `ml_mono_lt` (the step for the corollary `Z02L_stmt`), and `count_le_of_dmle` (the step for the corollary `Z01I1_stmt`)
  are proved here.
* `monLam_of_desc` ((MON) of the written proof): connect $T^{i+1}(n) \prec T^i(n)$ ($T^i(n) > X_0$) by transitivity to get
  $T^J(n) \prec n$ (`desc_iter`); by (C), $F(T^Jn) \le_{\mathrm{mul}} F(n)$; and by (D), compare the maximal lengths.
  That $\lambda$ equals the maximal length in $F$ (`lam_eq_sup`) and that run lengths are at least 1 (`runs_len_pos`)
  are not available within the imports of this file (only `Defs`), so they are shown here as auxiliary lemmas in the namespace `…Z01.UDM`
  (the same content as the lemmas of the same names in the module `U_Runs`).
-/
import CollatzProof.Buchi.R3.Z01.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UDM

variable {Γ : Type v} [DecidableEq Γ]

/-- The lengths of the values produced by `runsAux` are at least 1 (if the length of the current run is at least 1). -/
theorem runsAux_len_pos : ∀ (w : List (Option Γ)) (cur : Option (Γ × ℕ)),
    (∀ g l, cur = some (g, l) → 1 ≤ l) → ∀ x ∈ runsAux cur w, 1 ≤ x.len
  | [], none, _, x, hx => by simp [runsAux] at hx
  | [], some (g, l), hc, x, hx => by
    simp only [runsAux, List.mem_singleton] at hx
    subst hx
    exact hc g l rfl
  | none :: w, none, _, x, hx => by
    simp only [runsAux] at hx
    exact runsAux_len_pos w none (by simp) x hx
  | some g :: w, none, _, x, hx => by
    simp only [runsAux] at hx
    exact runsAux_len_pos w (some (g, 1)) (by
      intro g' l' h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega) x hx
  | none :: w, some (g, l), hc, x, hx => by
    simp only [runsAux, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hc g l rfl
    · exact runsAux_len_pos w none (by simp) x hx
  | some g' :: w, some (g, l), hc, x, hx => by
    simp only [runsAux] at hx
    split_ifs at hx with hg
    · exact runsAux_len_pos w (some (g, l + 1)) (by
        intro g'' l'' h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega) x hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hc g l rfl
      · exact runsAux_len_pos w (some (g', 1)) (by
          intro g'' l'' h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega) x hx

theorem runs_len_pos (w : List (Option Γ)) : ∀ x ∈ runs w, 1 ≤ x.len :=
  runsAux_len_pos w none (by simp)

/-- `foldr max 0` of a list of natural numbers and `sup` of the multiset. -/
theorem foldr_max_eq_sup (l : List ℕ) : l.foldr max 0 = (l : Multiset ℕ).sup := by
  rw [Multiset.sup_coe]
  rfl

theorem lam_eq_sup {Q : Type u} (M : LTrans Q Γ) (msb : Bool) (n : ℕ) :
    lam M msb n = ((F M msb n).map RunVal.len).sup := by
  unfold lam F
  rw [Multiset.map_coe, foldr_max_eq_sup]

/-- $T^J(n) \prec n$ from descent at every step and transitivity. -/
theorem desc_iter {R : ℕ → ℕ → Prop} (hR : Trans' R) {X0 : ℕ} (hD : DescEvery R X0) (n : ℕ) :
    ∀ J, 1 ≤ J → (∀ i, i < J → X0 < T^[i] n) → R (T^[J] n) n := by
  intro J
  induction J with
  | zero => intro h; omega
  | succ J ih =>
    intro _ hi
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simpa using hD n (by simpa using hi 0 (by omega))
    · have h1 : R (T^[J] n) n := ih hJ (fun i hi' => hi i (by omega))
      have h2 : R (T (T^[J] n)) (T^[J] n) := hD _ (hi J (by omega))
      rw [Function.iterate_succ_apply']
      exact hR _ _ _ h2 h1

end UDM

section DM
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- (D) of the written proof. -/
theorem dm_le_maxlen [Preorder (RunVal Γ)] (hL : LenFirst Γ) {N M : Multiset (RunVal Γ)}
    (hM : ∀ x ∈ M, 1 ≤ x.len) (h : DMle N M) :
    (N.map RunVal.len).sup ≤ (M.map RunVal.len).sup := by
  rcases h with ⟨X, Y, Z, -, rfl, rfl, hYZ⟩ | rfl
  · rw [Multiset.sup_le]
    intro b hb
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hb
    rcases Multiset.mem_add.mp hy with hX | hY
    · exact Multiset.le_sup (Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inl hX)))
    · obtain ⟨z, hz, hlt⟩ := hYZ y hY
      have hzM : z ∈ X + Z := Multiset.mem_add.mpr (Or.inr hz)
      have hle : y.len ≤ z.len := by
        by_contra hc
        have := hL z y (hM z hzM) (by omega)
        exact lt_asymm hlt this
      exact hle.trans (Multiset.le_sup (Multiset.mem_map_of_mem _ hzM))
  · exact le_rfl

/-- (MON) of the written proof. -/
theorem monLam_of_desc [Preorder (RunVal Γ)] (M : LTrans Q Γ) (msb : Bool) (hL : LenFirst Γ)
    {R : ℕ → ℕ → Prop} (hR : Trans' R) (hC : CondC M msb R) {X0 : ℕ} (hD : DescEvery R X0) :
    MonLam M msb X0 := by
  intro n J _ hJ hi
  have hRJ := UDM.desc_iter hR hD n J hJ hi
  have hdm := hC _ _ hRJ
  rw [UDM.lam_eq_sup, UDM.lam_eq_sup]
  exact dm_le_maxlen hL (fun x hx => UDM.runs_len_pos _ x hx) hdm

/-- The step for the corollary `Z02L_stmt`: under `<` of level `j`, the maximal leaf length does not increase (the leaves of `Y` are positive). -/
theorem ml_mono_lt (P : Preorder (RunVal Γ)) (hL : @LenFirst Γ P) :
    ∀ (j : ℕ) (X Y : NType Γ j), LeafPos Γ j Y → (nestPre Γ P j).lt X Y → ml Γ j X ≤ ml Γ j Y := by
  intro j
  induction j with
  | zero =>
    intro X Y hY hlt
    change 1 ≤ RunVal.len Y at hY
    change @LT.lt _ P.toLT X Y at hlt
    change RunVal.len X ≤ RunVal.len Y
    by_contra hc
    have h2 := hL Y X hY (by omega)
    exact @lt_asymm _ P _ _ hlt h2
  | succ j ih =>
    let _ : Preorder (NType Γ j) := nestPre Γ P j
    show ∀ (X Y : Multiset (NType Γ j)), (∀ a ∈ Y, LeafPos Γ j a) →
      Multiset.IsDershowitzMannaLT X Y → (X.map (ml Γ j)).sup ≤ (Y.map (ml Γ j)).sup
    intro X Y hY hlt
    obtain ⟨A, B, C, -, hX, hY', hBC⟩ := hlt
    rw [Multiset.sup_le]
    intro b hb
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hb
    rw [hX] at hy
    rcases Multiset.mem_add.mp hy with hA | hB
    · exact Multiset.le_sup
        (Multiset.mem_map_of_mem _ (by rw [hY']; exact Multiset.mem_add.mpr (Or.inl hA)))
    · obtain ⟨z, hz, hyz⟩ := hBC y hB
      have hzY : z ∈ Y := by rw [hY']; exact Multiset.mem_add.mpr (Or.inr hz)
      exact (ih y z (hY z hzY) hyz).trans (Multiset.le_sup (Multiset.mem_map_of_mem _ hzY))

/-- The step for the corollary `Z01I1_stmt`: the multiplicity of a maximal value does not increase under `≤` of `U_DM` (only maximality among the elements of `M` is used). -/
theorem count_le_of_dmle [Preorder (RunVal Γ)] {N M : Multiset (RunVal Γ)} {v1 : RunVal Γ}
    (hmax : ∀ v ∈ M, ¬ v1 < v) (h : DMle N M) : N.count v1 ≤ M.count v1 := by
  rcases h with ⟨X, Y, Z, -, rfl, rfl, hYZ⟩ | rfl
  · rw [Multiset.count_add, Multiset.count_add]
    by_contra hc
    have hY : v1 ∈ Y := by
      apply Multiset.count_pos.mp; omega
    obtain ⟨z, hz, hlt⟩ := hYZ v1 hY
    exact hmax z (Multiset.mem_add.mpr (Or.inr hz)) hlt
  · exact le_rfl

end DM

end Collatz.Buchi.R3.Z01
