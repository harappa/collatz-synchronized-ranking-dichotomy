/-
Implementation of the module `U_CMI` (no markers of unproved parts).
Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.Z01.UCMI`.

Differences from the written proof (route only; the claims are the same):
* `countMon`: assuming (MON$_C$), steps 3, 4, 6 (the module `U_CM3`) give $d(\rho) \le g_S$ (for a bottom class $S$) at every rational point.
  At the point obtained by pumping the positive cycle $(x, y)$, $d > 0$, so $g > 0$ for the bottom class with the largest $g_S$, and step 7 (the module `U_CM4`) gives a contradiction.
* `count_expand`: the hypothesis $1 \le \ell_{v_1}$ is not used (the estimates of both sides hold even for $\ell_{v_1} = 0$).
  Induction on the length of the word, with the invariant relating the current run of the cutting and (the previous output, the truncated length).
* `posCycle_of_unbounded`: if there is no positive cycle, remove cycles one by one by the pigeonhole principle, giving $W \le \lvert P\rvert w_{\max}$.
* `z01i1`: the state type $Q \times \mathrm{Option}\,\Gamma \times \mathrm{Fin}(\ell_{v_1}+2)$ of `expandAut` is not finite unless $\Gamma$ is finite,
  so `Z01.countMon` is applied to the automaton `UCMI.finAut` restricted to the image of the outputs (and `none`) (with the same $W$).
  The hypotheses `Occurs M false v1` and $2 \le X_0$ are not used.
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_DM
import CollatzProof.Buchi.R3.Z01.U_CM3
import CollatzProof.Buchi.R3.Z01.U_CM4

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UCMI

/-! ### Sums along runs of automata -/

section Aut
variable {P : Type u} (A : WAut P)

lemma wsum_append : ∀ (q : P) (a b : List Bool),
    A.wsum q (a ++ b) = A.wsum q a + A.wsum (A.runFrom q a) b
  | _, [], _ => by simp [WAut.wsum, WAut.runFrom]
  | q, x :: a, b => by
    simp only [List.cons_append, WAut.wsum, WAut.runFrom]
    rw [wsum_append (A.step q x) a b]
    ring

lemma runFrom_append : ∀ (q : P) (a b : List Bool),
    A.runFrom q (a ++ b) = A.runFrom (A.runFrom q a) b
  | _, [], _ => by simp [WAut.runFrom]
  | q, x :: a, b => by
    simp only [List.cons_append, WAut.runFrom]
    exact runFrom_append (A.step q x) a b

end Aut

section FinP
variable {P : Type u} [Fintype P] (A : WAut P)

/-- The maximum weight. -/
def wmax : ℕ := Finset.univ.sup (fun x : P × Bool => A.wt x.1 x.2)

lemma wt_le (q : P) (b : Bool) : A.wt q b ≤ wmax A :=
  Finset.le_sup (f := fun x : P × Bool => A.wt x.1 x.2) (Finset.mem_univ (q, b))

lemma wsum_le : ∀ (q : P) (w : List Bool), A.wsum q w ≤ w.length * wmax A
  | _, [] => by simp [WAut.wsum]
  | q, b :: w => by
    simp only [WAut.wsum, List.length_cons]
    have h1 := wt_le A q b
    have h2 := wsum_le (A.step q b) w
    nlinarith

/-- If there is no positive cycle, the sum of weights from a reachable state is at most $\lvert P\rvert\,w_{\max}$
(remove cycles one by one by the pigeonhole principle; the removed cycles have weight 0). -/
lemma wsum_bound (hno : ¬ A.PosCycle) : ∀ (L : ℕ) (x w : List Bool), w.length ≤ L →
    A.wsum (A.runFrom A.start x) w ≤ Fintype.card P * wmax A := by
  intro L
  induction L with
  | zero =>
    intro x w hw
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [WAut.wsum]
  | succ L ih =>
    intro x w hw
    by_cases hsmall : w.length ≤ Fintype.card P
    · exact (wsum_le A _ w).trans (Nat.mul_le_mul_right _ hsmall)
    · have hbig : Fintype.card P < w.length := by omega
      obtain ⟨i, j, hij, hjP, hq⟩ : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card P ∧
          A.runFrom (A.runFrom A.start x) (w.take i) =
            A.runFrom (A.runFrom A.start x) (w.take j) := by
        obtain ⟨i, j, hne, hfe⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun i : Fin (Fintype.card P + 1) => A.runFrom (A.runFrom A.start x) (w.take i))
          (by simp)
        have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with h | h
        · exact ⟨i, j, h, Nat.lt_succ_iff.mp j.2, hfe⟩
        · exact ⟨j, i, h, Nat.lt_succ_iff.mp i.2, hfe.symm⟩
      have htj : w.take j = w.take i ++ (w.drop i).take (j - i) := by
        rw [← List.take_add]
        congr 1
        omega
      have hw3 : w = w.take i ++ (w.drop i).take (j - i) ++ w.drop j := by
        rw [← htj, List.take_append_drop]
      set q := A.runFrom A.start x with hqdef
      set qa := A.runFrom q (w.take i) with hqa
      have hcyc : A.runFrom qa ((w.drop i).take (j - i)) = qa := by
        rw [hqa, ← runFrom_append, ← htj, ← hq]
      have hbne : (w.drop i).take (j - i) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_drop, List.length_nil] at this
        omega
      have hzero : A.wsum qa ((w.drop i).take (j - i)) = 0 := by
        by_contra hne
        apply hno
        refine ⟨x ++ w.take i, (w.drop i).take (j - i), hbne, ?_, ?_⟩
        · rw [runFrom_append]; exact hcyc
        · rw [runFrom_append]; exact Nat.pos_of_ne_zero hne
      have hsplit : A.wsum q w = A.wsum q (w.take i ++ w.drop j) := by
        conv_lhs => rw [hw3]
        rw [wsum_append, wsum_append, runFrom_append, hcyc, hzero, wsum_append]
        ring
      have hlen : (w.take i ++ w.drop j).length ≤ L := by
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      rw [hsplit]
      exact ih x _ hlen

end FinP

/-! ### Weights of the expanded automaton and the number of maximal values -/

section Exp
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

/-- Invariant: the previous output `o` and the truncated length `c` match the current run `cur` of the cutting. -/
def Inv (v1 : RunVal Γ) (o : Option Γ) (c : Fin (v1.len + 2)) : Option (Γ × ℕ) → Prop
  | none => o = none ∧ c.val = 0
  | some (g, l) => o = some g ∧ 1 ≤ l ∧ c.val = min l (v1.len + 1)

omit [DecidableEq Γ] in
lemma mk_eq_iff (g : Γ) (l : ℕ) (v1 : RunVal Γ) :
    RunVal.mk g l = v1 ↔ g = Prod.fst (α := Γ) v1 ∧ l = v1.len := by
  obtain ⟨g1, l1⟩ := v1
  change ((g, l) : Γ × ℕ) = (g1, l1) ↔ g = g1 ∧ l = l1
  simp only [Prod.mk.injEq]

lemma count_cons_mk (v1 : RunVal Γ) (g : Γ) (l : ℕ) (rest : List (RunVal Γ)) :
    (RunVal.mk g l :: rest).count v1 = rest.count v1 + if RunVal.mk g l = v1 then 1 else 0 := by
  rw [List.count_cons]
  simp only [beq_iff_eq]

omit [DecidableEq Γ] in
lemma wt_emit (g : Γ) (l : ℕ) (v1 : RunVal Γ) :
    (some g = some (Prod.fst (α := Γ) v1) ∧ min l (v1.len + 1) = v1.len) ↔ RunVal.mk g l = v1 := by
  rw [mk_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Option.some_injective _ h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1], by omega⟩

lemma exp_step (M : LTrans Q Γ) (v1 : RunVal Γ) (q : Q) (o : Option Γ) (c : Fin (v1.len + 2))
    (b : Bool) : (expandAut M v1).step (q, o, c) b =
      (M.step q b, M.out q b,
        if M.out q b = none then 0 else if M.out q b = o then
          ⟨min (c.val + 1) (v1.len + 1), by omega⟩ else ⟨1, by omega⟩) := rfl

lemma exp_wt (M : LTrans Q Γ) (v1 : RunVal Γ) (q : Q) (o : Option Γ) (c : Fin (v1.len + 2))
    (b : Bool) : (expandAut M v1).wt (q, o, c) b =
      if o = some (Prod.fst (α := Γ) v1) ∧ c.val = v1.len ∧ M.out q b ≠ o then 1 else 0 := rfl

/-- Under the invariant, the sum of weights differs from the number of maximal values by at most 1 (for the last run). -/
lemma count_inv (M : LTrans Q Γ) (v1 : RunVal Γ) : ∀ (w : List Bool) (q : Q) (o : Option Γ)
    (c : Fin (v1.len + 2)) (cur : Option (Γ × ℕ)), Inv v1 o c cur →
    (expandAut M v1).wsum (q, o, c) w ≤ (runsAux cur (M.outFrom q w)).count v1 ∧
    (runsAux cur (M.outFrom q w)).count v1 ≤ (expandAut M v1).wsum (q, o, c) w + 1 := by
  intro w
  induction w with
  | nil =>
    intro q o c cur _
    rcases cur with _ | ⟨g, l⟩
    · simp [WAut.wsum, LTrans.outFrom, runsAux]
    · simp only [WAut.wsum, LTrans.outFrom, runsAux]
      rw [count_cons_mk]
      simp only [List.count_nil]
      split_ifs <;> omega
  | cons b w ih =>
    intro q o c cur hinv
    simp only [WAut.wsum, LTrans.outFrom]
    rcases cur with _ | ⟨g, l⟩
    · obtain ⟨ho, hc⟩ := hinv
      subst ho
      rcases hout : M.out q b with _ | g'
      · have hst : (expandAut M v1).step (q, none, c) b = (M.step q b, none, 0) := by
          rw [exp_step, hout]
          simp
        have hwt : (expandAut M v1).wt (q, none, c) b = 0 := by
          rw [exp_wt]
          simp
        rw [hst, hwt]
        simp only [runsAux, zero_add]
        exact ih _ _ _ none ⟨rfl, by simp⟩
      · have hst : (expandAut M v1).step (q, none, c) b = (M.step q b, some g', ⟨1, by omega⟩) := by
          rw [exp_step, hout]
          simp
        have hwt : (expandAut M v1).wt (q, none, c) b = 0 := by
          rw [exp_wt]
          simp
        rw [hst, hwt]
        simp only [runsAux, zero_add]
        exact ih _ _ _ (some (g', 1)) ⟨rfl, le_rfl, by simp⟩
    · obtain ⟨ho, hl, hc⟩ := hinv
      subst ho
      rcases hout : M.out q b with _ | g'
      · have hst : (expandAut M v1).step (q, some g, c) b = (M.step q b, none, 0) := by
          rw [exp_step, hout]
          simp
        have hwt : (expandAut M v1).wt (q, some g, c) b =
            if RunVal.mk g l = v1 then 1 else 0 := by
          rw [exp_wt, hout]
          have hiff : (some g = some (Prod.fst (α := Γ) v1) ∧ c.val = v1.len ∧
              (none : Option Γ) ≠ some g) ↔ RunVal.mk g l = v1 := by
            rw [hc, ← wt_emit g l v1]
            simp
          exact if_congr hiff rfl rfl
        rw [hst, hwt]
        simp only [runsAux]
        rw [count_cons_mk]
        have := ih (M.step q b) none 0 none ⟨rfl, by simp⟩
        split_ifs <;> omega
      · by_cases hg : g' = g
        · subst hg
          have hst : (expandAut M v1).step (q, some g', c) b =
              (M.step q b, some g', ⟨min (c.val + 1) (v1.len + 1), by omega⟩) := by
            rw [exp_step, hout]
            simp
          have hwt : (expandAut M v1).wt (q, some g', c) b = 0 := by
            rw [exp_wt, hout]
            simp
          rw [hst, hwt]
          simp only [runsAux, zero_add]
          exact ih _ _ _ (some (g', l + 1)) ⟨rfl, by omega, by simp only; omega⟩
        · have hne : (some g' : Option Γ) ≠ some g := fun h => hg (Option.some_injective _ h)
          have hst : (expandAut M v1).step (q, some g, c) b = (M.step q b, some g', ⟨1, by omega⟩) := by
            rw [exp_step, hout]
            simp [hg]
          have hwt : (expandAut M v1).wt (q, some g, c) b =
              if RunVal.mk g l = v1 then 1 else 0 := by
            rw [exp_wt, hout]
            have hiff : (some g = some (Prod.fst (α := Γ) v1) ∧ c.val = v1.len ∧
                (some g' : Option Γ) ≠ some g) ↔ RunVal.mk g l = v1 := by
              rw [hc, ← wt_emit g l v1]
              simp [hg]
            exact if_congr hiff rfl rfl
          rw [hst, hwt]
          simp only [runsAux, hg, ↓reduceIte]
          rw [count_cons_mk]
          have := ih (M.step q b) (some g') ⟨1, by omega⟩ (some (g', 1)) ⟨rfl, le_rfl, by simp⟩
          split_ifs <;> omega

/-- The form of `count_expand` without the hypothesis $1 \le \ell_{v_1}$. -/
theorem count_expand' (M : LTrans Q Γ) (v1 : RunVal Γ) (n : ℕ) :
    (expandAut M v1).W n ≤ (F M false n).count v1 ∧
      (F M false n).count v1 ≤ (expandAut M v1).W n + 1 := by
  have e : (F M false n).count v1 = (runsAux none (M.outFrom M.start (Nat.bits n))).count v1 := by
    unfold F
    rw [Multiset.coe_count]
    rfl
  rw [e]
  exact count_inv M v1 (Nat.bits n) M.start none 0 none ⟨rfl, by simp⟩

end Exp

/-! ### A finite automaton restricted to the image of the outputs -/

section FinExp
variable {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ]

/-- The image of the outputs (and `none`). -/
def outs (M : LTrans Q Γ) : Finset (Option Γ) :=
  insert none (Finset.univ.image (fun qb : Q × Bool => M.out qb.1 qb.2))

lemma out_mem (M : LTrans Q Γ) (q : Q) (b : Bool) : M.out q b ∈ outs M :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (q, b)))

/-- The projection. -/
def proj (M : LTrans Q Γ) (v1 : RunVal Γ) (p : Q × outs M × Fin (v1.len + 2)) :
    Q × Option Γ × Fin (v1.len + 2) := (p.1, p.2.1.val, p.2.2)

/-- `expandAut` restricted to the image of the outputs (its state type is finite). -/
def finAut (M : LTrans Q Γ) (v1 : RunVal Γ) : WAut (Q × outs M × Fin (v1.len + 2)) where
  start := (M.start, ⟨none, Finset.mem_insert_self _ _⟩, 0)
  step := fun p b =>
    ((expandAut M v1).step (proj M v1 p) b |>.1,
      ⟨((expandAut M v1).step (proj M v1 p) b).2.1, out_mem M p.1 b⟩,
      ((expandAut M v1).step (proj M v1 p) b).2.2)
  wt := fun p b => (expandAut M v1).wt (proj M v1 p) b

lemma wsum_fin (M : LTrans Q Γ) (v1 : RunVal Γ) : ∀ (w : List Bool) (p : Q × outs M × Fin (v1.len + 2)),
    (finAut M v1).wsum p w = (expandAut M v1).wsum (proj M v1 p) w
  | [], _ => rfl
  | b :: w, p => by
    simp only [WAut.wsum]
    rw [wsum_fin M v1 w]
    rfl

lemma W_fin (M : LTrans Q Γ) (v1 : RunVal Γ) (n : ℕ) : (finAut M v1).W n = (expandAut M v1).W n :=
  wsum_fin M v1 (Nat.bits n) _

end FinExp

/-! ### Chains of descent -/

lemma desc_iter (R : ℕ → ℕ → Prop) (hR : Trans' R) (X0 : ℕ) (hD : DescEvery R X0) :
    ∀ J n, 1 ≤ J → (∀ i, i < J → X0 < T^[i] n) → R (T^[J] n) n := by
  intro J
  induction J with
  | zero => intro n hJ; omega
  | succ J ih =>
    intro n _ hch
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · exact hD n (hch 0 (by omega))
    · have h1 := ih n hJ (fun i hi => hch i (by omega))
      have h2 := hD (T^[J] n) (hch J (by omega))
      rw [Function.iterate_succ_apply']
      exact hR _ _ _ h2 h1

/-! ### Weights of the pumped stream -/

/-- The word of length `L` from position `p`. -/
def pre (s : ℕ → Bool) (p L : ℕ) : List Bool := List.ofFn (fun t : Fin L => s (p + t))

lemma pre_add (s : ℕ → Bool) (p a b : ℕ) : pre s p (a + b) = pre s p a ++ pre s (p + a) b := by
  unfold pre
  rw [List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Fin.natAdd]
  congr 1
  omega

lemma wPref_eq {P : Type u} (A : WAut P) (s : ℕ → Bool) (K : ℕ) :
    A.wPref s K = A.wsum A.start (pre s 0 K) := by
  unfold WAut.wPref pre
  simp

lemma pump_pref {P : Type u} (A : WAut P) (x y : List Bool)
    (hcyc : A.runFrom (A.runFrom A.start x) y = A.runFrom A.start x)
    (hwpos : 0 < A.wsum (A.runFrom A.start x) y) :
    ∀ t : ℕ, A.runFrom A.start (pre (pumpS x y) 0 (x.length + t * y.length)) = A.runFrom A.start x ∧
      t ≤ A.wsum A.start (pre (pumpS x y) 0 (x.length + t * y.length)) := by
  have hx : pre (pumpS x y) 0 x.length = x := by
    apply List.ext_getElem
    · simp [pre]
    · intro k h1 h2
      simp [pre, pumpS]
  have hyb : ∀ t, pre (pumpS x y) (0 + (x.length + t * y.length)) y.length = y := by
    intro t
    apply List.ext_getElem
    · simp [pre]
    · intro k h1 h2
      have hk : ¬ (0 + (x.length + t * y.length) + k < x.length) := by omega
      have hm : (0 + (x.length + t * y.length) + k - x.length) % y.length = k := by
        rw [show 0 + (x.length + t * y.length) + k - x.length = k + y.length * t by
          ring_nf; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
      simp only [pre, List.getElem_ofFn, pumpS, hk, dite_false, hm, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h2, Option.getD_some]
  intro t
  induction t with
  | zero =>
    refine ⟨by simp only [zero_mul, add_zero, hx], Nat.zero_le _⟩
  | succ t ih =>
    rw [show x.length + (t + 1) * y.length = (x.length + t * y.length) + y.length by ring,
      pre_add, hyb t, runFrom_append, wsum_append, ih.1, hcyc]
    exact ⟨rfl, by have := ih.2; omega⟩

/-- The density at the rational point obtained by pumping a positive cycle is positive. -/
lemma dens_pos {P : Type u} [Fintype P] (A : WAut P) (x y : List Bool)
    (hcyc : A.runFrom (A.runFrom A.start x) y = A.runFrom A.start x)
    (hwpos : 0 < A.wsum (A.runFrom A.start x) y) (z : ℚ) (hz : OddDen z)
    (hdig : ∀ i, dig z i = pumpS x y i) : 0 < A.dens z := by
  obtain ⟨C', hC'⟩ := A.dens_spec hz
  have hd : dig z = pumpS x y := funext hdig
  by_contra hle
  have hle' : A.dens z ≤ 0 := not_lt.mp hle
  obtain ⟨t, ht⟩ := exists_nat_gt C'
  have h1 := hC' (x.length + t * y.length)
  rw [abs_le] at h1
  have h2 : (t : ℝ) ≤ A.wPref (dig z) (x.length + t * y.length) := by
    rw [hd, wPref_eq]
    exact_mod_cast (pump_pref A x y hcyc hwpos t).2
  have h3 := mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg (α := ℝ) (x.length + t * y.length)) hle'
  linarith [h1.2]

end UCMI

open UCMI in
/-- Module `U_CMI`: the proposition `Z01.countMon` (apply step 7 to the bottom class with the largest $g_S$). -/
theorem countMon : countMon_stmt.{u} := by
  intro P _ A hpc X0 C
  classical
  by_contra hcon
  have hM : A.MonC X0 C := by
    intro n J hn hJ hch
    by_contra hlt
    exact hcon ⟨n, J, hn, hJ, hch, not_le.mp hlt⟩
  have hd : ∀ z : ℚ, OddDen z → ∃ S, A.Bottom S ∧ A.dens z ≤ A.gB S :=
    fun z hz => A.dens_le_gB hM hz
  obtain ⟨x, y, hy, hcyc, hwpos⟩ := hpc
  obtain ⟨z, hz, hdig⟩ := exists_pump x y hy
  obtain ⟨S0, hS0, hzS0⟩ := hd z hz
  have hzpos : 0 < A.dens z := dens_pos A x y hcyc hwpos z hz hdig
  obtain ⟨Sst, hSst, hmaxS⟩ := ((Finset.univ : Finset (Finset P)).filter
    (fun S => A.Bottom S)).exists_max_image (fun S => A.gB S) ⟨S0, by simp [hS0]⟩
  have hSst' : A.Bottom Sst := (Finset.mem_filter.mp hSst).2
  have hmax : ∀ S, A.Bottom S → A.gB S ≤ A.gB Sst := fun S hS => hmaxS S (by simp [hS])
  have hpos : 0 < A.gB Sst := lt_of_lt_of_le hzpos (hzS0.trans (hmax S0 hS0))
  exact hcon (A.countMon_climb hd hSst' hpos hmax X0 C)

/-- Module `U_CMI`: the weight of the expanded automaton differs from $c_{v_1}$ by at most 1. -/
theorem count_expand {Q : Type u} {Γ : Type v} [DecidableEq Γ] (M : LTrans Q Γ) (v1 : RunVal Γ)
    (hv : 1 ≤ v1.len) (n : ℕ) :
    (expandAut M v1).W n ≤ (F M false n).count v1 ∧ (F M false n).count v1 ≤ (expandAut M v1).W n + 1 := by
  -- the hypothesis `hv` is not used (`UCMI.count_expand'` holds even for $\ell_{v_1} = 0$)
  exact (fun _ => UCMI.count_expand' M v1 n) hv

/-- Module `U_CMI`: if $W$ is unbounded, there is a reachable positive cycle. -/
theorem posCycle_of_unbounded {P : Type u} [Fintype P] (A : WAut P)
    (hU : ∀ L : ℕ, ∃ n, L < A.W n) : A.PosCycle := by
  by_contra hno
  obtain ⟨n, hn⟩ := hU (Fintype.card P * UCMI.wmax A)
  have h : A.wsum (A.runFrom A.start []) (Nat.bits n) ≤ Fintype.card P * UCMI.wmax A :=
    UCMI.wsum_bound A hno (Nat.bits n).length [] (Nat.bits n) le_rfl
  exact absurd h (not_le.mpr hn)

/-- Module `U_CMI`: the corollary `Z01I1_stmt`. -/
theorem z01i1 : Z01I1_stmt.{u, v} := by
  intro Q Γ _ _ M _ v1 _ hmax hU R hR hC X0 _ hD
  have hmono : ∀ n J, X0 < n → 1 ≤ J → (∀ i, i < J → X0 < T^[i] n) →
      (F M false (T^[J] n)).count v1 ≤ (F M false n).count v1 := by
    intro n J hn hJ hch
    have hRJ := UCMI.desc_iter R hR X0 hD J n hJ hch
    exact count_le_of_dmle (fun v hv => hmax v ⟨n, hv⟩) (hC _ _ hRJ)
  have hW : ∀ n, (UCMI.finAut M v1).W n ≤ (F M false n).count v1 ∧
      (F M false n).count v1 ≤ (UCMI.finAut M v1).W n + 1 := by
    intro n
    rw [UCMI.W_fin]
    exact UCMI.count_expand' M v1 n
  have hUW : ∀ L : ℕ, ∃ n, L < (UCMI.finAut M v1).W n := by
    intro L
    obtain ⟨n, hn⟩ := hU (L + 1)
    exact ⟨n, by have := (hW n).2; omega⟩
  have hpc := posCycle_of_unbounded (UCMI.finAut M v1) hUW
  obtain ⟨n, J, hn, hJ, hch, hlt⟩ := countMon (UCMI.finAut M v1) hpc X0 1
  have h1 := (hW (T^[J] n)).1
  have h2 := hmono n J hn hJ hch
  have h3 := (hW n).2
  omega

end Collatz.Buchi.R3.Z01
