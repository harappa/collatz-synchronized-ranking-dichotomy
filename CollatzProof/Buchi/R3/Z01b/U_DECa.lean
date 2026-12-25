/-
Implementation of module `U_DECa`.

The machine of proposition `Z01b.dec` in the written proof: reading the word of $m$ from the least significant digit, produce the digits of $Tm$ by `tstep`, and for each of the two streams
(the word of $m$ and the produced digits of $Tm$) keep the state of the transducer, the current run, and the restriction to $U$ of the closed separators.
The states are the range of the summary `absSt` of the word (the last digit, the state of `tstep`, and the summaries of the two streams), which is finite because runs are bounded and the numbers of values of $U$
are bounded (the closed separators of a prefix are the separators of `w ++ [1]`: `pre_count_le`, `pre_cur_le`).
The machine on the range is moved to `Fin` by `Fintype.equivFin`. The weight at each step is the difference of the numbers of closed separators of value `v`,
and the final weight consists of the part from `tflush` and the parts from the last runs of both streams.
-/
import CollatzProof.Buchi.R3.Z01b.Defs
import CollatzProof.Buchi.R3.Z01b.U_TAUT
import CollatzProof.Buchi.R3.Z01b.U_RUNS
import CollatzProof.Buchi.R3.Z01b.U_ZA
import CollatzProof.Buchi.R3.Z01b.U_DMC
import CollatzProof.Buchi.R3.Z01.U_Runs

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01b

open Collatz.Buchi Collatz.Buchi.R3.Z01

universe u v

namespace UDECa

/-! ## General lemmas -/

theorem restr_add {α : Type*} (U : Set α) (A B : Multiset α) :
    restr U (A + B) = restr U A + restr U B := by
  classical
  unfold restr
  exact Multiset.filter_add _ _ _

/-- Move a machine to another state type along an equivalence. -/
def mapZ {α : Type*} {σ₀ : Type*} {σ : Type*} (A : ZAut α σ₀) (e : σ₀ ≃ σ) : ZAut α σ where
  start := e A.start
  step s a := e (A.step (e.symm s) a)
  wt s a := A.wt (e.symm s) a
  fin s := A.fin (e.symm s)
  acc s := A.acc (e.symm s)

theorem mapZ_run {α : Type*} {σ₀ : Type*} {σ : Type*} (A : ZAut α σ₀) (e : σ₀ ≃ σ) (w : List α) :
    ∀ s : σ₀, (mapZ A e).runFrom (e s) w = e (A.runFrom s w) ∧
      (mapZ A e).wsum (e s) w = A.wsum s w := by
  induction w with
  | nil => intro s; exact ⟨rfl, rfl⟩
  | cons a w ih =>
    intro s
    have h1 : (mapZ A e).step (e s) a = e (A.step s a) := by simp [mapZ]
    have h2 : (mapZ A e).wt (e s) a = A.wt s a := by simp [mapZ]
    simp only [ZAut.runFrom, ZAut.wsum, h1, h2, (ih _).1, (ih _).2]
    exact ⟨trivial, trivial⟩

theorem mapZ_total {α : Type*} {σ₀ : Type*} {σ : Type*} (A : ZAut α σ₀) (e : σ₀ ≃ σ) (w : List α) :
    (mapZ A e).total w = A.total w := by
  unfold ZAut.total
  rw [show (mapZ A e).start = e A.start from rfl, (mapZ_run A e w _).1, (mapZ_run A e w _).2]
  simp [mapZ]

theorem mapZ_runFrom_start {α : Type*} {σ₀ : Type*} {σ : Type*} (A : ZAut α σ₀) (e : σ₀ ≃ σ)
    (w : List α) : e.symm ((mapZ A e).runFrom (mapZ A e).start w) = A.runFrom A.start w := by
  rw [show (mapZ A e).start = e A.start from rfl, (mapZ_run A e w _).1, Equiv.symm_apply_apply]

/-- One step of the machine on the states of `tstep` (one letter appended at the end of the word). -/
theorem trun_snoc (ph : ℕ) (w : List Bool) (b : Bool) :
    trun ph (w ++ [b]) =
      ((tstep (trun ph w).1 b).1, (trun ph w).2 ++ (tstep (trun ph w).1 b).2) := by
  rw [trun_append]
  simp [trun]

section Stream
variable {Q : Type u} {Γ : Type v} [DecidableEq Γ]

omit [DecidableEq Γ] in
theorem lrun_append (M : LTrans Q Γ) (q : Q) (w w' : List Bool) :
    M.runFrom q (w ++ w') = M.runFrom (M.runFrom q w) w' := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => simp [LTrans.runFrom, ih]

/-- The partial state of separators after reading the word `u` from the start (the list of closed separators and the current run). -/
def preR (M : LTrans Q Γ) (u : List Bool) : List (RunVal Γ) × Option (Γ × ℕ) :=
  runsPre none (M.outFrom M.start u)

/-- The partial state of separators after reading the word `e` from state `q` with current run `cur`. -/
def seg (M : LTrans Q Γ) (q : Q) (cur : Option (Γ × ℕ)) (e : List Bool) :
    List (RunVal Γ) × Option (Γ × ℕ) :=
  runsPre cur (M.outFrom q e)

/-- The closed separators of `seg`, followed by the closure of the last run. -/
def endL (M : LTrans Q Γ) (q : Q) (cur : Option (Γ × ℕ)) (e : List Bool) : List (RunVal Γ) :=
  (seg M q cur e).1 ++ closeCur (seg M q cur e).2

theorem preR_append (M : LTrans Q Γ) (u e : List Bool) :
    preR M (u ++ e) = ((preR M u).1 ++ (seg M (M.runFrom M.start u) (preR M u).2 e).1,
      (seg M (M.runFrom M.start u) (preR M u).2 e).2) := by
  unfold preR seg
  rw [outFrom_append, runsPre_append]

theorem runsAux_split (M : LTrans Q Γ) (u e : List Bool) :
    runsAux none (M.outFrom M.start (u ++ e)) =
      (preR M u).1 ++ endL M (M.runFrom M.start u) (preR M u).2 e := by
  have h := preR_append M u e
  unfold preR at h
  unfold preR endL
  rw [runsAux_eq_pre, h, List.append_assoc]

theorem F_bits (M : LTrans Q Γ) (n : ℕ) :
    F M false n = ((runsAux none (M.outFrom M.start (Nat.bits n)) : List (RunVal Γ)) :
      Multiset (RunVal Γ)) := by
  unfold F runs outWord wordOf
  simp only [Bool.false_eq_true, ite_false]

/-- The summary of one stream: the state of the transducer, the current run, and the restriction to `U` of the closed separators. -/
abbrev SS (Q : Type u) (Γ : Type v) : Type (max u v) :=
  Q × Option (Γ × ℕ) × Multiset (RunVal Γ)

/-- The summary of the stream after reading the word `u` from the start. -/
noncomputable def strm (M : LTrans Q Γ) (U : Set (RunVal Γ)) (u : List Bool) : SS Q Γ :=
  (M.runFrom M.start u, (preR M u).2, restr U ((preR M u).1 : Multiset (RunVal Γ)))

/-- Read the word `e` from a summary. -/
noncomputable def sstep (M : LTrans Q Γ) (U : Set (RunVal Γ)) (s : SS Q Γ) (e : List Bool) :
    SS Q Γ :=
  (M.runFrom s.1 e, (seg M s.1 s.2.1 e).2,
    s.2.2 + restr U ((seg M s.1 s.2.1 e).1 : Multiset (RunVal Γ)))

theorem strm_append (M : LTrans Q Γ) (U : Set (RunVal Γ)) (u e : List Bool) :
    strm M U (u ++ e) = sstep M U (strm M U u) e := by
  simp only [strm, sstep, preR_append, lrun_append, ← Multiset.coe_add, restr_add]

/-- The big state of the machine: the last digit, the state of `tstep`, the stream of $m$, and the stream of $Tm$. -/
abbrev BS (Q : Type u) (Γ : Type v) : Type (max u v) := Option Bool × ℕ × SS Q Γ × SS Q Γ

/-- The summary of the word `w`. -/
noncomputable def absSt (M : LTrans Q Γ) (U : Set (RunVal Γ)) (w : List Bool) : BS Q Γ :=
  (w.getLast?, (trun 0 w).1, strm M U w, strm M U (trun 0 w).2)

/-- One step of summaries. -/
noncomputable def absStep (M : LTrans Q Γ) (U : Set (RunVal Γ)) (s : BS Q Γ) (b : Bool) : BS Q Γ :=
  (some b, (tstep s.2.1 b).1, sstep M U s.2.2.1 [b], sstep M U s.2.2.2 (tstep s.2.1 b).2)

theorem absSt_snoc (M : LTrans Q Γ) (U : Set (RunVal Γ)) (w : List Bool) (b : Bool) :
    absSt M U (w ++ [b]) = absStep M U (absSt M U w) b := by
  simp [absSt, absStep, trun_snoc, strm_append]

/-- The weight of one step: the number of separators of value `v` closed in the stream of $Tm$ minus the number closed in the stream of $m$. -/
def wtF (M : LTrans Q Γ) (v : RunVal Γ) (s : BS Q Γ) (b : Bool) : ℤ :=
  (List.count v (seg M s.2.2.2.1 s.2.2.2.2.1 (tstep s.2.1 b).2).1 : ℤ) -
    (List.count v (seg M s.2.2.1.1 s.2.2.1.2.1 [b]).1 : ℤ)

/-- The final weight: the part from flushing `tflush` into the stream of $Tm$ and closing its last run, minus the part from the last run of $m$. -/
def finF (M : LTrans Q Γ) (v : RunVal Γ) (s : BS Q Γ) : ℤ :=
  (List.count v (endL M s.2.2.2.1 s.2.2.2.2.1 (tflush s.2.1)) : ℤ) -
    (List.count v (endL M s.2.2.1.1 s.2.2.1.2.1 []) : ℤ)

/-- The state function $(\Phi(Tm), \Phi(m))$. -/
noncomputable def gF (M : LTrans Q Γ) (U : Set (RunVal Γ)) (s : BS Q Γ) :
    Multiset (RunVal Γ) × Multiset (RunVal Γ) :=
  (s.2.2.2.2.2 + restr U ((endL M s.2.2.2.1 s.2.2.2.2.1 (tflush s.2.1) : List (RunVal Γ)) :
      Multiset (RunVal Γ)),
    s.2.2.1.2.2 + restr U ((endL M s.2.2.1.1 s.2.2.1.2.1 [] : List (RunVal Γ)) :
      Multiset (RunVal Γ)))

theorem gF_absSt (M : LTrans Q Γ) (U : Set (RunVal Γ)) (m : ℕ) (hm : 1 ≤ m) :
    gF M U (absSt M U (Nat.bits m)) = (restr U (F M false (T m)), restr U (F M false m)) := by
  have hT := trun_bits m hm
  have hm' := runsAux_split M (Nat.bits m) []
  rw [List.append_nil] at hm'
  rw [F_bits M (T m), F_bits M m, ← hT, runsAux_split, hm']
  simp only [gF, absSt, strm, ← Multiset.coe_add, restr_add]

theorem finF_absSt (M : LTrans Q Γ) (U : Set (RunVal Γ)) (v : RunVal Γ) (m : ℕ) (hm : 1 ≤ m) :
    ((preR M (trun 0 (Nat.bits m)).2).1.count v : ℤ) - ((preR M (Nat.bits m)).1.count v : ℤ) +
        finF M v (absSt M U (Nat.bits m)) =
      ((F M false (T m)).count v : ℤ) - (F M false m).count v := by
  have hT := trun_bits m hm
  have hm' := runsAux_split M (Nat.bits m) []
  rw [List.append_nil] at hm'
  rw [F_bits M (T m), F_bits M m, ← hT, runsAux_split, hm']
  simp only [finF, absSt, strm, Multiset.coe_count, List.count_append]
  push_cast
  ring

/-! ## Finiteness of the range -/

omit [DecidableEq Γ] in
theorem out_mem (M : LTrans Q Γ) (u : List Bool) :
    ∀ (q : Q) (g : Γ), some g ∈ M.outFrom q u → ∃ q' b, M.out q' b = some g := by
  induction u with
  | nil => intro q g h; simp [LTrans.outFrom] at h
  | cons b u ih =>
    intro q g h
    simp only [LTrans.outFrom, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨q, b, h.symm⟩
    · exact ih _ g h

theorem runsPre_good (P : Γ → Prop) (o : List (Option Γ)) :
    ∀ cur : Option (Γ × ℕ), (∀ g l, cur = some (g, l) → P g) → (∀ g, some g ∈ o → P g) →
      (∀ x ∈ (runsPre cur o).1, ∃ g l, x = RunVal.mk g l ∧ P g) ∧
      (∀ g l, (runsPre cur o).2 = some (g, l) → P g) := by
  induction o with
  | nil =>
    intro cur hc _
    exact ⟨by simp [runsPre], fun g l h => hc g l (by simpa [runsPre] using h)⟩
  | cons o w ih =>
    intro cur hc ho
    have ho' : ∀ g, some g ∈ w → P g := fun g hg => ho g (List.mem_cons_of_mem _ hg)
    rcases cur with _ | ⟨g, l⟩ <;> rcases o with _ | g'
    · simp only [runsPre]; exact ih none (by simp) ho'
    · simp only [runsPre]
      refine ih _ ?_ ho'
      intro g0 l0 h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ho _ (by simp)
    · simp only [runsPre]
      obtain ⟨h1, h2⟩ := ih none (by simp) ho'
      refine ⟨?_, h2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨g, l, rfl, hc g l rfl⟩
      · exact h1 x hx
    · simp only [runsPre]
      split_ifs with hgg
      · refine ih _ ?_ ho'
        intro g0 l0 h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hc g l rfl
      · obtain ⟨h1, h2⟩ := ih (some (g', 1)) (by
          intro g0 l0 h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ho _ (by simp)) ho'
        refine ⟨?_, h2⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨g, l, rfl, hc g l rfl⟩
        · exact h1 x hx

/-- Candidate values (an output letter and a length $\le L$). -/
def fV (M : LTrans Q Γ) (L : ℕ) (p : Q × Bool × Fin (L + 1)) : Option (RunVal Γ) :=
  (M.out p.1 p.2.1).map (fun g => RunVal.mk g p.2.2.val)

/-- Candidate current runs. -/
def fC (M : LTrans Q Γ) (L : ℕ) (p : Q × Bool × Fin (L + 1)) : Option (Γ × ℕ) :=
  (M.out p.1 p.2.1).map (fun g => (g, p.2.2.val))

theorem absSt_finite [Fintype Q] (M : LTrans Q Γ) (U : Set (RunVal Γ)) (hR : RunsBounded M)
    (hU : ∀ x, x ∈ U → CountBdd M x) : (Set.range (absSt M U)).Finite := by
  classical
  obtain ⟨L, hL⟩ := hR
  let Vs : Set (RunVal Γ) := Option.some ⁻¹' Set.range (fV M L)
  have hVs : Vs.Finite := (Set.finite_range (fV M L)).preimage (Option.some_injective _).injOn
  let Cs : Set (Option (Γ × ℕ)) := insert none (Set.range (fC M L))
  have hCs : Cs.Finite := (Set.finite_range (fC M L)).insert none
  let B' : RunVal Γ → ℕ := fun x => if h : x ∈ U then Classical.choose (hU x h) else 0
  have hB' : ∀ x, x ∈ U → ∀ n, (F M false n).count x ≤ B' x := by
    intro x hx n
    simp only [B', hx, ↓reduceDIte]
    exact Classical.choose_spec (hU x hx) n
  let S : Finset (RunVal Γ) := hVs.toFinset
  let K : ℕ := S.sup B'
  let Cl : Finset (Multiset (RunVal Γ)) := (K • S.val).powerset.toFinset
  let R1 : Set (SS Q Γ) := Set.univ ×ˢ (Cs ×ˢ (Cl : Set (Multiset (RunVal Γ))))
  have hR1 : R1.Finite := Set.finite_univ.prod (hCs.prod Cl.finite_toSet)
  have hgood : ∀ u : List Bool,
      (∀ x ∈ (preR M u).1, ∃ g l, x = RunVal.mk g l ∧ ∃ q b, M.out q b = some g) ∧
      (∀ g l, (preR M u).2 = some (g, l) → ∃ q b, M.out q b = some g) := fun u =>
    runsPre_good (fun g => ∃ q b, M.out q b = some g) _ none (by simp)
      (fun g hg => out_mem M u M.start g hg)
  have hlen : ∀ u : List Bool, ∀ x ∈ (preR M u).1, x.len ≤ L := by
    intro u x hx
    have h1 : 0 < (((preR M u).1 : List (RunVal Γ)) : Multiset (RunVal Γ)).count x :=
      Multiset.count_pos.mpr (Multiset.mem_coe.mpr hx)
    have h2 := pre_count_le M u x
    have hmem : x ∈ F M false (numOf (u ++ [true])) := Multiset.count_pos.mp (lt_of_lt_of_le h1 h2)
    have h3 := Multiset.le_sup (Multiset.mem_map_of_mem RunVal.len hmem)
    rw [← lam_eq_sup] at h3
    exact h3.trans (hL _)
  have hcur : ∀ (u : List Bool) (g : Γ) (l : ℕ), (preR M u).2 = some (g, l) → l ≤ L :=
    fun u g l h => (pre_cur_le M u g l h).trans (hL _)
  have hstrm : ∀ u, strm M U u ∈ R1 := by
    intro u
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · show (preR M u).2 ∈ Cs
      rcases h : (preR M u).2 with _ | ⟨g, l⟩
      · exact Set.mem_insert _ _
      · obtain ⟨q, b, hq⟩ := (hgood u).2 g l h
        have hl := hcur u g l h
        exact Set.mem_insert_of_mem _ ⟨(q, b, ⟨l, by omega⟩), by simp [fC, hq]⟩
    · show restr U ((preR M u).1 : Multiset (RunVal Γ)) ∈ (Cl : Set (Multiset (RunVal Γ)))
      rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
      intro x
      by_cases hx : x ∈ restr U ((preR M u).1 : Multiset (RunVal Γ))
      · have hx' : x ∈ ((preR M u).1 : Multiset (RunVal Γ)) ∧ x ∈ U := by
          unfold restr at hx
          exact Multiset.mem_filter.mp hx
        have hxl : x ∈ (preR M u).1 := Multiset.mem_coe.mp hx'.1
        obtain ⟨g, l, rfl, q, b, hq⟩ := (hgood u).1 x hxl
        have hl : l ≤ L := hlen u _ hxl
        have hxS : RunVal.mk g l ∈ S := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨(q, b, ⟨l, by omega⟩), by simp [fV, hq]⟩
        rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem S.nodup (Finset.mem_val.mpr hxS),
          mul_one, (count_restr U _ _).1 hx'.2]
        exact ((pre_count_le M u _).trans (hB' _ hx'.2 _)).trans (Finset.le_sup hxS)
      · rw [Multiset.count_eq_zero.mpr hx]
        exact Nat.zero_le _
  refine (Set.finite_univ.prod ((Set.finite_Iic 4).prod (hR1.prod hR1))).subset ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨Set.mem_univ _, trun_lt 0 (by norm_num) w, hstrm w, hstrm _⟩

/-! ## The machine on the range -/

/-- The machine on the range (acceptance is not used, so it is always true). -/
noncomputable def A0 (M : LTrans Q Γ) (U : Set (RunVal Γ)) (v : RunVal Γ) :
    ZAut Bool (Set.range (absSt M U)) where
  start := ⟨absSt M U [], [], rfl⟩
  step s b := ⟨absStep M U s.1 b, by
    obtain ⟨w, hw⟩ := s.2
    exact ⟨w ++ [b], by rw [absSt_snoc, hw]⟩⟩
  wt s b := wtF M v s.1 b
  fin s := finF M v s.1
  acc _ := True

theorem A0_run (M : LTrans Q Γ) (U : Set (RunVal Γ)) (v : RunVal Γ) (w : List Bool) :
    ((A0 M U v).runFrom (A0 M U v).start w).1 = absSt M U w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [ZAut.runFrom_append]
    show absStep M U ((A0 M U v).runFrom (A0 M U v).start w).1 b = _
    rw [ih, absSt_snoc]

theorem A0_wsum (M : LTrans Q Γ) (U : Set (RunVal Γ)) (v : RunVal Γ) (w : List Bool) :
    (A0 M U v).wsum (A0 M U v).start w =
      ((preR M (trun 0 w).2).1.count v : ℤ) - ((preR M w).1.count v : ℤ) := by
  induction w using List.reverseRecOn with
  | nil => simp [ZAut.wsum, preR, LTrans.outFrom, runsPre, trun]
  | append_singleton w b ih =>
    rw [ZAut.wsum_append, ih]
    have hstep : (A0 M U v).wsum ((A0 M U v).runFrom (A0 M U v).start w) [b] =
        wtF M v (absSt M U w) b := by
      simp only [ZAut.wsum, add_zero]
      show wtF M v ((A0 M U v).runFrom (A0 M U v).start w).1 b = _
      rw [A0_run]
    rw [hstep, trun_snoc, preR_append, preR_append]
    simp only [wtF, absSt, strm, List.count_append]
    push_cast
    ring

theorem A0_total (M : LTrans Q Γ) (U : Set (RunVal Γ)) (v : RunVal Γ) (m : ℕ) (hm : 1 ≤ m) :
    (A0 M U v).total (Nat.bits m) = ((F M false (T m)).count v : ℤ) - (F M false m).count v := by
  unfold ZAut.total
  have hfin : (A0 M U v).fin ((A0 M U v).runFrom (A0 M U v).start (Nat.bits m)) =
      finF M v (absSt M U (Nat.bits m)) := by
    show finF M v ((A0 M U v).runFrom (A0 M U v).start (Nat.bits m)).1 = _
    rw [A0_run]
  rw [A0_wsum, hfin]
  exact finF_absSt M U v m hm

end Stream

end UDECa

/-- The machine of proposition `Z01b.dec`: finitely many states; the transition weights give $c_v(Tm) - c_v(m)$, and the state function reads
$(\Phi(Tm), \Phi(m))$ and "the last digit is 1". -/
theorem pair_aut {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ] (M : LTrans Q Γ)
    (U : Set (RunVal Γ)) (hR : RunsBounded M) (hU : ∀ x, x ∈ U → CountBdd M x) (v : RunVal Γ) :
    ∃ (σ : Type) (_ : Fintype σ) (A : ZAut Bool σ)
      (g : σ → Multiset (RunVal Γ) × Multiset (RunVal Γ)) (last1 : σ → Prop),
      (∀ w, last1 (A.runFrom A.start w) ↔ w.getLast? = some true) ∧
      (∀ m, 1 ≤ m → g (A.runFrom A.start (Nat.bits m)) = (restr U (F M false (T m)), restr U (F M false m)) ∧
        A.total (Nat.bits m) = ((F M false (T m)).count v : ℤ) - (F M false m).count v) := by
  have hfin := UDECa.absSt_finite M U hR hU
  have : Finite (Set.range (UDECa.absSt M U)) := hfin.to_subtype
  let : Fintype (Set.range (UDECa.absSt M U)) := Fintype.ofFinite _
  refine ⟨Fin (Fintype.card (Set.range (UDECa.absSt M U))), inferInstance,
    UDECa.mapZ (UDECa.A0 M U v) (Fintype.equivFin _),
    fun s => UDECa.gF M U ((Fintype.equivFin _).symm s).1,
    fun s => (((Fintype.equivFin _).symm s).1).1 = some true, ?_, ?_⟩
  · intro w
    simp only [UDECa.mapZ_runFrom_start, UDECa.A0_run]
    rfl
  · intro m hm
    refine ⟨?_, ?_⟩
    · simp only [UDECa.mapZ_runFrom_start, UDECa.A0_run]
      exact UDECa.gF_absSt M U m hm
    · rw [UDECa.mapZ_total]
      exact UDECa.A0_total M U v m hm

end Collatz.Buchi.R3.Z01b
