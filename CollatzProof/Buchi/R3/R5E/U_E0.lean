/-
The module `U_E0` of `R3/R5E`.
The counterpart in the written proof is the deterministic-segment lemma. Part 2 uses the difference formula: a deterministic step of a state with the same class and a
greater height multiplies the difference of the residues by $p^{\iota}$ and a unit ($d' = 1$, so there is one $M'$-adic side), so a congruence modulo $p^{K+L}M'$
becomes a congruence modulo $p^{K+L+\iota}M'$ (`UE0.step_shadow`). This is applied to the sequence from time $l_1$ and the one from $l_2$ (`UE0.shadow_seq`,
strong induction). Part 3 uses that there are infinitely many ladder times (all later heights at least as large) and pigeonhole (`UE0.ladder_pair`).
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_ST

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UE0

variable {p K M' : ℕ}

/-- At a point $y$ of class $s$, $d_s \mid A_sy + b_s$ (by (F2) and (F3) of `P2Map`). -/
lemma dvd_num (G : P2Map p K M') (s : Fin (p ^ K * M')) (y : ℕ) (hy : G.cls y = s) :
    ((G.br s).d : ℤ) ∣ ((G.br s).A : ℤ) * (y : ℤ) + (G.br s).b := by
  have hF3 := G.F3 s
  have hdM := (G.F2 s).2
  have hys : y % (p ^ K * M') = (s : ℕ) := by subst hy; rfl
  have hy' : (y : ℤ) = ((s : ℕ) : ℤ) + ((p ^ K * M' : ℕ) : ℤ) * ((y / (p ^ K * M') : ℕ) : ℤ) := by
    have := Nat.mod_add_div y (p ^ K * M')
    rw [hys] at this
    exact_mod_cast this.symm
  have e : ((G.br s).A : ℤ) * (y : ℤ) + (G.br s).b =
      (((G.br s).A : ℤ) * ((s : ℕ) : ℤ) + (G.br s).b) +
        ((p ^ K * M' : ℕ) : ℤ) * (((G.br s).A : ℤ) * ((y / (p ^ K * M') : ℕ) : ℤ)) := by
    rw [hy']; ring
  rw [e]
  exact dvd_add hF3 (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hdM) _)

/-- $d'_s \ge 1$. -/
lemma dq_pos (G : P2Map p K M') (s : Fin (p ^ K * M')) : 1 ≤ G.dq s :=
  UU0.div_pow_pos (G.F2 s).1

/-- A state that is not a choice point: $d'_s = 1$ and $h + \iota(s) \ge 0$. -/
lemma not_choice_iff (G : P2Map p K M') (ξ : ℕ × ℕ) :
    ¬ isChoice G ξ ↔ G.dq (stCls G ξ) = 1 ∧ 0 ≤ (ξ.1 : ℤ) + G.iota (stCls G ξ) := by
  have := dq_pos G (stCls G ξ)
  unfold isChoice
  constructor
  · intro h
    simp only [not_or, not_lt] at h
    exact ⟨by omega, h.2⟩
  · rintro ⟨h1, h2⟩ h
    rcases h with h | h <;> omega

/-- A state with the same class and a greater height inherits not being a choice point. -/
lemma not_choice_of_le (G : P2Map p K M') (η η' : ℕ × ℕ) (hnc : ¬ isChoice G η)
    (hcls : stCls G η = stCls G η') (hh : η.1 ≤ η'.1) : ¬ isChoice G η' := by
  rw [not_choice_iff] at hnc ⊢
  rw [← hcls]
  refine ⟨hnc.1, ?_⟩
  have : (η.1 : ℤ) ≤ η'.1 := by exact_mod_cast hh
  linarith [hnc.2]

/-- The height after the deterministic step of a state that is not a choice point is $h + \iota(s)$. -/
lemma detNext_fst (G : P2Map p K M') (η : ℕ × ℕ) (hnc : ¬ isChoice G η) :
    ((detNext G η).1 : ℤ) = η.1 + G.iota (stCls G η) := by
  have := ((not_choice_iff G η).1 hnc).2
  show ((((η.1 : ℤ) + G.iota (stCls G η)).toNat : ℕ) : ℤ) = _
  omega

/-- A congruence modulo $p^{K+L}M'$ gives the same class. -/
lemma cls_eq_of_modEq (G : P2Map p K M') (y y' L : ℕ)
    (h : (y : ℤ) ≡ (y' : ℤ) [ZMOD ((p ^ (K + L) * M' : ℕ) : ℤ)]) : G.cls y = G.cls y' := by
  have h1 : y ≡ y' [MOD p ^ (K + L) * M'] := Int.natCast_modEq_iff.1 h
  have h2 : y ≡ y' [MOD p ^ K * M'] :=
    Nat.ModEq.of_dvd (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (Nat.le_add_right K L)) M') h1
  exact Fin.ext h2

/-- If the classes are equal, the residues are congruent modulo $p^{K+0}M'$. -/
lemma modEq_of_cls (G : P2Map p K M') (η η' : ℕ × ℕ) (h : stCls G η = stCls G η') :
    (η.2 : ℤ) ≡ (η'.2 : ℤ) [ZMOD ((p ^ (K + 0) * M' : ℕ) : ℤ)] := by
  rw [Nat.add_zero]
  apply Int.natCast_modEq_iff.2
  exact congrArg Fin.val h

/-- The modulus $p^{K+h}M'$ of a state is positive. -/
lemma modulus_pos (G : P2Map p K M') (n : ℕ) : 0 < p ^ (K + n) * M' :=
  Nat.mul_pos (pow_pos G.prime.pos _) (by have := G.two_le_M'; omega)

/-- The residue after the deterministic step is congruent to the center modulo $p^{K+h'}M'$. -/
lemma detNext_snd_modEq (G : P2Map p K M') (η : ℕ × ℕ) :
    ((detNext G η).2 : ℤ) ≡ stCenter G η [ZMOD ((p ^ (K + (detNext G η).1) * M' : ℕ) : ℤ)] := by
  have hN : ((p ^ (K + stH' G η) * M' : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (modulus_pos G (stH' G η)).ne'
  show (((stCenter G η % ((p ^ (K + stH' G η) * M' : ℕ) : ℤ)).toNat : ℕ) : ℤ) ≡ stCenter G η [ZMOD _]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN)]
  exact Int.mod_modEq _ _

/-- One-step shadowing (the difference formula): if $\eta$ is not a choice point, $\eta'$ has the same class and no smaller height, and the residues are congruent
modulo $p^{K+L}M'$ ($L \le h$), then after one step the height difference is kept and the residues are congruent modulo $p^{K+L'}M'$ ($L' = L + \iota(s)$). -/
lemma step_shadow (G : P2Map p K M') (η η' : ℕ × ℕ) (L L' : ℕ)
    (hnc : ¬ isChoice G η) (hcls : stCls G η = stCls G η') (hh : η.1 ≤ η'.1)
    (hLh : L ≤ η.1) (hL' : (L' : ℤ) = L + G.iota (stCls G η))
    (hcong : (η.2 : ℤ) ≡ (η'.2 : ℤ) [ZMOD ((p ^ (K + L) * M' : ℕ) : ℤ)]) :
    (detNext G η').1 = (detNext G η).1 + (η'.1 - η.1) ∧ L' ≤ (detNext G η).1 ∧
      ((detNext G η).2 : ℤ) ≡ ((detNext G η').2 : ℤ) [ZMOD ((p ^ (K + L') * M' : ℕ) : ℤ)] := by
  obtain ⟨hdq, hpos⟩ := (not_choice_iff G η).1 hnc
  have hs' : stCls G η' = stCls G η := hcls.symm
  have hH : ((detNext G η).1 : ℤ) = η.1 + G.iota (stCls G η) := detNext_fst G η hnc
  have hH' : (detNext G η').1 = ((η'.1 : ℤ) + G.iota (stCls G η)).toNat := by
    show stH' G η' = _
    unfold stH'
    rw [hs']
  have hhz : (η.1 : ℤ) ≤ η'.1 := by exact_mod_cast hh
  have hL'le : L' ≤ (detNext G η).1 := by omega
  refine ⟨by omega, hL'le, ?_⟩
  -- Quantities
  set s := stCls G η with hs
  set A := (G.br s).A with hA
  set b := (G.br s).b with hb
  set d := (G.br s).d with hd
  set e := padicValNat p A with he
  set v := padicValNat p d with hv
  have hAe : A = p ^ e * G.Ap s := (UU0.pow_mul_div (p := p) (n := A)).symm
  have hdv : d = p ^ v := by
    have h1 : p ^ v * (d / p ^ v) = d := UU0.pow_mul_div
    have h2 : d / p ^ v = 1 := hdq
    rw [h2, mul_one] at h1
    exact h1.symm
  have hiota : G.iota s = (e : ℤ) - v := rfl
  have hLv : L' + v = L + e := by omega
  -- The center
  have hc : (d : ℤ) * stCenter G η = (A : ℤ) * (η.2 : ℤ) + b := by
    show (d : ℤ) * (((A : ℤ) * (η.2 : ℤ) + b) / (d : ℤ)) = _
    exact Int.mul_ediv_cancel' (dvd_num G s η.2 rfl)
  have hc'eq : stCenter G η' = ((A : ℤ) * (η'.2 : ℤ) + b) / (d : ℤ) := by
    unfold stCenter
    rw [hs']
  have hc' : (d : ℤ) * stCenter G η' = (A : ℤ) * (η'.2 : ℤ) + b := by
    rw [hc'eq]
    exact Int.mul_ediv_cancel' (dvd_num G s η'.2 hs')
  obtain ⟨t, ht⟩ := hcong.dvd
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  have key : (p : ℤ) ^ v * (stCenter G η' - stCenter G η) =
      (p : ℤ) ^ v * ((p : ℤ) ^ (K + L') * (M' : ℤ) * ((G.Ap s : ℤ) * t)) := by
    have e1 : (d : ℤ) * (stCenter G η' - stCenter G η) = (A : ℤ) * ((η'.2 : ℤ) - η.2) := by
      linear_combination hc' - hc
    rw [hdv] at e1
    push_cast at e1
    rw [e1, ht, hAe]
    push_cast
    have hpow : (p : ℤ) ^ e * (p : ℤ) ^ (K + L) = (p : ℤ) ^ v * (p : ℤ) ^ (K + L') := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    linear_combination ((G.Ap s : ℤ) * (M' : ℤ) * t) * hpow
  have hdiff : stCenter G η' - stCenter G η = (p : ℤ) ^ (K + L') * (M' : ℤ) * ((G.Ap s : ℤ) * t) :=
    mul_left_cancel₀ (pow_ne_zero _ hp0) key
  have hcc : stCenter G η ≡ stCenter G η' [ZMOD ((p ^ (K + L') * M' : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd, hdiff]
    push_cast
    exact dvd_mul_right _ _
  have hN1 : ((p ^ (K + L') * M' : ℕ) : ℤ) ∣ ((p ^ (K + (detNext G η).1) * M' : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) M')
  have hN1' : ((p ^ (K + L') * M' : ℕ) : ℤ) ∣ ((p ^ (K + (detNext G η').1) * M' : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) M')
  exact (((detNext_snd_modEq G η).of_dvd hN1).trans hcc).trans
    ((detNext_snd_modEq G η').of_dvd hN1').symm

/-- The body of part 2 of the deterministic-segment lemma: in a sequence $X$ of deterministic steps, the state at time $l_1 + n + P$ shadows that at time $l_1 + n$. -/
lemma shadow_seq (G : P2Map p K M') (X : ℕ → ℕ × ℕ) (hX : ∀ n, X (n + 1) = detNext G (X n))
    (l1 P : ℕ) (hP : 0 < P) (hnc : ∀ j < l1 + P, ¬ isChoice G (X j))
    (hcls : stCls G (X l1) = stCls G (X (l1 + P)))
    (hht : ∀ j, l1 ≤ j → j ≤ l1 + P → (X l1).1 ≤ (X j).1) :
    ∀ n, ¬ isChoice G (X (l1 + n)) ∧ (X l1).1 ≤ (X (l1 + n)).1 ∧
      (X (l1 + n + P)).1 = (X (l1 + n)).1 + ((X (l1 + P)).1 - (X l1).1) ∧
      ((X (l1 + n)).2 : ℤ) ≡ ((X (l1 + n + P)).2 : ℤ)
        [ZMOD ((p ^ (K + ((X (l1 + n)).1 - (X l1).1)) * M' : ℕ) : ℤ)] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      simp only [Nat.add_zero, Nat.sub_self]
      refine ⟨hnc l1 (by omega), le_rfl, ?_, modEq_of_cls G _ _ hcls⟩
      have := hht (l1 + P) (by omega) le_rfl
      omega
    | succ m =>
      obtain ⟨hm1, hm2, hm3, hm4⟩ := ih m (Nat.lt_succ_self m)
      have hi : ¬ isChoice G (X (l1 + (m + 1))) ∧ (X l1).1 ≤ (X (l1 + (m + 1))).1 := by
        rcases lt_or_ge (m + 1) P with hlt | hge
        · exact ⟨hnc _ (by omega), hht _ (by omega) (by omega)⟩
        · obtain ⟨hr1, hr2, hr3, hr4⟩ := ih (m + 1 - P) (by omega)
          have eidx : l1 + (m + 1 - P) + P = l1 + (m + 1) := by omega
          rw [eidx] at hr3 hr4
          have hc := cls_eq_of_modEq G _ _ _ hr4
          exact ⟨not_choice_of_le G _ _ hr1 hc (by omega), by omega⟩
      obtain ⟨hi1, hi2⟩ := hi
      have e1 : X (l1 + (m + 1)) = detNext G (X (l1 + m)) := hX (l1 + m)
      have e2 : X (l1 + (m + 1) + P) = detNext G (X (l1 + m + P)) := by
        rw [← hX]
        congr 1
        omega
      have hcm := cls_eq_of_modEq G _ _ _ hm4
      have hfst := detNext_fst G _ hm1
      rw [← e1] at hfst
      obtain ⟨s1, -, s3⟩ := step_shadow G (X (l1 + m)) (X (l1 + m + P)) ((X (l1 + m)).1 - (X l1).1)
        ((X (l1 + (m + 1))).1 - (X l1).1) hm1 hcm (by omega) (by omega) (by omega) hm4
      rw [← e1] at s1 s3
      refine ⟨hi1, hi2, ?_, ?_⟩
      · rw [e2, s1]
        omega
      · rw [e2]
        exact s3

end UE0

/-- The successor of a state that is not a choice point is `detNext`. -/
theorem detNext_stOf {p K M' : ℕ} (G : P2Map p K M') (x l : ℕ) (hx : 1 ≤ x) (h : ¬ isChoice G (stOf G x l)) :
    stOf G x (l + 1) = detNext G (stOf G x l) := by
  have h1 := trans_sound G x l hx
  rw [succ_nonchoice G _ h] at h1
  exact Finset.mem_singleton.1 h1

/-- Part 2 of the deterministic-segment lemma: if times $l_1 < l_2$ of a deterministic segment have the same class and the heights on $[l_1, l_2]$ are
at least the height at $l_1$, then the segment continues forever, and the sequence of classes is periodic with period $l_2 - l_1$ from $l_1$ on. -/
theorem e0_2 {p K M' : ℕ} (G : P2Map p K M') (ξ : ℕ × ℕ) (hval : ξ.2 < p ^ (K + ξ.1) * M') (l1 l2 : ℕ)
    (h12 : l1 < l2) (hnc : ∀ j < l2, ¬ isChoice G ((detNext G)^[j] ξ))
    (hcls : stCls G ((detNext G)^[l1] ξ) = stCls G ((detNext G)^[l2] ξ))
    (hht : ∀ j, l1 ≤ j → j ≤ l2 → ((detNext G)^[l1] ξ).1 ≤ ((detNext G)^[j] ξ).1) :
    ∀ j, ¬ isChoice G ((detNext G)^[j] ξ) ∧
      (l1 ≤ j → stCls G ((detNext G)^[j + (l2 - l1)] ξ) = stCls G ((detNext G)^[j] ξ)) := by
  have hl : l1 + (l2 - l1) = l2 := by omega
  have key := UE0.shadow_seq G (fun n => (detNext G)^[n] ξ) (fun n => Function.iterate_succ_apply' _ _ _)
    l1 (l2 - l1) (by omega) (fun j hj => hnc j (by omega))
    (by show stCls G ((detNext G)^[l1] ξ) = stCls G ((detNext G)^[l1 + (l2 - l1)] ξ)
        rw [hl]; exact hcls)
    (fun j h1 h2 => hht j h1 (by omega))
  intro j
  refine ⟨?_, fun hj => ?_⟩
  · rcases lt_or_ge j l1 with hj | hj
    · exact hnc j (by omega)
    · have h1 : ¬ isChoice G ((detNext G)^[l1 + (j - l1)] ξ) := (key (j - l1)).1
      rwa [show l1 + (j - l1) = j by omega] at h1
  · have h4 : (((detNext G)^[l1 + (j - l1)] ξ).2 : ℤ) ≡ (((detNext G)^[l1 + (j - l1) + (l2 - l1)] ξ).2 : ℤ)
        [ZMOD ((p ^ (K + (((detNext G)^[l1 + (j - l1)] ξ).1 - ((detNext G)^[l1] ξ).1)) * M' : ℕ) : ℤ)] :=
      (key (j - l1)).2.2.2
    have hc := UE0.cls_eq_of_modEq G _ _ _ h4
    rw [show l1 + (j - l1) = j by omega] at hc
    exact hc.symm

namespace UE0

/-- A sequence of natural numbers has, after every $a$, a time from which all later values are at least as large (a ladder time). -/
lemma ladder (H : ℕ → ℕ) (a : ℕ) : ∃ l, a < l ∧ ∀ l', l ≤ l' → H l ≤ H l' := by
  classical
  have hex : ∃ v, ∃ l, a < l ∧ H l = v := ⟨H (a + 1), a + 1, by omega, rfl⟩
  obtain ⟨l, hal, hl⟩ := Nat.find_spec hex
  refine ⟨l, hal, fun l' hl' => ?_⟩
  rw [hl]
  exact Nat.find_min' hex ⟨l', by omega, rfl⟩

/-- Pigeonhole on ladder times: for $f$ with values in a finite set, there are ladder times $l_1 < l_2$ with the same value of $f$. -/
lemma ladder_pair {α : Type*} [Finite α] (H : ℕ → ℕ) (f : ℕ → α) :
    ∃ l1 l2, l1 < l2 ∧ f l1 = f l2 ∧ ∀ j, l1 ≤ j → j ≤ l2 → H l1 ≤ H j := by
  have hS : {l : ℕ | ∀ l', l ≤ l' → H l ≤ H l'}.Infinite :=
    Set.infinite_of_forall_exists_gt fun a => by
      obtain ⟨l, hal, hl⟩ := ladder H a
      exact ⟨l, hl, hal⟩
  obtain ⟨x, hx, y, hy, hxy, hf⟩ :=
    hS.exists_ne_map_eq_of_mapsTo (f := f) (Set.mapsTo_univ _ _) Set.finite_univ
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact ⟨x, y, hlt, hf, fun j h1 _ => hx j h1⟩
  · exact ⟨y, x, hlt, hf.symm, fun j h1 _ => hy j h1⟩

end UE0

/-- Part 3 of the deterministic-segment lemma: if a deterministic segment is infinite, the certificate of part 2 exists. -/
theorem e0_3 {p K M' : ℕ} (G : P2Map p K M') (ξ : ℕ × ℕ) (hval : ξ.2 < p ^ (K + ξ.1) * M')
    (h : ∀ j, ¬ isChoice G ((detNext G)^[j] ξ)) : ∃ T, segCert G ξ T := by
  obtain ⟨l1, l2, h12, hc, hht⟩ :=
    UE0.ladder_pair (fun j => ((detNext G)^[j] ξ).1) (fun j => stCls G ((detNext G)^[j] ξ))
  exact ⟨l2, l1, l2, h12, le_rfl, fun j _ => h j, hc, hht⟩

end Collatz.Buchi.R3.R5E
