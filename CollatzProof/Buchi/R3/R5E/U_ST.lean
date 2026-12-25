/-
The module `U_ST` of `R3/R5E`.
The counterpart in the written proof: Steps 1, 2 of an upstream result on states (in corrected form).
Contains `levSeq_orb`, `ht_succ`, `stOf_zero`, `stOf_lt`, `stCls_stOf`, `trans_sound`,
`succ_cls_inj`, `stOf_congr` (auxiliary lemmas in the namespace `UST`), and further `orb_iterate`, `succ_nonchoice`,
`choice_height`, `sigma_orb`, `sigma_shift`.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5A.U_U0

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UST

/-- The recursion for the level of a word. -/
theorem levSeq_succ {p K M' : ℕ} (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (l : ℕ) :
    levSeq G ω (l + 1) = levSeq G ω l + G.iota (ω l) := by
  simp [levSeq, Finset.sum_range_succ]

/-- The height at time 0 is 0. -/
theorem htSeq_zero {p K M' : ℕ} (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) : htSeq G ω 0 = 0 := by
  simp [htSeq, levSeq]

/-- The height is the difference between the level and its running minimum (the form without `toNat`). -/
theorem htSeq_eq {p K M' : ℕ} (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (l : ℕ) :
    (htSeq G ω l : ℤ) =
      levSeq G ω l - (Finset.range (l + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω) := by
  have h : (Finset.range (l + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω) ≤ levSeq G ω l :=
    Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_self l))
  unfold htSeq
  rw [Int.toNat_of_nonneg (by linarith)]

/-- The recursion for the height of a word, $h_{l+1} = \max(h_l + \iota(\omega_l), 0)$. -/
theorem htSeq_succ {p K M' : ℕ} (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (l : ℕ) :
    htSeq G ω (l + 1) = ((htSeq G ω l : ℤ) + G.iota (ω l)).toNat := by
  have hsplit : (Finset.range (l + 1 + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω)
      = min ((Finset.range (l + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω)) (levSeq G ω (l + 1)) := by
    simp only [Finset.range_add_one (n := l + 1)]
    rw [Finset.inf'_insert]
    exact min_comm _ _
  rw [htSeq_eq]
  show (levSeq G ω (l + 1) - (Finset.range (l + 1 + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω)).toNat = _
  rw [hsplit, levSeq_succ]
  rcases le_total ((Finset.range (l + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω))
      (levSeq G ω l + G.iota (ω l)) with h | h
  · rw [min_eq_left h]; congr 1; ring
  · rw [min_eq_right h]
    have : levSeq G ω l - (Finset.range (l + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω)
        + G.iota (ω l) ≤ 0 := by linarith
    rw [Int.toNat_of_nonpos this]; simp

/-- $d'_s \ge 1$. -/
theorem dq_pos {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : 1 ≤ G.dq s := by
  have hd := (G.F2 s).1
  have h : p ^ padicValNat p (G.br s).d * ((G.br s).d / p ^ padicValNat p (G.br s).d) = (G.br s).d :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  unfold P2Map.dq
  rcases Nat.eq_zero_or_pos ((G.br s).d / p ^ padicValNat p (G.br s).d) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

end UST

/-- The level of a word equals the level of the point (from the definitions). -/
theorem levSeq_orb {p K M' : ℕ} (G : P2Map p K M') (x l : ℕ) : levSeq G (orb G x) l = G.lev x l := rfl

/-- Shifting the symbols of a path. -/
theorem orb_iterate {p K M' : ℕ} (G : P2Map p K M') (x l j : ℕ) :
    orb G (G.step^[l] x) j = orb G x (l + j) := by
  simp only [orb]
  rw [Nat.add_comm l j, Function.iterate_add_apply]

/-- The recursion for the height, $h_{l+1} = \max(h_l + \iota(s_l), 0)$. -/
theorem ht_succ {p K M' : ℕ} (G : P2Map p K M') (x l : ℕ) :
    ht G x (l + 1) = ((ht G x l : ℤ) + G.iota (orb G x l)).toNat := UST.htSeq_succ G _ l

/-- The initial state. -/
theorem stOf_zero {p K M' : ℕ} (G : P2Map p K M') (x : ℕ) : stOf G x 0 = (0, x % (p ^ K * M')) := by
  have h0 : ht G x 0 = 0 := UST.htSeq_zero G _
  simp [stOf, h0]

/-- The residue of a state is in range. -/
theorem stOf_lt {p K M' : ℕ} (G : P2Map p K M') (x l : ℕ) :
    (stOf G x l).2 < p ^ (K + (stOf G x l).1) * M' := by
  simp only [stOf]
  apply Nat.mod_lt
  apply Nat.mul_pos (pow_pos G.prime.pos _)
  have := G.two_le_M'; omega

/-- The class of a state is the symbol of the path. -/
theorem stCls_stOf {p K M' : ℕ} (G : P2Map p K M') (x l : ℕ) : stCls G (stOf G x l) = orb G x l := by
  simp only [stCls, stOf, orb, P2Map.cls]
  ext
  simp only
  rw [pow_add, mul_assoc, mul_comm (p ^ (ht G x l)), ← mul_assoc]
  exact Nat.mod_mul_right_mod _ _ _

/-- Soundness of the one-step rule: the state of a positive integer at the next time is one of the successors of the current state. -/
theorem trans_sound {p K M' : ℕ} (G : P2Map p K M') (x l : ℕ) (hx : 1 ≤ x) :
    stOf G x (l + 1) ∈ succ G (stOf G x l) := by
  have hz : 1 ≤ G.step^[l] x := G.iterate_pos x hx l
  have hcls : stCls G (stOf G x l) = G.cls (G.step^[l] x) := stCls_stOf G x l
  have hstepl : G.step^[l + 1] x = G.step (G.step^[l] x) := Function.iterate_succ_apply' _ _ _
  have hht : ht G x (l + 1) = stH' G (stOf G x l) := by
    rw [ht_succ]; simp only [stH', hcls]; rfl
  unfold succ
  rw [Finset.mem_image]
  refine ⟨(stOf G x (l + 1)).2, ?_, ?_⟩
  swap
  · ext
    · exact hht.symm
    · rfl
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · have := stOf_lt G x (l + 1)
    rwa [show (stOf G x (l + 1)).1 = stH' G (stOf G x l) from hht] at this
  -- Congruence
  set z := G.step^[l] x with hzdef
  set s := G.cls z with hsdef
  set h := ht G x l with hhdef
  set N := p ^ (K + h) * M' with hNdef
  set w := G.step z with hwdef
  set h' := stH' G (stOf G x l) with hh'def
  have hξ : stOf G x l = (h, z % N) := rfl
  have hcls' : stCls G (h, z % N) = s := hcls
  have hy2 : (stOf G x (l + 1)).2 = w % (p ^ (K + h') * M') := by
    simp only [stOf]; rw [hht, hstepl]
  rw [hy2]
  -- The center and the modulus
  have hcen : stCenter G (stOf G x l) =
      (((G.br s).A : ℤ) * ((z % N : ℕ) : ℤ) + (G.br s).b) / ((G.br s).d : ℤ) := by
    rw [hξ]; simp only [stCenter, hcls']
  have hQ : stQ G (stOf G x l) = p ^ ((K : ℤ) + h + G.iota s).toNat * (M' / G.dq s) := by
    rw [hξ]; simp only [stQ, hcls']
  rw [hcen, hQ]
  -- Quantities
  set A := (G.br s).A with hA
  set b := (G.br s).b with hb
  set d := (G.br s).d with hd
  have hd1 : 1 ≤ d := (G.F2 s).1
  set e := padicValNat p A with he
  set v := padicValNat p d with hv
  have hAe : A = p ^ e * G.Ap s := by
    simp only [P2Map.Ap, ← hA, ← he]; exact (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hdv : d = p ^ v * G.dq s := by
    simp only [P2Map.dq, ← hd, ← hv]; exact (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hiota : G.iota s = (e : ℤ) - v := rfl
  have hge : -(K : ℤ) ≤ G.iota s := G.iota_ge s
  set a := ((K : ℤ) + h + G.iota s).toNat with hadef
  have ha : (a : ℤ) = K + h + e - v := by
    rw [hadef, Int.toNat_of_nonneg (by linarith [Int.natCast_nonneg h]), hiota]; ring
  set Q := p ^ a * (M' / G.dq s) with hQdef
  -- A N = d Q A'
  have hAN : A * N = d * Q * G.Ap s := by
    have hdq : G.dq s * (M' / G.dq s) = M' := Nat.mul_div_cancel' (G.dq_dvd s)
    rw [hAe, hdv, hNdef, hQdef]
    calc p ^ e * G.Ap s * (p ^ (K + h) * M') = p ^ (K + h + e) * M' * G.Ap s := by
          rw [pow_add p (K + h) e]; ring
      _ = p ^ (v + a) * (G.dq s * (M' / G.dq s)) * G.Ap s := by
          rw [hdq, show v + a = K + h + e by omega]
      _ = p ^ v * G.dq s * (p ^ a * (M' / G.dq s)) * G.Ap s := by rw [pow_add]; ring
  -- d w = A z + b, z = y + N t
  have hspec := (G.step_spec z hz).1
  rw [← hsdef, ← hA, ← hb, ← hd, ← hwdef] at hspec
  have hzsplit : (z : ℤ) = ((z % N : ℕ) : ℤ) + (N : ℤ) * ((z / N : ℕ) : ℤ) := by
    have := Nat.mod_add_div z N; exact_mod_cast this.symm
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hnum : (A : ℤ) * ((z % N : ℕ) : ℤ) + b =
      (d : ℤ) * ((w : ℤ) - (Q : ℤ) * ((G.Ap s : ℤ) * ((z / N : ℕ) : ℤ))) := by
    have hAN' : (A : ℤ) * (N : ℤ) = (d : ℤ) * (Q : ℤ) * (G.Ap s : ℤ) := by exact_mod_cast hAN
    have : (A : ℤ) * (z : ℤ) + b = (d : ℤ) * (w : ℤ) := hspec.symm
    rw [hzsplit] at this
    linear_combination this - ((z / N : ℕ) : ℤ) * hAN'
  rw [hnum, Int.mul_ediv_cancel_left _ hd0]
  -- w mod N' ≡ w ≡ the center (mod Q)
  have hQN' : (Q : ℤ) ∣ ((p ^ (K + h') * M' : ℕ) : ℤ) := by
    rw [hQdef]
    have h1 : p ^ a ∣ p ^ (K + h') := by
      apply Nat.pow_dvd_pow
      rw [hh'def, stH', hcls]
      show a ≤ K + ((h : ℤ) + G.iota s).toNat
      omega
    exact_mod_cast Nat.mul_dvd_mul h1 (Nat.div_dvd_of_dvd (G.dq_dvd s))
  have h1 : (((w % (p ^ (K + h') * M') : ℕ) : ℤ)) ≡ (w : ℤ) [ZMOD (Q : ℤ)] := by
    push_cast
    exact (Int.mod_modEq _ _).of_dvd hQN'
  refine h1.trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-((G.Ap s : ℤ) * ((z / N : ℕ) : ℤ)), by ring⟩

/-- Successors are distinguished by their classes (in corrected form: a successor state is determined by the current state and the next class). -/
theorem succ_cls_inj {p K M' : ℕ} (G : P2Map p K M') (ξ η η' : ℕ × ℕ) (hη : η ∈ succ G ξ) (hη' : η' ∈ succ G ξ)
    (hc : stCls G η = stCls G η') : η = η' := by
  unfold succ at hη hη'
  rw [Finset.mem_image] at hη hη'
  obtain ⟨y1, hy1, rfl⟩ := hη
  obtain ⟨y2, hy2, rfl⟩ := hη'
  rw [Finset.mem_filter, Finset.mem_range] at hy1 hy2
  set s := stCls G ξ with hs
  set h' := stH' G ξ with hh'
  have hc' : y1 % (p ^ K * M') = y2 % (p ^ K * M') := by
    have := congrArg Fin.val hc
    simpa [stCls, P2Map.cls] using this
  -- Congruent modulo Q
  have hQ : y1 ≡ y2 [MOD stQ G ξ] := Int.natCast_modEq_iff.1 (hy1.2.trans hy2.2.symm)
  have hM : y1 ≡ y2 [MOD p ^ K * M'] := hc'
  -- p^(K+h') ∣ the difference, M' ∣ the difference
  have hpK : y1 ≡ y2 [MOD p ^ (K + h')] := by
    rcases le_or_gt 0 ((ξ.1 : ℤ) + G.iota s) with h0 | h0
    · have ha : ((K : ℤ) + ξ.1 + G.iota s).toNat = K + h' := by
        rw [hh', stH', ← hs]; omega
      have : p ^ (K + h') ∣ stQ G ξ := by
        rw [stQ, ← hs, ha]; exact Dvd.intro _ rfl
      exact Nat.ModEq.of_dvd this hQ
    · have : h' = 0 := by rw [hh', stH', ← hs]; omega
      rw [this, Nat.add_zero]
      exact Nat.ModEq.of_dvd (Dvd.intro _ rfl) hM
  have hM' : y1 ≡ y2 [MOD M'] := Nat.ModEq.of_dvd (Dvd.intro_left _ rfl) hM
  have hcop : Nat.Coprime (p ^ (K + h')) M' := Nat.Coprime.pow_left _ G.copM'
  have hall : y1 ≡ y2 [MOD p ^ (K + h') * M'] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hpK, hM'⟩
  have : y1 = y2 := by
    have := hall
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hy1.1, Nat.mod_eq_of_lt hy2.1] at this
  rw [this]

/-- A state that is not a choice point has exactly one successor, `detNext`. -/
theorem succ_nonchoice {p K M' : ℕ} (G : P2Map p K M') (ξ : ℕ × ℕ) (h : ¬ isChoice G ξ) :
    succ G ξ = {detNext G ξ} := by
  unfold isChoice at h
  simp only [not_or, not_lt] at h
  obtain ⟨hdq, hnn⟩ := h
  set s := stCls G ξ with hs
  have hdq1 : G.dq s = 1 := le_antisymm hdq (UST.dq_pos G s)
  have hK : ((K : ℤ) + ξ.1 + G.iota s).toNat = K + stH' G ξ := by
    rw [stH', ← hs]; omega
  have hQ : stQ G ξ = p ^ (K + stH' G ξ) * M' := by
    rw [stQ, ← hs, hK, hdq1, Nat.div_one]
  set P := p ^ (K + stH' G ξ) * M' with hP
  have hPpos : 0 < P := Nat.mul_pos (pow_pos G.prime.pos _) (by have := G.two_le_M'; omega)
  have hPz : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hPpos
  set c := stCenter G ξ with hc
  have hc0 : 0 ≤ c % (P : ℤ) := Int.emod_nonneg _ (ne_of_gt hPz)
  have hc1 : c % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos _ hPz
  have hfilt : (Finset.range P).filter (fun y' : ℕ => ((y' : ℕ) : ℤ) ≡ c [ZMOD (stQ G ξ : ℤ)])
      = {(c % (P : ℤ)).toNat} := by
    ext y'
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hQ]
    constructor
    · rintro ⟨hy, hmod⟩
      have hy' : ((y' : ℕ) : ℤ) % (P : ℤ) = ((y' : ℕ) : ℤ) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy)
      have : ((y' : ℕ) : ℤ) = c % (P : ℤ) := by
        rw [← hy']; exact hmod
      omega
    · intro hy
      have hcast : (((c % (P : ℤ)).toNat : ℕ) : ℤ) = c % (P : ℤ) := Int.toNat_of_nonneg hc0
      refine ⟨?_, ?_⟩
      · have : ((y' : ℕ) : ℤ) < (P : ℤ) := by rw [hy, hcast]; exact hc1
        exact_mod_cast this
      · rw [hy, hcast]
        exact Int.mod_modEq c (P : ℤ)
  unfold succ detNext
  rw [← hP, hfilt, Finset.image_singleton]

/-- A choice point of the descending type has height less than $K$ ($\iota \ge -v \ge -K$). -/
theorem choice_height {p K M' : ℕ} (G : P2Map p K M') (ξ : ℕ × ℕ)
    (h : (ξ.1 : ℤ) + G.iota (stCls G ξ) < 0) : ξ.1 < K := by
  have := G.iota_ge (stCls G ξ)
  omega

/-- A state is determined by the word: if the symbols up to time $l$ agree, the states at time $l$ agree. -/
theorem stOf_congr {p K M' : ℕ} (G : P2Map p K M') (x x' l : ℕ) (hx : 1 ≤ x) (hx' : 1 ≤ x')
    (h : ∀ j ≤ l, orb G x j = orb G x' j) : stOf G x l = stOf G x' l := by
  induction l with
  | zero =>
    rw [stOf_zero, stOf_zero]
    have := congrArg Fin.val (h 0 le_rfl)
    simp only [orb, P2Map.cls, Function.iterate_zero, id] at this
    rw [this]
  | succ n ih =>
    have ih' := ih (fun j hj => h j (by omega))
    have h1 := trans_sound G x n hx
    have h2 := trans_sound G x' n hx'
    rw [ih'] at h1
    apply succ_cls_inj G _ _ _ h1 h2
    rw [stCls_stOf, stCls_stOf]
    exact h (n + 1) le_rfl

/-- The symbols of the path of a positive integer are in $\Sigma_g$. -/
theorem sigma_orb {p K M' : ℕ} (G : P2Map p K M') (x : ℕ) (hx : 1 ≤ x) : InSigma G (orb G x) :=
  fun _ => ⟨x, hx, fun _ _ => rfl⟩

/-- $\Sigma_g$ is closed under $S$. -/
theorem sigma_shift {p K M' : ℕ} (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (h : InSigma G ω) :
    InSigma G (shiftSeq ω) := by
  intro n
  obtain ⟨x, hx, hω⟩ := h (n + 1)
  refine ⟨G.step^[1] x, G.iterate_pos x hx 1, fun l hl => ?_⟩
  rw [orb_iterate, Nat.add_comm 1 l]
  exact hω (l + 1) (by omega)

end Collatz.Buchi.R3.R5E
