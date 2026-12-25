/-
The module `U_TC` of `R3/R5E`.
The counterpart in the written proof: Step 1 of an upstream result on states (the image is one class on the $p$-adic side and all classes on the $M'$-adic side).
The lemmas of `U_ST.lean` are used.

Route: $x' := x + p^{K+N_p}(M'D'_l)\,t$ ($N_p := h_l - \iota_l = -\min_{m \le l}\iota_m \ge 0$, $D'_l = \prod_{m<l}d'_{s_m}$). By the lemma
`lemma1p` of `R5A` ($i = l+1$), the classes up to time $l$ are the same, and $x'_{l+1} = x_{l+1} + Q\,A'_{(l+1)}\,t$ ($Q$ is the modulus `stQ` of the image,
$A'_{(l+1)} = \prod_{m \le l}A'_{s_m}$ is coprime to $p^{K+h'}M'$). A successor $y'$ has $y' \equiv x_{l+1} \pmod Q$, so
$y' - x_{l+1} = Qw$; taking $t \ge 0$ with $A'_{(l+1)}t \equiv w \pmod{p^{K+h'}M'}$ (Bézout) gives
$x'_{l+1} \equiv y' \pmod{p^{K+h'}M'}$. The height is determined by the symbols up to time $l$, so $h_{l+1}(x') = h'$.
-/
import CollatzProof.Buchi.R3.R5E.Statements
import CollatzProof.Buchi.R3.R5E.U_ST
import CollatzProof.Buchi.R3.R5A.U_U1

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5E

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

namespace UTC

/-- The height is the difference between the level and its running minimum (the form without `toNat`). -/
theorem htSeq_eq {p K M' : ℕ} (G : P2Map p K M') (ω : ℕ → Fin (p ^ K * M')) (l : ℕ) :
    (htSeq G ω l : ℤ) =
      levSeq G ω l - (Finset.range (l + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω) := by
  have h : (Finset.range (l + 1)).inf' Finset.nonempty_range_add_one (levSeq G ω) ≤ levSeq G ω l :=
    Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_self l))
  unfold htSeq
  rw [Int.toNat_of_nonneg (by linarith)]

/-- The running minimum $\iota_l - h_l$ is at most $0$ and at most the levels for $m \le l$. -/
theorem runmin_le {p K M' : ℕ} (G : P2Map p K M') (x l : ℕ) :
    G.lev x l - (ht G x l : ℤ) ≤ 0 ∧ ∀ m ≤ l, G.lev x l - (ht G x l : ℤ) ≤ G.lev x m := by
  have he : G.lev x l - (ht G x l : ℤ) =
      (Finset.range (l + 1)).inf' Finset.nonempty_range_add_one (levSeq G (orb G x)) := by
    rw [ht, htSeq_eq, levSeq_orb]; ring
  rw [he]
  refine ⟨?_, fun m hm => ?_⟩
  · have := Finset.inf'_le (levSeq G (orb G x)) (Finset.mem_range.2 (Nat.succ_pos l))
    have h0 : levSeq G (orb G x) 0 = 0 := by simp [levSeq]
    rw [h0] at this; exact this
  · have := Finset.inf'_le (levSeq G (orb G x)) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    rwa [levSeq_orb] at this

/-- If $m \le l$, then $D'_m \mid D'_l$. -/
theorem dqProd_dvd_of_le {p K M' : ℕ} (G : P2Map p K M') (u m l : ℕ) (h : m ≤ l) :
    G.dqProd u m ∣ G.dqProd u l := by
  unfold P2Map.dqProd
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h)

/-- $\prod A'$ is coprime to $pM'$. -/
theorem apProd_coprime {p K M' : ℕ} (G : P2Map p K M') (u i : ℕ) : Nat.Coprime (G.apProd u i) (p * M') := by
  unfold P2Map.apProd
  exact Nat.Coprime.prod_left fun m _ => G.coprime_ap _

/-- The modulus of the image divides the modulus of the next state: $Q \mid p^{K+h'}M'$. -/
theorem stQ_dvd {p K M' : ℕ} (G : P2Map p K M') (ξ : ℕ × ℕ) : stQ G ξ ∣ p ^ (K + stH' G ξ) * M' := by
  unfold stQ
  have h1 : p ^ ((K : ℤ) + ξ.1 + G.iota (stCls G ξ)).toNat ∣ p ^ (K + stH' G ξ) := by
    apply Nat.pow_dvd_pow
    have := G.iota_ge (stCls G ξ)
    unfold stH'
    omega
  exact Nat.mul_dvd_mul h1 (Nat.div_dvd_of_dvd (G.dq_dvd _))

end UTC

/-- Every successor state is realized by a positive integer following the same head (the part of the image in the class $t$ is nonempty). -/
theorem trans_complete {p K M' : ℕ} (G : P2Map p K M') (x l : ℕ) (hx : 1 ≤ x) (η : ℕ × ℕ)
    (hη : η ∈ succ G (stOf G x l)) :
    ∃ x', 1 ≤ x' ∧ (∀ j ≤ l, orb G x' j = orb G x j) ∧ stOf G x' (l + 1) = η := by
  set ξ := stOf G x l with hξ
  set s := orb G x l with hs
  set h := ht G x l with hh
  have hcls : stCls G ξ = s := stCls_stOf G x l
  have hξ1 : ξ.1 = h := rfl
  set P' := p ^ (K + stH' G ξ) * M' with hP'
  set Q := stQ G ξ with hQ
  set c := stCenter G ξ with hc
  have hP'pos : 0 < P' := Nat.mul_pos (pow_pos G.prime.pos _) (by have := G.two_le_M'; omega)
  have hQP : Q ∣ P' := UTC.stQ_dvd G ξ
  -- The form of η
  have hη' := hη
  unfold succ at hη'
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hη'
  rw [Finset.mem_filter, Finset.mem_range] at hy'
  obtain ⟨hy'lt, hy'c⟩ := hy'
  -- The actual next state (trans_sound)
  set X := G.step^[l + 1] x with hX
  have hts := trans_sound G x l hx
  unfold succ at hts
  obtain ⟨y0, hy0, hy0eq⟩ := Finset.mem_image.1 hts
  rw [Finset.mem_filter, Finset.mem_range] at hy0
  have hht1 : ht G x (l + 1) = stH' G ξ := (congrArg Prod.fst hy0eq).symm
  have hy0X : y0 = X % P' := by
    have := congrArg Prod.snd hy0eq
    simp only [stOf] at this
    rw [this, hht1]
  -- y' ≡ X (mod Q)
  have hy'X : (X : ℤ) ≡ (y' : ℤ) [ZMOD (Q : ℤ)] := by
    have h1 : ((X % P' : ℕ) : ℤ) ≡ (X : ℤ) [ZMOD (Q : ℤ)] := by
      push_cast
      exact (Int.mod_modEq _ _).of_dvd (by exact_mod_cast hQP)
    have h2 : ((X % P' : ℕ) : ℤ) ≡ c [ZMOD (Q : ℤ)] := by rw [← hy0X]; exact hy0.2
    exact (h1.symm.trans h2).trans hy'c.symm
  obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.1 hy'X
  -- The depth N_p and the modulus
  obtain ⟨hmin0, hminm⟩ := UTC.runmin_le G x l
  set Np := ((h : ℤ) - G.lev x l).toNat with hNp
  have hNpz : (Np : ℤ) = (h : ℤ) - G.lev x l := Int.toNat_of_nonneg (by linarith)
  set Q0 := M' * G.dqProd x l with hQ0
  set a := G.apProd x (l + 1) with ha
  -- a is coprime to P'
  have hacop : Nat.Coprime a P' := by
    have hc0 := UTC.apProd_coprime G x (l + 1)
    have hap : Nat.Coprime a p := Nat.Coprime.coprime_dvd_right (dvd_mul_right p M') hc0
    have haM : Nat.Coprime a M' := Nat.Coprime.coprime_dvd_right (dvd_mul_left M' p) hc0
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hap) haM
  have hbez : (1 : ℤ) = (a : ℤ) * Int.gcdA (a : ℤ) (P' : ℤ) + (P' : ℤ) * Int.gcdB (a : ℤ) (P' : ℤ) := by
    have := Int.gcd_eq_gcd_ab (a : ℤ) (P' : ℤ)
    rw [Int.gcd_natCast_natCast, hacop] at this
    exact_mod_cast this
  set t0 : ℤ := Int.gcdA (a : ℤ) (P' : ℤ) * w with ht0
  have hP'z : (P' : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hP'pos)
  set t := (t0 % (P' : ℤ)).toNat with htdef
  have htz : (t : ℤ) = t0 % (P' : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hP'z)
  -- The new point
  set x' := x + p ^ (K + Np) * Q0 * t with hx'def
  have hx' : 1 ≤ x' := by omega
  have hmod : Nat.ModEq (p ^ (K + Np) * Q0) x x' := (Nat.add_mul_mod_self_left x _ t).symm
  have hQh : ∀ m < l + 1, M' * G.dqProd x m ∣ Q0 := fun m hm =>
    mul_dvd_mul_left M' (UTC.dqProd_dvd_of_le G x m l (by omega))
  have hNh : ∀ m < l + 1, -(Np : ℤ) ≤ G.lev x m := fun m hm => by
    have := hminm m (by omega); rw [hNpz]; linarith
  obtain ⟨hclsEq, hdiff⟩ := G.lemma1p Np Q0 (l + 1) x x' hx hx' hQh hNh hmod
  have hagree : ∀ j ≤ l, orb G x' j = orb G x j := fun j hj => hclsEq j (by omega)
  -- λ_{l+1} p^{K+N_p} Q_0 = Q a
  have hlev1 : G.lev x (l + 1) = G.lev x l + G.iota s := by
    simp [P2Map.lev, Finset.sum_range_succ, hs, orb]
  have hdq1 : G.dqProd x (l + 1) = G.dqProd x l * G.dq s := by
    simp [P2Map.dqProd, Finset.prod_range_succ, hs, orb]
  set ae := ((K : ℤ) + h + G.iota s).toNat with hae
  have haez : (ae : ℤ) = K + h + G.iota s := by
    rw [hae, Int.toNat_of_nonneg (by linarith [G.iota_ge s, Int.natCast_nonneg h])]
  have hQe : Q = p ^ ae * (M' / G.dq s) := by
    rw [hQ, stQ, hcls, hξ1]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  have hD0 : (G.dqProd x l : ℚ) ≠ 0 := by exact_mod_cast UU1.dqProd_ne_zero G x l
  have hd0 : (G.dq s : ℚ) ≠ 0 := by
    have := UU1.dq_pos G s; exact_mod_cast (show G.dq s ≠ 0 by omega)
  have hMd : ((M' / G.dq s : ℕ) : ℚ) * (G.dq s : ℚ) = (M' : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (G.dq_dvd s)
  have hpow : (p : ℚ) ^ (G.lev x l + G.iota s) * (p : ℚ) ^ (K + Np) = (p : ℚ) ^ ae := by
    rw [← zpow_natCast (p : ℚ) (K + Np), ← zpow_natCast (p : ℚ) ae, ← zpow_add₀ hp0]
    congr 1
    push_cast
    rw [haez, hNpz]; ring
  have hlamQ : G.lam x (l + 1) * ((p ^ (K + Np) * Q0 : ℕ) : ℚ) = ((Q * a : ℕ) : ℚ) := by
    rw [G.lam_decomp, hlev1, hdq1, hQe, hQ0]
    push_cast
    rw [← hMd, ← hpow, ha]
    field_simp
  -- x'_{l+1} = X + Q a t
  have hX' : G.step^[l + 1] x' = X + Q * a * t := by
    have h1 := hdiff (l + 1) le_rfl
    have h2 : ((x : ℕ) : ℚ) - ((x' : ℕ) : ℚ) = -(((p ^ (K + Np) * Q0 : ℕ) : ℚ) * (t : ℚ)) := by
      rw [hx'def]; push_cast; ring
    have h3 : ((G.step^[l + 1] x' : ℕ) : ℚ) = (X : ℚ) + ((Q * a : ℕ) : ℚ) * (t : ℚ) := by
      rw [h2] at h1
      rw [← hlamQ]
      linear_combination -h1
    exact_mod_cast h3
  -- The height
  have hstl : stOf G x' l = stOf G x l := stOf_congr G x' x l hx' hx hagree
  have hht' : ht G x' (l + 1) = stH' G ξ := by
    rw [ht_succ, show ht G x' l = ht G x l from congrArg Prod.fst hstl, hagree l le_rfl, ← hht1, ht_succ]
  refine ⟨x', hx', hagree, ?_⟩
  -- The residue
  have hfin : (X + Q * a * t) % P' = y' := by
    have hz : ((X + Q * a * t : ℕ) : ℤ) ≡ ((y' : ℕ) : ℤ) [ZMOD ((P' : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨(Q : ℤ) * (w * Int.gcdB (a : ℤ) (P' : ℤ) + (a : ℤ) * (t0 / (P' : ℤ))), ?_⟩
      push_cast
      rw [htz, Int.emod_def, ht0]
      linear_combination hw + (Q : ℤ) * w * hbez
    have := Int.natCast_modEq_iff.1 hz
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt hy'lt]
  show (ht G x' (l + 1), G.step^[l + 1] x' % (p ^ (K + ht G x' (l + 1)) * M')) = (stH' G ξ, y')
  rw [hht', hX']
  exact Prod.ext rfl hfin

/-- Every finite path of the successor rule is realized (induction with `trans_complete` and `stOf_congr`). -/
theorem path_realize {p K M' : ℕ} (G : P2Map p K M') (x l n : ℕ) (hx : 1 ≤ x) (ξs : ℕ → ℕ × ℕ)
    (h0 : ξs 0 = stOf G x l) (hs : ∀ i < n, ξs (i + 1) ∈ succ G (ξs i)) :
    ∃ x', 1 ≤ x' ∧ (∀ j ≤ l, orb G x' j = orb G x j) ∧ ∀ i ≤ n, stOf G x' (l + i) = ξs i := by
  induction n with
  | zero =>
    refine ⟨x, hx, fun _ _ => rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simpa using h0.symm
  | succ n ih =>
    obtain ⟨x'', hx'', hagree, hst⟩ := ih (fun i hi => hs i (by omega))
    have hmem : ξs (n + 1) ∈ succ G (stOf G x'' (l + n)) := by
      rw [hst n le_rfl]; exact hs n (by omega)
    obtain ⟨x', hx', hagree', hst'⟩ := trans_complete G x'' (l + n) hx'' (ξs (n + 1)) hmem
    refine ⟨x', hx', fun j hj => (hagree' j (by omega)).trans (hagree j hj), fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
    · rw [← hst i (by omega)]
      exact stOf_congr G x' x'' (l + i) hx' hx'' (fun j hj => hagree' j (by omega))
    · obtain rfl : i = n + 1 := by omega
      rw [← Nat.add_assoc]
      exact hst'

end Collatz.Buchi.R3.R5E
