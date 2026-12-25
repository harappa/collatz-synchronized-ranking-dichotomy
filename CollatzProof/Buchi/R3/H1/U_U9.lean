import CollatzProof.Buchi.R3.H1.U_U8

/-!
# `R3/H1`, module `U_U9`

The corollary (`y5_2_stmt`). Main theorems `y5_2_J` and `y5_2`.

Outline:
* In $\mathcal P(K)$ the slope of each branch is $2^{\iota(s)}$ ($1/2$ for even classes, $2^{e}$ for odd classes), so $\lambda_i = 2^{\iota_i}$.
  The level drops by at most 1 per step, so the level at the first return is exactly $-1$, and the level at the $l$-th record is $-l$.
* With $h \equiv 1$, $q_0 = 1/2$, $r = 1 - 1/(4S)$, $j = 2E_\omega + 1$, the bundle of hypotheses `PotHyp` holds
  (`overflow` follows from Bernoulli, $r^S \ge 3/4$, and $(3/4)^2 \ge 1/2$).
* Apply `psi_mod` with $N = j - 1 = 2E_\omega$ and the right alternative of `hlast` ($h$ constant), then `coeff_of_psi` and `condA''At_of_coeff`
  give a proportional rank modulo $2^{K + 2E_\omega}$.
* The equivalences of the corollary form the cycle of implications 1 ⇒ 5 ⇒ 3 ⇒ 4 ⇒ 2 ⇒ 1 (1 ⇒ 5 is `grow_of_not_sigmaFin`, 2 ⇒ 1 is infinite descent).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU9

variable {K : ℕ} (G : PMap 2 K)

lemma parity (s : Fin (2 ^ K)) : (s : ℕ) % 2 = 0 ∨ (s : ℕ) % 2 = 1 := Nat.mod_two_eq_zero_or_one _

/-- The slope of each branch is $2^{\iota}$. -/
lemma slope_eq (hP : IsPow2Mult G) (s : Fin (2 ^ K)) : G.slope s = (2 : ℚ) ^ (G.iota s) := by
  rcases parity s with hs | hs
  · have h := (hP s).1 hs
    simp [PMap.slope, PMap.iota, h]
  · obtain ⟨hd, e, hA⟩ := (hP s).2 hs
    simp [PMap.slope, PMap.iota, hd, hA]

lemma iota_ge (hP : IsPow2Mult G) (s : Fin (2 ^ K)) : -1 ≤ G.iota s := by
  rcases parity s with hs | hs
  · have h := (hP s).1 hs
    simp [PMap.iota, h]
  · obtain ⟨hd, e, hA⟩ := (hP s).2 hs
    simp [PMap.iota, hd, hA]

end UU9

section Pow2

variable {K : ℕ} (G : PMap 2 K)

lemma pow2_lam (hP : IsPow2Mult G) (u i : ℕ) : G.lam u i = (2 : ℚ) ^ (G.lev u i) := by
  induction i with
  | zero => simp [PMap.lam, PMap.lev]
  | succ i ih =>
    have e1 : G.lam u (i + 1) = G.lam u i * G.slope (G.cls (G.step^[i] u)) := by
      simp only [PMap.lam, Finset.prod_range_succ]
    have e2 : G.lev u (i + 1) = G.lev u i + G.iota (G.cls (G.step^[i] u)) := by
      simp only [PMap.lev, Finset.sum_range_succ]
    rw [e1, e2, ih, UU9.slope_eq G hP, zpow_add₀ (two_ne_zero)]

lemma pow2_iota_even (hP : IsPow2Mult G) (s : Fin (2 ^ K)) (hs : (s : ℕ) % 2 = 0) : G.iota s = -1 := by
  have h := (hP s).1 hs
  simp [PMap.iota, h]

lemma pow2_iota_odd (hP : IsPow2Mult G) (s : Fin (2 ^ K)) (hs : (s : ℕ) % 2 = 1) : 0 ≤ G.iota s := by
  obtain ⟨hd, e, hA⟩ := (hP s).2 hs
  simp [PMap.iota, hd, hA]

lemma pow2_lev_sig (hP : IsPow2Mult G) (hall : G.AllSigmaFin) (u : ℕ) (hu : 1 ≤ u) :
    G.lev u (G.sig (G.cls u)) = -1 := by
  obtain ⟨h1, hneg, hnn, -⟩ := G.sig_point hall u hu
  obtain ⟨m, hm⟩ : ∃ m, G.sig (G.cls u) = m + 1 := ⟨G.sig (G.cls u) - 1, by omega⟩
  have hadd := G.lev_add u m 1
  rw [G.lev_one] at hadd
  have hm0 : 0 ≤ G.lev u m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, G.lev_zero]
    · exact hnn m h (by omega)
  have hio := UU9.iota_ge G hP (G.cls (G.step^[m] u))
  rw [hm] at hneg ⊢
  rw [hadd] at hneg ⊢
  omega

end Pow2

namespace UU9

variable {K : ℕ} (G : PMap 2 K)

lemma recT_succ (n l : ℕ) :
    G.recT n (l + 1) = G.recT n l + G.sig (G.cls (G.step^[G.recT n l] n)) := rfl

/-- The level at the $l$-th record is $-l$. -/
lemma lev_recT_eq (hP : IsPow2Mult G) (hall : G.AllSigmaFin) (n : ℕ) (hn : 1 ≤ n) (l : ℕ) :
    G.lev n (G.recT n l) = -(l : ℤ) := by
  induction l with
  | zero => simp [PMap.recT, G.lev_zero]
  | succ l ih =>
    rw [recT_succ, G.lev_add, ih,
      pow2_lev_sig G hP hall _ (G.iterate_pos n _ hn)]
    push_cast
    ring

lemma one_le_Sbig (hall : G.AllSigmaFin) : 1 ≤ G.Sbig := by
  have h := (G.sig_spec ⟨0, G.pK_pos⟩ (hall _)).1
  exact le_trans h (Finset.le_sup (f := G.sig) (Finset.mem_univ _))

end UU9

section Pow2

variable {K : ℕ} (G : PMap 2 K)

/-- In $\mathcal P(K)$, the levels at $L < \tau_j$ are $\ge -(j-1)$. -/
lemma pow2_recT_lev (hP : IsPow2Mult G) (hall : G.AllSigmaFin) (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : 1 ≤ j)
    (l : ℕ) (hl : l < G.recT n j) : -((j : ℤ) - 1) ≤ G.lev n l := by
  induction j, hj using Nat.le_induction generalizing l with
  | base =>
    have := (G.lev_recT hall n hn 0).2.2 l (by simp [PMap.recT]) hl
    rw [UU9.lev_recT_eq G hP hall n hn 0] at this
    push_cast at this ⊢
    linarith
  | succ j hj ih =>
    by_cases h : l < G.recT n j
    · have := ih l h
      push_cast
      linarith
    · have := (G.lev_recT hall n hn j).2.2 l (by omega) hl
      rw [UU9.lev_recT_eq G hP hall n hn j] at this
      push_cast
      linarith

lemma pow2_Emax (hP : IsPow2Mult G) (hall : G.AllSigmaFin) : G.Emax = (2 : ℚ) ^ (Eomega G) := by
  have hle : ∀ c : Fin (2 ^ K), ∀ i ∈ Finset.range (G.sig c + 1),
      (G.lev (G.rep c) i).toNat ≤ Eomega G := by
    intro c i hi
    exact le_trans (Finset.le_sup (f := fun i => (G.lev (G.rep c) i).toNat) hi)
      (Finset.le_sup (f := fun c : Fin (2 ^ K) =>
        (Finset.range (G.sig c + 1)).sup fun i => (G.lev (G.rep c) i).toNat) (Finset.mem_univ c))
  apply le_antisymm
  · unfold PMap.Emax
    refine Finset.sup'_le _ _ (fun c _ => Finset.sup'_le _ _ (fun L hL => ?_))
    rw [pow2_lam G hP]
    calc (2 : ℚ) ^ (G.lev (G.rep c) L) ≤ (2 : ℚ) ^ (((G.lev (G.rep c) L).toNat : ℕ) : ℤ) :=
          zpow_le_zpow_right₀ one_le_two (Int.self_le_toNat _)
      _ = (2 : ℚ) ^ ((G.lev (G.rep c) L).toNat) := zpow_natCast _ _
      _ ≤ (2 : ℚ) ^ (Eomega G) := pow_le_pow_right₀ one_le_two (hle c L hL)
  · have hne : (Finset.univ : Finset (Fin (2 ^ K))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, G.pK_pos⟩⟩
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup _ hne (fun c : Fin (2 ^ K) =>
        (Finset.range (G.sig c + 1)).sup fun i => (G.lev (G.rep c) i).toNat)
    obtain ⟨i, hi, hci⟩ := Finset.exists_mem_eq_sup _ Finset.nonempty_range_add_one
      (fun i => (G.lev (G.rep c) i).toNat)
    have hE : Eomega G = (G.lev (G.rep c) i).toNat := by
      unfold Eomega
      rw [hc]
      exact hci
    have hin : ∀ L ∈ Finset.range (G.sig c + 1), G.lam (G.rep c) L ≤ G.Emax := by
      intro L hL
      unfold PMap.Emax
      exact le_trans (Finset.le_sup' (fun L => G.lam (G.rep c) L) hL)
        (Finset.le_sup' (fun c : Fin (2 ^ K) =>
          (Finset.range (G.sig c + 1)).sup' Finset.nonempty_range_add_one fun L => G.lam (G.rep c) L)
          (Finset.mem_univ c))
    rcases le_or_gt 0 (G.lev (G.rep c) i) with h0 | h0
    · have := hin i hi
      rw [pow2_lam G hP] at this
      rw [hE, ← zpow_natCast, Int.toNat_of_nonneg h0]
      exact this
    · have := hin 0 (by simp)
      rw [G.lam_zero] at this
      rw [hE, Int.toNat_eq_zero.mpr h0.le, pow_zero]
      exact this

/-- With $h \equiv 1$, $q_0 = 1/2$, $r = 1 - 1/(4S)$, $j = 2E_\omega + 1$, the bundle of hypotheses holds. -/
lemma pow2_potHyp (hP : IsPow2Mult G) (hall : G.AllSigmaFin) :
    G.PotHyp (fun _ => 1) (1 - 1 / (4 * (G.Sbig : ℚ))) (1 / 2) (2 * Eomega G + 1) := by
  have hS := UU9.one_le_Sbig G hall
  have hSq : (1 : ℚ) ≤ G.Sbig := by exact_mod_cast hS
  have hx0 : 0 < 1 / (4 * (G.Sbig : ℚ)) := by positivity
  have hx1 : 1 / (4 * (G.Sbig : ℚ)) ≤ 1 / 4 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  refine
    { hall := hall
      h1 := fun _ => le_rfl
      r0 := by linarith
      r1 := by linarith
      q0nn := by norm_num
      edge := ?_
      overflow := ?_
      j1 := by omega }
  · intro u hu
    rw [pow2_lam G hP, pow2_lev_sig G hP hall u hu]
    norm_num
  · have hne : (Finset.univ : Finset (Fin (2 ^ K))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, G.pK_pos⟩⟩
    rw [Finset.sup_const hne, pow2_Emax G hP hall]
    set E := Eomega G
    set S := G.Sbig
    set r : ℚ := 1 - 1 / (4 * (S : ℚ)) with hr
    -- Bernoulli: $r^S \ge 3/4$
    have hB : (3 / 4 : ℚ) ≤ r ^ S := by
      have := one_add_mul_le_pow (a := -(1 / (4 * (S : ℚ)))) (by linarith) S
      have e : (1 : ℚ) + (S : ℚ) * -(1 / (4 * (S : ℚ))) = 3 / 4 := by
        field_simp
        ring
      rw [e] at this
      rw [hr, sub_eq_add_neg]
      exact this
    have hrS : (2 * E + 1 + 1) * S = S * (2 * E + 2) := by ring
    rw [hrS, pow_mul]
    have h1 : (3 / 4 : ℚ) ^ (2 * E + 2) ≤ (r ^ S) ^ (2 * E + 2) :=
      pow_le_pow_left₀ (by norm_num) hB _
    have h2 : (1 / 2 : ℚ) ^ (E + 1) ≤ (3 / 4 : ℚ) ^ (2 * E + 2) := by
      rw [show 2 * E + 2 = 2 * (E + 1) by ring, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h3 : (1 / 2 : ℚ) ^ (2 * E + 1) * (2 : ℚ) ^ E * ((1 : ℕ) : ℚ) = (1 / 2 : ℚ) ^ (E + 1) := by
      have e2 : (1 / 2 : ℚ) ^ E * 2 ^ E = 1 := by rw [← mul_pow]; norm_num
      rw [show 2 * E + 1 = (E + 1) + E by ring, pow_add]
      push_cast
      linear_combination (1 / 2 : ℚ) ^ (E + 1) * e2
    rw [h3]
    linarith

end Pow2

namespace UU9

variable {K : ℕ} (G : PMap 2 K)

/-- 5 ⇒ 3 ($J = K + 2E_\omega$). -/
lemma condProp_of_all (hP : IsPow2Mult G) (hall : G.AllSigmaFin) : CondPropAt G (K + 2 * Eomega G) := by
  have H := pow2_potHyp G hP hall
  have hN : ∀ n, 1 ≤ n → ∀ l < G.recT n (2 * Eomega G + 1), -((2 * Eomega G : ℕ) : ℤ) ≤ G.lev n l := by
    intro n hn l hl
    have := pow2_recT_lev G hP hall n hn (2 * Eomega G + 1) (by omega) l hl
    push_cast at this ⊢
    linarith
  have hdet : ∀ n n', 1 ≤ n → 1 ≤ n' → n % 2 ^ (K + 2 * Eomega G) = n' % 2 ^ (K + 2 * Eomega G) →
      G.psi (fun _ => 1) (1 - 1 / (4 * (G.Sbig : ℚ))) (2 * Eomega G + 1) n =
        G.psi (fun _ => 1) (1 - 1 / (4 * (G.Sbig : ℚ))) (2 * Eomega G + 1) n' :=
    fun n n' hn hn' hc => G.psi_mod _ _ _ _ H (2 * Eomega G) hN (Or.inr (fun _ _ => rfl)) n n' hn hn' hc
  obtain ⟨a, ha, hd⟩ := G.coeff_of_psi _ _ _ _ H _ hdet
  exact ⟨a, G.condA''At_of_coeff _ a ha hd⟩

/-- 1 ⇒ 5. -/
lemma all_of_reach (h : ReachFinite G) : G.AllSigmaFin := by
  obtain ⟨F, hF⟩ := h
  intro c
  by_contra hc
  set t := F.sup id + 1
  obtain ⟨i, hi⟩ := hF (G.rep c + 2 ^ K * t) (by have := G.rep_pos c; omega)
  have hg := G.grow_of_not_sigmaFin c hc t i
  have hle : G.step^[i] (G.rep c + 2 ^ K * t) ≤ F.sup id := Finset.le_sup (f := id) hi
  have hpk : t ≤ 2 ^ K * t := Nat.le_mul_of_pos_left t (G.pK_pos)
  omega

/-- 2 ⇒ 1 (infinite descent). -/
lemma reach_of_condR (h : G.CondR) : ReachFinite G := by
  obtain ⟨Φ, F, hF⟩ := h
  refine ⟨F, ?_⟩
  have key : ∀ v n, Φ n = v → 1 ≤ n → ∃ i, G.step^[i] n ∈ F := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro n hv hn
      by_cases hnF : n ∈ F
      · exact ⟨0, hnF⟩
      · have hlt := hF n hn hnF
        have hpos : 1 ≤ G.step n := by simpa using G.iterate_pos n 1 hn
        obtain ⟨i, hi⟩ := ih (Φ (G.step n)) (by omega) (G.step n) rfl hpos
        exact ⟨i + 1, by rw [Function.iterate_succ_apply]; exact hi⟩
  exact fun n hn => key _ n rfl hn

end UU9

/-- The modulus $J = K + 2E_\omega$ in part 3 of the corollary. -/
theorem y5_2_J : y5_2_J_stmt := fun _ G hP hall => UU9.condProp_of_all G hP hall

/-- The corollary (`y5_2_stmt`). -/
theorem y5_2 : y5_2_stmt := by
  intro K G hP
  have hA : ReachFinite G → G.AllSigmaFin := UU9.all_of_reach G
  have hB : G.AllSigmaFin → ∃ J, CondPropAt G J := fun h => ⟨_, UU9.condProp_of_all G hP h⟩
  have hC : (∃ J, CondPropAt G J) → G.CondA' := by
    rintro ⟨J, a, hfib, hF⟩
    exact G.condA''At_to_condA' J (G.condA''At_of_prop J a hfib hF)
  have hD : G.CondA' → G.CondR := fun h => G.condA_to_condR (G.condA'_to_condA h)
  have hE : G.CondR → ReachFinite G := UU9.reach_of_condR G
  refine ⟨⟨fun h => hD (hC (hB (hA h))), hE⟩, ⟨fun h => hB (hA (hE h)), fun h => hD (hC h)⟩,
    ⟨hC, fun h => hB (hA (hE (hD h)))⟩, ⟨fun h => hA (hE (hD h)), fun h => hC (hB h)⟩, ?_⟩
  constructor
  · intro hall c _ t hl
    exact G.loop_not_sigmaFin c t hl (hall c)
  · intro hno c
    by_contra hc
    obtain ⟨c', t, hl⟩ := G.loop_of_not_sigmaFin c hc
    rcases UU9.parity c' with hs | hs
    · have h0 := hl.2.1 1 le_rfl hl.1
      rw [G.lev_one, G.cls_rep, pow2_iota_even G hP c' hs] at h0
      omega
    · exact hno c' hs t hl

end Collatz.Buchi.R3.H1
