/- Proofs adapted from `F12` (no `sorry`). -/
import CollatzProof.Buchi.R3.H7.U_T
import CollatzProof.Buchi.R3.H7.U_E1

/-!
# The module `U_3K` of `R3/H7` (the theorem `thm3k`, every base $k \ge 2$)

The written proof for base $2^e$ (the proof for bases that are not powers of 2 read with $c = 0$, $k_1 = 1$, with steps S10 and S11 replaced by `target_pow2`),
and the written proof for bases that are not powers of 2.

**This module contains a copy without `sorry`** (depending only on the upstream `target_all` and `f1_land2`).
It is a copy of the proofs of `F1B2.lean` and `F1C.lean` of `F12`; the only changes are:
* `f1b2_core` → `f1b2_core2`: the hypothesis `NotPowTwo k` → `2 ≤ k`, `target hk` → `target_all hk` (this is the replacement of steps S10 and S11 in the written proof).
* `f1_ycons` → `f1_ycons2`: the hypothesis, `f1b2_core hk` → `f1b2_core2 hk` (two places).
* `f1_stage` → `f1_stage2`: the hypothesis, `f1_land` → `f1_land2`, `f1_ycons` → `f1_ycons2`, the `private` `f1ac_T_iter_le` →
  `h7_T_iter_le` in `Defs`.
* `thm3k` → `thm3k_all` (statement `thm3k_all_stmt`): the 5 lines making `3 ≤ k` from `hk.2 1` were deleted (they were unused).
  The first pair keeps $\delta_1 < 2$ (as in the written proof; it is a digit also for $k = 2$).


-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H7

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.F12

/-- Apply `F12.target` to the family `pre ++ α` (`α` a word of a common length, chosen for each product state of `u`).
The returned `u` begins with $p$ (`u = wv k wu p`, `wu` has $p'$ at the top), and the number continued by `α`
reaches the target $t^* = (s(\alpha_P(p)), \alpha_P(p) \bmod M)$. -/
theorem f1b2_core2 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {p : ℕ} (hp : 1 ≤ p)
    {N : DFA (ℕ × ℕ) τ} (hq : Recurrent (dstep N) (fun d => d < k) (topSt N k p))
    (M : ℕ) [NeZero M] (hkM : Nat.Coprime k M) {pre : List ℕ} (hpre : Dig k pre)
    {αP : List ℕ} (hαP : Dig k αP) {p' : ℕ} (hp' : p' < k) :
    ∃ C, ∀ F0, ∃ f u wu α, F0 ≤ f ∧ Dig k wu ∧ 1 ≤ wu.length ∧ u = wv k wu p ∧
      StartsWith k (k * p + p') u ∧ Dig k α ∧
      topSt N k (wv k α u) = topSt N k (wv k αP p) ∧
      ((wv k α u : ℕ) : ZMod M) = ((wv k αP p : ℕ) : ZMod M) ∧
      T^[C] (wv k (pre ++ α) u) = 2 ^ f := by
  have hk2 : 2 ≤ k := hk
  set δ := f1b2_stepP N k M with hδ
  set s0 : Set τ × ZMod M := (topSt N k p, (p : ZMod M)) with hs0
  have hrec : Recurrent δ (fun d => d < k) s0 := f1b2_recurrent N M hkM hq _
  obtain ⟨gD, hgD⟩ := common_length δ (fun d => d < k) ⟨0, by omega⟩ hrec
  set tstar : Set τ × ZMod M := (topSt N k (wv k αP p), ((wv k αP p : ℕ) : ZMod M)) with htstar
  have hreach : Reach δ (fun d => d < k) s0 tstar :=
    ⟨αP.reverse.length, αP.reverse, f1b2_dig_reverse hαP, rfl, f1b2_read hk2 N M hαP hp⟩
  obtain ⟨Λ, -, hΛ⟩ := hgD.2.2 tstar hreach 0
  let ι := {s : Set τ × ZMod M // ∃ n, gD ∣ n ∧ ReachIn δ (fun d => d < k) s0 n s}
  have : Nonempty ι := ⟨⟨s0, 0, dvd_zero _, [], by simp, rfl, rfl⟩⟩
  have : Finite ι := Subtype.finite
  have hΛ' : ∀ i : ι, ∃ a : List ℕ, (∀ x ∈ a, x < k) ∧ a.length = Λ ∧ a.foldl δ i.1 = tstar :=
    fun i => hΛ i.1 i.2
  choose a ha using hΛ'
  set ω : ι → List ℕ := fun i => pre ++ (a i).reverse with hω
  have hωd : ∀ i, Dig k (ω i) := fun i =>
    hpre.append (fun x hx => (ha i).1 x (List.mem_reverse.mp hx))
  have hωL : ∀ i, (ω i).length = pre.length + Λ := fun i => by
    simp [hω, (ha i).2.1]
  obtain ⟨C, hC⟩ := target_all hk ω hωd hωL (p := k * p + p') (g := gD) (ν := nd k p) (b := 1)
    (by nlinarith) hgD.1 le_rfl (by norm_num)
  refine ⟨C, fun F0 => ?_⟩
  obtain ⟨f, u, hf, hst, hnd, hT⟩ := hC F0
  obtain ⟨ω0, hω0, hu0⟩ := hst
  set wu := ω0 ++ [p'] with hwu
  have hwud : Dig k wu := hω0.append (fun x hx => by simp at hx; omega)
  have hu : u = wv k wu p := by
    rw [hu0, hwu, f1b2_wv_append]
    congr 1
    simp [wv]
  have hu1 : 1 ≤ u := hu ▸ le_trans hp (f1b2_le_wv (by omega) wu p)
  have hndu : nd k u = nd k p + wu.length := hu ▸ (topSt_wv hk2 N hwud hp).2
  have hdvd : gD ∣ wu.length := by
    rw [hndu] at hnd
    have h1 : nd k p + wu.length ≡ nd k p + 0 [MOD gD] := by rw [Nat.add_zero]; exact hnd
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ h1)
  have hi0 : ∃ n, gD ∣ n ∧ ReachIn δ (fun d => d < k) s0 n (topSt N k u, (u : ZMod M)) := by
    refine ⟨wu.length, hdvd, wu.reverse, f1b2_dig_reverse hwud, by simp, ?_⟩
    rw [hs0, hδ, f1b2_read hk2 N M hwud hp, hu]
  set i0 : ι := ⟨(topSt N k u, (u : ZMod M)), hi0⟩
  set α := (a i0).reverse with hα
  have hαd : Dig k α := fun x hx => (ha i0).1 x (List.mem_reverse.mp hx)
  have hfold := (ha i0).2.2
  have hai : a i0 = α.reverse := by rw [hα, List.reverse_reverse]
  rw [hai, show i0.1 = (topSt N k u, (u : ZMod M)) from rfl, hδ, f1b2_read hk2 N M hαd hu1,
    htstar, Prod.mk.injEq] at hfold
  refine ⟨f, u, wu, α, hf, hwud, by simp [hwu], hu, ⟨ω0, hω0, hu0⟩, hαd, hfold.1, hfold.2, ?_⟩
  have := hT i0
  simpa [hω] using this

/-! ### Step S12 and check 4: assembling the conclusion -/

/-- **The form of `F12.f1_ycons`** (steps S6 to S12 of the written proof, in `F1B2.lean` of `F12`; S9 to S11 are replaced by `F12.target`): for arbitrarily large $f$ there is $y$
that satisfies the residue returned by `F12.f1_land`, begins with $pp'$, is kept by $w$ ($y = w(V_y)$, $s(V_y) = q$; in the conclusion written $y = (w w'')(p)$,
with $R(a, y)$ derived from (11)), and reaches $2^f$ in a bounded number $C_y$ of steps. -/
theorem f1_ycons2 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {B : ℕ}
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) {p dstar : ℕ} (hp : 1 ≤ p)
    (hq : Recurrent (dstep N) (fun d => d < k) (topSt N k p))
    {g : ℕ} (hg : LoopGen (dstep N) (fun d => d < k) (topSt N k p) g)
    {F : Finset ℕ} {w : List ℕ} (hF : WellFormed k B p dstar R F w) {κ : List ℕ} (hκ : MRProp N k p κ)
    {c0 : ℕ} (hc0 : ¬ 3 ∣ k → Pin3Prop N k p c0)
    {p' R3 lx j Yx : ℕ} (hp' : p' < k) (hlx3 : Nat.Coprime lx 3) (hlx : lx ∣ k ^ j)
    (h3k : 3 ∣ k → 3 ^ R3 ∣ k ^ j) (hc0R : c0 ≤ R3)
    (hYk : Yx ≡ Nat.ofDigits k (w ++ κ) [MOD Nat.gcd (3 ^ R3 * lx) (k ^ (w.length + κ.length))])
    (hY3 : ¬ 3 ∣ k → Yx ≡ wv k w p [MOD 3 ^ c0]) :
    ∃ Cy, ∀ F0, ∃ y f, F0 ≤ f ∧ y ≡ Yx [MOD 3 ^ R3 * lx] ∧ StartsWith k (k * p + p') y ∧
      nd k y % g = (w.length + nd k p) % g ∧ (∀ a ∈ F, R y a) ∧
      (∃ w'', Dig k w'' ∧ w''.length = nd k y - nd k p - w.length ∧ 1 ≤ w''.length ∧
        y = wv k (w ++ w'') p) ∧ T^[Cy] y = 2 ^ f := by
  have hk2 : 2 ≤ k := hk
  obtain ⟨hwd, hFa, -, -⟩ := hF
  obtain ⟨hκd, hκ⟩ := hκ
  have hcop : Nat.Coprime (3 ^ R3) lx := Nat.Coprime.pow_left R3 hlx3.symm
  have hX0 : Nat.ofDigits k (w ++ κ) < k ^ (w.length + κ.length) := by
    rw [← List.length_append]
    exact Nat.ofDigits_lt_base_pow_length (by omega) (hwd.append hκd)
  -- The modulus of step S6: $3^{R_3}\lambda_x$ if $3 \mid k$, $\lambda_x$ if $3 \nmid k$.
  obtain ⟨m, hmj, hmY, hm3⟩ : ∃ m, m ∣ k ^ j ∧ Yx ≡ Nat.ofDigits k (w ++ κ) [MOD Nat.gcd m (k ^ (w.length + κ.length))] ∧
      (3 ∣ k → m = 3 ^ R3 * lx) ∧ (¬ 3 ∣ k → m = lx) := by
    by_cases h3 : 3 ∣ k
    · exact ⟨3 ^ R3 * lx, Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (h3k h3) hlx, hYk,
        fun _ => rfl, fun h => absurd h3 h⟩
    · exact ⟨lx, hlx, hYk.of_dvd (Nat.gcd_dvd_gcd_of_dvd_left _ (dvd_mul_left lx _)),
        fun h => absurd h h3, fun _ => rfl⟩
  obtain ⟨t, htj, ht⟩ := f1b2_hi hk2 hmj hX0 hmY
  set ωhi := lw k j t with hωhi
  have hωhid : Dig k ωhi := lw_dig (by omega) j t
  set ζ := κ ++ ωhi with hζ
  have hζd : Dig k ζ := hκd.append hωhid
  have hζval : Nat.ofDigits k (w ++ ζ) = Nat.ofDigits k (w ++ κ) + k ^ (w.length + κ.length) * t := by
    rw [hζ, ← List.append_assoc, Nat.ofDigits_append, hωhi, ofDigits_lw hk2, Nat.mod_eq_of_lt htj,
      List.length_append]
  have hζlen : (w ++ ζ).length = (w.length + κ.length) + j := by
    simp [hζ, hωhi, lw_length, Nat.add_assoc]
  -- A number whose low-order digits are `w ++ ζ` is $Y_x$ modulo `m`.
  have hlow : ∀ X, wv k (w ++ ζ) X ≡ Yx [MOD m] := by
    intro X
    unfold wv
    refine (f1b2_low_mod ?_).trans (hζval ▸ ht)
    rw [hζlen, pow_add]
    exact Dvd.dvd.mul_left hmj _
  -- The second half of step S6: $\tau_0$ (`MRProp`).
  obtain ⟨τ0, hτ0, hτ0q⟩ := hκ ωhi.reverse (fun x hx => hωhid x (List.mem_reverse.mp hx))
  have hζq : dsteps N τ0 ζ.reverse = topSt N k p := by
    rw [hζ, List.reverse_append]; exact hτ0q
  have hwζα : ∀ α u, wv k (w ++ ζ ++ α) u = wv k (w ++ ζ) (wv k α u) := fun α u =>
    f1b2_wv_append k (w ++ ζ) α u
  apply f1b2_finish hk2 hN hp hg hwd hFa hζd
  by_cases h3 : 3 ∣ k
  · -- $3 \mid k$: the product modulus is 1. The target is a word to $\tau_0$.
    rw [hm3.1 h3] at hlow
    obtain ⟨_, x, hx, -, ex⟩ := hτ0
    have hxd : Dig k x.reverse := fun a ha => hx a (List.mem_reverse.mp ha)
    have htopP : topSt N k (wv k x.reverse p) = τ0 := by
      rw [(topSt_wv hk2 N hxd hp).1, List.reverse_reverse]; exact ex
    obtain ⟨C, hC⟩ := f1b2_core2 hk hp hq 1 (Nat.coprime_one_right k) (hwd.append hζd) hxd hp'
    refine ⟨C, fun F0 => ?_⟩
    obtain ⟨f, u, wu, α, hf, hwud, hwu1, hu, hst, hαd, htα, -, hT⟩ := hC F0
    have hu1 : 1 ≤ u := hu ▸ le_trans hp (f1b2_le_wv (by omega) wu p)
    have hα1 : 1 ≤ wv k α u := le_trans hu1 (f1b2_le_wv (by omega) α u)
    refine ⟨f, u, wu, α, hf, hwud, hwu1, hu, hst, hαd, ?_, ?_, hT⟩
    · rw [(topSt_wv hk2 N hζd hα1).1, htα, htopP, hζq]
    · rw [hwζα]; exact hlow _
  · -- $3 \nmid k$: the product modulus is $3^{R_3}$. The target is the word of `Pin3Prop`.
    rw [hm3.2 h3] at hlow
    obtain ⟨V, hVY, hVp⟩ := f1b2_vstar h3 w hc0R (hY3 h3)
    obtain ⟨αP, hαPd, htopP, hαPV⟩ := (hc0 h3).2 R3 V τ0 ζ hζd hτ0 hζq hVp
    have hk3 : Nat.Coprime k (3 ^ R3) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
    obtain ⟨C, hC⟩ := f1b2_core2 hk hp hq (3 ^ R3) hk3 (hwd.append hζd) hαPd hp'
    refine ⟨C, fun F0 => ?_⟩
    obtain ⟨f, u, wu, α, hf, hwud, hwu1, hu, hst, hαd, htα, hvα, hT⟩ := hC F0
    have hu1 : 1 ≤ u := hu ▸ le_trans hp (f1b2_le_wv (by omega) wu p)
    have hα1 : 1 ≤ wv k α u := le_trans hu1 (f1b2_le_wv (by omega) α u)
    refine ⟨f, u, wu, α, hf, hwud, hwu1, hu, hst, hαd, ?_, ?_, hT⟩
    · rw [(topSt_wv hk2 N hζd hα1).1, htα, htopP, hζq]
    · have hm1 : wv k α u ≡ wv k αP p [MOD 3 ^ R3] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hvα
      have h3part : wv k (w ++ ζ ++ α) u ≡ Yx [MOD 3 ^ R3] := by
        rw [hwζα, f1b2_wv_append]
        refine (f1b2_wv_modEq k w (f1b2_wv_modEq k ζ hm1)).trans ?_
        rw [← f1b2_wv_append k ζ αP p]
        exact (f1b2_wv_modEq k w hαPV).trans hVY
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h3part, by rw [hwζα]; exact hlow _⟩

/-- **The form of `F12.f1_stage`** (the one-stage lemma of the written proof; assembled in `F1C.lean` of `F12` from `F12.f1_pin3`, `F12.min_rank`, `F12.common_length`, `F12.f1_land`, `F12.f1_ycons`, `F12.good_of_reach`). -/
theorem f1_stage2 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {B K : ℕ} (hK : 1 ≤ K)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (helig : ∀ x t, Eligible B K x t → R (T^[t] x) x) {p dstar : ℕ} (hp : 1 ≤ p)
    (hq : Recurrent (dstep N) (fun d => d < k) (topSt N k p)) (hd : Nat.Coprime dstar k) (hdk : dstar < k)
    {F : Finset ℕ} {w : List ℕ} (hF : WellFormed k B p dstar R F w) :
    ∃ x w', Good B x ∧ (∀ a ∈ F, a < x) ∧ (∀ a ∈ F, R x a) ∧ WellFormed k B p dstar R (insert x F) w' := by
  have hk2 : 2 ≤ k := hk
  have _ := hdk
  obtain ⟨g, hg⟩ := common_length (dstep N) (fun d => d < k) ⟨0, by omega⟩ hq
  obtain ⟨κ0, hκA, -, hκβ⟩ := min_rank (dstep N) (fun d => d < k) hq
  have hκ : MRProp N k p κ0.reverse := by
    refine ⟨fun d hd => hκA d (List.mem_reverse.mp hd), fun β hβ => ?_⟩
    obtain ⟨τ0, h1, h2⟩ := hκβ β hβ
    exact ⟨τ0, h1, by rw [List.reverse_reverse]; exact h2⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, ¬ 3 ∣ k → Pin3Prop N k p c0 := by
    by_cases h3 : 3 ∣ k
    · exact ⟨0, fun h => absurd h3 h⟩
    · obtain ⟨c0, hc⟩ := f1_pin3 hk2 h3 N hp hq
      exact ⟨c0, fun _ => hc⟩
  obtain ⟨p', R3, lx, j, Yx, Y0, Cx, hp', hlx3, hlx, h3k, hc0R, hR3, hYk, hY3, hland⟩ :=
    f1_land2 hk hK hN hp hq hd hg hF κ0.reverse hκ.1 c0
  obtain ⟨Cy, hy⟩ := f1_ycons2 hk hN hp hq hg hF hκ hc0 hp' hlx3 hlx h3k hc0R hYk hY3
  obtain ⟨y, f, hf, hyY, hyS, hynd, hyR, ⟨w'', hw''D, -, -, hyw⟩, hyT⟩ :=
    hy (Cy + Y0 + 3 * (Cx + Cy) + B)
  have hyY0 : Y0 ≤ y := by
    have h1 := h7_T_iter_le Cy y
    rw [hyT] at h1
    have h2 : 2 ^ Cy * 2 ^ Y0 ≤ 2 ^ Cy * y := by
      rw [← pow_add]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h1
    have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
    have h4 : Y0 < 2 ^ Y0 := Nat.lt_two_pow_self
    omega
  obtain ⟨x, t, hxt, hKt, htC, hxF, hxy⟩ := hland y hyY0 hyY hyS hynd
  have hgood : ∀ i, i ≤ t → Good B (T^[i] x) := by
    intro i hi
    refine good_of_reach (b := 1) (nb := 0) (f := f) (t := t - i + Cy) (C := Cx + Cy) le_rfl
      (by simp) rfl ?_ (by omega) (by omega) ?_
    · rw [← Function.iterate_add_apply, show t - i + Cy + i = Cy + t by omega,
        Function.iterate_add_apply, hxt, hyT, mul_one]
    · calc B < 2 ^ B := Nat.lt_two_pow_self
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRyx : R y x := by
    have := helig x t ⟨hKt, hgood⟩
    rwa [hxt] at this
  obtain ⟨hwD, hwF, hwh, hw3⟩ := hF
  have hylt : y < (p + 1) * k ^ (w ++ w'').length := by
    have h1 := Nat.ofDigits_lt_base_pow_length (by omega : 1 < k) (hwD.append hw''D)
    rw [hyw]
    unfold wv
    nlinarith
  refine ⟨x, w ++ w'', hgood 0 (Nat.zero_le _), fun a ha => (hxF a ha).1, fun a ha => (hxF a ha).2,
    hwD.append hw''D, ?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_insert] at ha
    rw [← hyw]
    rcases ha with rfl | ha
    · refine ⟨hgood 0 (Nat.zero_le _), ?_, hRyx⟩
      by_contra hcon
      replace hcon := not_lt.mp hcon
      have : (p + 1) * k ^ (w ++ w'').length ≤ a * (p + 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hcon
      omega
    · obtain ⟨hga, halt, -⟩ := hwF a ha
      refine ⟨hga, lt_of_lt_of_le halt (Nat.pow_le_pow_right (by omega) (by simp)), hyR a ha⟩
  · cases w with
    | nil => simp at hwh
    | cons d w => simpa using hwh
  · intro h3 hdiv
    rw [← hyw] at hdiv
    have hc1 := (hc0 h3).1
    have hm1 : y ≡ Yx [MOD 3] :=
      Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega : R3 ≠ 0)) (Nat.ModEq.of_mul_right lx hyY)
    have hm2 : Yx ≡ wv k w p [MOD 3] :=
      Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega : c0 ≠ 0)) (hY3 h3)
    have hm := hm1.trans hm2
    unfold Nat.ModEq at hm
    exact hw3 h3 (Nat.dvd_of_mod_eq_zero (by omega))

universe u in
/-- **The theorem `thm3k` (every base $k \ge 2$)** (a copy of the assembly of `thm3k` of `F12`). -/
theorem thm3k_all : thm3k_all_stmt.{u} := by
  intro τ _ k hk B K hK R N hN helig
  have hk2 : 2 ≤ k := hk
  -- A prefix `p` reaching a recurrent state (words are continued below 1)
  obtain ⟨s', ⟨n, v, hvA, -, hv⟩, hrec⟩ :=
    exists_recurrent (dstep N) (fun d => d < k) (topSt N k 1)
  have hvD : Dig k v.reverse := fun d hd => hvA d (List.mem_reverse.mp hd)
  have hp : 1 ≤ wv k v.reverse 1 := by
    unfold wv
    have := Nat.one_le_pow v.reverse.length k (by omega)
    omega
  have hps : topSt N k (wv k v.reverse 1) = s' := by
    rw [(topSt_wv hk2 N hvD le_rfl).1, List.reverse_reverse]
    exact hv
  have hq : Recurrent (dstep N) (fun d => d < k) (topSt N k (wv k v.reverse 1)) := hps ▸ hrec
  set p := wv k v.reverse 1 with hpdef
  -- The first pair `(∅, [1, δ1])`
  obtain ⟨δ1, hδ1, hδ1'⟩ : ∃ δ1, δ1 < 2 ∧ (¬ 3 ∣ k → ¬ 3 ∣ wv k [1, δ1] p) := by
    by_cases h3 : 3 ∣ k
    · exact ⟨0, by norm_num, fun h => absurd h3 h⟩
    · by_cases h0 : 3 ∣ wv k [1, 0] p
      · refine ⟨1, by norm_num, fun _ h1 => h3 ?_⟩
        have : wv k [1, 1] p = wv k [1, 0] p + k := by
          unfold wv; simp [Nat.ofDigits]; ring
        rw [this] at h1
        exact (Nat.dvd_add_right h0).mp h1
      · exact ⟨0, by norm_num, fun _ => h0⟩
  have hW0 : WellFormed k B p 1 R ∅ [1, δ1] := by
    refine ⟨?_, by simp, rfl, hδ1'⟩
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  -- Iterating the one-stage lemma
  let S := {Fw : Finset ℕ × List ℕ // WellFormed k B p 1 R Fw.1 Fw.2}
  have hstep : ∀ s : S, ∃ x w', Good B x ∧ (∀ a ∈ s.1.1, a < x) ∧ (∀ a ∈ s.1.1, R x a) ∧
      WellFormed k B p 1 R (insert x s.1.1) w' :=
    fun s => f1_stage2 hk hK hN helig hp hq (Nat.coprime_one_left k) (by omega) s.2
  choose X W' hX using hstep
  let nxt : S → S := fun s => ⟨(insert (X s) s.1.1, W' s), (hX s).2.2.2⟩
  let sq : ℕ → S := fun n => nxt^[n] ⟨(∅, [1, δ1]), hW0⟩
  have hsq : ∀ j, (sq (j + 1)).1.1 = insert (X (sq j)) (sq j).1.1 := by
    intro j
    show (nxt^[j + 1] _).1.1 = _
    rw [Function.iterate_succ_apply']
  have hmem : ∀ j i, i < j → X (sq i) ∈ (sq j).1.1 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rw [hsq j, Finset.mem_insert]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Or.inr (ih i h)
      · exact Or.inl (by rw [h])
  refine ⟨fun n => X (sq n), fun i j hij => (hX (sq j)).2.1 _ (hmem j i hij),
    fun n => (hX (sq n)).1, fun i j hij => (hX (sq j)).2.2.1 _ (hmem j i hij)⟩

end Collatz.Buchi.R3.H7
