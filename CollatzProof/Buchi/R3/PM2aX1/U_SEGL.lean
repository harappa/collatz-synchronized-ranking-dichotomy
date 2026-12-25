import CollatzProof.Buchi.R3.PM2aX1.Statements
import CollatzProof.Buchi.R3.H4.U_U6
import CollatzProof.Buchi.R3.PM2aX1.U_ORB

/-!
# Module `U_SEGL` of `R3/PM2aX1`

`PM2aX1.x11` and corollaries (`lower_step_segE`, a copy of `H4.lower_step` with the line `chain_off htrans hD` replaced by one application of (Seg↑$_E$)).
No `sorry`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.PM2aX1

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

section USEGL

open Collatz.Buchi.R3.H4 Collatz.Buchi.R3.H4.UU6

/-- One stage of the pumping (least-significant-digit alignment): for a rich `D`, there is a point `x ∈ D` whose lower set is rich. -/
theorem lower_step_segE {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) {E : Set ℕ} (hE : H4.UDZero E)
    (hseg : SegUpE R E) {D : Set ℕ} (hDr : H4.LRich k D) :
    ∃ x ∈ D, H4.LRich k {y | R y x} := by
  classical
  obtain ⟨c, v, Bc, hv, hvnz, hc, hDm⟩ := hDr
  have hk1 : 1 ≤ k := by omega
  -- the killing word `K'`, the window numbers `A < B`, and the growth `G`
  obtain ⟨z0, hz0, hK⟩ := killL_ext N [1] (dig_one hk) nzLast_one
  have hK'd : Dig k (z0 ++ [1]) := hz0.append (dig_one hk)
  have hK'nz : NzLast (z0 ++ [1]) := nzLast_append nzLast_one
  set Kv := Nat.ofDigits k (z0 ++ [1]) with hKv
  set V0 := Nat.ofDigits k v with hV0def
  have hV0 : 1 ≤ V0 := one_le_ofDigits hk1 hvnz
  set A := Kv * k ^ 2 + 1 with hA
  set B := Kv * k ^ 2 + 2 with hB
  set G := B * k ^ (Bc + v.length) with hG
  set cands : List (ℕ × ℕ) :=
    (List.range (Bc + 1)).flatMap (fun j => (List.range (k ^ j)).map (fun q => (j, q))) with hcands
  have hcl : ∀ p ∈ cands, p.2 < k ^ p.1 := fun p hp => ((mem_cands p).mp hp).2
  obtain ⟨Nm, X0, hst⟩ := steer_candidates hk cands hcl V0 A B G 1 hV0 (by omega) (by omega)
  have hst' : ∀ p : ℕ × ℕ, ∃ n e s E' : ℕ, p ∈ cands → (1 ≤ n ∧ G * 2 ^ n ≤ 3 ^ e ∧
      A * k ^ E' * 2 ^ n < 3 ^ e * k ^ p.1 * V0 ∧ 3 ^ e * k ^ p.1 * V0 < B * k ^ E' * 2 ^ n ∧
      ∀ X, X ≡ X0 [MOD 2 ^ Nm] →
        2 ^ n * T^[n] (p.2 + k ^ p.1 * X) = 3 ^ e * (p.2 + k ^ p.1 * X) + s) := by
    intro p
    by_cases hp : p ∈ cands
    · obtain ⟨n, e, s, E', h1, h2, h3, h4, h5⟩ := hst p hp
      exact ⟨n, e, s, E', fun _ => ⟨h1, h2, h3, h4, fun X hX => (h5 X hX).1⟩⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hp⟩
  choose nf ef sf Ef hP using hst'
  set Mx := cands.toFinset.sup nf + 1 with hMx
  set Sx := cands.toFinset.sup sf with hSx
  have hnM : ∀ p ∈ cands, nf p < Mx := fun p hp =>
    Nat.lt_succ_of_le (Finset.le_sup (f := nf) (List.mem_toFinset.mpr hp))
  have hsS : ∀ p ∈ cands, sf p ≤ Sx := fun p hp => Finset.le_sup (f := sf) (List.mem_toFinset.mpr hp)
  -- the scale avoiding the exceptions
  have hQ1 : 1 ≤ B * 2 ^ Nm := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨L0, hL0⟩ := exists_avoid hk (udzero_orbit hE Mx) (2 * (B * 2 ^ Nm)) (Bc + v.length)
    (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = L0 + 2 * (B * 2 ^ Nm) + Sx + 3 * 2 ^ Mx := ⟨_, rfl⟩
  have hkL : L < k ^ L := Nat.lt_pow_self (by omega)
  have hPc := count_progression (V0 * k ^ L) (k ^ L / B) (2 ^ Nm) X0 Nat.one_le_two_pow
  have hW : k ^ L / B ≤ k ^ L := Nat.div_le_self _ _
  have hBW : B * (k ^ L / B) ≤ k ^ L := Nat.mul_div_le (k ^ L) B
  have hzd : ∀ X, Dig k (lw k L X) := fun X => lw_dig hk1 L X
  have hwin : ∀ X, V0 * k ^ L ≤ X → X < V0 * k ^ L + k ^ L / B →
      Nat.ofDigits k (lw k L X ++ v) = X := by
    intro X h1 h2
    have hdiv : X / k ^ L = V0 := Nat.div_eq_of_lt_le h1 (by rw [add_mul, one_mul]; omega)
    rw [Nat.ofDigits_append, lw_length, ofDigits_lw hk, ← hV0def, ← hdiv, Nat.mod_add_div]
  have hxfe : ∀ X, V0 * k ^ L ≤ X → X < V0 * k ^ L + k ^ L / B →
      Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v) =
        Nat.ofDigits k (c (lw k L X)) + k ^ (c (lw k L X)).length * X := by
    intro X h1 h2
    rw [List.append_assoc, Nat.ofDigits_append, hwin X h1 h2]
  have hxdig : ∀ X, Dig k (c (lw k L X) ++ lw k L X ++ v) := fun X =>
    ((hc _ (hzd X)).1.append (hzd X)).append hv
  have hxnz : ∀ X, NzLast (c (lw k L X) ++ lw k L X ++ v) := fun X => nzLast_append hvnz
  have hxlen : ∀ X, (c (lw k L X) ++ lw k L X ++ v).length ≤ L + (Bc + v.length) := by
    intro X
    have := (hc _ (hzd X)).2
    simp only [List.length_append, lw_length]; omega
  have hxlt : ∀ X, Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v) < k ^ (L + (Bc + v.length)) := by
    intro X
    calc Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v)
        < k ^ (c (lw k L X) ++ lw k L X ++ v).length :=
          Nat.ofDigits_lt_base_pow_length (by omega) (hxdig X)
      _ ≤ k ^ (L + (Bc + v.length)) := Nat.pow_le_pow_right hk1 (hxlen X)
  have hinj : Set.InjOn (fun X => Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v))
      ((Finset.Ico (V0 * k ^ L) (V0 * k ^ L + k ^ L / B)).filter (fun X => X ≡ X0 [MOD 2 ^ Nm])) := by
    intro X hX X' hX' heq
    obtain ⟨hXI, -⟩ := Finset.mem_filter.mp hX
    obtain ⟨hX1, hX2⟩ := Finset.mem_Ico.mp hXI
    obtain ⟨hXI', -⟩ := Finset.mem_filter.mp hX'
    obtain ⟨hX1', hX2'⟩ := Finset.mem_Ico.mp hXI'
    have hd := congrArg (Nat.digits k) heq
    simp only at hd
    rw [digits_ofDigits_nz hk (hxdig X) (hxnz X), digits_ofDigits_nz hk (hxdig X') (hxnz X')] at hd
    have hlen := congrArg List.length hd
    simp only [List.length_append, lw_length] at hlen
    rw [List.append_assoc, List.append_assoc] at hd
    obtain ⟨-, h2⟩ := List.append_inj hd (by omega)
    rw [← hwin X hX1 hX2, ← hwin X' hX1' hX2', h2]
  have hFc := Finset.card_image_of_injOn hinj
  have hbig : k ^ L ≤ 2 * (B * 2 ^ Nm) *
      (((Finset.Ico (V0 * k ^ L) (V0 * k ^ L + k ^ L / B)).filter
        (fun X => X ≡ X0 [MOD 2 ^ Nm])).image
          (fun X => Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v))).card := by
    rw [hFc]
    have hWQ : k ^ L / B / 2 ^ Nm = k ^ L / (B * 2 ^ Nm) := Nat.div_div_eq_div_mul _ _ _
    rw [hWQ] at hPc
    have h2Q : 2 * (B * 2 ^ Nm) ≤ k ^ L := by omega
    have hdm := Nat.div_add_mod (k ^ L) (B * 2 ^ Nm)
    have hml := Nat.mod_lt (k ^ L) (show 0 < B * 2 ^ Nm by omega)
    have hm2 := Nat.mul_le_mul_left (2 * (B * 2 ^ Nm)) hPc
    have e : 2 * (B * 2 ^ Nm) * (k ^ L / (B * 2 ^ Nm)) = 2 * ((B * 2 ^ Nm) * (k ^ L / (B * 2 ^ Nm))) := by
      ring
    omega
  obtain ⟨x, hxF, hxS⟩ := hL0 L (by omega) _ hbig (fun x hx => by
    obtain ⟨X, -, rfl⟩ := Finset.mem_image.mp hx; exact hxlt X)
  obtain ⟨X, hXP, rfl⟩ := Finset.mem_image.mp hxF
  obtain ⟨hXI, hXmod⟩ := Finset.mem_filter.mp hXP
  obtain ⟨hXa, hXb⟩ := Finset.mem_Ico.mp hXI
  -- the chosen candidate
  have hcz := hc _ (hzd X)
  have hp : ((c (lw k L X)).length, Nat.ofDigits k (c (lw k L X))) ∈ cands :=
    (mem_cands _).mpr ⟨hcz.2, Nat.ofDigits_lt_base_pow_length (by omega) hcz.1⟩
  obtain ⟨hn1, hGe, hlo, hhi, hfor⟩ := hP _ hp
  have hT := hfor X hXmod
  simp only at hT hlo hhi
  rw [← hxfe X hXa hXb] at hT
  set pp : ℕ × ℕ := ((c (lw k L X)).length, Nat.ofDigits k (c (lw k L X))) with hpp
  set x := Nat.ofDigits k (c (lw k L X) ++ lw k L X ++ v) with hxdef
  have hxeq : x = Nat.ofDigits k (c (lw k L X)) + k ^ (c (lw k L X)).length * X := hxfe X hXa hXb
  set n := nf pp with hn
  set e := ef pp with he
  set s := sf pp with hs
  set E' := Ef pp with hE'
  have hnMx : n < Mx := hnM pp hp
  have hsL : s ≤ k ^ L := by have := hsS pp hp; omega
  -- `E' > Bc + |v|`
  have hE'big : Bc + v.length < E' := by
    have hkjV : 1 ≤ k ^ (c (lw k L X)).length * V0 :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ hk1) hV0
    have h1 : B * 2 ^ n * k ^ (Bc + v.length) < B * 2 ^ n * k ^ E' := by
      calc B * 2 ^ n * k ^ (Bc + v.length) = G * 2 ^ n * 1 := by rw [hG]; ring
        _ ≤ G * 2 ^ n * (k ^ (c (lw k L X)).length * V0) := Nat.mul_le_mul_left _ hkjV
        _ ≤ 3 ^ e * (k ^ (c (lw k L X)).length * V0) := Nat.mul_le_mul_right _ hGe
        _ = 3 ^ e * k ^ (c (lw k L X)).length * V0 := by ring
        _ < B * k ^ E' * 2 ^ n := hhi
        _ = B * 2 ^ n * k ^ E' := by ring
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    exact (Nat.pow_lt_pow_iff_right (by omega)).mp h2
  -- the orbit stays above 2 and outside `E` for `n` steps
  have hxge : k ^ L ≤ x := by
    rw [hxeq]
    have : k ^ L ≤ X := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hXa
    have : X ≤ k ^ (c (lw k L X)).length * X := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have horb : ∀ i, i < n → 2 < T^[i] x ∧ T^[i] x ∉ E := by
    intro i hi
    constructor
    · have h1 := AutoWF.le_two_pow_T_iter i x
      have h2 : 2 ^ i ≤ 2 ^ Mx := Nat.pow_le_pow_right (by norm_num) (by omega)
      by_contra hle
      push Not at hle
      have h3 : 2 ^ i * T^[i] x ≤ 2 ^ i * 2 := Nat.mul_le_mul_left _ hle
      have h4 : 1 ≤ 2 ^ Mx := Nat.one_le_two_pow
      omega
    · intro hin; exact hxS ⟨i, by omega, hin⟩
  -- the top digits of `y := T^n x` are `K'`
  have hm : (Nat.digits k x).length ≤ 2 + E' + L := by
    rw [Nat.digits_length_le_iff (by omega)]
    calc x < k ^ (L + (Bc + v.length)) := hxlt X
      _ ≤ k ^ (2 + E' + L) := Nat.pow_le_pow_right hk1 (by omega)
  have hkm : k ^ (2 + E' + L) = k ^ 2 * k ^ E' * k ^ L := by rw [pow_add, pow_add]
  have hy1 : Kv * k ^ (2 + E' + L) ≤ T^[n] x := by
    have h := lower_arith (3 ^ e) (2 ^ n) (k ^ (c (lw k L X)).length) (k ^ E') (k ^ L) V0 X
      (Nat.ofDigits k (c (lw k L X))) s A Kv (k ^ 2) hlo hXa rfl (Nat.one_le_pow _ _ (by omega))
    rw [← hxeq, ← hT, ← hkm] at h
    exact (Nat.lt_of_mul_lt_mul_left h).le
  have hy2 : T^[n] x < (Kv + 1) * k ^ (2 + E' + L) := by
    have hk2 : 4 ≤ k ^ 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    have h := upper_arith (3 ^ e) (2 ^ n) (k ^ (c (lw k L X)).length) (k ^ E') (k ^ L) V0 X
      (Nat.ofDigits k (c (lw k L X))) (k ^ L / B) s B Kv (k ^ 2) hhi
      (Nat.ofDigits_lt_base_pow_length (by omega) hcz.1) hXb hBW hsL Nat.one_le_two_pow
      (Nat.one_le_pow _ _ (by omega)) (by rw [add_mul, one_mul]; omega) hV0
      (Nat.one_le_pow _ _ (by norm_num))
    rw [← hxeq, ← hT, ← hkm] at h
    exact Nat.lt_of_mul_lt_mul_left h
  -- one application of (Seg↑_E) (the only place that differs from `H4.lower_step`)
  have hKv1 : 1 ≤ Kv := one_le_ofDigits hk1 hK'nz
  have hasc : x < T^[n] x := by
    have h1 : x < k ^ (2 + E' + L) :=
      lt_of_lt_of_le (hxlt X) (Nat.pow_le_pow_right hk1 (by omega))
    have h2 : k ^ (2 + E' + L) ≤ Kv * k ^ (2 + E' + L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hR : R (T^[n] x) x := hseg x n hn1 horb hasc
  have hgp := goodPtL_of_top hk hN hK hK'd hK'nz hm hy1 hy2 hR
  exact ⟨x, hDm _ (hzd X), lrich_of_goodPtL hk hN hgp⟩


end USEGL


/-- **`PM2aX1.x11`**. The proof is assembled from `H4.no_wf_of_lrich` and `lower_step_segE`. -/
theorem x11 : x11_stmt.{u} := by
  intro τ _ k hk R N hN hwf E hE hseg
  exact H4.no_wf_of_lrich hk (fun _ hDr => lower_step_segE hk hN hE hseg hDr) hwf

/-- `PM2aX1.x11` with `E = ∅`: `F34.autoWFSegUp_stmt`. -/
theorem x11_empty : x11_empty_stmt.{u} := by
  intro τ _ k hk R N hN hwf hseg
  exact x11 hk hN hwf ∅ H4.udzero_empty ((segUpE_empty_iff R).mpr hseg)

/-- **`PM2aX1.x13`**: with `E = EUp R`, (Seg↑$_E$) holds automatically (`segUpE_EUp`). -/
theorem x13 : x13_stmt.{u} := by
  intro τ _ k hk R N hN hwf hE
  exact x11 hk hN hwf (EUp R) hE (segUpE_EUp R)

/-- **`H4.densS` in `PM2aX1.x14*` (b)**. -/
theorem x14b_densS : x14b_densS_stmt.{u} := by
  intro h11 σ _ k hk R N hN htrans hwf E hE hD
  exact h11 hk hN hwf E hE (x14a R E htrans hD)

/-- **Theorem A in `PM2aX1.x14*` (b)** (`E = ∅`). -/
theorem x14b_thmA : x14b_thmA_stmt.{u} := by
  intro h11 τ _ k hk R N hN htrans hwf hdesc
  refine h11 hk hN hwf ∅ H4.udzero_empty (x14a R ∅ htrans ?_)
  intro n hn _
  exact hdesc n hn

/-- **The core of `PM2aX1.x15*` (c) (least-significant-digit alignment)**: `segUp_iff_MUp` and `x11_empty`. -/
theorem x15c_core_low : x15c_core_low_stmt.{u} := by
  intro τ _ k hk R N hN hwf hM
  exact x11_empty hk hN hwf ((segUp_iff_MUp R).mpr hM)

end Collatz.Buchi.R3.PM2aX1
