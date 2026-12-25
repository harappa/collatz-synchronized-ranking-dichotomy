import CollatzProof.Buchi.R3.H4.Defs
import CollatzProof.Buchi.R3.H4.U_U1
import CollatzProof.Buchi.R3.H4.U_U3
import CollatzProof.Buchi.R3.H4.U_U4
import CollatzProof.Buchi.R3.H4.U_U5

/-!
# Implementation `U_U6` of `R3/H4`: the assembly for least-significant-digit alignment (`H4.densS`)

No `sorry`. Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H4.UU6`.
Upstream it uses `U_U1`, `U_U3`, `U_U5` (`U_U4` is only loaded, as through the import of `U_U5`).

The route of `lower_step` (written to fit the form of the upstream lemmas):
1. `c, v, Bc` of the rich `D`. The killing word `K' := z0 ++ [1]` (`killL_ext`), `Kv := val K'`, `V0 := val v ≥ 1`.
2. Use `steer_candidates` for all candidates `(j, q)` (`j ≤ Bc`, `q < k^j`) with the window `A = Kv k^2 + 1`, `B = Kv k^2 + 2`,
   growth `G = B k^(Bc + |v|)` (this gives `E > Bc + |v|`), and `d = 1` (`n ≥ 1`).
3. At scale `L`, for each point `X ∈ [V0 k^L, V0 k^L + k^L / B)` with `X ≡ X0 (mod 2^Nm)`,
   `z := lw k L X` and `x := val (c z ++ z ++ v) ∈ D`. The map `X ↦ x` is injective.
4. Avoid, by `exists_avoid`, the set of points whose orbit meets the exceptions `E` in the first `Mx` steps (`udzero_orbit`).
5. The orbit of the chosen `x` stays above 2 and outside `E` for `n` steps, so `T^n x ≺ x` by transitivity.
   `y := T^n x` lies in `[Kv k^m, (Kv+1) k^m)` (`m = 2 + E + L ≥ |x|`), so by `goodPtL_of_top` and
   `lrich_of_goodPtL` the set `{y | R y x}` is rich.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

namespace UU6

/-- The bound from above (integer form). -/
lemma upper_arith (P3 P2 kj kE kL V0 X q W s B Kv k2 : ℕ) (h2 : P3 * kj * V0 < B * kE * P2)
    (hq : q < kj) (hX : X < V0 * kL + W) (hBW : B * W ≤ kL) (hs : s ≤ kL) (hP2 : 1 ≤ P2)
    (hkE : 1 ≤ kE) (hB : B + 2 ≤ (Kv + 1) * k2) (hV0 : 1 ≤ V0) (hP3 : 1 ≤ P3) :
    P3 * (q + kj * X) + s < P2 * ((Kv + 1) * (k2 * kE * kL)) := by
  have e1 : P3 * (q + kj * X) < P3 * kj * (X + 1) := by nlinarith
  have e2 : P3 * kj * (X + 1) ≤ P3 * kj * V0 * kL + P3 * kj * W := by
    have : X + 1 ≤ V0 * kL + W := hX
    calc P3 * kj * (X + 1) ≤ P3 * kj * (V0 * kL + W) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have e3 : P3 * kj * V0 * kL ≤ B * kE * P2 * kL := Nat.mul_le_mul_right _ h2.le
  have e4 : P3 * kj * W ≤ B * kE * P2 * W := by
    calc P3 * kj * W ≤ P3 * kj * V0 * W := by
          apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_right _ hV0
      _ ≤ B * kE * P2 * W := Nat.mul_le_mul_right _ h2.le
  have e5 : B * kE * P2 * W ≤ kE * P2 * kL := by
    calc B * kE * P2 * W = kE * P2 * (B * W) := by ring
      _ ≤ kE * P2 * kL := Nat.mul_le_mul_left _ hBW
  have e6 : s ≤ kE * P2 * kL := by
    calc s ≤ kL := hs
      _ = 1 * 1 * kL := by ring
      _ ≤ kE * P2 * kL := Nat.mul_le_mul_right _ (Nat.mul_le_mul hkE hP2)
  have e7 : B * kE * P2 * kL + kE * P2 * kL + kE * P2 * kL ≤ P2 * ((Kv + 1) * (k2 * kE * kL)) := by
    calc B * kE * P2 * kL + kE * P2 * kL + kE * P2 * kL = (B + 2) * (kE * P2 * kL) := by ring
      _ ≤ ((Kv + 1) * k2) * (kE * P2 * kL) := Nat.mul_le_mul_right _ hB
      _ = _ := by ring
  omega

/-- The bound from below (integer form). -/
lemma lower_arith (P3 P2 kj kE kL V0 X q s A Kv k2 : ℕ) (h1 : A * kE * P2 < P3 * kj * V0)
    (hX : V0 * kL ≤ X) (hA : Kv * k2 + 1 = A) (hkL : 1 ≤ kL) :
    P2 * (Kv * (k2 * kE * kL)) < P3 * (q + kj * X) + s := by
  have e1 : P2 * (Kv * (k2 * kE * kL)) ≤ A * kE * P2 * kL := by
    rw [← hA]
    calc P2 * (Kv * (k2 * kE * kL)) = (Kv * k2) * kE * P2 * kL := by ring
      _ ≤ (Kv * k2 + 1) * kE * P2 * kL := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
  have e2 : A * kE * P2 * kL < P3 * kj * V0 * kL := Nat.mul_lt_mul_of_pos_right h1 hkL
  have e3 : P3 * kj * V0 * kL ≤ P3 * (q + kj * X) := by
    calc P3 * kj * V0 * kL = P3 * (kj * (V0 * kL)) := by ring
      _ ≤ P3 * (kj * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX)
      _ ≤ P3 * (q + kj * X) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The chain of transitivity along an orbit outside the exceptions. -/
lemma chain_off {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z) {E : Set ℕ}
    (hD : DescOff R E) (x n : ℕ) (h : ∀ i, i < n → 2 < T^[i] x ∧ T^[i] x ∉ E) :
    ∀ j, 1 ≤ j → j ≤ n → R (T^[j] x) x := by
  intro j hj1 hjn
  induction j with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hstep := hD _ (h j (by omega)).1 (h j (by omega)).2
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simpa using hstep
    · exact htrans _ _ _ hstep (ih hpos (by omega))

/-- The value of a digit word (most significant digit nonzero) is at least 1. -/
lemma one_le_ofDigits {k : ℕ} (hk : 1 ≤ k) {v : List ℕ} (hnz : NzLast v) : 1 ≤ Nat.ofDigits k v := by
  obtain ⟨hne, hl⟩ := hnz
  rw [← List.dropLast_append_getLast hne, Nat.ofDigits_append, Nat.ofDigits_singleton]
  have h1 : 1 ≤ k ^ v.dropLast.length := Nat.one_le_pow _ _ hk
  have h2 : 1 ≤ v.getLast hne := Nat.one_le_iff_ne_zero.mpr hl
  have h3 := Nat.mul_le_mul h1 h2
  omega

lemma nzLast_append {z w : List ℕ} (h : NzLast w) : NzLast (z ++ w) := by
  obtain ⟨hne, hl⟩ := h
  have hne' : z ++ w ≠ [] := by simp [hne]
  exact ⟨hne', by rw [List.getLast_append_of_ne_nil hne' hne]; exact hl⟩

lemma nzLast_one : NzLast [1] := ⟨by simp, by simp⟩

lemma dig_one {k : ℕ} (hk : 2 ≤ k) : Dig k [1] := by
  intro d hd; simp at hd; omega

/-- A digit word (most significant digit nonzero) is recovered as the digit sequence of its value. -/
lemma digits_ofDigits_nz {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hw : Dig k w) (hnz : NzLast w) :
    Nat.digits k (Nat.ofDigits k w) = w := by
  apply Nat.digits_ofDigits k (by omega) w hw
  intro h
  obtain ⟨h', hl⟩ := hnz
  exact hl

/-- The list of candidates. -/
lemma mem_cands {k Bc : ℕ} (p : ℕ × ℕ) :
    p ∈ (List.range (Bc + 1)).flatMap (fun j => (List.range (k ^ j)).map (fun q => (j, q))) ↔
      p.1 ≤ Bc ∧ p.2 < k ^ p.1 := by
  obtain ⟨j, q⟩ := p
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', q', hq', rfl, rfl⟩; exact ⟨by omega, hq'⟩
  · rintro ⟨hj, hq⟩; exact ⟨j, by omega, q, hq, rfl, rfl⟩

end UU6

open UU6

/-- One stage of pumping (least-significant-digit alignment): a rich `D` contains a point `x ∈ D` whose set below is rich. -/
theorem lower_step {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) (htrans : ∀ x y z, R x y → R y z → R x z)
    {E : Set ℕ} (hE : UDZero E) (hD : DescOff R E) {D : Set ℕ} (hDr : LRich k D) :
    ∃ x ∈ D, LRich k {y | R y x} := by
  classical
  obtain ⟨c, v, Bc, hv, hvnz, hc, hDm⟩ := hDr
  have hk1 : 1 ≤ k := by omega
  -- The killing word `K'`, the window counts `A < B`, and the growth `G`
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
  -- The scale that avoids the exceptions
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
  -- The chosen candidate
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
  -- For `n` steps the orbit stays above 2 and outside `E`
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
  have hR : R (T^[n] x) x := chain_off htrans hD x n horb n hn1 le_rfl
  -- The upper digits of `y := T^n x` are `K'`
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
  have hgp := goodPtL_of_top hk hN hK hK'd hK'nz hm hy1 hy2 hR
  exact ⟨x, hDm _ (hzd X), lrich_of_goodPtL hk hN hgp⟩

/-- Main theorem (`H4.densS`). The proof is an assembly from `no_wf_of_lrich` and `lower_step`. -/
theorem densS : densS_stmt.{u} := by
  intro σ _ k hk R N hN htrans hwf E hE hD
  exact no_wf_of_lrich hk (fun _ hDr => lower_step hk hN htrans hE hD hDr) hwf

/-- Main theorem. -/
theorem densS_pos : densS_pos_stmt.{u} := densS_pos_of_densS densS

end Collatz.Buchi.R3.H4
