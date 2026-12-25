/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_AFF`.
Proves `walkQ_affine`, `follows_of_cong`, `follows_walkBack`, `perPt_fixed`, `perPt_oddDen`, `perPt_follows` and the lemmas they use
(in the form with $\mathbb Z_2$ replaced by rationals with odd denominators). The
upstream module `U_CONG` is used, and the auxiliary lemmas of `U_CONG` (oddness of denominators) are copied into the namespace `UAFF` of this file.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_CONG
import CollatzProof.Buchi.R3.Q5UB.U_AFF

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UAFF

/-! ### Oddness of denominators (copies of the auxiliary lemmas `UCONG` of the module `U_CONG`) -/

theorem oddDen_add {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) : Odd (a + b).den :=
  Odd.of_dvd_nat (ha.mul hb) (Rat.add_den_dvd a b)

theorem oddDen_mul {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) : Odd (a * b).den :=
  Odd.of_dvd_nat (ha.mul hb) (Rat.mul_den_dvd a b)

theorem oddDen_neg {a : ℚ} (ha : Odd a.den) : Odd (-a).den := by
  rwa [Rat.neg_den]

theorem oddDen_intCast (n : ℤ) : Odd (n : ℚ).den := by
  simp

theorem oddDen_natCast (n : ℕ) : Odd (n : ℚ).den := by
  simp

theorem oddDen_inv_nat {a : ℕ} (ha : Odd a) : Odd (a : ℚ)⁻¹.den := by
  rw [Rat.inv_natCast_den]; split_ifs <;> simp_all

theorem two_pow_ne (n : ℕ) : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero

/-! ### Auxiliary facts on linear maps along a walk -/

theorem walkQ_zero {M : ℕ} (g : FMap M) (p : ℕ → Fin M) (y : ℚ) : walkQ g p 0 y = y := rfl

theorem walkQ_succ {M : ℕ} (g : FMap M) (p : ℕ → Fin M) (t : ℕ) (y : ℚ) :
    walkQ g p (t + 1) y = phiQ g (p t) (walkQ g p t y) := rfl

theorem walkBack_succ {M : ℕ} (g : FMap M) (p : ℕ → Fin M) (t : ℕ) (y : ℚ) :
    walkBack g p (t + 1) y = walkBack g p t (backQ g (p t) y) := rfl

theorem coefA_pos {M : ℕ} (g : FMap M) (s : Fin M) : 1 ≤ g.coefA s := by
  rcases h : g.br s with _ | β
  · simp [FMap.coefA, h]
  · rw [g.coefA_of h]; exact (g.F1 s β h).1

theorem coefA_ne {M : ℕ} (g : FMap M) (s : Fin M) : (g.coefA s : ℚ) ≠ 0 := by
  have := coefA_pos g s
  exact_mod_cast (show g.coefA s ≠ 0 by omega)

theorem phiQ_backQ {M : ℕ} (g : FMap M) (s : Fin M) (y : ℚ) : phiQ g s (backQ g s y) = y := by
  have := coefA_ne g s
  unfold phiQ backQ; field_simp; ring

theorem backQ_phiQ {M : ℕ} (g : FMap M) (s : Fin M) (z : ℚ) : backQ g s (phiQ g s z) = z := by
  have := coefA_ne g s
  unfold phiQ backQ; field_simp; ring

theorem cong2_refl (n : ℕ) (a : ℚ) : Cong2 n a a := by
  unfold Cong2; simp

theorem cong2_congr {n : ℕ} {a b a' b' : ℚ} (ha : a = a') (hb : b = b') (h : Cong2 n a b) : Cong2 n a' b' := by
  subst ha; subst hb; exact h

theorem walkQ_cong {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (p : ℕ → Fin (2 ^ m)) :
    ∀ (i n : ℕ) {y y' : ℚ}, Cong2 (n + i) y y' → Cong2 n (walkQ g p i y) (walkQ g p i y')
  | 0, n, y, y', h => by simpa [walkQ_zero] using h
  | i + 1, n, y, y', h => by
    have h1 := walkQ_cong g hd p i (n + 1) (y := y) (y' := y') (by rwa [show n + 1 + i = n + (i + 1) by omega])
    exact cong2_phiQ g hd (p i) h1

theorem walkQ_congr_walk {M : ℕ} (g : FMap M) {p p' : ℕ → Fin M} :
    ∀ (i : ℕ), (∀ j, j < i → p j = p' j) → ∀ y, walkQ g p i y = walkQ g p' i y
  | 0, _, y => rfl
  | i + 1, h, y => by
    rw [walkQ_succ, walkQ_succ, walkQ_congr_walk g i (fun j hj => h j (by omega)) y, h i (by omega)]

theorem oddDen_div_int (n k : ℤ) (hk : Odd k) : Odd ((n : ℚ) / k).den := by
  have h := Rat.den_dvd n k
  rw [Rat.divInt_eq_div] at h
  rcases Nat.even_or_odd ((n : ℚ) / k).den with he | ho
  · exfalso
    obtain ⟨r, hr⟩ := he
    have : (2 : ℤ) ∣ k := dvd_trans ⟨(r : ℤ), by rw [hr]; push_cast; ring⟩ h
    exact (Int.not_even_iff_odd.2 hk) (even_iff_two_dvd.2 this)
  · exact ho

/-- The backward congruence for one step (for an edge $s \to s'$, if $z \equiv s' \pmod{2^m}$ then `backQ s z ≡ s`). -/
theorem back_step {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {s s' : Fin (2 ^ m)} (he : g.Edge s s')
    {z : ℚ} (hz : Cong2 m z (((s' : ℕ) : ℕ) : ℚ)) : Cong2 m (backQ g s z) (((s : ℕ) : ℕ) : ℚ) := by
  obtain ⟨β, hβ, -, hmod⟩ := he
  obtain ⟨β', hβ', hβd⟩ := hd s
  have hββ : β' = β := by rw [hβ] at hβ'; exact (Option.some.inj hβ').symm
  subst hββ
  have hm : 1 ≤ m := by
    have := g.two_le
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at this
    · exact h0
  have hdiv : (2 : ℤ) ∣ (β'.A : ℤ) * ((s : ℕ) : ℤ) + β'.b := by
    have := g.F3 s β' hβ'; rwa [hβd] at this
  have hM : ((2 ^ m / β'.d : ℕ) : ℤ) = 2 ^ (m - 1) := by
    rw [hβd]
    have : 2 ^ m / 2 = 2 ^ (m - 1) := by
      rw [show m = (m - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]; simp
    rw [this]; push_cast; rfl
  rw [hM, hβd] at hmod
  simp only [Nat.cast_ofNat] at hmod
  have h2 : 2 * ((s' : ℕ) : ℤ) ≡ (β'.A : ℤ) * ((s : ℕ) : ℤ) + β'.b [ZMOD 2 ^ m] := by
    have := Int.ModEq.mul_left' (c := 2) hmod
    rw [Int.mul_ediv_cancel' hdiv] at this
    rwa [show (2 : ℤ) * 2 ^ (m - 1) = 2 ^ m by rw [← pow_succ']; congr 1; omega] at this
  have hc := (cong2_int_iff m _ _).2 h2
  push_cast at hc
  have h3 : Cong2 m (2 * z) (2 * (((s' : ℕ) : ℕ) : ℚ)) := cong2_mul (q := 2) (by simp) hz
  have h4 := cong2_trans h3 hc
  have hA : Odd β'.A := by
    have := coefA_odd g hd s; rw [g.coefA_of hβ'] at this; exact Nat.odd_iff.2 this
  have h5 : Cong2 m ((β'.A : ℚ)⁻¹ * (2 * z - β'.b)) ((β'.A : ℚ)⁻¹ * ((β'.A : ℚ) * ((s : ℕ) : ℚ))) := by
    apply cong2_mul (oddDen_inv_nat hA)
    unfold Cong2 at h4 ⊢
    have : (2 * z - (β'.b : ℚ) - (β'.A : ℚ) * ((s : ℕ) : ℚ)) = (2 * z - ((β'.A : ℚ) * ((s : ℕ) : ℚ) + β'.b)) := by
      ring
    rw [this]; exact h4
  have hA0 : (β'.A : ℚ) ≠ 0 := by
    have := (g.F1 s β' hβ').1; exact_mod_cast (show β'.A ≠ 0 by omega)
  refine cong2_congr ?_ ?_ h5
  · unfold backQ; rw [g.coefA_of hβ', g.coefB_of hβ']; field_simp
  · field_simp

theorem walkQ_zero_int {M : ℕ} (g : FMap M) (p : ℕ → Fin M) :
    ∀ t : ℕ, ∃ n : ℤ, (2 : ℚ) ^ t * walkQ g p t 0 = n
  | 0 => ⟨0, by simp [walkQ_zero]⟩
  | t + 1 => by
    obtain ⟨n, hn⟩ := walkQ_zero_int g p t
    refine ⟨(g.coefA (p t) : ℤ) * n + 2 ^ t * g.coefB (p t), ?_⟩
    rw [walkQ_succ]; unfold phiQ; push_cast; rw [← hn]; ring

theorem prodA_ne_pow {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L : ℕ} (hL : 1 ≤ L) (p : ℕ → Fin (2 ^ m)) :
    (g.prodA L p : ℚ) ≠ 2 ^ L := by
  intro h
  have h' : g.prodA L p = 2 ^ L := by exact_mod_cast h
  have ho := prodA_odd g hd L p
  rw [h'] at ho
  have : Even (2 ^ L) := (Nat.even_pow' (by omega)).2 even_two
  exact (Nat.not_even_iff_odd.2 ho) this

theorem loop_walk {m : ℕ} (g : FMap (2 ^ m)) {L : ℕ} {p : ℕ → Fin (2 ^ m)} (hp : g.ClosedWalk L p) (n : ℕ) :
    g.Walk n (loopExt L p) := by
  obtain ⟨hL, hcl, hw⟩ := hp
  intro i _
  unfold loopExt
  have hr : i % L < L := Nat.mod_lt _ (by omega)
  have hdm := Nat.mod_add_div i L
  rcases Nat.lt_or_ge (i % L + 1) L with h | h
  · have hi : i + 1 = (i % L + 1) + L * (i / L) := by omega
    rw [hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]; exact hw _ (by omega)
  · have he : i % L + 1 = L := by omega
    have hi : i + 1 = L + L * (i / L) := by omega
    rw [hi, Nat.add_mul_mod_self_left, Nat.mod_self, ← hcl]
    have := hw (i % L) hr
    rwa [he] at this

theorem loopExt_shift {M : ℕ} (L : ℕ) (p : ℕ → Fin M) (k : ℕ) : (fun i => loopExt L p (k * L + i)) = loopExt L p := by
  funext i; unfold loopExt; congr 1; rw [Nat.add_comm, Nat.add_mul_mod_self_right]

end UAFF

open UAFF

/-- `walkQ_affine`: $\Phi_t(y) = (\Pi_t/2^t)\,y + \Phi_t(0)$. -/
theorem walkQ_affine {M : ℕ} (g : FMap M) (p : ℕ → Fin M) (t : ℕ) (y : ℚ) :
    walkQ g p t y = (g.prodA t p : ℚ) / 2 ^ t * y + walkQ g p t 0 := by
  induction t with
  | zero => simp [walkQ_zero, FMap.prodA]
  | succ t ih =>
    rw [walkQ_succ, walkQ_succ, ih]
    unfold phiQ
    simp only [FMap.prodA, Finset.prod_range_succ]
    push_cast
    ring

/-- Splitting a composition. -/
theorem walkQ_add {M : ℕ} (g : FMap M) (p : ℕ → Fin M) (s t : ℕ) (y : ℚ) :
    walkQ g p (s + t) y = walkQ g (fun i => p (s + i)) t (walkQ g p s y) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, walkQ_succ, walkQ_succ, ih]

/-- The backward construction is a right inverse. -/
theorem walkQ_walkBack {M : ℕ} (g : FMap M) (p : ℕ → Fin M) (t : ℕ) (y : ℚ) :
    walkQ g p t (walkBack g p t y) = y := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih => rw [walkBack_succ, walkQ_succ, ih, phiQ_backQ]

/-- The rational form: following a walk for $t$ steps depends only on the class modulo $2^{t+m}$. -/
theorem follows_of_cong {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (p : ℕ → Fin (2 ^ m)) (t : ℕ) {y y' : ℚ}
    (hy : FollowsQ g p t y) (h : Cong2 (t + m) y y') : FollowsQ g p t y' := by
  intro i hi
  have h1 := walkQ_cong g hd p i m (y := y) (y' := y') (cong2_mono (by omega) h)
  exact cong2_trans (cong2_symm h1) (hy i hi)

/-- The walk followed is unique. -/
theorem follows_unique {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {p p' : ℕ → Fin (2 ^ m)} {t : ℕ} {y : ℚ}
    (h : FollowsQ g p t y) (h' : FollowsQ g p' t y) : ∀ i, i ≤ t → p i = p' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have heq := walkQ_congr_walk g i (fun j hj => ih j hj (by omega)) y
    have h1 := h i hi
    have h2 := h' i hi
    rw [heq] at h1
    exact Fin.ext (cong2_residue_unique (p i).2 (p' i).2 (cong2_symm (cong2_symm h1))
      (cong2_trans (cong2_refl _ _) h2) |> fun e => by simpa using e)

/-- The backward construction: going backward from a point in the class of the end of a walk gives a point following the walk. -/
theorem follows_walkBack {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (p : ℕ → Fin (2 ^ m)) (t : ℕ)
    (hp : g.Walk t p) {y : ℚ} (hy : Cong2 m y (((p t : ℕ) : ℕ) : ℚ)) : FollowsQ g p t (walkBack g p t y) := by
  set w := walkBack g p t y
  have key : ∀ j, j ≤ t → Cong2 m (walkQ g p (t - j) w) (((p (t - j) : ℕ) : ℕ) : ℚ) := by
    intro j
    induction j with
    | zero => intro _; simpa [w, walkQ_walkBack] using hy
    | succ j ih =>
      intro hj
      have hi : t - j = (t - (j + 1)) + 1 := by omega
      have h1 := ih (by omega)
      rw [hi] at h1
      have he := hp (t - (j + 1)) (by omega)
      have h2 := back_step g hd he h1
      rwa [walkQ_succ, backQ_phiQ] at h2
  intro i hi
  have := key (t - i) (by omega)
  rwa [show t - (t - i) = i by omega] at this

/-- Orbits in $\mathbb N$: $x \ge 1$ congruent modulo $2^{t+m}$ to a rational following a walk follows the same classes, with values from the linear formula. -/
theorem nat_follows {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (x : ℕ) (hx : 1 ≤ x) (p : ℕ → Fin (2 ^ m))
    (t : ℕ) {y : ℚ} (hy : FollowsQ g p t y) (h : Cong2 (t + m) (x : ℚ) y) :
    ∀ i, i ≤ t → g.cls (g.step^[i] x) = p i ∧ ((g.step^[i] x : ℕ) : ℚ) = walkQ g p i (x : ℚ) := by
  have hx' : FollowsQ g p t (x : ℚ) := follows_of_cong g hd p t hy (cong2_symm h)
  have hval : ∀ i, i ≤ t → ((g.step^[i] x : ℕ) : ℚ) = walkQ g p i (x : ℚ) →
      g.cls (g.step^[i] x) = p i := by
    intro i hi hv
    have hc := hx' i hi
    rw [← hv] at hc
    have hm := (cong2_nat_iff m _ _).1 hc
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt (p i).2] at hm
    exact Fin.ext hm
  intro i
  induction i with
  | zero => intro hi; exact ⟨hval 0 hi rfl, rfl⟩
  | succ i ih =>
    intro hi
    obtain ⟨hc, hv⟩ := ih (by omega)
    have hpos := Q5UB.UAFF.iter_pos m g hd x hx i
    have hq := Q5UB.UAFF.step_q m g hd (g.step^[i] x) hpos
    have hv' : ((g.step^[i + 1] x : ℕ) : ℚ) = walkQ g p (i + 1) (x : ℚ) := by
      rw [Function.iterate_succ_apply', walkQ_succ, ← hv]
      unfold phiQ
      rw [← hc]
      linarith
    exact ⟨hval (i + 1) hi hv', hv'⟩

/-- A periodic point is a fixed point of one round. -/
theorem perPt_fixed {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L : ℕ} {p : ℕ → Fin (2 ^ m)}
    (hp : ExpandingWalk g L p) : walkQ g p L (perPt g L p) = perPt g L p := by
  have hne := prodA_ne_pow g hd hp.1.1 p
  have h2 : (2 : ℚ) ^ L ≠ 0 := two_pow_ne L
  have hr : (1 : ℚ) - (g.prodA L p : ℚ) / 2 ^ L ≠ 0 := by
    intro h0
    apply hne
    field_simp at h0
    linarith
  rw [walkQ_affine]
  unfold perPt
  field_simp
  ring

/-- The denominator of a periodic point is odd. -/
theorem perPt_oddDen {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L : ℕ} {p : ℕ → Fin (2 ^ m)}
    (hp : ExpandingWalk g L p) : Odd (perPt g L p).den := by
  have hL := hp.1.1
  have hne := prodA_ne_pow g hd hL p
  obtain ⟨n, hn⟩ := walkQ_zero_int g p L
  have hodd : Odd ((2 : ℤ) ^ L - (g.prodA L p : ℤ)) := by
    have h1 : Even ((2 : ℤ) ^ L) := (Int.even_pow' (by omega)).2 even_two
    have h2 : Odd ((g.prodA L p : ℕ) : ℤ) := (Int.odd_coe_nat _).2 (prodA_odd g hd L p)
    exact Even.sub_odd h1 h2
  have : perPt g L p = (n : ℚ) / (((2 : ℤ) ^ L - (g.prodA L p : ℤ) : ℤ) : ℚ) := by
    unfold perPt
    have h2 : (2 : ℚ) ^ L ≠ 0 := two_pow_ne L
    have h3 : (2 : ℚ) ^ L - (g.prodA L p : ℚ) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    rw [← hn]
    push_cast
    field_simp
  rw [this]
  exact oddDen_div_int _ _ hodd

/-- $k$ rounds: $\Phi_{kL}(y) - \xi = (\Pi/2^L)^k(y - \xi)$. -/
theorem walkQ_loop_sub {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L : ℕ} {p : ℕ → Fin (2 ^ m)}
    (hp : ExpandingWalk g L p) (k : ℕ) (y : ℚ) :
    walkQ g (loopExt L p) (k * L) y - perPt g L p = ((g.prodA L p : ℚ) / 2 ^ L) ^ k * (y - perPt g L p) := by
  have hL := hp.1.1
  have hagree : ∀ z, walkQ g (loopExt L p) L z = walkQ g p L z :=
    walkQ_congr_walk g L (fun j hj => by unfold loopExt; rw [Nat.mod_eq_of_lt hj])
  have hone : ∀ z, walkQ g p L z - perPt g L p = (g.prodA L p : ℚ) / 2 ^ L * (z - perPt g L p) := by
    intro z
    have hf := perPt_fixed g hd hp
    rw [walkQ_affine] at hf
    rw [walkQ_affine]
    linear_combination hf
  induction k with
  | zero => simp [walkQ_zero]
  | succ k ih =>
    rw [Nat.succ_mul, walkQ_add, loopExt_shift, hagree, hone, ih, pow_succ]
    ring

/-- The inverse of $k$ rounds: $y \mapsto \xi + (2^L/\Pi)^k(y - \xi)$. -/
theorem walkBack_loop {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L : ℕ} {p : ℕ → Fin (2 ^ m)}
    (hp : ExpandingWalk g L p) (k : ℕ) (y : ℚ) :
    walkBack g (loopExt L p) (k * L) y = perPt g L p + ((2 : ℚ) ^ L / g.prodA L p) ^ k * (y - perPt g L p) := by
  have h := walkQ_loop_sub g hd hp k (walkBack g (loopExt L p) (k * L) y)
  rw [walkQ_walkBack] at h
  have hA : (g.prodA L p : ℚ) ≠ 0 := by
    have := prodA_odd g hd L p
    exact_mod_cast (show g.prodA L p ≠ 0 by rintro h0; rw [h0] at this; exact Nat.not_odd_zero this)
  have h2 : (2 : ℚ) ^ L ≠ 0 := two_pow_ne L
  rw [h, ← mul_assoc, ← mul_pow, show (2 : ℚ) ^ L / g.prodA L p * (g.prodA L p / 2 ^ L) = 1 by field_simp,
    one_pow, one_mul]
  ring

/-- A periodic point follows the closed walk forever. -/
theorem perPt_follows {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) {L : ℕ} {p : ℕ → Fin (2 ^ m)}
    (hp : ExpandingWalk g L p) (t : ℕ) : FollowsQ g (loopExt L p) t (perPt g L p) := by
  have hL := hp.1.1
  set k := t + m + 1
  have hkL : t + m + 1 ≤ k * L := by
    have : k * 1 ≤ k * L := Nat.mul_le_mul_left _ hL
    omega
  set z := walkBack g (loopExt L p) (k * L) (((p 0 : ℕ) : ℕ) : ℚ)
  have hz : FollowsQ g (loopExt L p) (k * L) z := by
    apply follows_walkBack g hd _ _ (loop_walk g hp.1 _)
    have : loopExt L p (k * L) = p 0 := by unfold loopExt; rw [Nat.mul_mod_left]
    rw [this]; exact cong2_refl _ _
  have hξ := perPt_oddDen g hd hp
  have hc : Cong2 (k * L) z (perPt g L p) := by
    have hzv : z = perPt g L p + ((2 : ℚ) ^ L / g.prodA L p) ^ k * ((((p 0 : ℕ) : ℕ) : ℚ) - perPt g L p) :=
      walkBack_loop g hd hp k _
    unfold Cong2
    have hA : Odd (g.prodA L p ^ k) := (prodA_odd g hd L p).pow
    have hA0 : (g.prodA L p : ℚ) ≠ 0 := by
      have := prodA_odd g hd L p
      exact_mod_cast (show g.prodA L p ≠ 0 by rintro h0; rw [h0] at this; exact Nat.not_odd_zero this)
    have h2 : (2 : ℚ) ^ L ≠ 0 := two_pow_ne L
    have : (z - perPt g L p) / 2 ^ (k * L) =
        ((((g.prodA L p ^ k : ℕ) : ℚ))⁻¹) * ((((p 0 : ℕ) : ℕ) : ℚ) - perPt g L p) := by
      have hAk : (g.prodA L p : ℚ) ^ k ≠ 0 := pow_ne_zero _ hA0
      have h2k : ((2 : ℚ) ^ L) ^ k ≠ 0 := pow_ne_zero _ h2
      rw [hzv, add_sub_cancel_left, mul_comm k L, pow_mul, div_pow]
      push_cast
      rw [mul_comm, mul_div_assoc, div_right_comm, div_self h2k, one_div, mul_comm]
    rw [this, sub_eq_add_neg]
    exact oddDen_mul (oddDen_inv_nat hA) (oddDen_add (oddDen_natCast _) (oddDen_neg hξ))
  have hz' : FollowsQ g (loopExt L p) (k * L - m) z := fun i hi => hz i (by omega)
  have hξf := follows_of_cong g hd (loopExt L p) (k * L - m) hz'
    (by rwa [show k * L - m + m = k * L by omega])
  exact fun i hi => hξf i (by omega)

/-- The backward construction preserves oddness of denominators. -/
theorem walkBack_oddDen {m : ℕ} (g : FMap (2 ^ m)) (hd : AllD2 g) (p : ℕ → Fin (2 ^ m)) (t : ℕ) {y : ℚ}
    (hy : Odd y.den) : Odd (walkBack g p t y).den := by
  induction t generalizing y with
  | zero => exact hy
  | succ t ih =>
    rw [walkBack_succ]
    apply ih
    have hA : Odd (g.coefA (p t)) := Nat.odd_iff.2 (coefA_odd g hd (p t))
    have : backQ g (p t) y = (g.coefA (p t) : ℚ)⁻¹ * (((2 : ℤ) : ℚ) * y + ((-g.coefB (p t) : ℤ) : ℚ)) := by
      unfold backQ; push_cast; ring
    rw [this]
    exact oddDen_mul (oddDen_inv_nat hA) (oddDen_add (oddDen_mul (oddDen_intCast _) hy) (oddDen_intCast _))

end Collatz.Buchi.R3.LevL
