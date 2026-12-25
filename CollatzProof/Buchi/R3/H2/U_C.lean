import CollatzProof.Buchi.R3.H2.Defs
import CollatzProof.Buchi.R3.H2.U_A1
import CollatzProof.Buchi.R3.H2.U_A2
import CollatzProof.Buchi.R3.H2.U_B
import CollatzProof.Buchi.R3.C.Main

/-!
# Implementation of module `U_C`: Proposition `prop:sharp-g` and the running text

Upstream: `U_A1` (`rec_pow2_y/x`), `U_A2` (`rec_tOne_lt` and the arithmetic of $t$),
`U_B` (`mersenne_of_agree`). The residues of the left band are `R3.C.rec_ymod`. Internal lemmas are in `Collatz.Buchi.R3.H2.UC`.

Automaticity is the union over the pairs of $\theta$-classes: within a class the comparison is `<` for classes
0 and 3, false for class 1 ($\varphi = 0$), and for class 2 $2^{t(y)}-1 < 2^{t(x)}-1 \iff t(y) < t(x)$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H2

open Collatz.Buchi Collatz.SyncDicho Collatz.Buchi.R3.F34

universe u

namespace UC

/-- `2 m` is a power of 2 if and only if `m` is a power of 2. -/
lemma isPow2_two_mul (m : ℕ) : IsPow2 (2 * m) ↔ IsPow2 m := by
  constructor
  · rintro ⟨e, he⟩
    rcases e with _ | e
    · rw [pow_zero] at he; omega
    · exact ⟨e, by rw [pow_succ] at he; omega⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e + 1, by rw [pow_succ]; ring⟩

/-- The only odd power of 2 is 1. -/
lemma isPow2_odd (n : ℕ) (hn : n % 2 = 1) : IsPow2 n ↔ n = 1 := by
  constructor
  · rintro ⟨e, rfl⟩
    rcases e with _ | e
    · rfl
    · rw [pow_succ] at hn; omega
  · rintro rfl
    exact ⟨0, rfl⟩

/-- The four cases of $\theta$ and $\varphi$ (disjoint and covering everything). -/
lemma theta_cases (n : ℕ) :
    (IsPow2 n ∧ thetaG n = 0 ∧ phiG n = n) ∨
      (n % 4 = 1 ∧ n ≠ 1 ∧ thetaG n = 1 ∧ phiG n = 0) ∨
      (n % 4 = 3 ∧ thetaG n = 2 ∧ phiG n = 2 ^ tOne n - 1) ∨
      (n % 2 = 0 ∧ ¬ IsPow2 n ∧ thetaG n = 3 ∧ phiG n = n) := by
  unfold thetaG phiG
  by_cases hp : IsPow2 n
  · left; simp [hp]
  · by_cases h1 : n % 4 = 1 ∧ 5 ≤ n
    · right; left
      refine ⟨h1.1, by omega, ?_, ?_⟩ <;> simp [hp, h1]
    · by_cases h3 : n % 4 = 3
      · right; right; left
        simp [hp, h3]
      · right; right; right
        simp only [hp, h1, h3, if_false, not_false_eq_true, and_true]
        -- If odd: 1, or $1 \bmod 4$ and at least 5, or $3 \bmod 4$
        by_contra hodd
        have ho : n % 2 = 1 := by omega
        rcases (show n = 1 ∨ (n % 4 = 1 ∧ 5 ≤ n) ∨ n % 4 = 3 by omega) with h | h | h
        · exact hp ((isPow2_odd n ho).mpr h)
        · exact h1 h
        · exact h3 h

lemma theta_le (n : ℕ) : thetaG n ≤ 3 := by
  rcases theta_cases n with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩ <;> omega

lemma theta_eq0 (n : ℕ) : thetaG n = 0 ↔ IsPow2 n := by
  rcases theta_cases n with ⟨hp, h, -⟩ | ⟨h1, h2, h, -⟩ | ⟨h1, h, -⟩ | ⟨h1, hp, h, -⟩
  · exact iff_of_true h hp
  · exact iff_of_false (by omega) (fun hp => h2 ((isPow2_odd n (by omega)).mp hp))
  · exact iff_of_false (by omega) (fun hp => by have := (isPow2_odd n (by omega)).mp hp; omega)
  · exact iff_of_false (by omega) hp

lemma theta_eq1 (n : ℕ) : thetaG n = 1 ↔ (n % 4 = 1 ∧ n ≠ 1) := by
  rcases theta_cases n with ⟨hp, h, -⟩ | ⟨h1, h2, h, -⟩ | ⟨h1, h, -⟩ | ⟨h1, hp, h, -⟩
  · refine iff_of_false (by omega) ?_
    rintro ⟨h1, h2⟩
    exact h2 ((isPow2_odd n (by omega)).mp hp)
  · exact iff_of_true h ⟨h1, h2⟩
  · exact iff_of_false (by omega) (by omega)
  · exact iff_of_false (by omega) (by omega)

lemma theta_eq2 (n : ℕ) : thetaG n = 2 ↔ n % 4 = 3 := by
  rcases theta_cases n with ⟨hp, h, -⟩ | ⟨h1, h2, h, -⟩ | ⟨h1, h, -⟩ | ⟨h1, hp, h, -⟩
  · refine iff_of_false (by omega) (fun h3 => ?_)
    have := (isPow2_odd n (by omega)).mp hp; omega
  · exact iff_of_false (by omega) (by omega)
  · exact iff_of_true h h1
  · exact iff_of_false (by omega) (by omega)

lemma theta_eq3 (n : ℕ) : thetaG n = 3 ↔ (n % 2 = 0 ∧ ¬ IsPow2 n) := by
  rcases theta_cases n with ⟨hp, h, -⟩ | ⟨h1, h2, h, -⟩ | ⟨h1, h, -⟩ | ⟨h1, hp, h, -⟩
  · exact iff_of_false (by omega) (fun h' => h'.2 hp)
  · exact iff_of_false (by omega) (by omega)
  · exact iff_of_false (by omega) (by omega)
  · exact iff_of_true h ⟨h1, hp⟩

/-- $2^a - 1 < 2^b - 1 \iff a < b$. -/
lemma pow_sub_one_lt_iff (a b : ℕ) : 2 ^ a - 1 < 2 ^ b - 1 ↔ a < b := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [show (2 ^ a - 1 < 2 ^ b - 1) ↔ 2 ^ a < 2 ^ b by omega]
  exact Nat.pow_lt_pow_iff_right (by norm_num)

/-- The $\theta$-class of the left band is automatic in base 2. -/
lemma rec_theta_y (i : ℕ) : l4_Rec 2 (fun y _ => thetaG y = i) := by
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl | rfl | rfl | rfl | hi
  · exact l4_rec_congr (fun y x => (theta_eq0 y).symm) rec_pow2_y
  · have hm := R3.C.rec_ymod (k := 2) (Q := 4) (by norm_num) 1 (by norm_num)
    have h1 := l4_rec_not (l4_rec_lin h2 1 0 0 1)
    refine l4_rec_congr (fun y x => ?_) (l4_rec_and hm h1)
    rw [theta_eq1]; simp
  · exact l4_rec_congr (fun y x => (theta_eq2 y).symm)
      (R3.C.rec_ymod (k := 2) (Q := 4) (by norm_num) 3 (by norm_num))
  · have he := R3.C.rec_ymod (k := 2) (Q := 2) (by norm_num) 0 (by norm_num)
    refine l4_rec_congr (fun y x => (theta_eq3 y).symm) (l4_rec_and he (l4_rec_not rec_pow2_y))
  · exact l4_rec_congr (fun y x => iff_of_false id (fun h => by have := theta_le y; omega))
      (l4_rec_false 2)

/-- The $\theta$-class of the right band is automatic in base 2. -/
lemma rec_theta_x (i : ℕ) : l4_Rec 2 (fun _ x => thetaG x = i) := by
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl | rfl | rfl | rfl | hi
  · exact l4_rec_congr (fun y x => (theta_eq0 x).symm) rec_pow2_x
  · have hm := l4_rec_mod h2 (Q := 4) (by norm_num) 1 (by norm_num)
    have h1 := l4_rec_not (l4_rec_xeq h2 1)
    exact l4_rec_congr (fun y x => (theta_eq1 x).symm) (l4_rec_and hm h1)
  · exact l4_rec_congr (fun y x => (theta_eq2 x).symm)
      (l4_rec_mod h2 (Q := 4) (by norm_num) 3 (by norm_num))
  · have he := l4_rec_mod h2 (Q := 2) (by norm_num) 0 (by norm_num)
    exact l4_rec_congr (fun y x => (theta_eq3 x).symm) (l4_rec_and he (l4_rec_not rec_pow2_x))
  · exact l4_rec_congr (fun y x => iff_of_false id (fun h => by have := theta_le x; omega))
      (l4_rec_false 2)

/-- If half of an even number that is not a power of $2$ is even, it is not a power of $2$ either. -/
lemma not_isPow2_half (n : ℕ) (hn : n % 2 = 0) (hp : ¬ IsPow2 n) : ¬ IsPow2 (n / 2) := by
  intro h
  apply hp
  rw [show n = 2 * (n / 2) by omega]
  exact (isPow2_two_mul _).mpr h

end UC

open UC

theorem prop72aAuto : prop72aAuto_stmt := by
  have hlt : l4_Rec 2 (fun y x => y < x) := ⟨_, inferInstance, ltDFA, lt_relRecognized le_rfl⟩
  have hP : l4_Rec 2 (fun y x => 2 ^ tOne y - 1 < 2 ^ tOne x - 1) :=
    l4_rec_congr (fun y x => (pow_sub_one_lt_iff _ _).symm) rec_tOne_lt
  have ty := rec_theta_y
  have tx := rec_theta_x
  -- Different classes: θ(y) < θ(x)
  have hA : l4_Rec 2 (fun y x =>
      (thetaG y = 0 ∧ (thetaG x = 1 ∨ thetaG x = 2 ∨ thetaG x = 3)) ∨
      (thetaG y = 1 ∧ (thetaG x = 2 ∨ thetaG x = 3)) ∨ (thetaG y = 2 ∧ thetaG x = 3)) :=
    l4_rec_or (l4_rec_and (ty 0) (l4_rec_or (tx 1) (l4_rec_or (tx 2) (tx 3))))
      (l4_rec_or (l4_rec_and (ty 1) (l4_rec_or (tx 2) (tx 3))) (l4_rec_and (ty 2) (tx 3)))
  -- Same class
  have hB : l4_Rec 2 (fun y x =>
      ((thetaG y = 0 ∧ thetaG x = 0) ∧ y < x) ∨
      ((thetaG y = 2 ∧ thetaG x = 2) ∧ 2 ^ tOne y - 1 < 2 ^ tOne x - 1) ∨
      ((thetaG y = 3 ∧ thetaG x = 3) ∧ y < x)) :=
    l4_rec_or (l4_rec_and (l4_rec_and (ty 0) (tx 0)) hlt)
      (l4_rec_or (l4_rec_and (l4_rec_and (ty 2) (tx 2)) hP)
        (l4_rec_and (l4_rec_and (ty 3) (tx 3)) hlt))
  refine l4_rec_congr (fun y x => ?_) (l4_rec_or hA hB)
  unfold precG
  rcases theta_cases y with ⟨-, hy, py⟩ | ⟨-, -, hy, py⟩ | ⟨-, hy, py⟩ | ⟨-, -, hy, py⟩ <;>
  rcases theta_cases x with ⟨-, hx, px⟩ | ⟨-, -, hx, px⟩ | ⟨-, hx, px⟩ | ⟨-, -, hx, px⟩ <;>
  rw [hy, hx, py, px] <;> simp

theorem prop72aTrans : prop72aTrans_stmt := by
  intro x y z hxy hyz
  unfold precG at *
  omega

theorem prop72aWF : prop72aWF_stmt := by
  have hw : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) (fun n : ℕ => (thetaG n, phiG n))) :=
    InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  refine Subrelation.wf (fun {y x} h => ?_) hw
  show Prod.Lex (· < ·) (· < ·) (thetaG y, phiG y) (thetaG x, phiG x)
  rw [Prod.lex_def]
  exact h

theorem prop72b : prop72b_stmt := by
  intro n hn
  unfold precG
  rcases theta_cases n with ⟨hp, hθ, hφ⟩ | ⟨h1, h1', hθ, hφ⟩ | ⟨h3, hθ, hφ⟩ | ⟨he, hp, hθ, hφ⟩
  · -- Power of 2 (n ≥ 4)
    have hev : n % 2 = 0 := by
      by_contra ho
      have := (isPow2_odd n (by omega)).mp hp; omega
    have hg : gMap n = n / 2 := by unfold gMap; rw [if_pos hev]
    have hp' : IsPow2 (n / 2) := by
      rw [show n = 2 * (n / 2) by omega] at hp; exact (isPow2_two_mul _).mp hp
    rw [hg, hθ, hφ, (theta_eq0 (n / 2)).mpr hp']
    rcases theta_cases (n / 2) with ⟨-, -, h⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩
    · rw [h]; right; exact ⟨rfl, by omega⟩
    all_goals (rw [(theta_eq0 (n / 2)).mpr hp'] at h; omega)
  · -- 1 mod 4 (n ≥ 5): g(n) is a power of 2
    have hg : gMap n = 2 ^ bitLen n := by
      unfold gMap; rw [if_neg (by omega), if_neg (by omega)]
    rw [hg, hθ, (theta_eq0 _).mpr ⟨bitLen n, rfl⟩]
    left; omega
  · -- 3 mod 4: n = 4 m + 3
    obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 3 := ⟨n / 4, by omega⟩
    have hg : gMap (4 * m + 3) = 6 * m + 5 := by
      unfold gMap; rw [if_neg (by omega), if_pos (by omega)]; omega
    rw [hg, hθ, hφ]
    have tn : tOne (4 * m + 3) = tOne m + 2 := by
      rw [show 4 * m + 3 = 2 * (2 * m + 1) + 1 by ring, tOne_two_mul_add_one,
        tOne_two_mul_add_one]
    have tg : tOne (6 * m + 5) = tOne m + 1 := by
      rw [show 6 * m + 5 = 2 * (3 * m + 2) + 1 by ring, tOne_two_mul_add_one]
      unfold tOne
      rw [show 3 * m + 2 + 1 = 3 * (m + 1) by ring, padicValNat.mul (by norm_num) (by omega),
        padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide), zero_add]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · -- t = 2: g(n) ≡ 1 (mod 4), g(n) ≥ 5
      rw [(theta_eq1 _).mpr ⟨by omega, by omega⟩]
      left; omega
    · -- t ≥ 3: g(n) ≡ 3 (mod 4)
      rcases theta_cases (6 * m + 5) with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, hφ'⟩ | ⟨-, -, h, -⟩
      · rw [(theta_eq2 _).mpr (by omega)] at h; omega
      · rw [(theta_eq2 _).mpr (by omega)] at h; omega
      · rw [h, hφ', tn, tg]
        right
        refine ⟨rfl, ?_⟩
        exact (pow_sub_one_lt_iff _ _).mpr (by omega)
      · rw [(theta_eq2 _).mpr (by omega)] at h; omega
  · -- An even number that is not a power of 2
    have hg : gMap n = n / 2 := by unfold gMap; rw [if_pos he]
    rw [hg, hθ, hφ]
    rcases Nat.mod_two_eq_zero_or_one (n / 2) with h2 | h2
    · have hθ3 := (theta_eq3 _).mpr ⟨h2, not_isPow2_half n he hp⟩
      have hφ3 : phiG (n / 2) = n / 2 := by
        rcases theta_cases (n / 2) with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, h⟩ <;>
          first | exact h | omega
      rw [hθ3, hφ3]
      right; exact ⟨rfl, by omega⟩
    · left
      have : thetaG (n / 2) ≠ 3 := fun h => by have := ((theta_eq3 _).mp h).1; omega
      have := theta_le (n / 2)
      omega

theorem prop72c : prop72c_stmt :=
  mersenne_of_agree gMap (fun n hn => by unfold gMap T; rw [if_neg (by omega), if_pos hn,
    if_neg (by omega)])

theorem prop72 : prop72_stmt :=
  ⟨prop72aAuto, prop72aTrans, prop72aWF, prop72b, prop72c⟩

theorem text72 : text72_stmt := by
  have np5 : ¬ IsPow2 5 := fun h => by have := (isPow2_odd 5 (by norm_num)).mp h; omega
  have np7 : ¬ IsPow2 7 := fun h => by have := (isPow2_odd 7 (by norm_num)).mp h; omega
  have np11 : ¬ IsPow2 11 := fun h => by have := (isPow2_odd 11 (by norm_num)).mp h; omega
  have t11 : tOne 11 = 2 := by
    rw [show 11 = 2 * (2 * 2 + 1) + 1 by rfl, tOne_two_mul_add_one, tOne_two_mul_add_one]
    have : tOne 2 = 0 := tOne_two_mul 1
    omega
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · exact (theta_eq1 5).mpr ⟨by norm_num, by norm_num⟩
  · exact (theta_eq2 7).mpr (by norm_num)
  · rcases theta_cases 11 with ⟨hp, -, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
    · exact absurd hp np11
    · norm_num at h
    · rw [h, t11]; norm_num
    · norm_num at h
  · intro n
    induction n using prop72aWF.induction with
    | _ n ih =>
      intro hn
      by_cases h2 : n ≤ 2
      · exact ⟨0, h2⟩
      · have hd := prop72b n (by omega)
        have hg1 : 1 ≤ gMap n := by
          unfold gMap
          split_ifs
          · omega
          · omega
          · exact Nat.one_le_two_pow
        obtain ⟨j, hj⟩ := ih (gMap n) hd hg1
        exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

end Collatz.Buchi.R3.H2
