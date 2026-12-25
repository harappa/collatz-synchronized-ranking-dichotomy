/-
# The module `U_CASEB` of the theorem on rational readers

The proofs of the congruence sequence and of case B of the core lemma.

-/
import CollatzProof.Buchi.R3.RatRd.Statements

set_option autoImplicit false

namespace Collatz.Buchi.R3.RatRd

open Collatz.Buchi (T)

universe u v

-- ===== K4 =====


namespace UK4

/-- If `m ∣ x`, then `m N(x') = n' N(x)` (`x' = 1 + n' (x / m)`). -/
theorem key_step {m n' x : ℕ} (hmn : m < n') (hx : m ∣ x) :
    m * ((n' - m) * (1 + n' * (x / m)) + m) = n' * ((n' - m) * x + m) := by
  obtain ⟨j, rfl⟩ := hx
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp
  · rw [Nat.mul_div_cancel_left j h0]
    obtain ⟨d, rfl⟩ : ∃ d, n' = m + d := ⟨n' - m, by omega⟩
    rw [show m + d - m = d by omega]
    ring

/-- If `m^{k+1} ∣ N(x)`, then `m ∣ x`. -/
theorem dvd_of_dvd_N {m n' x k : ℕ} (hmn : m < n') (hcop : Nat.Coprime m n')
    (h : m ^ (k + 1) ∣ (n' - m) * x + m) : m ∣ x := by
  have h1 : m ∣ (n' - m) * x + m := (Dvd.intro_left _ rfl : m ∣ m ^ (k + 1)) |>.trans h |> fun h' => by
    exact (dvd_pow_self m (Nat.succ_ne_zero k)).trans h
  have h2 : m ∣ (n' - m) * x := (Nat.dvd_add_right (dvd_refl m)).mp (by rwa [Nat.add_comm] at h1)
  have hc : Nat.Coprime m (n' - m) := (Nat.coprime_sub_self_right hmn.le).mpr hcop
  exact hc.dvd_of_dvd_mul_left h2

end UK4

theorem k4_chain {m n' : ℕ} (hm : 1 ≤ m) (hmn : m < n') (hcop : Nat.Coprime m n') (J : ℕ) :
    ∃ c : ℕ, c < m ^ J ∧ ∀ x0 : ℕ, x0 % m ^ J = c →
      (∀ i < J, m ∣ k4seq m n' x0 i) ∧ x0 + J + J * (x0 / m) ≤ k4seq m n' x0 J := by
  have hmJ : 0 < m ^ J := pow_pos (by omega) J
  have : NeZero (m ^ J) := ⟨by omega⟩
  have hc' : Nat.Coprime (n' - m) (m ^ J) :=
    Nat.Coprime.pow_right J ((Nat.coprime_sub_self_left hmn.le).mpr hcop.symm)
  set u := ZMod.unitOfCoprime (n' - m) hc' with hu
  set w : ZMod (m ^ J) := -(m : ZMod (m ^ J)) * ((u⁻¹ : (ZMod (m ^ J))ˣ) : ZMod (m ^ J)) with hw
  refine ⟨w.val, ZMod.val_lt w, fun x0 hx0 => ?_⟩
  -- `m^J ∣ N(x0)`
  have hN0 : m ^ J ∣ (n' - m) * x0 + m := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hx : (x0 : ZMod (m ^ J)) = w := by
      rw [← ZMod.natCast_mod, hx0, ZMod.natCast_zmod_val]
    push_cast [Nat.cast_sub hmn.le]
    rw [hx, hw]
    have : ((n' : ZMod (m ^ J)) - m) = (u : ZMod (m ^ J)) := by
      rw [hu, ZMod.coe_unitOfCoprime]; push_cast [Nat.cast_sub hmn.le]; ring
    rw [this]
    have hinv : (u : ZMod (m ^ J)) * ((u⁻¹ : (ZMod (m ^ J))ˣ) : ZMod (m ^ J)) = 1 := Units.mul_inv u
    linear_combination (-(m : ZMod (m ^ J))) * hinv
  -- Invariant: `m^{J-i} ∣ N(x_i)` for `i ≤ J`
  have hinv : ∀ i, i ≤ J → m ^ (J - i) ∣ (n' - m) * k4seq m n' x0 i + m := by
    intro i
    induction i with
    | zero => intro _; show m ^ (J - 0) ∣ (n' - m) * x0 + m; simpa using hN0
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      rw [show J - i = (J - (i + 1)) + 1 by omega] at h
      have hx : m ∣ k4seq m n' x0 i := UK4.dvd_of_dvd_N hmn hcop h
      have hk := UK4.key_step hmn hx
      have : m ^ (J - (i + 1)) * m ∣ m * ((n' - m) * k4seq m n' x0 (i + 1) + m) := by
        show m ^ (J - (i + 1)) * m ∣ m * ((n' - m) * (1 + n' * (k4seq m n' x0 i / m)) + m)
        rw [hk, ← pow_succ]
        exact Dvd.dvd.mul_left h n'
      rw [mul_comm] at this
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
  have hdiv : ∀ i < J, m ∣ k4seq m n' x0 i := by
    intro i hi
    have h := hinv i hi.le
    rw [show J - i = (J - i - 1) + 1 by omega] at h
    exact UK4.dvd_of_dvd_N hmn hcop h
  refine ⟨hdiv, ?_⟩
  -- Growth: `x_i ≥ x0 + i (1 + x0 / m)`
  have hgrow : ∀ i, i ≤ J → x0 + i + i * (x0 / m) ≤ k4seq m n' x0 i := by
    intro i
    induction i with
    | zero => intro _; simp [k4seq]
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      obtain ⟨j, hj⟩ := hdiv i (by omega)
      have hstep : k4seq m n' x0 (i + 1) = 1 + n' * j := by
        show 1 + n' * (k4seq m n' x0 i / m) = 1 + n' * j
        rw [hj, Nat.mul_div_cancel_left j (by omega)]
      rw [hstep]
      have h1 : x0 / m ≤ j := by
        have : x0 ≤ m * j := by rw [← hj]; omega
        exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
      have h2 : (m + 1) * j ≤ n' * j := Nat.mul_le_mul_right j (by omega)
      have h3 : m * j ≤ m * j := le_rfl
      nlinarith
  exact hgrow J le_rfl

-- ===== CaseB =====

namespace UCASEB

theorem dvd_lcmUpTo {q i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ q) : i ∣ lcmUpTo q := by
  unfold lcmUpTo
  exact Finset.dvd_lcm (s := Finset.Icc 1 q) (f := id) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

end UCASEB

theorem irrefl_of_posFwdWF {S : ℕ → ℕ → Prop} (hWF : PosFwdWF S) {x : ℕ} (hx : 0 < x) :
    ¬ S x x := fun h => hWF ⟨fun _ => x, fun _ => hx, fun _ => h⟩

theorem caseB12 {S : ℕ → ℕ → Prop} (hWF : PosFwdWF S) {q a e cu cv : ℕ} (ha : 1 ≤ a)
    (he : 1 ≤ e) (hu : 1 ≤ cu) (huq : cu ≤ q) (hL : lcmUpTo q ∣ e) (hvu : cv ≤ cu)
    (hpump : ∀ k : ℕ, S (a + cu * k) (a + e + cv * k)) : False := by
  rcases Nat.lt_or_eq_of_le hvu with hlt | heq
  · -- B1: self-comparison
    have hd : cu - cv ∣ e := (UCASEB.dvd_lcmUpTo (by omega) (by omega)).trans hL
    obtain ⟨k, hk⟩ := hd
    have h := hpump k
    have : a + e + cv * k = a + cu * k := by
      rw [hk]
      have : (cu - cv) * k + cv * k = cu * k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hvu]
      omega
    rw [this] at h
    exact irrefl_of_posFwdWF hWF (by omega) h
  · -- B2: an infinite forward chain
    subst heq
    have hd : cv ∣ e := (UCASEB.dvd_lcmUpTo hu huq).trans hL
    obtain ⟨k, hk⟩ := hd
    apply hWF
    refine ⟨fun j => a + j * e, fun j => by positivity, fun j => ?_⟩
    have h := hpump (j * k)
    have e1 : a + cv * (j * k) = a + j * e := by rw [hk]; ring
    have e2 : a + e + cv * (j * k) = a + (j + 1) * e := by rw [hk]; ring
    rw [e1, e2] at h
    exact h

theorem caseB3 {S : ℕ → ℕ → Prop} (hT : PosTrans S) (hWF : PosFwdWF S) {q n a e cu cv : ℕ}
    (ha : 1 ≤ a) (he : 1 ≤ e) (hu : 1 ≤ cu) (huq : cu ≤ q) (huv : cu < cv) (hL : lcmUpTo q ∣ e)
    (hpump : ∀ k : ℕ, S (a + cu * k) (a + e + cv * k))
    (hpump2 : ∀ α β : ℕ, q * (n + α + 1) ≤ β → S α β →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ q ∧ ∀ k : ℕ, S α (β + k * ℓ)) : False := by
  -- Step B3-1: make it reduced
  set g := Nat.gcd cu cv with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  set m := cu / g with hmdef
  set n' := cv / g with hndef
  have hcu : cu = m * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left cu cv)).symm
  have hcv : cv = n' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right cu cv)).symm
  have hcop : Nat.Coprime m n' := Nat.coprime_div_gcd_div_gcd hg
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, zero_mul] at hcu; omega
    · exact h
  have hmn : m < n' := by
    by_contra hc
    have : n' * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
    omega
  have hmq : m ≤ q := by
    have : m ≤ cu := by rw [hcu]; exact Nat.le_mul_of_pos_right m hg
    omega
  have hq1 : 1 ≤ q := by omega
  obtain ⟨E, hE⟩ : cu ∣ e := (UCASEB.dvd_lcmUpTo hu huq).trans hL
  have hA : ∀ j : ℕ, S (a + e * (m * j)) (a + e * (1 + n' * j)) := by
    intro j
    have h := hpump (E * m * j)
    have e1 : a + cu * (E * m * j) = a + e * (m * j) := by rw [hE]; ring
    have e2 : a + e + cv * (E * m * j) = a + e * (1 + n' * j) := by
      rw [hE, hcv]; rw [hcu]; ring
    rw [e1, e2] at h
    exact h
  -- Step B3-2: a chain of congruences
  set J := q ^ 2 with hJ
  obtain ⟨c, hc, hK⟩ := k4_chain hm1 hmn hcop J
  have hmJ : 1 ≤ m ^ J := Nat.one_le_pow _ _ hm1
  -- Step B3-3: one step
  have hstep : ∀ x0 : ℕ, x0 % m ^ J = c → q * (n + a + 1) ≤ e * x0 →
      ∃ x' : ℕ, x' % m ^ J = c ∧ x0 ≤ x' ∧ S (a + e * x0) (a + e * x') := by
    intro x0 hx0 hbig
    obtain ⟨hdiv, hgrow⟩ := hK x0 hx0
    have hone : ∀ i < J, S (a + e * k4seq m n' x0 i) (a + e * k4seq m n' x0 (i + 1)) := by
      intro i hi
      obtain ⟨j, hj⟩ := hdiv i hi
      have h := hA j
      have e3 : k4seq m n' x0 (i + 1) = 1 + n' * j := by
        show 1 + n' * (k4seq m n' x0 i / m) = 1 + n' * j
        rw [hj, Nat.mul_div_cancel_left j (by omega)]
      rw [e3, hj]
      exact h
    have hchain : ∀ i, 1 ≤ i → i ≤ J → S (a + e * x0) (a + e * k4seq m n' x0 i) := by
      intro i
      induction i with
      | zero => intro h; omega
      | succ i ih =>
        intro _ hi
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; simpa [k4seq] using hone 0 (by omega)
        · exact hT _ _ _ (by positivity) (by positivity) (by positivity)
            (ih h0 (by omega)) (hone i (by omega))
    set xJ := k4seq m n' x0 J with hxJdef
    have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ hq1
    have hAJ := hchain J hJ1 le_rfl
    -- Comparison of quantities
    have hD : x0 / q ≤ x0 / m := Nat.div_le_div_left hmq (by omega)
    have hqd : x0 + 1 ≤ q * (x0 / q) + q := by
      have := Nat.div_add_mod x0 q
      have := Nat.mod_lt x0 (by omega : 0 < q)
      omega
    have h4 : q * x0 + q ≤ J * (x0 / m) + J := by
      have : q * (x0 + 1) ≤ q * (q * (x0 / q) + q) := Nat.mul_le_mul_left q hqd
      have h5 : q * (q * (x0 / q)) ≤ J * (x0 / m) := by
        rw [hJ, sq, mul_assoc]; exact Nat.mul_le_mul_left q (Nat.mul_le_mul_left q hD)
      nlinarith
    have h6 : x0 + q * x0 + q ≤ xJ := by omega
    have h7 : e * (x0 + q * x0 + q) ≤ e * xJ := Nat.mul_le_mul_left e h6
    have hβ : q * (n + (a + e * x0) + 1) ≤ a + e * xJ := by nlinarith
    obtain ⟨ℓ, hℓ1, hℓq, hℓ⟩ := hpump2 _ _ hβ hAJ
    obtain ⟨E', hE'⟩ : ℓ ∣ e := (UCASEB.dvd_lcmUpTo hℓ1 hℓq).trans hL
    refine ⟨xJ * m ^ J + c, ?_, ?_, ?_⟩
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    · have : xJ ≤ xJ * m ^ J := Nat.le_mul_of_pos_right xJ hmJ
      omega
    · have h := hℓ (E' * (xJ * m ^ J + c - xJ))
      have hle : xJ ≤ xJ * m ^ J + c := le_trans (Nat.le_mul_of_pos_right xJ hmJ) (Nat.le_add_right _ _)
      have e4 : a + e * xJ + E' * (xJ * m ^ J + c - xJ) * ℓ = a + e * (xJ * m ^ J + c) := by
        rw [hE']
        have : xJ * m ^ J + c = xJ + (xJ * m ^ J + c - xJ) := by omega
        conv_rhs => rw [this]
        ring
      rw [e4] at h
      exact h
  -- Step B3-4: the infinite chain
  let Pr : ℕ → Prop := fun x => x % m ^ J = c ∧ q * (n + a + 1) ≤ e * x
  have hnext : ∀ x : {x // Pr x}, ∃ y : {x // Pr x}, S (a + e * x.1) (a + e * y.1) := by
    rintro ⟨x, hx1, hx2⟩
    obtain ⟨x', h1, h2, h3⟩ := hstep x hx1 hx2
    exact ⟨⟨x', h1, le_trans hx2 (Nat.mul_le_mul_left e h2)⟩, h3⟩
  choose F hF using hnext
  have hx₀ : Pr (c + m ^ J * (q * (n + a + 1))) := by
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    · have : q * (n + a + 1) ≤ m ^ J * (q * (n + a + 1)) := Nat.le_mul_of_pos_left _ hmJ
      have : c + m ^ J * (q * (n + a + 1)) ≤ e * (c + m ^ J * (q * (n + a + 1))) :=
        Nat.le_mul_of_pos_left _ he
      omega
  apply hWF
  refine ⟨fun i => a + e * (F^[i] ⟨_, hx₀⟩).1, fun i => by positivity, fun i => ?_⟩
  show S (a + e * (F^[i] ⟨_, hx₀⟩).1) (a + e * (F^[i + 1] ⟨_, hx₀⟩).1)
  rw [Function.iterate_succ_apply']
  exact hF _

end Collatz.Buchi.R3.RatRd
