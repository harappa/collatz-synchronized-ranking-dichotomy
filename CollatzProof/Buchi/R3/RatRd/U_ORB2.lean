/-
# The module `U_ORB2` of the theorem on rational readers

The proofs of the orbit families and of the corollary on one-state readers.

-/
import CollatzProof.Buchi.R3.RatRd.Statements
import CollatzProof.Buchi.R3.RatRd.U_ORB1
import CollatzProof.Buchi.R3.RatRd.U_CORE

set_option autoImplicit false

namespace Collatz.Buchi.R3.RatRd

open Collatz.Buchi (T)

universe u v

-- ===== `U_ORB2` =====


open Collatz.Buchi (T)

namespace UORB2

/-- A geometric sum: `δ_a (b - 1) = d (b^a - 1)`. -/
theorem geom (b d a : ℕ) : (deltaE b d a : ℚ) * ((b : ℚ) - 1) = d * ((b : ℚ) ^ a - 1) := by
  induction a with
  | zero => simp [deltaE]
  | succ a ih =>
    have h : deltaE b d (a + 1) = d + b * deltaE b d a := by
      simp [deltaE, List.replicate_succ, Nat.ofDigits_cons]
    rw [h]
    push_cast
    linear_combination (b : ℚ) * ih

theorem deltaE_ge {b d a : ℕ} (ha : 1 ≤ a) : d * b ^ (a - 1) ≤ deltaE b d a := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  unfold deltaE
  rw [List.replicate_succ', Nat.ofDigits_append]
  simp [Nat.ofDigits_singleton, mul_comm]

/-- `ℓ_a b^w = b^{w-a} δ_a`. -/
theorem ellA_mul {b d a w : ℕ} (hb : 2 ≤ b) (haw : a ≤ w) :
    ellA b d a * (b : ℚ) ^ w = ((b ^ (w - a) * deltaE b d a : ℕ) : ℚ) := by
  have hb1 : (b : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ b := by exact_mod_cast hb
    linarith
  have hba : (b : ℚ) ^ a ≠ 0 := pow_ne_zero _ (by positivity)
  have hδ : (deltaE b d a : ℚ) = d * ((b : ℚ) ^ a - 1) / ((b : ℚ) - 1) := by
    rw [eq_div_iff hb1]; exact geom b d a
  have hw : (b : ℚ) ^ w = (b : ℚ) ^ (w - a) * (b : ℚ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel haw]
  push_cast
  rw [hδ, hw]
  unfold ellA
  field_simp

theorem ellA_add_mul {b d a w : ℕ} (hb : 2 ≤ b) (haw : a ≤ w) :
    (ellA b d a + 1 / (b : ℚ) ^ a) * (b : ℚ) ^ w =
      ((b ^ (w - a) * deltaE b d a : ℕ) : ℚ) + ((b ^ (w - a) : ℕ) : ℚ) := by
  have hba : (b : ℚ) ^ a ≠ 0 := pow_ne_zero _ (by positivity)
  have hw : (b : ℚ) ^ w = (b : ℚ) ^ (w - a) * (b : ℚ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel haw]
  rw [add_mul, ellA_mul hb haw]
  congr 1
  rw [hw]
  push_cast
  field_simp

/-- The digits of the value of a canonical word are the original word. -/
theorem digits_app {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b) {P : List ℕ}
    (hP : ∀ c ∈ P, c < b) {k : ℕ} (hk : 1 ≤ k) :
    Nat.digits b (Nat.ofDigits b (P ++ List.replicate k d)) = P ++ List.replicate k d := by
  apply Nat.digits_ofDigits b (by omega)
  · intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact hP l h
    · rw [List.eq_of_mem_replicate h]; exact hdb
  · intro hne
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hne' : List.replicate (k' + 1) d ≠ [] := by simp
    rw [List.getLast_append_of_ne_nil hne hne', List.getLast_replicate_succ]
    omega

end UORB2

theorem shape_holds : shape_stmt := by
  intro b d a e w hb hd hdb ha he haw x
  have hb1 : 1 < b := by omega
  set n0 := w - a with hn0
  set A₀ := b ^ n0 * deltaE b d a with hA₀
  have hlo : ellA b d a * (b : ℚ) ^ w = (A₀ : ℚ) := UORB2.ellA_mul hb haw
  have hhi : (ellA b d a + 1 / (b : ℚ) ^ a) * (b : ℚ) ^ w = (A₀ : ℚ) + ((b ^ n0 : ℕ) : ℚ) :=
    UORB2.ellA_add_mul hb haw
  refine ⟨?_, ?_⟩
  · rw [hlo, hhi]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : A₀ ≤ x := by exact_mod_cast h1
      have h2' : x < A₀ + b ^ n0 := by exact_mod_cast h2
      set r := x - A₀ with hr
      have hrlt : r < b ^ n0 := by omega
      set L := Nat.digits b r with hL
      have hLlen : L.length ≤ n0 := (Nat.digits_length_le_iff hb1 r).mpr hrlt
      refine ⟨L ++ List.replicate (n0 - L.length) 0, by simp; omega, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact Nat.digits_lt_base hb1 h
        · rw [List.eq_of_mem_replicate h]; omega
      · have hval : Nat.ofDigits b (L ++ List.replicate (n0 - L.length) 0 ++ List.replicate a d) = x := by
          rw [Nat.ofDigits_append, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
          simp only [List.length_append, List.length_replicate]
          rw [show L.length + (n0 - L.length) = n0 by omega]
          show r + b ^ n0 * deltaE b d a = x
          omega
        rw [← hval]
        apply UORB2.digits_app hb hd hdb _ ha
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact Nat.digits_lt_base hb1 h
        · rw [List.eq_of_mem_replicate h]; omega
    · rintro ⟨P, hPl, hP, hdig⟩
      have hx : x = Nat.ofDigits b P + b ^ n0 * deltaE b d a := by
        have := Nat.ofDigits_digits b x
        rw [hdig, Nat.ofDigits_append, hPl] at this
        rw [← this]; rfl
      have hPlt : Nat.ofDigits b P < b ^ n0 := by
        have := Nat.ofDigits_lt_base_pow_length hb1 hP
        rwa [hPl] at this
      constructor
      · have : A₀ ≤ x := by omega
        exact_mod_cast this
      · have : x < A₀ + b ^ n0 := by omega
        exact_mod_cast this
  · intro P hPl hdig
    have hP : ∀ c ∈ P, c < b := by
      intro c hc
      have : c ∈ Nat.digits b x := by rw [hdig]; exact List.mem_append_left _ hc
      exact Nat.digits_lt_base hb1 this
    have hx : x = Nat.ofDigits b (P ++ List.replicate a d) := by
      rw [← hdig, Nat.ofDigits_digits]
    have hval : x + deltaE b d e * b ^ w = Nat.ofDigits b (P ++ List.replicate (a + e) d) := by
      rw [List.replicate_add, ← List.append_assoc, Nat.ofDigits_append (l1 := P ++ List.replicate a d), ← hx]
      simp only [List.length_append, List.length_replicate, hPl]
      rw [show w - a + a = w by omega, mul_comm]
      rfl
    rw [hval]
    exact UORB2.digits_app hb hd hdb hP (by omega)

theorem famThm_holds : famThm_stmt := by
  intro b d a e v w0 M hb hd hdb ha he hv hc k hW
  have hshape := shape_holds
  set w := w0 + k * M with hw
  have hδ : 1 ≤ deltaE b d e := by
    have h1 := UORB2.deltaE_ge (b := b) (d := d) he
    have h2 : 1 ≤ b ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ d * b ^ (e - 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  -- Divisibility
  have hmod : (b : ℤ) ^ w ≡ (b : ℤ) ^ w0 [ZMOD famK v] := by
    have h1 := hc.c3.pow k
    rw [one_pow] at h1
    have h2 := h1.mul_left ((b : ℤ) ^ w0)
    rw [mul_one, ← pow_mul, ← pow_add, mul_comm M k] at h2
    exact h2
  have hdiv : famK v ∣ 2 ^ v.length * (deltaE b d e : ℤ) * (b : ℤ) ^ w - (parC v : ℤ) := by
    have h2 := (hmod.mul_left (2 ^ v.length * (deltaE b d e : ℤ))).sub_right (parC v : ℤ)
    rw [Int.dvd_iff_emod_eq_zero, h2.eq]
    exact Int.emod_eq_zero_of_dvd hc.c2
  obtain ⟨Y, hY⟩ := hdiv
  obtain ⟨haw, hWq⟩ := hW
  have hKq : (0 : ℚ) < (famK v : ℚ) := by exact_mod_cast hc.c1
  have hYq : (2 : ℚ) ^ v.length * (deltaE b d e : ℚ) * (b : ℚ) ^ w - (parC v : ℚ) =
      (famK v : ℚ) * (Y : ℚ) := by exact_mod_cast hY
  set A₀ := b ^ (w - a) * deltaE b d a with hA₀
  have hlo : ellA b d a * (b : ℚ) ^ w = (A₀ : ℚ) := UORB2.ellA_mul hb haw
  have hbw : (0 : ℚ) < (b : ℚ) ^ w := by positivity
  -- Lower: `1 + A₀ ≤ Y`
  have hYlo : (1 : ℚ) + A₀ ≤ Y := by
    have e1 : (b : ℚ) ^ w * (2 ^ v.length * (deltaE b d e : ℚ) - (famK v : ℚ) * ellA b d a) =
        2 ^ v.length * (deltaE b d e : ℚ) * (b : ℚ) ^ w - (famK v : ℚ) * (ellA b d a * (b : ℚ) ^ w) := by
      ring
    rw [e1, hlo] at hWq
    have e2 : (famK v : ℚ) * (1 + A₀) ≤ (famK v : ℚ) * Y := by
      have : (famK v : ℚ) * (1 + A₀) = (famK v : ℚ) + (famK v : ℚ) * A₀ := by ring
      rw [this]
      linarith
    exact le_of_mul_le_mul_left e2 hKq
  have hYlo' : (1 : ℤ) + A₀ ≤ Y := by exact_mod_cast hYlo
  -- Upper: `Y ≤ λ b^w`
  have hYhi : (Y : ℚ) ≤ famLam b d e v * (b : ℚ) ^ w := by
    have hC : (0 : ℚ) ≤ (parC v : ℚ) := by positivity
    have e3 : famLam b d e v * (b : ℚ) ^ w =
        2 ^ v.length * (deltaE b d e : ℚ) * (b : ℚ) ^ w / (famK v : ℚ) := by
      unfold famLam; ring
    rw [e3, le_div_iff₀ hKq]
    linarith
  set x := (Y - 1).toNat with hxdef
  have hxz : (x : ℤ) = Y - 1 := Int.toNat_of_nonneg (by omega)
  have hxq : (x : ℚ) = (Y : ℚ) - 1 := by exact_mod_cast hxz
  have hA₀x : A₀ ≤ x := by omega
  have hdA : d * b ^ (w - 1) ≤ A₀ := by
    have h1 := UORB2.deltaE_ge (b := b) (d := d) ha
    have h2 : b ^ (w - a) * (d * b ^ (a - 1)) = d * b ^ (w - 1) := by
      rw [mul_left_comm, ← pow_add]
      congr 2
      omega
    rw [← h2, hA₀]
    exact Nat.mul_le_mul_left _ h1
  have hx0 : 0 < x := by
    have : 1 ≤ b ^ (w - 1) := Nat.one_le_pow _ _ (by omega)
    have : 1 ≤ d * b ^ (w - 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hKx : famK v * ((x : ℤ) + 1) =
      2 ^ v.length * (deltaE b d e : ℤ) * (b : ℤ) ^ w - (parC v : ℤ) := by
    rw [hxz, hY]; ring
  obtain ⟨hpar, hT⟩ := (reductionDelta_holds v x b (deltaE b d e) w hv hx0 hδ).mpr hKx
  have hwin : ellA b d a * (b : ℚ) ^ w ≤ (x : ℚ) ∧
      (x : ℚ) < (ellA b d a + 1 / (b : ℚ) ^ a) * (b : ℚ) ^ w := by
    constructor
    · rw [hlo, hxq]; linarith
    · have h4 : famLam b d e v * (b : ℚ) ^ w < (ellA b d a + 1 / (b : ℚ) ^ a) * (b : ℚ) ^ w :=
        mul_lt_mul_of_pos_right hc.c4hi hbw
      rw [hxq]; linarith
  obtain ⟨P, hPl, hP, hdig⟩ := ((hshape b d a e w hb hd hdb ha he haw x).1).mp hwin
  refine ⟨x, hx0, hKx, hpar, hT, le_trans hdA hA₀x, P, hPl, hP, hdig, ?_⟩
  rw [hT]
  exact (hshape b d a e w hb hd hdb ha he haw x).2 P hPl hdig

theorem wmin_eventually {b d a e : ℕ} {v : List Bool} {w0 M : ℕ} (hb : 2 ≤ b)
    (h : FamCert b d a e v w0 M) : ∃ W : ℕ, ∀ w : ℕ, W ≤ w → WminCond b d a e v w := by
  have hKq : (0 : ℚ) < (famK v : ℚ) := by exact_mod_cast h.c1
  set g : ℚ := 2 ^ v.length * (deltaE b d e : ℚ) - (famK v : ℚ) * ellA b d a with hg
  have hg0 : 0 < g := by
    have h1 := h.c4lo
    unfold famLam at h1
    rw [lt_div_iff₀ hKq] at h1
    rw [hg]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (((parC v : ℚ) + (famK v : ℚ)) / g)
  refine ⟨max a n, fun w hw => ⟨le_trans (le_max_left _ _) hw, ?_⟩⟩
  have hnw : n < b ^ w := lt_of_le_of_lt (le_trans (le_max_right _ _) hw) (Nat.lt_pow_self (by omega))
  have hnw' : (n : ℚ) ≤ (b : ℚ) ^ w := by exact_mod_cast hnw.le
  rw [div_lt_iff₀ hg0] at hn
  have : (n : ℚ) * g ≤ (b : ℚ) ^ w * g := mul_le_mul_of_nonneg_right hnw' hg0.le
  rw [← hg]
  linarith

-- ===== O5 =====


open Collatz.Buchi (T)

theorem orbitFam_holds : orbitFam_stmt.{u} := by
  intro b d a e v w0 M hb hd hdb ha he hv hc Q _ D hthr hL hT hWF N
  obtain ⟨W, hW⟩ := wmin_eventually (b := b) hb hc
  have hkM : N + W + 1 ≤ (N + W + 1) * M := Nat.le_mul_of_pos_right _ hc.c3pos
  have hwW : W ≤ w0 + (N + W + 1) * M := by omega
  obtain ⟨x, -, -, -, -, hlow, P, -, hP, hdx, hdT⟩ :=
    famThm_holds b d a e v w0 M hb hd hdb ha he hv hc (N + W + 1) (hW _ hwW)
  refine ⟨x, ?_, ?_⟩
  · have h1 : w0 + (N + W + 1) * M - 1 < b ^ (w0 + (N + W + 1) * M - 1) := Nat.lt_pow_self (by omega)
    have h2 : b ^ (w0 + (N + W + 1) * M - 1) ≤ d * b ^ (w0 + (N + W + 1) * M - 1) :=
      Nat.le_mul_of_pos_left _ hd
    omega
  · intro hR
    have ex : xk b P d a = x := by
      unfold xk; rw [← hdx, Nat.ofDigits_digits]
    have eT : xk b P d (a + e) = T^[v.length] x := by
      unfold xk; rw [← hdT, Nat.ofDigits_digits]
    have hR' : ratRel b D (xk b P d a) (xk b P d (a + e)) := by rw [ex, eT]; exact hR
    exact lemma3bGen_holds b hb d hd hdb P hP Q D hT hWF a e (Or.inl (by omega)) he hL hR'

theorem orbitQ1b3_holds : orbitQ1b3_stmt.{u} := by
  intro Q _ hq D hT hWF N
  have hlen : vF3a.length = 19 := by decide
  have := orbitFam_holds.{u} 3 1 3 4 vF3a 372687 372690 (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by rw [hlen]; norm_num) famCerts_holds.1 Q D (by rw [hq]; norm_num)
    (by rw [hq]; simp [lcmUpTo]) hT hWF N
  rwa [hlen] at this

theorem orbitQ1b6_holds : orbitQ1b6_stmt.{u} := by
  intro Q _ hq D hT hWF N
  have hlen : vF6.length = 7 := by decide
  have := orbitFam_holds.{u} 6 1 2 1 vF6 75 75 (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by rw [hlen]; norm_num) famCerts_holds.2.2.2.2 Q D (by rw [hq]; norm_num)
    (by rw [hq]; simp [lcmUpTo]) hT hWF N
  rwa [hlen] at this

end Collatz.Buchi.R3.RatRd
