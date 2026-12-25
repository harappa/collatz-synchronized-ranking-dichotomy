import CollatzProof.Buchi.R3.F12.Defs

/-!
# Module `F12.F0B` of `R3/F12` (Collatz arithmetic)

Proves lemmas on Collatz arithmetic.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi Collatz.Buchi.TopShort

/-- **`F12.arm`**: for $k = 2^e3^ck''$ and a word $\omega$ of length $L$,
$T^{eL}(\omega(u)) = a_\omega + 3^{h_\omega}k''^Lu$ (from `T_iter_add`). -/
theorem arm {k e c k'' : ℕ} (hk : k = 2 ^ e * 3 ^ c * k'') (w : List ℕ) :
    ∃ a h, ∀ u, T^[e * w.length] (wv k w u) = a + 3 ^ h * k'' ^ w.length * u := by
  obtain ⟨e', he'⟩ := AutoWF.T_iter_add (e * w.length) (Nat.ofDigits k w)
  refine ⟨T^[e * w.length] (Nat.ofDigits k w), e' + c * w.length, fun u => ?_⟩
  have h1 : wv k w u = Nat.ofDigits k w +
      2 ^ (e * w.length) * (3 ^ (c * w.length) * k'' ^ w.length * u) := by
    unfold wv; rw [hk]; ring
  rw [h1, he', pow_add]; ring

/-! ### Preparation for `F12.merge`: reaching families -/

section MergeAux

variable {ι : Type*} (lam : ℕ)

/-- From the family $a_i + 3^{h_i}\lambda u$, restricting the 2-adic class $r \bmod 2^d$ of $u$ and advancing $d$ steps gives the family
$a'_i + 3^{h'_i}\lambda v$. -/
private def FR (a h a' h' : ι → ℕ) : Prop :=
  ∃ d r, r < 2 ^ d ∧ ∀ i v, T^[d] (a i + 3 ^ h i * lam * (r + 2 ^ d * v)) = a' i + 3 ^ h' i * lam * v

private lemma FR_refl (a h : ι → ℕ) : FR lam a h a h := ⟨0, 0, by norm_num, fun i v => by simp⟩

private lemma FR_trans {a h a' h' a'' h'' : ι → ℕ} (h1 : FR lam a h a' h') (h2 : FR lam a' h' a'' h'') :
    FR lam a h a'' h'' := by
  obtain ⟨d, r, hr, H⟩ := h1
  obtain ⟨d', r', hr', H'⟩ := h2
  refine ⟨d' + d, r + 2 ^ d * r', ?_, fun i v => ?_⟩
  · have h3 : 2 ^ d * (r' + 1) ≤ 2 ^ d * 2 ^ d' := Nat.mul_le_mul_left _ hr'
    rw [pow_add]
    nlinarith
  · rw [Function.iterate_add_apply,
      show r + 2 ^ d * r' + 2 ^ (d' + d) * v = r + 2 ^ d * (r' + 2 ^ d' * v) by ring, H, H']

/-- The image after one step (constant part). -/
private def stA (a h : ι → ℕ) (b : ℕ) : ι → ℕ := fun l => T (a l + 3 ^ h l * lam * b)

/-- The image after one step (exponent part). -/
private def stH (a h : ι → ℕ) (b : ℕ) : ι → ℕ := fun l => h l + (a l + 3 ^ h l * lam * b) % 2

private lemma FR_step (a h : ι → ℕ) (b : ℕ) (hb : b < 2) :
    FR lam a h (stA lam a h b) (stH lam a h b) := by
  refine ⟨1, b, by simpa using hb, fun i v => ?_⟩
  have := AutoWF.T_add_two_pow (a i + 3 ^ h i * lam * b) 0 (3 ^ h i * lam * v)
  simp only [Function.iterate_one, stA, stH]
  rw [show a i + 3 ^ h i * lam * (b + 2 ^ 1 * v) =
      a i + 3 ^ h i * lam * b + 2 ^ (0 + 1) * (3 ^ h i * lam * v) by ring, this, pow_add]
  ring

private lemma f0b_odd_coef (hlam : lam % 2 = 1) (p : ℕ) : (3 ^ p * lam) % 2 = 1 := by
  rw [Nat.mul_mod, Nat.pow_mod]; simp [hlam]

private lemma f0b_par (hlam : lam % 2 = 1) (x p b : ℕ) (hb : b < 2) :
    (x + 3 ^ p * lam * b) % 2 = (x + b) % 2 := by
  have hc := f0b_odd_coef lam hlam p
  interval_cases b
  · simp
  · omega

private lemma f0b_choose (y t : ℕ) (ht : t < 2) : ∃ b, b < 2 ∧ (y + b) % 2 = t := by
  by_cases h : y % 2 = t
  · exact ⟨0, by norm_num, by simpa using h⟩
  · exact ⟨1, by norm_num, by omega⟩

private lemma f0b_T_ev {n : ℕ} (h : n % 2 = 0) : 2 * T n = n := by
  unfold T; simp [h]; omega

private lemma f0b_T_od {n : ℕ} (h : n % 2 = 1) : 2 * T n = 3 * n + 1 := by
  unfold T; simp [h]; omega

private lemma FR_eq (hlam : lam % 2 = 1) {a h a' h' : ι → ℕ} (H : FR lam a h a' h') {i l : ι}
    (ha : a i = a l) (hh : h i = h l) : a' i = a' l ∧ h' i = h' l := by
  obtain ⟨d, r, -, H⟩ := H
  have h0 := H i 0
  have h0' := H l 0
  have h1 := H i 1
  have h1' := H l 1
  rw [ha, hh] at h0 h1
  have e0 : a' i + 3 ^ h' i * lam * 0 = a' l + 3 ^ h' l * lam * 0 := h0.symm.trans h0'
  have e1 : a' i + 3 ^ h' i * lam * 1 = a' l + 3 ^ h' l * lam * 1 := h1.symm.trans h1'
  simp only [mul_zero, add_zero, mul_one] at e0 e1
  refine ⟨e0, ?_⟩
  rw [e0] at e1
  have e2 : 3 ^ h' i * lam = 3 ^ h' l * lam := by omega
  have hl : 0 < lam := by omega
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (Nat.eq_of_mul_eq_mul_right hl e2)

/-! ### Merging two expressions (via the relation $X = 3^kY + E$) -/

/-- The case $k = 1$: from $a_i = 3a_j + F$ ($F > 0$) and $h_i = h_j + 1$, one can reach $h'_i = h'_j$ and
$a'_i = a'_j + G$ ($2G + 1 \le F$). -/
private lemma f0b_W (hlam : lam % 2 = 1) (i j : ι) : ∀ F, ∀ a h : ι → ℕ, 0 < F →
    a i = 3 * a j + F → h i = h j + 1 →
    ∃ a' h', FR lam a h a' h' ∧ h' i = h' j ∧ ∃ G, a' i = a' j + G ∧ 2 * G + 1 ≤ F := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro a h hF ha hh
  rcases Nat.mod_two_eq_zero_or_one F with hFe | hFo
  · obtain ⟨b, hb, hpb⟩ := f0b_choose (a j) 0 (by norm_num)
    have p2 := f0b_par lam hlam (a j) (h j) b hb
    have p1 := f0b_par lam hlam (a i) (h i) b hb
    have hn : a i + 3 ^ h i * lam * b = 3 * (a j + 3 ^ h j * lam * b) + F := by
      rw [ha, hh, pow_succ]; ring
    have t1 := f0b_T_ev (n := a i + 3 ^ h i * lam * b) (by omega)
    have t2 := f0b_T_ev (n := a j + 3 ^ h j * lam * b) (by omega)
    obtain ⟨a', h', H', hh', G, hG, hGF⟩ := ih (F / 2) (by omega) (stA lam a h b) (stH lam a h b)
      (by omega) (by simp only [stA]; omega) (by simp only [stH]; omega)
    exact ⟨a', h', FR_trans lam (FR_step lam a h b hb) H', hh', G, hG, by omega⟩
  · obtain ⟨b, hb, hpb⟩ := f0b_choose (a j) 1 (by norm_num)
    have p2 := f0b_par lam hlam (a j) (h j) b hb
    have p1 := f0b_par lam hlam (a i) (h i) b hb
    have hn : a i + 3 ^ h i * lam * b = 3 * (a j + 3 ^ h j * lam * b) + F := by
      rw [ha, hh, pow_succ]; ring
    have t1 := f0b_T_ev (n := a i + 3 ^ h i * lam * b) (by omega)
    have t2 := f0b_T_od (n := a j + 3 ^ h j * lam * b) (by omega)
    exact ⟨stA lam a h b, stH lam a h b, FR_step lam a h b hb, by simp only [stH]; omega,
      (F - 1) / 2, by simp only [stA]; omega, by omega⟩

/-- The case $k = 0$: from $a_i = a_j + E$ ($E \ge 0$) and $h_i = h_j$, the two can be merged. -/
private lemma f0b_Z (hlam : lam % 2 = 1) (i j : ι) : ∀ E, ∀ a h : ι → ℕ, a i = a j + E →
    h i = h j → ∃ a' h', FR lam a h a' h' ∧ a' i = a' j ∧ h' i = h' j := by
  intro E
  induction E using Nat.strong_induction_on with
  | _ E ih =>
  intro a h ha hh
  rcases Nat.eq_zero_or_pos E with hE0 | hEpos
  · exact ⟨a, h, FR_refl lam a h, by omega, hh⟩
  obtain ⟨b, hb, hpb⟩ := f0b_choose (a j) 0 (by norm_num)
  have p2 := f0b_par lam hlam (a j) (h j) b hb
  have p1 := f0b_par lam hlam (a i) (h i) b hb
  have hn : a i + 3 ^ h i * lam * b = (a j + 3 ^ h j * lam * b) + E := by rw [ha, hh]; ring
  have t2 := f0b_T_ev (n := a j + 3 ^ h j * lam * b) (by omega)
  rcases Nat.mod_two_eq_zero_or_one E with hEe | hEo
  · have t1 := f0b_T_ev (n := a i + 3 ^ h i * lam * b) (by omega)
    obtain ⟨a', h', H', e1, e2⟩ := ih (E / 2) (by omega) (stA lam a h b) (stH lam a h b)
      (by simp only [stA]; omega) (by simp only [stH]; omega)
    exact ⟨a', h', FR_trans lam (FR_step lam a h b hb) H', e1, e2⟩
  · have t1 := f0b_T_od (n := a i + 3 ^ h i * lam * b) (by omega)
    obtain ⟨a1, h1, H1, hh1, G, hG, hGF⟩ := f0b_W lam hlam i j ((3 * E + 1) / 2)
      (stA lam a h b) (stH lam a h b) (by omega) (by simp only [stA]; omega)
      (by simp only [stH]; omega)
    obtain ⟨a2, h2, H2, e1, e2⟩ := ih G (by omega) a1 h1 hG hh1
    exact ⟨a2, h2, FR_trans lam (FR_trans lam (FR_step lam a h b hb) H1) H2, e1, e2⟩

private lemma f0b_Zs (hlam : lam % 2 = 1) (i j : ι) (a h : ι → ℕ) (hh : h i = h j) :
    ∃ a' h', FR lam a h a' h' ∧ a' i = a' j ∧ h' i = h' j := by
  by_cases hle : a j ≤ a i
  · exact f0b_Z lam hlam i j (a i - a j) a h (by omega) hh
  · obtain ⟨a', h', H, e1, e2⟩ := f0b_Z lam hlam j i (a j - a i) a h (by omega) hh.symm
    exact ⟨a', h', H, e1.symm, e2.symm⟩

/-- An integer relation: $n_1 - 3^{k+1}n_2 = a_i - 3^{k+1}a_j$. -/
private lemma f0b_rel {a h : ι → ℕ} {i j : ι} {k : ℕ} (hh : h i = h j + (k + 1)) (b : ℕ) :
    ((a i + 3 ^ h i * lam * b : ℕ) : ℤ) - 3 ^ (k + 1) * ((a j + 3 ^ h j * lam * b : ℕ) : ℤ)
      = (a i : ℤ) - 3 ^ (k + 1) * a j := by
  push_cast; rw [hh, pow_add]; ring

/-- The case $k + 1 \ge 1$ with $E \ne 0$: lower $k$ by one, by strong induction on $\lvert E\rvert$. -/
private lemma f0b_L1 (hlam : lam % 2 = 1) (i j : ι) (k : ℕ) : ∀ m, ∀ a h : ι → ℕ,
    h i = h j + (k + 1) → ((a i : ℤ) - 3 ^ (k + 1) * a j) ≠ 0 →
    ((a i : ℤ) - 3 ^ (k + 1) * a j).natAbs = m → ∃ a' h', FR lam a h a' h' ∧ h' i = h' j + k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a h hh hE hm
  rcases Nat.mod_two_eq_zero_or_one (a i + a j) with hae | hao
  · obtain ⟨b, hb, hpb⟩ := f0b_choose (a j) 0 (by norm_num)
    have p2 := f0b_par lam hlam (a j) (h j) b hb
    have p1 := f0b_par lam hlam (a i) (h i) b hb
    have t1 := f0b_T_ev (n := a i + 3 ^ h i * lam * b) (by omega)
    have t2 := f0b_T_ev (n := a j + 3 ^ h j * lam * b) (by omega)
    have hZ := f0b_rel lam (a := a) hh b
    have t1' : (2 : ℤ) * (T (a i + 3 ^ h i * lam * b) : ℤ) =
        ((a i + 3 ^ h i * lam * b : ℕ) : ℤ) := by exact_mod_cast t1
    have t2' : (2 : ℤ) * (T (a j + 3 ^ h j * lam * b) : ℤ) =
        ((a j + 3 ^ h j * lam * b : ℕ) : ℤ) := by exact_mod_cast t2
    have h2 : 2 * ((stA lam a h b i : ℤ) - 3 ^ (k + 1) * stA lam a h b j) =
        (a i : ℤ) - 3 ^ (k + 1) * a j := by
      simp only [stA]
      linear_combination t1' - 3 ^ (k + 1) * t2' + hZ
    set E : ℤ := (a i : ℤ) - 3 ^ (k + 1) * a j with hEdef
    set E' : ℤ := (stA lam a h b i : ℤ) - 3 ^ (k + 1) * stA lam a h b j with hE'def
    have hlt : E'.natAbs < m := by clear_value E E'; omega
    have hne : E' ≠ 0 := by clear_value E E'; omega
    obtain ⟨a', h', H', e⟩ := ih _ hlt (stA lam a h b) (stH lam a h b)
      (by simp only [stH]; omega) hne rfl
    exact ⟨a', h', FR_trans lam (FR_step lam a h b hb) H', e⟩
  · obtain ⟨b, hb, hpb⟩ := f0b_choose (a j) 1 (by norm_num)
    have p2 := f0b_par lam hlam (a j) (h j) b hb
    have p1 := f0b_par lam hlam (a i) (h i) b hb
    exact ⟨stA lam a h b, stH lam a h b, FR_step lam a h b hb, by simp only [stH]; omega⟩

/-- The case $k + 1 \ge 1$: lower $k$ by one. -/
private lemma f0b_L (hlam : lam % 2 = 1) (i j : ι) (k : ℕ) (a h : ι → ℕ)
    (hh : h i = h j + (k + 1)) : ∃ a' h', FR lam a h a' h' ∧ h' i = h' j + k := by
  by_cases hE : ((a i : ℤ) - 3 ^ (k + 1) * a j) = 0
  · obtain ⟨b, hb, hpb⟩ := f0b_choose (a j) 1 (by norm_num)
    have p2 := f0b_par lam hlam (a j) (h j) b hb
    have p1 := f0b_par lam hlam (a i) (h i) b hb
    have hai : a i = 3 ^ (k + 1) * a j := by
      have := sub_eq_zero.mp hE
      exact_mod_cast this
    have hP : 3 ^ (k + 1) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have hPa : (3 ^ (k + 1) * a j) % 2 = a j % 2 := by rw [Nat.mul_mod, hP, one_mul, Nat.mod_mod]
    have t1 := f0b_T_od (n := a i + 3 ^ h i * lam * b) (by omega)
    have t2 := f0b_T_od (n := a j + 3 ^ h j * lam * b) (by omega)
    have hZ := f0b_rel lam (a := a) hh b
    have t1' : (2 : ℤ) * (T (a i + 3 ^ h i * lam * b) : ℤ) =
        3 * ((a i + 3 ^ h i * lam * b : ℕ) : ℤ) + 1 := by exact_mod_cast t1
    have t2' : (2 : ℤ) * (T (a j + 3 ^ h j * lam * b) : ℤ) =
        3 * ((a j + 3 ^ h j * lam * b : ℕ) : ℤ) + 1 := by exact_mod_cast t2
    have h2 : 2 * ((stA lam a h b i : ℤ) - 3 ^ (k + 1) * stA lam a h b j) = 1 - 3 ^ (k + 1) := by
      simp only [stA]
      linear_combination t1' - 3 ^ (k + 1) * t2' + 3 * hZ + 3 * hE
    have h3 : (3 : ℤ) ≤ 3 ^ (k + 1) := by
      calc (3 : ℤ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hne : ((stA lam a h b i : ℤ) - 3 ^ (k + 1) * stA lam a h b j) ≠ 0 := by
      intro h0; rw [h0] at h2; linarith
    obtain ⟨a', h', H', e⟩ := f0b_L1 lam hlam i j k _ (stA lam a h b) (stH lam a h b)
      (by simp only [stH]; omega) hne rfl
    exact ⟨a', h', FR_trans lam (FR_step lam a h b hb) H', e⟩
  · exact f0b_L1 lam hlam i j k _ a h hh hE rfl

private lemma f0b_Lk (hlam : lam % 2 = 1) (i j : ι) : ∀ k, ∀ a h : ι → ℕ, h i = h j + k →
    ∃ a' h', FR lam a h a' h' ∧ h' i = h' j := by
  intro k
  induction k with
  | zero => intro a h hh; exact ⟨a, h, FR_refl lam a h, by simpa using hh⟩
  | succ k ih =>
    intro a h hh
    obtain ⟨a1, h1, H1, e1⟩ := f0b_L lam hlam i j k a h hh
    obtain ⟨a2, h2, H2, e2⟩ := ih a1 h1 e1
    exact ⟨a2, h2, FR_trans lam H1 H2, e2⟩

/-- Merging a pair (the case of two expressions). -/
private lemma f0b_pair (hlam : lam % 2 = 1) (i j : ι) (a h : ι → ℕ) :
    ∃ a' h', FR lam a h a' h' ∧ a' i = a' j ∧ h' i = h' j := by
  have H0 : ∃ a1 h1, FR lam a h a1 h1 ∧ h1 i = h1 j := by
    by_cases hle : h j ≤ h i
    · exact f0b_Lk lam hlam i j (h i - h j) a h (by omega)
    · obtain ⟨a1, h1, H, e⟩ := f0b_Lk lam hlam j i (h j - h i) a h (by omega)
      exact ⟨a1, h1, H, e.symm⟩
  obtain ⟨a1, h1, H1, e1⟩ := H0
  obtain ⟨a2, h2, H2, e2, e3⟩ := f0b_Zs lam hlam i j a1 h1 e1
  exact ⟨a2, h2, FR_trans lam H1 H2, e2, e3⟩

/-- Merging over a finite index set (one index at a time). -/
private lemma f0b_family [DecidableEq ι] (hlam : lam % 2 = 1) (i0 : ι) : ∀ S : Finset ι,
    ∀ a h : ι → ℕ, ∃ a' h', FR lam a h a' h' ∧ ∀ l ∈ S, a' l = a' i0 ∧ h' l = h' i0 := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro a h; exact ⟨a, h, FR_refl lam a h, by simp⟩
  | insert j S hj ih =>
    intro a h
    obtain ⟨a1, h1, H1, hS⟩ := ih a h
    obtain ⟨a2, h2, H2, e1, e2⟩ := f0b_pair lam hlam j i0 a1 h1
    refine ⟨a2, h2, FR_trans lam H1 H2, fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact ⟨e1, e2⟩
    · obtain ⟨u1, u2⟩ := hS l hl
      exact FR_eq lam hlam H2 u1 u2

end MergeAux

/-- **`F12.merge`**: for odd $\lambda$, a finite nonempty family $a_i + 3^{h_i}\lambda u$, after restricting the 2-adic class of $u$ and advancing $d$ steps,
merges into a single expression $A + 3^s\lambda v$ ($3 \nmid A$, $s \ge 1$). -/
theorem merge {ι : Type*} [Finite ι] [Nonempty ι] (lam : ℕ) (hlam : lam % 2 = 1) (a h : ι → ℕ) :
    ∃ d r A s, 1 ≤ d ∧ r < 2 ^ d ∧ 1 ≤ A ∧ ¬ 3 ∣ A ∧ 1 ≤ s ∧
      ∀ i v, T^[d] (a i + 3 ^ h i * lam * (r + 2 ^ d * v)) = A + 3 ^ s * lam * v := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨a1, h1, ⟨d, r, hr, H⟩, hall⟩ := f0b_family lam hlam i0 Finset.univ a h
  obtain ⟨b, hb, hpb⟩ := f0b_choose (a1 i0) 1 (by norm_num)
  have p := f0b_par lam hlam (a1 i0) (h1 i0) b hb
  have tn := f0b_T_od (n := a1 i0 + 3 ^ h1 i0 * lam * b) (by omega)
  refine ⟨1 + d, r + 2 ^ d * b, T (a1 i0 + 3 ^ h1 i0 * lam * b), h1 i0 + 1, by omega, ?_,
    by omega, by omega, by omega, fun i v => ?_⟩
  · rw [pow_add]
    interval_cases b <;> simp <;> omega
  · obtain ⟨ea, eh⟩ := hall i (Finset.mem_univ i)
    rw [Function.iterate_add_apply,
      show r + 2 ^ d * b + 2 ^ (1 + d) * v = r + 2 ^ d * (b + 2 ^ 1 * v) by ring, H i, ea, eh,
      Function.iterate_one,
      show a1 i0 + 3 ^ h1 i0 * lam * (b + 2 ^ 1 * v) =
        a1 i0 + 3 ^ h1 i0 * lam * b + 2 ^ (0 + 1) * (3 ^ h1 i0 * lam * v) by ring,
      AutoWF.T_add_two_pow, show (a1 i0 + 3 ^ h1 i0 * lam * b) % 2 = 1 by omega]
    ring

/-! ### `F12.good_of_reach` and `F12.good_two_pow_mul` -/

private lemma f0b_T_le (n : ℕ) : T n ≤ 2 * n := by unfold T; split_ifs <;> omega

private lemma f0b_T_iter_le (t : ℕ) : ∀ n, T^[t] n ≤ 2 ^ t * n := by
  induction t with
  | zero => intro n; simp
  | succ t ih =>
    intro n
    rw [Function.iterate_succ_apply']
    calc T (T^[t] n) ≤ 2 * T^[t] n := f0b_T_le _
      _ ≤ 2 * (2 ^ t * n) := Nat.mul_le_mul_left _ (ih n)
      _ = 2 ^ (t + 1) * n := by ring

/-- **`F12.good_of_reach`**: if $b$ is fast, $T^{n_b}b = 1$, $T^t x' = 2^f b$, $t \le C$,
$f \ge 3C + n_b$ and $B < 2^{f - 3C - n_b}$ (the written proof's $f \ge 3C + n_b + \log_2(B+1)$), then $x'$ is good. -/
theorem good_of_reach {B b nb f t C x' : ℕ} (hb : 1 ≤ b) (hnb : nb ≤ 2 * ell b) (hb1 : T^[nb] b = 1)
    (ht : T^[t] x' = 2 ^ f * b) (htC : t ≤ C) (hf : 3 * C + nb ≤ f) (hB : B < 2 ^ (f - 3 * C - nb)) :
    Good B x' := by
  have hle := f0b_T_iter_le t x'
  rw [ht] at hle
  have hx : 2 ^ (f - t) ≤ x' := by
    have h2 : 2 ^ f * b = 2 ^ t * (2 ^ (f - t) * b) := by
      rw [← mul_assoc, ← pow_add, show t + (f - t) = f by omega]
    rw [h2] at hle
    have h3 : 2 ^ (f - t) * b ≤ x' := Nat.le_of_mul_le_mul_left hle (by positivity)
    calc 2 ^ (f - t) ≤ 2 ^ (f - t) * b := Nat.le_mul_of_pos_right _ hb
      _ ≤ x' := h3
  have hx1 : 1 ≤ x' := le_trans Nat.one_le_two_pow hx
  have hlog : f - t ≤ Nat.log 2 x' := Nat.le_log_of_pow_le (by norm_num) hx
  refine ⟨⟨hx1, t + f + nb, ?_, ?_⟩, ?_⟩
  · unfold ell; omega
  · rw [show t + f + nb = nb + (f + t) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, ht, T_iter_two_pow_mul, hb1]
  · calc B < 2 ^ (f - 3 * C - nb) := hB
      _ ≤ 2 ^ (f - t) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ x' := hx

private lemma f0b_log_two_pow_mul (b : ℕ) (hb : b ≠ 0) :
    ∀ i, Nat.log 2 (2 ^ i * b) = i + Nat.log 2 b
  | 0 => by simp
  | i + 1 => by
    rw [show 2 ^ (i + 1) * b = (2 ^ i * b) * 2 by ring,
      Nat.log_mul_base (by norm_num) (by positivity), f0b_log_two_pow_mul b hb i]
    ring

/-- **`F12.good_two_pow_mul`**: if $b$ is good, then so is $2^i b$. -/
theorem good_two_pow_mul {B b : ℕ} (hb : Good B b) (i : ℕ) : Good B (2 ^ i * b) := by
  obtain ⟨⟨hb1, n, hn, hTn⟩, hBb⟩ := hb
  have hpos : 0 < 2 ^ i := by positivity
  refine ⟨⟨?_, i + n, ?_, ?_⟩, ?_⟩
  · exact le_trans hb1 (Nat.le_mul_of_pos_left b hpos)
  · unfold ell at hn ⊢
    rw [f0b_log_two_pow_mul b (by omega) i]
    omega
  · rw [show i + n = n + i from add_comm _ _, Function.iterate_add_apply, T_iter_two_pow_mul, hTn]
  · exact lt_of_lt_of_le hBb (Nat.le_mul_of_pos_left b hpos)

/-! ### `F12.chain12` -/

/-- **`F12.chain12`** (transitivity): if every good $Z$ has some $1 \le d \le K$ with $R(Z, T^dZ)$, then
an eligible path $x \to y = T^t x$ of length $t \ge K$ satisfies $\forall i < K\ \exists j < K:\ R(T^ix, T^jy)$. -/
theorem chain12 {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z) {B K : ℕ}
    (hdesc : ∀ Z, Good B Z → ∃ d, 1 ≤ d ∧ d ≤ K ∧ R (T^[d] Z) Z) {x t : ℕ} (hel : Eligible B K x t) :
    ∀ i, i < K → ∃ j, j < K ∧ R (T^[j] (T^[t] x)) (T^[i] x) := by
  obtain ⟨hKt, hgood⟩ := hel
  have key : ∀ m p, t - p = m → p < t →
      ∃ q, t ≤ q ∧ q < t + K ∧ R (T^[q] x) (T^[p] x) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro p hm hp
      obtain ⟨d, hd1, hdK, hR⟩ := hdesc _ (hgood p hp.le)
      rw [← Function.iterate_add_apply] at hR
      by_cases hpd : t ≤ d + p
      · exact ⟨d + p, hpd, by omega, hR⟩
      · obtain ⟨q, hq1, hq2, hR'⟩ := ih (t - (d + p)) (by omega) (d + p) rfl (by omega)
        exact ⟨q, hq1, hq2, htrans _ _ _ hR' hR⟩
  intro i hi
  obtain ⟨q, hq1, hq2, hR⟩ := key _ i rfl (by omega)
  refine ⟨q - t, by omega, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hq1]
  exact hR

end Collatz.Buchi.R3.F12
