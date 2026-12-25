-- Namespace: Collatz.Buchi.R3.Half.
/- The first half is a copy of an earlier check file (without the `#print axioms` lines).
The second half (`namespace Collatz.Buchi.R3.Half.O5`) adds `Iff.rfl` with the statements, and the version in base 3. -/
import CollatzProof.Buchi.R3.RatRd.Statements

/-!
# `orbitQ1b6_stmt` remains true when `T` is replaced by `n / 2` (a contrast)

A reader with one state, `x = 6^n - 1` (the word `5^n`), `y = x / 128` (`n / 2` seven times). `y` contains the digit 5 and has fewer than `n` digits.
If there is a label `(5,5)`, or the two labels `(ε,5)` and `(5,ε)`, then `R(5,5)` contradicts forward well-foundedness. Otherwise each letter of the input
reads one letter of the output, so `n ≤ (the number of digits of y)`, a contradiction.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.Half.O5Six

open Collatz.Buchi.R3.RatRd

def Hh (n : ℕ) : ℕ := n / 2

theorem iterate_Hh (k x : ℕ) : Hh^[k] x = x / 2 ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, Hh, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

/-- `orbitQ1b6_stmt` with `T` replaced by `Hh`. -/
def orbitQ1b6H_stmt : Prop :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q = 1 → ∀ D : RatReader ℕ Q,
    PosTrans (ratRel 6 D) → PosFwdWF (ratRel 6 D) →
    ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ ¬ ratRel 6 D x (Hh^[7] x)

theorem ofDigits_rep5 (n : ℕ) : Nat.ofDigits 6 (List.replicate n 5) + 1 = 6 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem digits_rep5 (n : ℕ) : Nat.digits 6 (Nat.ofDigits 6 (List.replicate n 5)) = List.replicate n 5 := by
  apply Nat.digits_ofDigits 6 (by norm_num)
  · intro l hl; rw [List.eq_of_mem_replicate hl]; norm_num
  · intro hne
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by
      rcases n with _ | n
      · simp at hne
      · omega⟩
    simp [List.replicate_succ']

/-- There is a transition reading the output letter 5 (the input is only 5s). -/
theorem out5 {Q : Type} (D : RatReader ℕ Q) {p q : Q} {u w : List ℕ} (h : D.Run p u w q)
    (hu : ∀ c ∈ u, c = 5) (hw : 5 ∈ w) :
    ∃ p1 p2, D.step p1 (some 5) (some 5) p2 ∨ D.step p1 none (some 5) p2 := by
  induction h with
  | refl p => simp at hw
  | @cons p p' q α β u w hs _ ih =>
    rcases List.mem_append.1 hw with h5 | h5
    · cases β with
      | none => simp at h5
      | some c =>
        simp at h5
        subst h5
        cases α with
        | none => exact ⟨p, p', Or.inr hs⟩
        | some a =>
          have : a = 5 := hu a (by simp)
          subst this
          exact ⟨p, p', Or.inl hs⟩
    · exact ih (fun c hc => hu c (List.mem_append_right _ hc)) h5

/-- If there is no transition `(5, ε)`, the length of the input (only 5s) is at most the length of the output. -/
theorem count5 {Q : Type} (D : RatReader ℕ Q) {p q : Q} {u w : List ℕ} (h : D.Run p u w q)
    (hu : ∀ c ∈ u, c = 5) (hno : ∀ p p', ¬ D.step p (some 5) none p') : u.length ≤ w.length := by
  induction h with
  | refl p => simp
  | @cons p p' q α β u w hs _ ih =>
    have ih' := ih (fun c hc => hu c (List.mem_append_right _ hc))
    cases α with
    | none => cases β <;> simp <;> omega
    | some a =>
      have : a = 5 := hu a (by simp)
      subst this
      cases β with
      | none => exact absurd hs (hno p p')
      | some b => simp; omega

theorem orbitQ1b6H_holds : orbitQ1b6H_stmt := by
  intro Q _ hQ D _ hw N
  obtain ⟨s, hs⟩ := Fintype.card_eq_one_iff.1 hQ
  -- x = 6^(N+8) - 1
  set m := N
  set x := Nat.ofDigits 6 (List.replicate (m + 8) 5) with hxdef
  have hx1 : x + 1 = 6 ^ (m + 8) := ofDigits_rep5 (m + 8)
  set n' := Nat.ofDigits 6 (List.replicate (m + 1) 5) with hn'def
  have hn1 : n' + 1 = 6 ^ (m + 1) := ofDigits_rep5 (m + 1)
  have h67 : (6 : ℕ) ^ (m + 8) = 279936 * 6 ^ (m + 1) := by
    rw [show m + 8 = (m + 1) + 7 by ring, pow_add]; norm_num; ring
  have hy : Hh^[7] x = n' + 6 ^ (m + 1) * 2186 := by
    rw [iterate_Hh]
    norm_num
    omega
  -- The output word
  have hL : Nat.ofDigits 6 (List.replicate (m + 1) 5 ++ [2, 4, 0, 4, 1]) = n' + 6 ^ (m + 1) * 2186 := by
    rw [Nat.ofDigits_append, List.length_replicate]
    norm_num [Nat.ofDigits]
    exact hn'def.symm
  have hdy : Nat.digits 6 (Hh^[7] x) = List.replicate (m + 1) 5 ++ [2, 4, 0, 4, 1] := by
    rw [hy, ← hL]
    apply Nat.digits_ofDigits 6 (by norm_num)
    · intro l hl
      rcases List.mem_append.1 hl with h | h
      · rw [List.eq_of_mem_replicate h]; norm_num
      · simp at h; omega
    · intro hne; simp
  have hdx : Nat.digits 6 x = List.replicate (m + 8) 5 := digits_rep5 (m + 8)
  refine ⟨x, ?_, ?_⟩
  · have h1 : m + 8 < 2 ^ (m + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (m + 8) ≤ 6 ^ (m + 8) := Nat.pow_le_pow_left (by norm_num) _
    omega
  · rintro ⟨p, q, hp, hq, hr⟩
    rw [hdx, hdy] at hr
    have hps := hs p
    have hqs := hs q
    subst p
    subst q
    -- A contradiction from R(5,5)
    have h55 : ¬ ratRel 6 D 5 5 := by
      intro h
      exact hw ⟨fun _ => 5, fun _ => by norm_num, fun _ => h⟩
    have hd5 : Nat.digits 6 5 = [5] := Nat.digits_of_lt 6 5 (by norm_num) (by norm_num)
    obtain ⟨p1, p2, h12⟩ := out5 D hr (fun c hc => List.eq_of_mem_replicate hc) (by simp)
    rw [hs p1, hs p2] at h12
    rcases h12 with h12 | h12
    · apply h55
      unfold ratRel
      rw [hd5]
      refine ⟨s, s, hp, hq, ?_⟩
      simpa using RatReader.Run.cons h12 (RatReader.Run.refl s)
    · by_cases hno : ∃ a b, D.step a (some 5) none b
      · obtain ⟨a, b, hab⟩ := hno
        rw [hs a, hs b] at hab
        apply h55
        unfold ratRel
        rw [hd5]
        refine ⟨s, s, hp, hq, ?_⟩
        simpa using RatReader.Run.cons h12 (RatReader.Run.cons hab (RatReader.Run.refl s))
      · simp only [not_exists] at hno
        have := count5 D hr (fun c hc => List.eq_of_mem_replicate hc) hno
        simp at this


end Collatz.Buchi.R3.Half.O5Six

/-! ## Additions -/

namespace Collatz.Buchi.R3.Half.O5

open Collatz.Buchi Collatz.Buchi.R3.RatRd

/-- The corollary (base `b`, `t` steps) with the map `f` as a parameter (the universe is `Type`). -/
def orbitQ1_for (b t : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q = 1 → ∀ D : RatReader ℕ Q,
    PosTrans (ratRel b D) → PosFwdWF (ratRel b D) →
    ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ ¬ ratRel b D x (f^[t] x)

example : orbitQ1b6_stmt.{0} ↔ orbitQ1_for 6 7 T := Iff.rfl
example : orbitQ1b3_stmt.{0} ↔ orbitQ1_for 3 19 T := Iff.rfl
example : O5Six.orbitQ1b6H_stmt ↔ orbitQ1_for 6 7 O5Six.Hh := Iff.rfl

/-- Base 6: true also at `⌊n/2⌋`. -/
theorem orbitQ1b6_half : orbitQ1_for 6 7 (· / 2) := O5Six.orbitQ1b6H_holds

/-! ### Base 3 (`t = 19`). The witness is `x = 3^n - 1`, `n = 2^{17} (N+1)` (in Lean `2 ^ (16 + 1)`, so that `3 ^ 2 ^ 17` is not evaluated) (`2^19 ∣ x`).
`y = x / 2^19` satisfies `y ≡ -2^{-19} ≡ 580 (mod 3^6)`, and its low 6 base-3 digits are `1,1,1,0,1,2` (containing the digit 2). It has fewer than `n` digits. -/

theorem ofDigits_rep2 (n : ℕ) : Nat.ofDigits 3 (List.replicate n 2) + 1 = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem digits_rep2 (n : ℕ) : Nat.digits 3 (Nat.ofDigits 3 (List.replicate n 2)) = List.replicate n 2 := by
  apply Nat.digits_ofDigits 3 (by norm_num)
  · intro l hl; rw [List.eq_of_mem_replicate hl]; norm_num
  · intro hne
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by
      rcases n with _ | n
      · simp at hne
      · omega⟩
    simp [List.replicate_succ']

theorem out2 {Q : Type} (D : RatReader ℕ Q) {p q : Q} {u w : List ℕ} (h : D.Run p u w q)
    (hu : ∀ c ∈ u, c = 2) (hw : 2 ∈ w) :
    ∃ p1 p2, D.step p1 (some 2) (some 2) p2 ∨ D.step p1 none (some 2) p2 := by
  induction h with
  | refl p => simp at hw
  | @cons p p' q α β u w hs _ ih =>
    rcases List.mem_append.1 hw with h5 | h5
    · cases β with
      | none => simp at h5
      | some c =>
        simp at h5
        subst h5
        cases α with
        | none => exact ⟨p, p', Or.inr hs⟩
        | some a =>
          have : a = 2 := hu a (by simp)
          subst this
          exact ⟨p, p', Or.inl hs⟩
    · exact ih (fun c hc => hu c (List.mem_append_right _ hc)) h5

theorem count2 {Q : Type} (D : RatReader ℕ Q) {p q : Q} {u w : List ℕ} (h : D.Run p u w q)
    (hu : ∀ c ∈ u, c = 2) (hno : ∀ p p', ¬ D.step p (some 2) none p') : u.length ≤ w.length := by
  induction h with
  | refl p => simp
  | @cons p p' q α β u w hs _ ih =>
    have ih' := ih (fun c hc => hu c (List.mem_append_right _ hc))
    cases α with
    | none => cases β <;> simp <;> omega
    | some a =>
      have : a = 2 := hu a (by simp)
      subst this
      cases β with
      | none => exact absurd hs (hno p p')
      | some b => simp; omega

lemma iterate_half (k x : ℕ) : (fun n : ℕ => n / 2)^[k] x = x / 2 ^ k := O5Six.iterate_Hh k x

lemma three_pow_two_pow (j : ℕ) : 3 ^ (2 ^ (j + 1)) % 2 ^ (j + 3) = 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have ha : 3 ^ (2 ^ (j + 1)) = 2 ^ (j + 3) * (3 ^ (2 ^ (j + 1)) / 2 ^ (j + 3)) + 1 := by
      have := Nat.div_add_mod (3 ^ (2 ^ (j + 1))) (2 ^ (j + 3))
      rw [ih] at this
      omega
    set c := 3 ^ (2 ^ (j + 1)) / 2 ^ (j + 3)
    have e : 3 ^ (2 ^ (j + 1 + 1)) = (3 ^ (2 ^ (j + 1))) ^ 2 := by
      rw [← pow_mul, pow_succ 2 (j + 1)]
    rw [e, ha]
    have e2 : (2 ^ (j + 3) * c + 1) ^ 2 = 2 ^ (j + 1 + 3) * (c + 2 ^ (j + 2) * c ^ 2) + 1 := by ring
    rw [e2, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by norm_num))

lemma pow3_mod : 3 ^ (2 ^ (16 + 1)) % 2 ^ (16 + 3) = 1 := three_pow_two_pow 16

lemma two19_dvd (k : ℕ) : 2 ^ (16 + 3) ∣ 3 ^ (2 ^ (16 + 1) * k) - 1 := by
  have h1 : 3 ^ (2 ^ (16 + 1) * k) % 2 ^ (16 + 3) = 1 := by
    rw [pow_mul, Nat.pow_mod, pow3_mod, one_pow]
    norm_num
  have h2 : 1 ≤ 3 ^ (2 ^ (16 + 1) * k) := Nat.one_le_pow _ _ (by norm_num)
  exact (Nat.modEq_iff_dvd' h2).1 (by unfold Nat.ModEq; rw [h1]; norm_num)

lemma digits_580 : Nat.digits 3 580 = [1, 1, 1, 0, 1, 2] := by norm_num

theorem orbitQ1b3_half : orbitQ1_for 3 19 (· / 2) := by
  intro Q _ hQ D _ hw N
  obtain ⟨s, hs⟩ := Fintype.card_eq_one_iff.1 hQ
  set n := 2 ^ (16 + 1) * (N + 1) with hn
  set x := Nat.ofDigits 3 (List.replicate n 2) with hxdef
  have hx1 : x + 1 = 3 ^ n := ofDigits_rep2 n
  have hdx : Nat.digits 3 x = List.replicate n 2 := digits_rep2 n
  have h17 : (2 : ℕ) ^ (16 + 1) = 131072 := by norm_num
  have hn6 : 6 ≤ n := by rw [hn, h17]; omega
  -- `y = x / 2^19`, `2^19 * y = x`
  set y := x / 2 ^ 19 with hydef
  have hxd : 2 ^ 19 ∣ x := by
    have := two19_dvd (N + 1)
    rw [← hn, show (2 : ℕ) ^ (16 + 3) = 2 ^ 19 by norm_num] at this
    have e : x = 3 ^ n - 1 := by omega
    rw [e]; exact this
  have hxy : 2 ^ 19 * y = x := Nat.mul_div_cancel' hxd
  have hx729 : x % 729 = 728 := by
    have h3 : 3 ^ n % 729 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      have := pow_dvd_pow 3 hn6
      norm_num at this
      exact this
    omega
  have hy729 : y % 729 = 580 := by
    have : 524288 * y = x := by rw [← hxy]; norm_num
    omega
  have hdy : Nat.digits 3 y = [1, 1, 1, 0, 1, 2] ++ Nat.digits 3 (y / 729) := by
    have hy_eq : y = 580 + 3 ^ (Nat.digits 3 580).length * (y / 729) := by
      have h6 : (3 : ℕ) ^ (Nat.digits 3 580).length = 729 := by rw [digits_580]; norm_num
      rw [h6]
      omega
    calc Nat.digits 3 y = Nat.digits 3 (580 + 3 ^ (Nat.digits 3 580).length * (y / 729)) := by
          rw [← hy_eq]
      _ = Nat.digits 3 580 ++ Nat.digits 3 (y / 729) := (Nat.digits_append_digits (by norm_num)).symm
      _ = [1, 1, 1, 0, 1, 2] ++ Nat.digits 3 (y / 729) := by rw [digits_580]
  have h2y : 2 ∈ Nat.digits 3 y := by rw [hdy]; simp
  have hlen : (Nat.digits 3 y).length < n := by
    have hy3 : y < 3 ^ (n - 1) := by
      have h3n : 3 ^ n = 3 * 3 ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      omega
    have := (Nat.digits_length_le_iff (by norm_num : 1 < 3) y).2 hy3
    omega
  refine ⟨x, ?_, ?_⟩
  · have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by norm_num) _
    have h3 : N < n := by rw [hn, h17]; omega
    omega
  · rintro ⟨p, q, hp, hq, hr⟩
    rw [iterate_half, ← hydef, hdx] at hr
    have hps := hs p
    have hqs := hs q
    subst p
    subst q
    have h22 : ¬ ratRel 3 D 2 2 := by
      intro h
      exact hw ⟨fun _ => 2, fun _ => by norm_num, fun _ => h⟩
    have hd2 : Nat.digits 3 2 = [2] := Nat.digits_of_lt 3 2 (by norm_num) (by norm_num)
    obtain ⟨p1, p2, h12⟩ := out2 D hr (fun c hc => List.eq_of_mem_replicate hc) h2y
    rw [hs p1, hs p2] at h12
    rcases h12 with h12 | h12
    · apply h22
      unfold ratRel
      rw [hd2]
      refine ⟨s, s, hp, hq, ?_⟩
      simpa using RatReader.Run.cons h12 (RatReader.Run.refl s)
    · by_cases hno : ∃ a b, D.step a (some 2) none b
      · obtain ⟨a, b, hab⟩ := hno
        rw [hs a, hs b] at hab
        apply h22
        unfold ratRel
        rw [hd2]
        refine ⟨s, s, hp, hq, ?_⟩
        simpa using RatReader.Run.cons h12 (RatReader.Run.cons hab (RatReader.Run.refl s))
      · simp only [not_exists] at hno
        have := count2 D hr (fun c hc => List.eq_of_mem_replicate hc) hno
        simp at this
        omega

end Collatz.Buchi.R3.Half.O5
