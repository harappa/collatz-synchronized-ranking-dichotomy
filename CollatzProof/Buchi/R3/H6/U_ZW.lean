import CollatzProof.Buchi.R3.H6.Defs

/-!
# `R3/H6`, implementation `U_ZW`: Zeckendorf words

The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H6.UZW`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi

namespace UZW

/-- The formula for the value of a concatenation. -/
theorem zvFrom_append (u v : List ℕ) (k : ℕ) :
    zvFrom k (u ++ v) = zvFrom k u + zvFrom (k + u.length) v := by
  induction u generalizing k with
  | nil => simp [zvFrom]
  | cons d u ih =>
    simp only [List.cons_append, zvFrom, ih, List.length_cons]
    rw [show k + 1 + u.length = k + (u.length + 1) by omega]; ring

theorem zvFrom_replicate_zero (k n : ℕ) : zvFrom k (List.replicate n 0) = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, zvFrom, ih]

/-- Validity of a word with a last letter appended. -/
theorem valid_append_single {u : List ℕ} {d : ℕ} :
    Valid (u ++ [d]) ↔ Valid u ∧ d ≤ 1 ∧ ∀ e ∈ u.getLast?, e + d ≤ 1 := by
  unfold Valid
  rw [List.isChain_append]
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    refine ⟨⟨fun x hx => h1 x (List.mem_append_left _ hx), h2⟩, h1 d (by simp), ?_⟩
    intro e he
    exact h4 e he d (by simp)
  · rintro ⟨⟨h1, h2⟩, hd, h3⟩
    refine ⟨?_, h2, List.isChain_singleton d, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h1 x hx
      · simp at hx; omega
    · intro e he y hy
      simp at hy; subst hy; exact h3 e he

theorem valid_of_append {u v : List ℕ} (h : Valid (u ++ v)) : Valid u :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), h.2.left_of_append⟩

theorem valid_nil : Valid [] := ⟨by simp, List.isChain_nil⟩

theorem concat_cases (w : List ℕ) : w = [] ∨ ∃ u d, w = u ++ [d] := by
  rcases List.eq_nil_or_concat w with h | ⟨u, d, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, d, by simpa using h⟩

/-- For `m ≥ 1`, `F_{m+j} ≤ 2^j F_m`. -/
theorem fib_add_le_two_pow_mul {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    Nat.fib (m + j) ≤ 2 ^ j * Nat.fib m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Nat.fib (m + j + 1) ≤ 2 * Nat.fib (m + j) := by
      obtain ⟨r, hr⟩ : ∃ r, m + j = r + 1 := ⟨m + j - 1, by omega⟩
      rw [hr, Nat.fib_add_two]
      have : Nat.fib r ≤ Nat.fib (r + 1) := Nat.fib_mono (by omega)
      omega
    calc Nat.fib (m + (j + 1)) = Nat.fib (m + j + 1) := by rw [Nat.add_assoc]
      _ ≤ 2 * Nat.fib (m + j) := h1
      _ ≤ 2 * (2 ^ j * Nat.fib m) := by omega
      _ = 2 ^ (j + 1) * Nat.fib m := by ring

end UZW

open UZW

/-- Appending one letter at the top. -/
theorem zv_append_single (u : List ℕ) (d : ℕ) : zv (u ++ [d]) = zv u + d * Nat.fib (u.length + 2) := by
  unfold zv
  rw [zvFrom_append]
  simp [zvFrom]

/-- Zeros at the top do not change the value. -/
theorem zv_append_replicate_zero (w : List ℕ) (k : ℕ) : zv (w ++ List.replicate k 0) = zv w := by
  unfold zv
  rw [zvFrom_append, zvFrom_replicate_zero]; simp

/-- Zeros at the top preserve validity. -/
theorem valid_append_replicate_zero {w : List ℕ} (hw : Valid w) (k : ℕ) :
    Valid (w ++ List.replicate k 0) := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, valid_append_single]
    refine ⟨ih, by omega, ?_⟩
    intro e he
    have : e ∈ w ++ List.replicate k 0 := List.mem_of_getLast? he
    rcases List.mem_append.mp this with h | h
    · have := hw.1 e h; omega
    · have := List.eq_of_mem_replicate h; omega

/-- The upper bound on the value. -/
theorem zv_lt_fib {w : List ℕ} (hw : Valid w) : zv w < Nat.fib (w.length + 2) := by
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases concat_cases w with rfl | ⟨u, d, rfl⟩
    · simp only [List.length_nil] at h; subst h; decide
    · rw [valid_append_single] at hw
      obtain ⟨hu, hd, hlast⟩ := hw
      simp only [List.length_append, List.length_singleton] at h
      subst h
      rw [zv_append_single]
      have ihu := ih u.length (by omega) hu rfl
      interval_cases d
      · have := Nat.fib_mono (show u.length + 2 ≤ u.length + 1 + 2 by omega)
        omega
      · rcases concat_cases u with rfl | ⟨u', e, rfl⟩
        · decide
        · have he : e = 0 := by
            have := hlast e (by simp); omega
          subst he
          rw [valid_append_single] at hu
          have ihu' := ih u'.length
            (by simp only [List.length_append, List.length_singleton]; omega) hu.1 rfl
          rw [zv_append_single] at ihu ⊢
          simp only [List.length_append, List.length_singleton] at ihu ⊢
          have hf : Nat.fib (u'.length + 1 + 1 + 2) =
              Nat.fib (u'.length + 2) + Nat.fib (u'.length + 1 + 2) := by
            rw [show u'.length + 1 + 1 + 2 = (u'.length + 2) + 2 by omega, Nat.fib_add_two]
          omega

/-- The lower bound on the value: if the last letter is 1, then $F_{\lvert w\rvert+1} \le \mathrm{zv}(w)$ (validity is not needed). -/
theorem fib_le_zv_last (u : List ℕ) : Nat.fib (u.length + 2) ≤ zv (u ++ [1]) := by
  rw [zv_append_single]; omega

/-- Valid words of the same length are determined by their value. -/
theorem eq_of_valid_of_zv {w w' : List ℕ} (hw : Valid w) (hw' : Valid w')
    (hlen : w.length = w'.length) (h : zv w = zv w') : w = w' := by
  induction w using List.reverseRecOn generalizing w' with
  | nil => simp at hlen; exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | append_singleton u d ih =>
    rcases concat_cases w' with rfl | ⟨u', d', rfl⟩
    · simp at hlen
    · simp only [List.length_append, List.length_singleton] at hlen
      have hl : u.length = u'.length := by omega
      rw [valid_append_single] at hw hw'
      rw [zv_append_single, zv_append_single, hl] at h
      have hu := zv_lt_fib hw.1
      have hu' := zv_lt_fib hw'.1
      rw [hl] at hu
      have hd := hw.2.1
      have hd' := hw'.2.1
      have hdd : d = d' := by
        interval_cases d <;> interval_cases d' <;> omega
      subst hdd
      rw [ih hw.1 hw'.1 hl (by omega)]

namespace UZW

theorem zdAux_zero (f : ℕ) : zdAux f 0 = [] := by
  cases f <;> simp [zdAux]

/-- Appending 1 to a valid word that is empty or ends in 0. -/
theorem valid_append_one {v : List ℕ} (hv : Valid v) (hl : ∀ e ∈ v.getLast?, e = 0) :
    Valid (v ++ [1]) := by
  rw [valid_append_single]
  refine ⟨hv, le_refl _, ?_⟩
  intro e he; rw [hl e he]

/-- Properties of the greedy construction with fuel `f ≥ n`. -/
theorem zdAux_spec (f : ℕ) : ∀ n, n ≤ f →
    Valid (zdAux f n) ∧ zv (zdAux f n) = n ∧ (n ≠ 0 → ∃ u, zdAux f n = u ++ [1]) := by
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    exact ⟨valid_nil, rfl, fun h => absurd rfl h⟩
  | succ f ih =>
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; rw [zdAux_zero]; exact ⟨valid_nil, rfl, fun h => absurd rfl h⟩
    set G := Nat.greatestFib n with hG
    have hG2 : 2 ≤ G := Nat.le_greatestFib.mpr (by rw [Nat.fib_two]; omega)
    have hFG := Nat.fib_greatestFib_le n
    have hFG1 := Nat.lt_fib_greatestFib_add_one n
    rw [← hG] at hFG hFG1
    have hfibpos : 1 ≤ Nat.fib G := by
      have := Nat.fib_mono hG2; rw [Nat.fib_two] at this; exact this
    set n' := n - Nat.fib G with hn'
    have hn'f : n' ≤ f := by omega
    have hrec : Nat.fib (G + 1) = Nat.fib (G - 1) + Nat.fib G := by
      obtain ⟨r, hr⟩ : ∃ r, G = r + 1 := ⟨G - 1, by omega⟩
      rw [hr, Nat.add_sub_cancel]
      exact Nat.fib_add_two
    have hn'lt : n' < Nat.fib (G - 1) := by omega
    obtain ⟨hv', hz', hl'⟩ := ih n' hn'f
    set w' := zdAux f n' with hw'
    -- The length estimate: if `w'` is not empty, then `|w'| ≤ G - 3`
    have hlen' : w' = [] ∨ w'.length + 3 ≤ G := by
      rcases concat_cases w' with h | ⟨u, d, h⟩
      · exact Or.inl h
      · right
        have hn'0 : n' ≠ 0 := by
          intro h0
          rw [h0, zdAux_zero] at hw'
          rw [hw'] at h; simp at h
        obtain ⟨u1, hu1⟩ := hl' hn'0
        have hle := fib_le_zv_last u1
        rw [← hu1, hz'] at hle
        have hlen1 : w'.length = u1.length + 1 := by rw [hu1]; simp
        by_contra hcon
        have : Nat.fib (G - 1) ≤ Nat.fib (u1.length + 2) := Nat.fib_mono (by omega)
        omega
    have hlenle : w'.length ≤ G - 2 := by
      rcases hlen' with h | h
      · rw [h]; simp
      · omega
    have hunfold : zdAux (f + 1) n = padTo (G - 2) w' ++ [1] := by
      rw [zdAux]; simp only [hn0, ↓reduceIte]; rfl
    rw [hunfold]
    have hpad : padTo (G - 2) w' = w' ++ List.replicate (G - 2 - w'.length) 0 := rfl
    have hpadlen : (padTo (G - 2) w').length = G - 2 := by
      rw [length_padTo]; omega
    refine ⟨?_, ?_, fun _ => ⟨_, rfl⟩⟩
    · apply valid_append_one
      · rw [hpad]; exact valid_append_replicate_zero hv' _
      · intro e he
        rw [hpad] at he
        rcases hlen' with h | h
        · rw [h] at he
          simp only [List.nil_append, List.length_nil] at he
          have := List.mem_of_getLast? he
          exact List.eq_of_mem_replicate this
        · rw [List.getLast?_append_of_ne_nil] at he
          · exact List.eq_of_mem_replicate (List.mem_of_getLast? he)
          · simp; omega
    · rw [zv_append_single, hpad, zv_append_replicate_zero, hz', ← hpad, hpadlen,
        show G - 2 + 2 = G by omega]
      omega

end UZW

/-- Existence of the Zeckendorf representation: validity. -/
theorem zd_valid (n : ℕ) : Valid (zd n) := (zdAux_spec n n le_rfl).1

/-- Existence of the Zeckendorf representation: the value. -/
theorem zv_zd (n : ℕ) : zv (zd n) = n := (zdAux_spec n n le_rfl).2.1

/-- Existence of the Zeckendorf representation: if `n ≠ 0`, the last letter is 1. -/
theorem zd_last {n : ℕ} (hn : n ≠ 0) : ∃ u, zd n = u ++ [1] := (zdAux_spec n n le_rfl).2.2 hn

/-- The Zeckendorf word of 0 is empty: $\mathrm{zd}(0) = []$. -/
theorem zd_zero : zd 0 = [] := rfl

/-- Uniqueness of the Zeckendorf representation: a valid word whose last letter is 1 is the `zd` of its value. -/
theorem zd_zv_of_last {w : List ℕ} (hw : Valid w) (hl : ∃ u, w = u ++ [1]) : zd (zv w) = w := by
  obtain ⟨u, rfl⟩ := hl
  set n := zv (u ++ [1]) with hn
  have hlow := fib_le_zv_last u
  have hup := zv_lt_fib hw
  have hn0 : n ≠ 0 := by
    have : 1 ≤ Nat.fib (u.length + 2) := Nat.fib_pos.mpr (by omega)
    omega
  obtain ⟨u', hu'⟩ := zd_last hn0
  have hv := zd_valid n
  have hz := zv_zd n
  rw [hu'] at hv hz
  have hlow' := fib_le_zv_last u'
  have hup' := zv_lt_fib hv
  rw [hz] at hlow' hup'
  rw [← hn] at hlow hup
  simp only [List.length_append, List.length_singleton] at hup hup'
  have hlen : u.length = u'.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := Nat.fib_mono (show u.length + 1 + 2 ≤ u'.length + 2 by omega)
      omega
    · have := Nat.fib_mono (show u'.length + 1 + 2 ≤ u.length + 2 by omega)
      omega
  rw [hu']
  exact eq_of_valid_of_zv hv hw (by simp [hlen]) (by rw [hz])

/-- The lower bound in terms of the length. -/
theorem fib_zlen_le {n : ℕ} (hn : 1 ≤ n) : Nat.fib (zlen n + 1) ≤ n := by
  obtain ⟨u, hu⟩ := zd_last (show n ≠ 0 by omega)
  have h := fib_le_zv_last u
  rw [← hu, zv_zd] at h
  unfold zlen; rw [hu]; simpa using h

/-- The upper bound in terms of the length. -/
theorem lt_fib_zlen (n : ℕ) : n < Nat.fib (zlen n + 2) := by
  have := zv_lt_fib (zd_valid n)
  rwa [zv_zd] at this

/-- (Used in step 2 of case B.) If the length is at most `K`, the value is less than `fib (K + 2)`. -/
theorem lt_fib_of_zlen_le {n K : ℕ} (h : zlen n ≤ K) : n < Nat.fib (K + 2) :=
  lt_of_lt_of_le (lt_fib_zlen n) (Nat.fib_mono (by omega))

/-- A bound on the value from a bound on the length. -/
theorem lt_of_zlen_le {a b s : ℕ} (h : zlen a ≤ zlen b + s) : a < 2 ^ (s + 1) * (b + 1) := by
  have h1 := lt_fib_of_zlen_le h
  have h2 := fib_add_le_two_pow_mul (m := zlen b + 1) (by omega) (s + 1)
  rw [show zlen b + 1 + (s + 1) = zlen b + s + 2 by omega] at h2
  have h3 : Nat.fib (zlen b + 1) ≤ b + 1 := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [zlen, zd_zero]
    · have := fib_zlen_le hb; omega
  calc a < Nat.fib (zlen b + s + 2) := h1
    _ ≤ 2 ^ (s + 1) * Nat.fib (zlen b + 1) := h2
    _ ≤ 2 ^ (s + 1) * (b + 1) := Nat.mul_le_mul_left _ h3

end Collatz.Buchi.R3.H6
