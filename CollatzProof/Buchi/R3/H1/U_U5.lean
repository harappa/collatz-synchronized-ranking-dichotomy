import CollatzProof.Buchi.R3.H1.U_U1

/-!
# `R3/H1`, module `U_U5`

Record times (the "record times" of the written proof and the two cases of the claim). The definitions `recT` and `Sbig` are in `Defs.lean`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H1.UU5`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU5

variable {p K : ℕ} (G : PMap p K)

lemma sig_le_Sbig (c : Fin (p ^ K)) : G.sig c ≤ G.Sbig :=
  Finset.le_sup (f := G.sig) (Finset.mem_univ c)

lemma one_le_sig (hall : G.AllSigmaFin) (c : Fin (p ^ K)) : 1 ≤ G.sig c :=
  (G.sig_spec c (hall c)).1

lemma recT_strictMono (hall : G.AllSigmaFin) (n : ℕ) : StrictMono (G.recT n) := by
  apply strictMono_nat_of_lt_succ
  intro l
  show G.recT n l < G.recT n l + G.sig (G.cls (G.step^[G.recT n l] n))
  have := one_le_sig G hall (G.cls (G.step^[G.recT n l] n))
  omega

/-- $\sigma$ is the first return time: if $1 \le s$ and $\iota_s(u) < 0$, then $\sigma(u) \le s$. -/
lemma sig_le_of_neg (hall : G.AllSigmaFin) (u : ℕ) (hu : 1 ≤ u) (s : ℕ) (hs : 1 ≤ s)
    (hneg : G.lev u s < 0) : G.sig (G.cls u) ≤ s := by
  obtain ⟨-, -, hmin, -⟩ := G.sig_point hall u hu
  by_contra hlt
  have := hmin s hs (not_le.mp hlt)
  omega

/-- The level shifted by one step: $\iota_{i+1}(n) = \iota_1(n) + \iota_i(g(n))$. -/
lemma lev_succ (n i : ℕ) : G.lev n (i + 1) = G.lev n 1 + G.lev (G.step n) i := by
  rw [add_comm i 1, G.lev_add n 1 i]
  rfl

/-- The level within an interval is at least the record value at the start of the interval (a preliminary form of the third field of `lev_recT`). -/
lemma lev_interval (hall : G.AllSigmaFin) (n : ℕ) (hn : 1 ≤ n) (l i : ℕ)
    (h1 : G.recT n l ≤ i) (h2 : i < G.recT n (l + 1)) : G.lev n (G.recT n l) ≤ G.lev n i := by
  set m := G.step^[G.recT n l] n with hm
  have hm1 : 1 ≤ m := G.iterate_pos n _ hn
  obtain ⟨-, -, hmin, -⟩ := G.sig_point hall m hm1
  have hsucc : G.recT n (l + 1) = G.recT n l + G.sig (G.cls m) := rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [G.lev_add n (G.recT n l) k]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; rw [G.lev_zero]; simp
  · have := hmin k hk (by omega)
    rw [← hm]; linarith

/-- The levels before time $\tau_{l+1}$ are at least $\iota_{\tau_l}$. -/
lemma lev_before (hall : G.AllSigmaFin) (n : ℕ) (hn : 1 ≤ n) :
    ∀ l i, i < G.recT n (l + 1) → G.lev n (G.recT n l) ≤ G.lev n i := by
  intro l
  induction l with
  | zero =>
    intro i hi
    exact lev_interval G hall n hn 0 i (by simp [PMap.recT]) hi
  | succ l ih =>
    intro i hi
    by_cases hle : G.recT n (l + 1) ≤ i
    · exact lev_interval G hall n hn (l + 1) i hle hi
    · replace hle := not_le.mp hle
      have h1 := ih i hle
      -- The record values decrease
      set m := G.step^[G.recT n l] n with hm
      have hm1 : 1 ≤ m := G.iterate_pos n _ hn
      obtain ⟨-, hneg, -, -⟩ := G.sig_point hall m hm1
      have hsucc : G.recT n (l + 1) = G.recT n l + G.sig (G.cls m) := rfl
      have : G.lev n (G.recT n (l + 1)) = G.lev n (G.recT n l) + G.lev m (G.sig (G.cls m)) := by
        rw [hsucc, G.lev_add]
      linarith

/-- Lower bound on the level at record times: $\iota_{\tau_l} \ge -lK$. -/
lemma lev_recT_ge (hall : G.AllSigmaFin) (n : ℕ) (hn : 1 ≤ n) :
    ∀ l : ℕ, -((l : ℤ) * K) ≤ G.lev n (G.recT n l) := by
  intro l
  induction l with
  | zero => show -(((0 : ℕ) : ℤ) * K) ≤ G.lev n 0; rw [G.lev_zero]; simp
  | succ l ih =>
    set m := G.step^[G.recT n l] n with hm
    have hm1 : 1 ≤ m := G.iterate_pos n _ hn
    have hge := G.lev_sig_ge hall m hm1
    have hsucc : G.recT n (l + 1) = G.recT n l + G.sig (G.cls m) := rfl
    have : G.lev n (G.recT n (l + 1)) = G.lev n (G.recT n l) + G.lev m (G.sig (G.cls m)) := by
      rw [hsucc, G.lev_add]
    rw [this]
    push_cast
    linarith

/-- Correspondence of records (shift by one step): if $L \ge 2$ is a record of $n$, then $L - 1$ is a record of $g(n)$. -/
lemma record_shift_down (n L : ℕ) (hL : 2 ≤ L) (hrec : ∀ i < L, G.lev n L < G.lev n i) :
    ∀ i < L - 1, G.lev (G.step n) (L - 1) < G.lev (G.step n) i := by
  intro i hi
  have h := hrec (i + 1) (by omega)
  have e1 := lev_succ G n i
  have e2 := lev_succ G n (L - 1)
  rw [show L - 1 + 1 = L by omega] at e2
  linarith

/-- Correspondence of records (shift by one step, $\iota_1(n) < 0$): if $L' \ge 1$ is a record of $g(n)$, then $L' + 1$ is a record of $n$. -/
lemma record_shift_up (n L' : ℕ) (hneg : G.lev n 1 < 0)
    (hrec : ∀ i < L', G.lev (G.step n) L' < G.lev (G.step n) i) (hL' : 1 ≤ L') :
    ∀ i < L' + 1, G.lev n (L' + 1) < G.lev n i := by
  intro i hi
  have e2 := lev_succ G n L'
  rcases i with _ | i
  · rw [G.lev_zero]
    have h0 := hrec 0 (by omega)
    rw [G.lev_zero] at h0
    linarith
  · have h := hrec i (by omega)
    have e1 := lev_succ G n i
    linarith

end UU5

namespace PMap

variable {p K : ℕ} (G : PMap p K)

set_option linter.unusedVariables false in
lemma recT_succ_map (hall : G.AllSigmaFin) (n : ℕ) (hn : 1 ≤ n) (l : ℕ) :
    G.step^[G.recT n (l + 1)] n = G.retMap (G.step^[G.recT n l] n) := by
  show G.step^[G.recT n l + G.sig (G.cls (G.step^[G.recT n l] n))] n = _
  rw [add_comm, Function.iterate_add_apply]
  rfl

lemma recT_gap (hall : G.AllSigmaFin) (n l : ℕ) :
    G.recT n l < G.recT n (l + 1) ∧ G.recT n (l + 1) ≤ G.recT n l + G.Sbig := by
  show G.recT n l < G.recT n l + G.sig (G.cls (G.step^[G.recT n l] n)) ∧
    G.recT n l + G.sig (G.cls (G.step^[G.recT n l] n)) ≤ G.recT n l + G.Sbig
  have h1 := UU5.one_le_sig G hall (G.cls (G.step^[G.recT n l] n))
  have h2 := UU5.sig_le_Sbig G (G.cls (G.step^[G.recT n l] n))
  omega

lemma recT_le (hall : G.AllSigmaFin) (n l : ℕ) : G.recT n l ≤ l * G.Sbig := by
  induction l with
  | zero => simp [recT]
  | succ l ih =>
    have := (G.recT_gap hall n l).2
    rw [Nat.succ_mul]
    omega

/-- At each record the level drops by an amount in $[-K, -1]$, and within an interval it stays at least the record value. -/
lemma lev_recT (hall : G.AllSigmaFin) (n : ℕ) (hn : 1 ≤ n) (l : ℕ) :
    G.lev n (G.recT n (l + 1)) < G.lev n (G.recT n l) ∧
    G.lev n (G.recT n l) - K ≤ G.lev n (G.recT n (l + 1)) ∧
    ∀ i, G.recT n l ≤ i → i < G.recT n (l + 1) → G.lev n (G.recT n l) ≤ G.lev n i := by
  set m := G.step^[G.recT n l] n with hm
  have hm1 : 1 ≤ m := G.iterate_pos n _ hn
  obtain ⟨-, hneg, -, -⟩ := G.sig_point hall m hm1
  have hge := G.lev_sig_ge hall m hm1
  have hsucc : G.recT n (l + 1) = G.recT n l + G.sig (G.cls m) := rfl
  have e : G.lev n (G.recT n (l + 1)) = G.lev n (G.recT n l) + G.lev m (G.sig (G.cls m)) := by
    rw [hsucc, G.lev_add]
  refine ⟨by linarith, by linarith, ?_⟩
  intro i h1 h2
  exact UU5.lev_interval G hall n hn l i h1 h2

/-- Agreement with the written proof's definition of records: $L \ge 1$ is a strict prefix minimum if and only if $L = \tau_{l+1}$ for some $l$. -/
lemma isRecord_iff (hall : G.AllSigmaFin) (n : ℕ) (hn : 1 ≤ n) (L : ℕ) (hL : 1 ≤ L) :
    (∀ i < L, G.lev n L < G.lev n i) ↔ ∃ l, G.recT n (l + 1) = L := by
  have hmono := UU5.recT_strictMono G hall n
  constructor
  · intro hrec
    -- The largest l with τ_l < L
    have hex : ∃ l, L ≤ G.recT n l := ⟨L, hmono.id_le L⟩
    classical
    let l0 := Nat.find hex
    have hl0 : L ≤ G.recT n l0 := Nat.find_spec hex
    have hl0pos : l0 ≠ 0 := by
      intro h0
      have : L ≤ G.recT n 0 := h0 ▸ hl0
      simp [recT] at this
      omega
    obtain ⟨l, hl⟩ : ∃ l, l0 = l + 1 := ⟨l0 - 1, by omega⟩
    have hlt : G.recT n l < L := by
      have := Nat.find_min hex (show l < l0 by omega)
      omega
    refine ⟨l, ?_⟩
    rw [← hl]
    by_contra hne
    have hgt : L < G.recT n (l + 1) := by rw [← hl]; omega
    have h1 := UU5.lev_interval G hall n hn l L hlt.le hgt
    have h2 := hrec _ hlt
    linarith
  · rintro ⟨l, rfl⟩ i hi
    have h1 := UU5.lev_before G hall n hn l i hi
    have h2 := (G.lev_recT hall n hn l).1
    linarith

/-- The case $\iota_1(n) \ge 0$ of the claim: $\tau_j(g(n)) + 1 \le \tau_j(n)$ (**$j \ge 1$**; false for $j = 0$). -/
lemma recT_step_nonneg (hall : G.AllSigmaFin) (n : ℕ) (hn : 1 ≤ n) (h : 0 ≤ G.iota (G.cls n))
    (j : ℕ) (hj : 1 ≤ j) : G.recT (G.step n) j + 1 ≤ G.recT n j := by
  have hm1 : 1 ≤ G.step n := (G.step_spec n hn).2
  have hmonoN := UU5.recT_strictMono G hall n
  have hmonoM := UU5.recT_strictMono G hall (G.step n)
  have hlev1 : G.lev n 1 = G.iota (G.cls n) := G.lev_one n
  -- A record L of n is ≥ 2, and L - 1 is a record of g(n)
  have key : ∀ l, ∃ k, G.recT (G.step n) (k + 1) = G.recT n (l + 1) - 1 ∧ 2 ≤ G.recT n (l + 1) := by
    intro l
    have hrec := (G.isRecord_iff hall n hn (G.recT n (l + 1))
      (by have := hmonoN (Nat.zero_lt_succ l); simp [recT] at this ⊢; omega)).2 ⟨l, rfl⟩
    have h2 : 2 ≤ G.recT n (l + 1) := by
      have hpos : 1 ≤ G.recT n (l + 1) := by
        have := hmonoN (Nat.zero_lt_succ l); simp [recT] at this ⊢; omega
      by_contra hlt
      have h1 : G.recT n (l + 1) = 1 := by omega
      have := hrec 0 (by omega)
      rw [h1, G.lev_zero, hlev1] at this
      linarith
    have hdown := UU5.record_shift_down G n _ h2 hrec
    obtain ⟨k, hk⟩ := (G.isRecord_iff hall (G.step n) hm1 (G.recT n (l + 1) - 1) (by omega)).1 hdown
    exact ⟨k, hk, h2⟩
  have P : ∀ l, G.recT (G.step n) (l + 1) + 1 ≤ G.recT n (l + 1) := by
    intro l
    induction l with
    | zero =>
      obtain ⟨k, hk, h2⟩ := key 0
      have : G.recT (G.step n) (0 + 1) ≤ G.recT (G.step n) (k + 1) := hmonoM.monotone (by omega)
      omega
    | succ l ih =>
      obtain ⟨k, hk, h2⟩ := key (l + 1)
      have hlt : G.recT n (l + 1) < G.recT n (l + 1 + 1) := hmonoN (by omega)
      have hk' : G.recT (G.step n) (l + 1) < G.recT (G.step n) (k + 1) := by omega
      have hkl : l + 1 < k + 1 := hmonoM.lt_iff_lt.mp hk'
      have : G.recT (G.step n) (l + 1 + 1) ≤ G.recT (G.step n) (k + 1) := hmonoM.monotone (by omega)
      omega
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact P l

/-- The case $\iota_1(n) < 0$ of the claim: $\tau_{j+1}(n) = \tau_j(g(n)) + 1$. -/
lemma recT_step_neg (hall : G.AllSigmaFin) (n : ℕ) (hn : 1 ≤ n) (h : G.iota (G.cls n) < 0) (j : ℕ) :
    G.recT n (j + 1) = G.recT (G.step n) j + 1 := by
  have hm1 : 1 ≤ G.step n := (G.step_spec n hn).2
  have hmonoN := UU5.recT_strictMono G hall n
  have hmonoM := UU5.recT_strictMono G hall (G.step n)
  have hlev1 : G.lev n 1 = G.iota (G.cls n) := G.lev_one n
  have hneg1 : G.lev n 1 < 0 := by rw [hlev1]; exact h
  induction j with
  | zero =>
    show G.recT n 0 + G.sig (G.cls (G.step^[G.recT n 0] n)) = 0 + 1
    have h0 : G.recT n 0 = 0 := rfl
    rw [h0]
    have hs1 := UU5.one_le_sig G hall (G.cls n)
    have hs2 := UU5.sig_le_of_neg G hall n hn 1 le_rfl hneg1
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ j ih =>
    -- τ_{j+2}(n) - 1 is a record of g(n)
    have hposN : 2 ≤ G.recT n (j + 1 + 1) := by
      have := hmonoN (show j + 1 < j + 1 + 1 by omega)
      omega
    have hrecN := (G.isRecord_iff hall n hn (G.recT n (j + 1 + 1)) (by omega)).2 ⟨j + 1, rfl⟩
    have hdown := UU5.record_shift_down G n _ hposN hrecN
    obtain ⟨k, hk⟩ := (G.isRecord_iff hall (G.step n) hm1 (G.recT n (j + 1 + 1) - 1) (by omega)).1 hdown
    -- τ_{j+1}(g(n)) + 1 is a record of n
    have hposM : 1 ≤ G.recT (G.step n) (j + 1) := by
      have := hmonoM (show 0 < j + 1 by omega)
      simp [recT] at this ⊢; omega
    have hrecM := (G.isRecord_iff hall (G.step n) hm1 (G.recT (G.step n) (j + 1)) hposM).2 ⟨j, rfl⟩
    have hup := UU5.record_shift_up G n _ hneg1 hrecM hposM
    obtain ⟨k', hk'⟩ := (G.isRecord_iff hall n hn (G.recT (G.step n) (j + 1) + 1) (by omega)).1 hup
    have hNlt : G.recT n (j + 1) < G.recT n (j + 1 + 1) := hmonoN (by omega)
    -- k + 1 ≥ j + 1
    have hA : G.recT (G.step n) j < G.recT (G.step n) (k + 1) := by omega
    have hkj : j < k + 1 := hmonoM.lt_iff_lt.mp hA
    have hA' : G.recT (G.step n) (j + 1) ≤ G.recT (G.step n) (k + 1) := hmonoM.monotone (by omega)
    -- k' + 1 ≥ j + 2
    have hMlt : G.recT (G.step n) j < G.recT (G.step n) (j + 1) := hmonoM (by omega)
    have hB : G.recT n (j + 1) < G.recT n (k' + 1) := by omega
    have hkj' : j + 1 < k' + 1 := hmonoN.lt_iff_lt.mp hB
    have hB' : G.recT n (j + 1 + 1) ≤ G.recT n (k' + 1) := hmonoN.monotone (by omega)
    omega

/-- The level estimate for $\phi$ being determined modulo $p^{(j+1)K}$ ($j \ge 1$). -/
lemma recT_lev_bound (hall : G.AllSigmaFin) (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : 1 ≤ j) :
    (∀ l < G.recT n j, -(((j : ℤ) - 1) * K) ≤ G.lev n l) ∧ -((j : ℤ) * K) ≤ G.lev n (G.recT n j) := by
  refine ⟨?_, UU5.lev_recT_ge G hall n hn j⟩
  intro l hl
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 := UU5.lev_before G hall n hn i l hl
  have h2 := UU5.lev_recT_ge G hall n hn i
  push_cast at h2 ⊢
  linarith

end PMap

end Collatz.Buchi.R3.H1
