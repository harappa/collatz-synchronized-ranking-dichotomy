/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_W2` (counting rotations; the strong form of the necklace step of `LexMax.window_lb` in the written proof).
Uses the upstream modules `U_B1b` and `U_B1a`
(`card_res_word`, `card_res_pos` of `U_B1b`, and `pre1_parW`, `T_iter_mod`, `buchiT_eq` of `U_B1a`). The auxiliary definitions
and lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UW2`. `CollatzProof.M1.Defs` is imported indirectly, so the map is written `Collatz.Buchi.T`.

Route ($n = m+1$): work on words (the Terras bijection `Collatz.M1.terrasEquiv`, residues `mOf v`).
- The rotation `rotK m k v` (the word $v$ rotated left by $k$ letters). $T(\mathrm{mOf}\,v) \bmod 2^m = \mathrm{mOf}(\mathrm{rotK}\,1\,v) \bmod 2^m$
  (the parities of the first $m$ steps agree, `terras_inj`).
- Summing the edges over the rotations $k = 0..n-1$: the $\psi$ terms cancel (`Finset.sum_range_sub`, $\mathrm{rotK}\,n = \mathrm{rotK}\,0$), and the weights
  sum to $a\log3 - n\log2$ ($a$ the number of 1s). If $3^a > 2^n$ this is positive, so some rotation lies in $\mathcal F'$ (the words with a positive edge).
- Hence the set of positive words is contained in $\bigcup_{k<n}\mathrm{rotK}_{n-k}(\mathcal F')$, and $2^n\Pr(S_n>0) \le n\lvert\mathcal F'\rvert$.
- Counts are transferred between residues and words by `card_res_word` and `card_res_pos`.
-/
import CollatzProof.Buchi.R3.LexMax.U_B1b

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax.UW2

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology Finset

/-- Rotates a word left by `k` letters: `(rotK m k v) j = v ((j + k) mod (m+1))`. -/
def rotK (m k : ℕ) (v : Fin (m + 1) → Bool) : Fin (m + 1) → Bool :=
  fun j => v ⟨((j : ℕ) + k) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

lemma rotK_zero (m : ℕ) (v : Fin (m + 1) → Bool) : rotK m 0 v = v := by
  funext j
  simp only [rotK, add_zero, Nat.mod_eq_of_lt j.isLt]

lemma rotK_self (m : ℕ) (v : Fin (m + 1) → Bool) : rotK m (m + 1) v = v := by
  funext j
  simp only [rotK, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

lemma rotK_rotK (m a b : ℕ) (v : Fin (m + 1) → Bool) : rotK m a (rotK m b v) = rotK m (a + b) v := by
  funext j
  simp only [rotK]
  congr 2
  rw [Nat.mod_add_mod, add_assoc]

/-- The word of the residue of the word `v` is `v` (the inverse of the Terras bijection). -/
lemma pw_mOf (n : ℕ) (v : Fin n → Bool) : Collatz.M1.pw (Collatz.M1.mOf v) n = v :=
  (Collatz.M1.terrasEquiv n).apply_symm_apply v

lemma mOf_lt (n : ℕ) (v : Fin n → Bool) : Collatz.M1.mOf v < 2 ^ n :=
  ((Collatz.M1.terrasEquiv n).symm v).isLt

/-- The residue of the word of a residue `r < 2^n` is `r`. -/
lemma mOf_parW (n r : ℕ) (hr : r < 2 ^ n) : Collatz.M1.mOf (parW r n) = r := by
  have h : parW r n = Collatz.M1.terrasEquiv n ⟨r, hr⟩ := rfl
  rw [Collatz.M1.mOf, h, Equiv.symm_apply_apply]

/-- The parity of step `i` of `mOf v` is `v i`. -/
lemma par_mOf (n : ℕ) (v : Fin n → Bool) (i : Fin n) :
    Collatz.Buchi.T^[(i : ℕ)] (Collatz.M1.mOf v) % 2 = 1 ↔ v i = true := by
  have h := congrFun (pw_mOf n v) i
  rw [← h]
  simp only [Collatz.M1.pw, buchiT_eq, decide_eq_true_eq]

/-- If `i < m`, the parity of `T^i` is determined by `x mod 2^m`. -/
lemma par_mod (m x i : ℕ) (hi : i < m) :
    Collatz.Buchi.T^[i] (x % 2 ^ m) % 2 = Collatz.Buchi.T^[i] x % 2 := by
  have h1 := T_iter_mod i 1 x
  have h2 := T_iter_mod i 1 (x % 2 ^ m)
  have hd : 2 ^ (1 + i) ∣ 2 ^ m := pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd x hd] at h2
  rw [pow_one] at h1 h2
  rw [h1, h2]

/-- The key fact: $T(\mathrm{mOf}\,v) \bmod 2^m = \mathrm{mOf}(\mathrm{rotK}\,1\,v) \bmod 2^m$ (the parities of the first $m$ steps agree). -/
lemma T_mOf_mod (m : ℕ) (v : Fin (m + 1) → Bool) :
    Collatz.Buchi.T (Collatz.M1.mOf v) % 2 ^ m = Collatz.M1.mOf (rotK m 1 v) % 2 ^ m := by
  set x := Collatz.M1.mOf v with hx
  set y := Collatz.M1.mOf (rotK m 1 v) with hy
  have hpar : ∀ i, i < m →
      Collatz.Buchi.T^[i] (Collatz.Buchi.T x % 2 ^ m) % 2 = Collatz.Buchi.T^[i] (y % 2 ^ m) % 2 := by
    intro i hi
    rw [par_mod m _ i hi, par_mod m _ i hi]
    have hrot : rotK m 1 v ⟨i, by omega⟩ = v ⟨i + 1, by omega⟩ := by
      simp only [rotK]
      congr 2
      exact Nat.mod_eq_of_lt (by omega)
    have e1 : Collatz.Buchi.T^[i] (Collatz.Buchi.T x) % 2 = 1 ↔ v ⟨i + 1, by omega⟩ = true := by
      rw [← Function.iterate_succ_apply]; exact par_mOf (m + 1) v ⟨i + 1, by omega⟩
    have e2 : Collatz.Buchi.T^[i] y % 2 = 1 ↔ v ⟨i + 1, by omega⟩ = true := by
      rw [← hrot]; exact par_mOf (m + 1) (rotK m 1 v) ⟨i, by omega⟩
    have e := e1.trans e2.symm
    rcases Nat.mod_two_eq_zero_or_one (Collatz.Buchi.T^[i] (Collatz.Buchi.T x)) with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one (Collatz.Buchi.T^[i] y) with hb | hb <;>
      simp_all
  exact Collatz.terras_inj m _ _ (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
    (fun i hi => by rw [← buchiT_eq]; exact hpar i hi)

/-- The edge quantity $w(u) + \psi(Tu \bmod 2^m) - \psi(u \bmod 2^m)$. -/
noncomputable def edgeE (m : ℕ) (ψ : ℕ → ℝ) (u : ℕ) : ℝ :=
  wt u + ψ (Collatz.Buchi.T u % 2 ^ m) - ψ (u % 2 ^ m)

/-- The weight of `mOf v` is determined by the first letter. -/
lemma wt_mOf (m : ℕ) (v : Fin (m + 1) → Bool) :
    wt (Collatz.M1.mOf v) = if v 0 = true then Real.log (3 / 2) else -Real.log 2 := by
  unfold wt
  have h := par_mOf (m + 1) v 0
  simp only [Fin.val_zero, Function.iterate_zero, id_eq] at h
  by_cases hv : v 0 = true
  · simp [h.2 hv, hv]
  · have hn : ¬ (Collatz.M1.mOf v % 2 = 1) := fun h' => hv (h.1 h')
    simp [hn, hv]

/-- The sum of the $n$ edges of the rotations: the $\psi$ terms cancel, and the sum of the weights is $a\log 3 - n\log 2$. -/
lemma sum_edges (m : ℕ) (ψ : ℕ → ℝ) (w : Fin (m + 1) → Bool) :
    ∑ k ∈ range (m + 1), edgeE m ψ (Collatz.M1.mOf (rotK m k w)) =
      (pre1 w (m + 1) : ℝ) * Real.log 3 - ((m : ℝ) + 1) * Real.log 2 := by
  have h1 : ∀ k ∈ range (m + 1), edgeE m ψ (Collatz.M1.mOf (rotK m k w)) =
      wt (Collatz.M1.mOf (rotK m k w)) + (ψ (Collatz.M1.mOf (rotK m (k + 1) w) % 2 ^ m) -
        ψ (Collatz.M1.mOf (rotK m k w) % 2 ^ m)) := by
    intro k _
    rw [edgeE, T_mOf_mod, rotK_rotK, add_comm 1 k]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun k => ψ (Collatz.M1.mOf (rotK m k w) % 2 ^ m)), rotK_self, rotK_zero,
    sub_self, add_zero]
  rw [← Fin.sum_univ_eq_sum_range (fun k => wt (Collatz.M1.mOf (rotK m k w))) (m + 1)]
  have h2 : ∀ i : Fin (m + 1), wt (Collatz.M1.mOf (rotK m i w)) =
      (if w i = true then Real.log 3 else 0) - Real.log 2 := by
    intro i
    rw [wt_mOf]
    have hr : rotK m i w 0 = w i := by
      simp only [rotK]
      congr 1
      ext
      simp [Nat.mod_eq_of_lt i.isLt]
    rw [hr]
    split_ifs
    · rw [Real.log_div (by norm_num) (by norm_num)]
    · ring
  rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_sub_distrib, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have hp : pre1 w (m + 1) = (univ.filter (fun i : Fin (m + 1) => w i = true)).card := by
    unfold pre1
    congr 1
    apply Finset.filter_congr
    intro i _
    simp [i.isLt]
  rw [hp]
  push_cast
  ring

end Collatz.Buchi.R3.LexMax.UW2

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-- `U_W2`: counting rotations (purely combinatorial; `ψ` arbitrary): with $\mathcal F_\psi$ the set of positive edges,
$2^n\Pr(S_n > 0) \le n\lvert\mathcal F_\psi\rvert$. -/
theorem rotation_count (m : ℕ) (hm : 1 ≤ m) (ψ : ℕ → ℝ) :
    posCnt (m + 1) ≤ (m + 1) * ((Finset.range (2 ^ (m + 1))).filter
      (fun u => 0 < wt u + ψ (Collatz.Buchi.T u % 2 ^ m) - ψ (u % 2 ^ m))).card := by
  show posCnt (m + 1) ≤ (m + 1) * ((Finset.range (2 ^ (m + 1))).filter
      (fun u => 0 < UW2.edgeE m ψ u)).card
  set Pw : Finset (Fin (m + 1) → Bool) :=
    Finset.univ.filter (fun w => 2 ^ (m + 1) < 3 ^ pre1 w (m + 1)) with hPw
  set Fw : Finset (Fin (m + 1) → Bool) :=
    Finset.univ.filter (fun v => 0 < UW2.edgeE m ψ (Collatz.M1.mOf v)) with hFw
  have hP : posCnt (m + 1) = Pw.card := by
    rw [← card_res_pos (m + 1), hPw, ← card_res_word (m + 1) (fun w => 2 ^ (m + 1) < 3 ^ pre1 w (m + 1))]
    congr 1
    apply Finset.filter_congr
    intro r _
    rw [pre1_parW r (m + 1) (m + 1) le_rfl]
  have hF : ((Finset.range (2 ^ (m + 1))).filter (fun u => 0 < UW2.edgeE m ψ u)).card = Fw.card := by
    rw [hFw, ← card_res_word (m + 1) (fun v => 0 < UW2.edgeE m ψ (Collatz.M1.mOf v))]
    congr 1
    apply Finset.filter_congr
    intro r hr
    rw [UW2.mOf_parW (m + 1) r (Finset.mem_range.1 hr)]
  rw [hP, hF]
  have hsub : Pw ⊆ (Finset.range (m + 1)).biUnion (fun k => Fw.image (UW2.rotK m (m + 1 - k))) := by
    intro w hw
    rw [hPw, Finset.mem_filter] at hw
    have hsum := UW2.sum_edges m ψ w
    have hpos : 0 < (pre1 w (m + 1) : ℝ) * Real.log 3 - ((m : ℝ) + 1) * Real.log 2 := by
      have h1 : ((2 : ℝ)) ^ (m + 1) < (3 : ℝ) ^ (pre1 w (m + 1)) := by exact_mod_cast hw.2
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith
    obtain ⟨k, hk, hkpos⟩ : ∃ k ∈ Finset.range (m + 1),
        0 < UW2.edgeE m ψ (Collatz.M1.mOf (UW2.rotK m k w)) := by
      by_contra hno
      have hle : ∀ k ∈ Finset.range (m + 1), UW2.edgeE m ψ (Collatz.M1.mOf (UW2.rotK m k w)) ≤ 0 := by
        intro k hk
        by_contra hk'
        exact hno ⟨k, hk, lt_of_not_ge hk'⟩
      have := Finset.sum_nonpos hle
      linarith
    rw [Finset.mem_biUnion]
    refine ⟨k, hk, Finset.mem_image.2 ⟨UW2.rotK m k w, ?_, ?_⟩⟩
    · rw [hFw, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hkpos⟩
    · have hk' := Finset.mem_range.1 hk
      rw [UW2.rotK_rotK, show m + 1 - k + k = m + 1 by omega, UW2.rotK_self]
  calc Pw.card ≤ ((Finset.range (m + 1)).biUnion (fun k => Fw.image (UW2.rotK m (m + 1 - k)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (m + 1), (Fw.image (UW2.rotK m (m + 1 - k))).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (m + 1), Fw.card := Finset.sum_le_sum (fun k _ => Finset.card_image_le)
    _ = (m + 1) * Fw.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end Collatz.Buchi.R3.LexMax
