/-
LEXMAX, `LexMax.window_lb`, `LexMax.aff_lb*`: implementation of the module `U_B1b` (the Terras counting).
`U_B1b` imports the upstream module `U_B1a`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.LexMax.UB1b`.
`CollatzProof.M1.Defs` is imported, so the map is written `Collatz.Buchi.T`, not `T` (the side of `Collatz.M1.pw` uses `Collatz.T`).
-/
import CollatzProof.Buchi.R3.LexMax.U_B1a
import CollatzProof.M1.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.LexMax.UB1b

open Collatz.Buchi.R3.LexMax

/-! ## The Terras bijection (moving `Collatz.M1.pw_bijective` to `parW`) -/

theorem parW_eq_pw (r n : ℕ) : parW r n = Collatz.M1.pw r n := by
  funext i
  simp only [parW, Collatz.M1.pw, buchiT_eq]

theorem parW_inj {n r r' : ℕ} (hr : r < 2 ^ n) (hr' : r' < 2 ^ n) (h : parW r n = parW r' n) :
    r = r' := by
  have h' : (fun m : Fin (2 ^ n) => Collatz.M1.pw (m : ℕ) n) ⟨r, hr⟩ =
      (fun m : Fin (2 ^ n) => Collatz.M1.pw (m : ℕ) n) ⟨r', hr'⟩ := by
    show Collatz.M1.pw r n = Collatz.M1.pw r' n
    rw [← parW_eq_pw, ← parW_eq_pw]
    exact h
  exact congrArg Fin.val ((Collatz.M1.pw_bijective n).1 h')

theorem parW_surj (n : ℕ) (w : Fin n → Bool) : ∃ r, r < 2 ^ n ∧ parW r n = w := by
  obtain ⟨m, hm⟩ := (Collatz.M1.pw_bijective n).2 w
  exact ⟨m, m.2, by rw [parW_eq_pw]; exact hm⟩

/-! ## The words with `a` ones number `n.choose a` -/

theorem pre1_full {n : ℕ} (w : Fin n → Bool) :
    pre1 w n = (Finset.univ.filter (fun j : Fin n => w j = true)).card := by
  unfold pre1
  congr 1
  apply Finset.filter_congr
  intro j _
  simp [j.isLt]

theorem pre1_le {n : ℕ} (w : Fin n → Bool) : pre1 w n ≤ n := by
  unfold pre1
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem card_ones (n a : ℕ) :
    (Finset.univ.filter (fun w : Fin n → Bool => pre1 w n = a)).card = n.choose a := by
  have hc : n.choose a = (Finset.powersetCard a (Finset.univ : Finset (Fin n))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  refine Finset.card_bij (fun (w : Fin n → Bool) _ => Finset.univ.filter (fun j => w j = true))
    ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [← pre1_full]; exact hw⟩
  · intro w _ w' _ h
    funext j
    have hj := congrArg (fun s => j ∈ s) h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at hj
    cases hw : w j <;> cases hw' : w' j <;> simp_all
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    have hs' : Finset.univ.filter (fun j : Fin n => decide (j ∈ s) = true) = s := by
      ext j; simp
    refine ⟨fun j => decide (j ∈ s), ?_, hs'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pre1_full, hs', hs.2]

/-- Counting $2^n\Pr(S_n > 0)$ by words. -/
theorem card_pos_words (n : ℕ) :
    (Finset.univ.filter (fun w : Fin n → Bool => 2 ^ n < 3 ^ pre1 w n)).card = posCnt n := by
  unfold posCnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin n → Bool => pre1 w n)
    (t := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.filter_filter]
    by_cases ha : 2 ^ n < 3 ^ a
    · simp only [ha, ↓reduceIte]
      rw [← card_ones n a]
      congr 1
      apply Finset.filter_congr
      intro w _
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by rw [h]; exact ha, h⟩
    · simp only [ha, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro w _ ⟨h1, h2⟩
      rw [h2] at h1
      exact ha h1
  · intro w _
    simp only [Finset.coe_range, Set.mem_Iio]
    have := pre1_le w
    omega

/-! ## Parts for Haar invariance -/

/-- If `j < L`, then `T^j (y mod 2^L)` and `T^j y` have the same parity. -/
theorem par_mod (y L j : ℕ) (hj : j < L) :
    Collatz.Buchi.T^[j] (y % 2 ^ L) % 2 = Collatz.Buchi.T^[j] y % 2 := by
  have h1 := T_iter_mod j 1 y
  have h2 := T_iter_mod j 1 (y % 2 ^ L)
  rw [Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : 1 + j ≤ L))] at h2
  simp only [pow_one] at h1 h2
  rw [h1, h2]

theorem parW_mod (y L : ℕ) : parW (y % 2 ^ L) L = parW y L := by
  funext j
  simp only [parW, par_mod y L j j.2]

/-- Positions `i .. i+L-1` of the word agree with the parity word of `v`. -/
def FixP (K L i v : ℕ) (w : Fin K → Bool) : Prop :=
  ∀ k : Fin K, i ≤ (k : ℕ) → (k : ℕ) < i + L →
    w k = decide (Collatz.Buchi.T^[(k : ℕ) - i] v % 2 = 1)

instance instDecFixP (K L i v : ℕ) : DecidablePred (FixP K L i v) := fun w =>
  inferInstanceAs (Decidable (∀ k : Fin K, i ≤ (k : ℕ) → (k : ℕ) < i + L →
    w k = decide (Collatz.Buchi.T^[(k : ℕ) - i] v % 2 = 1)))

/-- $T^i\xi \bmod 2^L = v$ is equivalent to positions $i..i+L-1$ of the parity word of $\xi$ agreeing with the word of $v$. -/
theorem fiber_iff (K L i v ξ : ℕ) (h : i + L ≤ K) (hv : v < 2 ^ L) :
    Collatz.Buchi.T^[i] ξ % 2 ^ L = v ↔ FixP K L i v (parW ξ K) := by
  constructor
  · intro hξ k hk1 hk2
    simp only [parW]
    rw [← hξ, par_mod _ L ((k : ℕ) - i) (by omega), ← Function.iterate_add_apply,
      Nat.sub_add_cancel hk1]
  · intro hk
    apply parW_inj (Nat.mod_lt _ (by positivity)) hv
    rw [parW_mod]
    funext j
    have hj := hk ⟨i + j, by have := j.2; omega⟩ (by simp) (by simp)
    simp only [parW, Nat.add_sub_cancel_left] at hj ⊢
    rw [← Function.iterate_add_apply, Nat.add_comm (j : ℕ) i, hj]

/-- The words of length `K` with `L` positions fixed number `2^(K-L)` (`i + L ≤ K`). -/
theorem card_fix (K L i v : ℕ) (h : i + L ≤ K) :
    (Finset.univ.filter (FixP K L i v)).card = 2 ^ (K - L) := by
  let t : (k : Fin K) → Finset Bool := fun k =>
    if i ≤ (k : ℕ) ∧ (k : ℕ) < i + L then {decide (Collatz.Buchi.T^[(k : ℕ) - i] v % 2 = 1)}
    else Finset.univ
  have e : Finset.univ.filter (FixP K L i v) = Fintype.piFinset t := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, FixP, t]
    apply forall_congr'
    intro k
    by_cases hk : i ≤ (k : ℕ) ∧ (k : ℕ) < i + L
    · obtain ⟨hk1, hk2⟩ := hk
      simp [hk1, hk2]
    · simp only [hk, ↓reduceIte, Finset.mem_univ, iff_true]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ hk
  have hcard : ∀ k : Fin K, (t k).card = if i ≤ (k : ℕ) ∧ (k : ℕ) < i + L then 1 else 2 := by
    intro k
    simp only [t]
    split_ifs <;> simp
  have h2 : (Finset.univ.filter (fun k : Fin K => i ≤ (k : ℕ) ∧ (k : ℕ) < i + L)).card = L := by
    refine (Finset.card_bij (t := Finset.range L) (fun (k : Fin K) _ => (k : ℕ) - i) ?_ ?_ ?_).trans
      (Finset.card_range L)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_range]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hab' : (a : ℕ) - i = (b : ℕ) - i := hab
      apply Fin.ext
      omega
    · intro b hb
      simp only [Finset.mem_range] at hb
      refine ⟨⟨i + b, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · simp
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
    (fun k : Fin K => i ≤ (k : ℕ) ∧ (k : ℕ) < i + L)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  rw [e, Fintype.card_piFinset, Finset.prod_congr rfl (fun k _ => hcard k), Finset.prod_ite,
    Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  omega

end Collatz.Buchi.R3.LexMax.UB1b

namespace Collatz.Buchi.R3.LexMax

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-- Counting on residues and counting on words (the Terras bijection, `Collatz.M1.pw_bijective`). -/
theorem card_res_word (n : ℕ) (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    ((Finset.range (2 ^ n)).filter (fun r => P (parW r n))).card = (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun r _ => parW r n) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.2
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    exact UB1b.parW_inj ha.1 hb.1 hab
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨r, hr, hrw⟩ := UB1b.parW_surj n w
    refine ⟨r, ?_, hrw⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hr, hrw ▸ hw⟩

theorem card_res_ladder (n : ℕ) :
    ((Finset.range (2 ^ n)).filter
      (fun r => ∀ i, i < n → 3 ^ oddCnt r i * 2 ^ n < 3 ^ oddCnt r n * 2 ^ i)).card = ladderCnt n := by
  unfold ladderCnt
  rw [← card_res_word n]
  congr 1
  apply Finset.filter_congr
  intro r _
  rw [pre1_parW r n n le_rfl]
  constructor
  · intro h i hi
    rw [pre1_parW r n i hi.le]
    exact h i hi
  · intro h i hi
    have hh := h i hi
    rw [pre1_parW r n i hi.le] at hh
    exact hh

theorem card_res_pos (n : ℕ) :
    ((Finset.range (2 ^ n)).filter (fun r => 2 ^ n < 3 ^ oddCnt r n)).card = posCnt n := by
  rw [← UB1b.card_pos_words n, ← card_res_word n]
  congr 1
  apply Finset.filter_congr
  intro r _
  rw [pre1_parW r n n le_rfl]

/-- Haar invariance: if `i + L ≤ K`, each fibre of `T^i ξ mod 2^L` has `2^(K-L)` elements. -/
theorem card_T_iter_fiber (K L i v : ℕ) (h : i + L ≤ K) (hv : v < 2 ^ L) :
    ((Finset.range (2 ^ K)).filter (fun ξ => Collatz.Buchi.T^[i] ξ % 2 ^ L = v)).card = 2 ^ (K - L) := by
  have e : (Finset.range (2 ^ K)).filter (fun ξ => Collatz.Buchi.T^[i] ξ % 2 ^ L = v) =
      (Finset.range (2 ^ K)).filter (fun ξ => UB1b.FixP K L i v (parW ξ K)) :=
    Finset.filter_congr (fun ξ _ => UB1b.fiber_iff K L i v ξ h hv)
  rw [e, card_res_word K (UB1b.FixP K L i v), UB1b.card_fix K L i v h]

end Collatz.Buchi.R3.LexMax
