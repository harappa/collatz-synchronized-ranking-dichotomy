/-
Implementation of the module `U_TR` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.LexMax.U_L1
import CollatzProof.Buchi.R3.LexMax.U_B1a

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-- $a_{i+l}(n) = a_i(n) + a_l(T^in)$. -/
theorem oddCnt_add (n i l : ℕ) : oddCnt n (i + l) = oddCnt n i + oddCnt (Collatz.Buchi.T^[i] n) l := by
  induction l with
  | zero => simp [UL1.oddCnt_zero]
  | succ l ih =>
    rw [← add_assoc, UL1.oddCnt_succ, ih, UL1.oddCnt_succ, ← Function.iterate_add_apply, add_comm l i]
    ring

/-- $S_{i+l}(n) + \delta(i+l) = (S_i(n) + \delta i) + (S_l(T^in) + \delta l)$. -/
theorem srTerm_add (δ : ℝ) (n i l : ℕ) :
    srTerm δ n (i + l) = srTerm δ n i + srTerm δ (Collatz.Buchi.T^[i] n) l := by
  unfold srTerm
  rw [oddCnt_add]
  push_cast
  ring

/-- $S_j$ is determined by $x \bmod 2^L$ ($j \le L$). -/
theorem srTerm_mod (δ : ℝ) (x j L : ℕ) (h : j ≤ L) : srTerm δ x j = srTerm δ (x % 2 ^ L) j := by
  unfold srTerm
  rw [oddCnt_mod x j L h]

theorem srTerm_zero (δ : ℝ) (x : ℕ) : srTerm δ x 0 = 0 := by
  simp [srTerm, UL1.oddCnt_zero]

/-- $\psi \ge 0$ (from the term $j = 0$). -/
theorem psiSR_nonneg (m : ℕ) (δ : ℝ) (r : ℕ) : 0 ≤ psiSR m δ r := by
  have h := Finset.le_sup' (fun j => srTerm δ r j) (Finset.mem_range.2 (Nat.succ_pos m))
  rw [srTerm_zero] at h
  exact h

/-- $\psi(x \bmod 2^m) = \psi(x)$. -/
theorem psiSR_mod (m : ℕ) (δ : ℝ) (x : ℕ) : psiSR m δ (x % 2 ^ m) = psiSR m δ x := by
  unfold psiSR
  apply Finset.sup'_congr _ rfl
  intro j hj
  rw [Finset.mem_range] at hj
  exact (srTerm_mod δ x j m (by omega)).symm

/-- $\psi(r') = \mathrm{Max}_1 - S_1(w) - \delta$ of the written proof. -/
theorem psiSR_T (m : ℕ) (δ : ℝ) (w : ℕ) :
    psiSR m δ (Collatz.Buchi.T w % 2 ^ m) = max1 m δ w - srTerm δ w 1 := by
  rw [psiSR_mod]
  have key : ∀ j, srTerm δ w (j + 1) = srTerm δ w 1 + srTerm δ (Collatz.Buchi.T w) j := by
    intro j
    rw [add_comm j 1, srTerm_add]
    rfl
  apply le_antisymm
  · unfold psiSR
    apply Finset.sup'_le
    intro j hj
    have := Finset.le_sup' (fun j => srTerm δ w (j + 1)) hj
    unfold max1
    rw [key] at this
    linarith
  · unfold max1
    rw [sub_le_iff_le_add]
    apply Finset.sup'_le
    intro j hj
    have := Finset.le_sup' (fun j => srTerm δ (Collatz.Buchi.T w) j) hj
    unfold psiSR
    rw [key]
    linarith

/-- If $\psi(w) < \mathrm{Max}_1(w)$, then $\psi(w) < S_{m+1}(w) + \delta(m+1)$. -/
theorem lt_srTerm_last (m : ℕ) (δ : ℝ) (w : ℕ) (h : psiSR m δ w < max1 m δ w) :
    psiSR m δ w < srTerm δ w (m + 1) := by
  obtain ⟨j0, hj0, he⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun j => srTerm δ w (j + 1))
  have hmax : max1 m δ w = srTerm δ w (j0 + 1) := he
  rw [Finset.mem_range] at hj0
  rcases Nat.lt_or_ge j0 m with hlt | hge
  · exfalso
    have := Finset.le_sup' (fun j => srTerm δ w j) (Finset.mem_range.2 (by omega : j0 + 1 < m + 1))
    unfold psiSR at h
    rw [hmax] at h
    linarith
  · obtain rfl : j0 = m := by omega
    rw [← hmax]; exact h

/-- If $\delta \ge 0$, then $\psi(r) \le m(\log 1.5 + \delta)$. -/
theorem psiSR_le (m : ℕ) (δ : ℝ) (r : ℕ) (hδ : 0 ≤ δ) :
    psiSR m δ r ≤ (m : ℝ) * (Real.log (3 / 2) + δ) := by
  unfold psiSR
  apply Finset.sup'_le
  intro j hj
  rw [Finset.mem_range] at hj
  have ha : (oddCnt r j : ℝ) ≤ j := by exact_mod_cast oddCnt_le r j
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have hpos : 0 ≤ Real.log (3 / 2) + δ := by
    have : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    linarith
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast (by omega : j ≤ m)
  unfold srTerm
  calc (oddCnt r j : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 + δ * (j : ℝ)
      ≤ (j : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 + δ * (j : ℝ) := by nlinarith
    _ = (j : ℝ) * (Real.log (3 / 2) + δ) := by rw [h32]; ring
    _ ≤ (m : ℝ) * (Real.log (3 / 2) + δ) := mul_le_mul_of_nonneg_right hj' hpos

/-- The value of $\psi$ is one of $a\log 3 - J\log 2 + \delta J$ for $(J, a)$ with $a \le J \le m$. -/
theorem psiSR_mem (m : ℕ) (δ : ℝ) (r : ℕ) :
    ∃ J a : ℕ, a ≤ J ∧ J ≤ m ∧ psiSR m δ r = (a : ℝ) * Real.log 3 - (J : ℝ) * Real.log 2 + δ * (J : ℝ) := by
  obtain ⟨J, hJ, he⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun j => srTerm δ r j)
  rw [Finset.mem_range] at hJ
  exact ⟨J, oddCnt r J, oddCnt_le r J, by omega, he⟩

/-- The value of the maximum so far is one of $a\log 3 - J\log 2 + \delta J$ for $(J, a)$ with $J \le i$, $a \le i$. -/
theorem preMax_mem (δ : ℝ) (i u : ℕ) :
    ∃ J a : ℕ, J ≤ i ∧ a ≤ i ∧ preMax δ i u = (a : ℝ) * Real.log 3 - (J : ℝ) * Real.log 2 + δ * (J : ℝ) := by
  obtain ⟨J, hJ, he⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun j => srTerm δ u j)
  rw [Finset.mem_range] at hJ
  exact ⟨J, oddCnt u J, by omega, (oddCnt_le u J).trans (by omega), he⟩

namespace UTR

/-- Decomposition: for $x = u + 2^iu'$ and $i \le m$, $\psi(x) = \max(\mathrm{preMax}_i(u), \max_{l \le m-i}(\mathrm{srTerm}_i(u) + \mathrm{srTerm}_l(z)))$. -/
theorem psiSR_split (m : ℕ) (δ : ℝ) (i : ℕ) (hi : i ≤ m) (u u' : ℕ) :
    psiSR m δ (u + 2 ^ i * u') =
      max (preMax δ i u) ((Finset.range (m - i + 1)).sup' Finset.nonempty_range_add_one
        (fun l => srTerm δ u i + srTerm δ (Collatz.Buchi.T^[i] u + 3 ^ oddCnt u i * u') l)) := by
  have hmod : ∀ j, j ≤ i → srTerm δ (u + 2 ^ i * u') j = srTerm δ u j := by
    intro j hj
    rw [srTerm_mod δ (u + 2 ^ i * u') j i hj, srTerm_mod δ u j i hj, Nat.add_mul_mod_self_left]
  have hlift : Collatz.Buchi.T^[i] (u + 2 ^ i * u') = Collatz.Buchi.T^[i] u + 3 ^ oddCnt u i * u' := by
    have := T_iter_lift i u u' i le_rfl
    simpa using this
  have hhi : ∀ l, srTerm δ (u + 2 ^ i * u') (i + l) =
      srTerm δ u i + srTerm δ (Collatz.Buchi.T^[i] u + 3 ^ oddCnt u i * u') l := by
    intro l
    rw [srTerm_add, hmod i le_rfl, hlift]
  apply le_antisymm
  · unfold psiSR
    apply Finset.sup'_le
    intro j hj
    rw [Finset.mem_range] at hj
    rcases le_or_gt j i with hji | hji
    · rw [hmod j hji]
      exact le_max_of_le_left (Finset.le_sup' (fun j => srTerm δ u j) (Finset.mem_range.2 (by omega)))
    · obtain ⟨l, rfl⟩ : ∃ l, j = i + l := ⟨j - i, by omega⟩
      rw [hhi l]
      apply le_max_of_le_right
      exact Finset.le_sup' (fun l => srTerm δ u i + srTerm δ (Collatz.Buchi.T^[i] u + 3 ^ oddCnt u i * u') l)
        (Finset.mem_range.2 (by omega))
  · apply max_le
    · unfold preMax
      apply Finset.sup'_le
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← hmod j (by omega)]
      unfold psiSR
      exact Finset.le_sup' (fun j => srTerm δ (u + 2 ^ i * u') j) (Finset.mem_range.2 (by omega))
    · apply Finset.sup'_le
      intro l hl
      rw [Finset.mem_range] at hl
      rw [← hhi l]
      unfold psiSR
      exact Finset.le_sup' (fun j => srTerm δ (u + 2 ^ i * u') j) (Finset.mem_range.2 (by omega))

end UTR

/-- **Key of a profile**: $i \le m$. If the maximum so far, $a_i$, and $T^i(u) \bmod 2^{m-i}$ agree, the profiles agree. -/
theorem prof_congr (m : ℕ) (δ : ℝ) (D i : ℕ) (hi : i ≤ m) (u1 u2 : ℕ)
    (h1 : preMax δ i u1 = preMax δ i u2) (h2 : oddCnt u1 i = oddCnt u2 i)
    (h3 : Collatz.Buchi.T^[i] u1 % 2 ^ (m - i) = Collatz.Buchi.T^[i] u2 % 2 ^ (m - i)) :
    prof m δ D i u1 = prof m δ D i u2 := by
  funext u'
  simp only [prof, alphaSR]
  rw [UTR.psiSR_split m δ i hi u1, UTR.psiSR_split m δ i hi u2, h1]
  have e1 : srTerm δ u1 i = srTerm δ u2 i := by
    unfold srTerm; rw [h2]
  have hz : (Collatz.Buchi.T^[i] u1 + 3 ^ oddCnt u1 i * (u' : ℕ)) % 2 ^ (m - i) =
      (Collatz.Buchi.T^[i] u2 + 3 ^ oddCnt u2 i * (u' : ℕ)) % 2 ^ (m - i) := by
    rw [Nat.add_mod, h3, h2, ← Nat.add_mod]
  have hs : (Finset.range (m - i + 1)).sup' Finset.nonempty_range_add_one
        (fun l => srTerm δ u1 i + srTerm δ (Collatz.Buchi.T^[i] u1 + 3 ^ oddCnt u1 i * (u' : ℕ)) l) =
      (Finset.range (m - i + 1)).sup' Finset.nonempty_range_add_one
        (fun l => srTerm δ u2 i + srTerm δ (Collatz.Buchi.T^[i] u2 + 3 ^ oddCnt u2 i * (u' : ℕ)) l) := by
    apply Finset.sup'_congr _ rfl
    intro l hl
    rw [Finset.mem_range] at hl
    rw [e1, srTerm_mod δ _ l (m - i) (by omega), hz, ← srTerm_mod δ _ l (m - i) (by omega)]
  rw [hs]


end Collatz.Buchi.R3.SRUp
