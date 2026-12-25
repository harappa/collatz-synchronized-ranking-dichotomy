/-
Implementation of module `U_OM`. The declarations are proved without placeholder markers.
It uses the modules `U_CC` (`hypCoverL`), `U_OT`, `U_OA`, `U_OW`, and `U_OK`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.OddNL.OM`. Source: stages 1–7 of the proof of `OddNL.oddNL` in the written proof.
-/
import CollatzProof.Buchi.R3.OddNL.Defs
import CollatzProof.Buchi.R3.H5.U_U4
import CollatzProof.Buchi.R3.OddNL.U_CC
import CollatzProof.Buchi.R3.OddNL.U_OT
import CollatzProof.Buchi.R3.OddNL.U_OA
import CollatzProof.Buchi.R3.OddNL.U_OW
import CollatzProof.Buchi.R3.OddNL.U_OK

set_option autoImplicit false

namespace Collatz.Buchi.R3.OddNL.OM

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

/-! ## The list of the lowest `w` digits (the same as the lemma of the same name in module `U_U5c` of `R3/H5`; copied, since `U_U5c` is not imported) -/

lemma wd_succ (k w ω : ℕ) : wd k (w + 1) ω = wd k w ω ++ [ω / k ^ w % k] := by
  simp [wd, List.range_succ]

lemma wd_length (k w ω : ℕ) : (wd k w ω).length = w := by simp [wd]

/-- $[\mathrm{pad}_w(\omega)] = \omega \bmod k^w$. -/
lemma ofDigits_wd (k w ω : ℕ) : Nat.ofDigits k (wd k w ω) = ω % k ^ w := by
  induction w with
  | zero => simp [wd, Nat.mod_one]
  | succ w ih =>
    rw [wd_succ, Nat.ofDigits_append, ih, wd_length, Nat.mod_pow_succ]
    simp [Nat.ofDigits]

lemma dig_wd {k : ℕ} (hk : 0 < k) (w ω : ℕ) : Dig k (wd k w ω) := by
  intro d hd
  simp only [wd, List.mem_map, List.mem_range] at hd
  obtain ⟨i, -, rfl⟩ := hd
  exact Nat.mod_lt _ hk

/-- The value of the seed (stage 2 of the proof of `OddNL.oddNL`): $[\,\ell\,w\,\mathrm{pad}_L(s)\,z\,] = [\ell] + k^{\lvert\ell\rvert}[w]
+ k^{\lvert\ell\rvert+\lvert w\rvert}s + k^{\lvert\ell\rvert+\lvert w\rvert+L}[z]$ ($s < k^L$). -/
lemma seed_val (k : ℕ) (lu w z : List ℕ) (L s : ℕ) (hs : s < k ^ L) :
    Nat.ofDigits k (lu ++ (w ++ wd k L s) ++ z) =
      Nat.ofDigits k lu + k ^ lu.length * Nat.ofDigits k w + k ^ (lu.length + w.length) * s +
        k ^ (lu.length + w.length + L) * Nat.ofDigits k z := by
  rw [show lu ++ (w ++ wd k L s) ++ z = lu ++ (w ++ (wd k L s ++ z)) by simp,
    Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append, ofDigits_wd, wd_length,
    Nat.mod_eq_of_lt hs]
  ring

end Collatz.Buchi.R3.OddNL.OM

namespace Collatz.Buchi.R3.OddNL

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5 Collatz.Buchi.R3.OddNL.OM

/-! ## Module `U_OM` (assembly, stages 1–7 of the proof of `OddNL.oddNL`) -/

universe u

theorem oddNL : H5.oddNL_stmt.{u} := by
  classical
  intro τ _ k hk3 hkodd R N hN htrans hwf B
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 < k := by omega
  have hk0 : 0 < k := by omega
  -- stage 1: the guard $u$ and the exclusion family (completions by type)
  obtain ⟨u, l, f, Bp, ζ, hu, hDu, hcan, hDl, hDf, hζ, hexc⟩ := exclFamilyTyp hk2 hN hwf
  have hlam : 1 ≤ u.length := List.length_pos_iff.mpr hu
  obtain ⟨a, ha⟩ : ∃ a, a = (l ++ u).length := ⟨_, rfl⟩
  have ha' : a = l.length + u.length := by rw [ha, List.length_append]
  obtain ⟨X, hX⟩ : ∃ X, X = Nat.ofDigits k (l ++ u) := ⟨_, rfl⟩
  have hDlu : Dig k (l ++ u) := hDl.append hDu
  -- stage 2: two words of the same type, $U = k^{\ell_b}$, $\Delta = 2^v\Delta'$
  obtain ⟨lb, α0, α1, hlb, hα0l, hα1l, hDα0, hDα1, hlt01, htyp01⟩ := twoWords N hk2
  obtain ⟨U, hU⟩ : ∃ U, U = k ^ lb := ⟨_, rfl⟩
  have hUodd : Odd U := by rw [hU]; exact hkodd.pow
  have hU3 : 3 ≤ U := by rw [hU]; exact hk3.trans (Nat.le_self_pow (by omega) k)
  obtain ⟨v, Δ', hΔ, hΔodd⟩ :=
    two_adic_split (Δ := Nat.ofDigits k α1 - Nat.ofDigits k α0) (by omega)
  -- the covering constant (the corollary of `OddNL.coverL`)
  obtain ⟨CU, hCU⟩ := hypCoverL U hUodd hU3
  obtain ⟨Bq, hBq⟩ : ∃ Bq, Bq = Fintype.card τ * Fintype.card τ + v := ⟨_, rfl⟩
  -- the constants of stages 6 and 7 ($t_0, N_0, K_r$ independent of $N$)
  obtain ⟨t0, N0, Kr, ht01, hvt0, hKr, hmain⟩ :=
    constants_odd hk3 u.length Bp Bq v a lb CU B hlam hlb
  refine ⟨N0 + 2, lb + Bp + t0, Real.log 2 / (2 * (Kr : ℝ)), ?_, fun Nw hNw => ?_⟩
  · have h1 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : (0 : ℝ) < (Kr : ℝ) := by exact_mod_cast hKr
    exact div_pos h1 (by positivity)
  obtain ⟨Rr, L, M, W, ht0R, hvR, hRML, hcovM, hNlo, hNhi, hval0, hrate, hW, hsum⟩ :=
    hmain Nw (by omega)
  obtain ⟨p, hp⟩ : ∃ p, p = a + M * lb := ⟨_, rfl⟩
  rw [← hp] at hNlo
  rw [← hp] at hval0
  have hNhi' : Nw < p + lb + L + Bp := by rw [add_one_mul] at hNhi; omega
  have hMp : M ≤ p := by have : M ≤ M * lb := Nat.le_mul_of_pos_right M hlb; omega
  -- the pigeonhole of stage 2 (the $A$ of type $\tau$) and the class of stage 3 ($A'$)
  obtain ⟨T0, hT0⟩ := pigeon_typ N k L
  obtain ⟨A, hmemA, hAcard⟩ : ∃ A : Finset ℕ,
      (∀ s, s ∈ A ↔ s < k ^ L ∧ typ N k (wd k L s) = T0) ∧
        k ^ L ≤ 2 ^ (Fintype.card τ * Fintype.card τ) * A.card :=
    ⟨_, fun s => by rw [Finset.mem_filter, Finset.mem_range], hT0⟩
  obtain ⟨c, hc, hA'⟩ := pigeon_mod A v
  obtain ⟨A', hmemA', hA'card⟩ : ∃ A' : Finset ℕ, (∀ s, s ∈ A' ↔ s ∈ A ∧ s % 2 ^ v = c) ∧
      A.card ≤ 2 ^ v * A'.card :=
    ⟨_, fun s => by rw [Finset.mem_filter], hA'⟩
  have hAc : k ^ L ≤ k ^ Bq * A'.card := by
    calc k ^ L ≤ 2 ^ (Fintype.card τ * Fintype.card τ) * A.card := hAcard
      _ ≤ 2 ^ (Fintype.card τ * Fintype.card τ) * (2 ^ v * A'.card) :=
          Nat.mul_le_mul_left _ hA'card
      _ = 2 ^ Bq * A'.card := by rw [hBq, pow_add]; ring
      _ ≤ k ^ Bq * A'.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk2 _)
  have hA'pos : 0 < A'.card := by
    rcases Nat.eq_zero_or_pos A'.card with h | h
    · rw [h, mul_zero] at hAc
      exact absurd hAc (Nat.not_le.mpr (pow_pos hk0 L))
    · exact h
  obtain ⟨s0, hs0⟩ := Finset.card_pos.mp hA'pos
  have hA'A : ∀ s ∈ A', s ∈ A := fun s hs => ((hmemA' s).1 hs).1
  have hA'lt : ∀ s ∈ A', s < k ^ L := fun s hs => ((hmemA s).1 (hA'A s hs)).1
  -- the type of the completion: $\mu(w_S\,\mathrm{pad}_L(s))$ does not depend on $S$ or on $s \in A$
  obtain ⟨Tv, hTv⟩ : ∃ Tv, Tv = typ N k (wS α0 α1 M ∅ ++ wd k L s0) := ⟨_, rfl⟩
  have htypv : ∀ (S : Finset ℕ) (s : ℕ), s ∈ A → typ N k (wS α0 α1 M S ++ wd k L s) = Tv := by
    intro S s hs
    have h1 := ((hmemA s).1 hs).2
    have h0 := ((hmemA s0).1 (hA'A s0 hs0)).2
    rw [U1b.typ_congr_left N k (typ_wS N k htyp01 M S) (wd k L s), hTv]
    exact U1b.typ_congr_right N k (h1.trans h0.symm) (wS α0 α1 M ∅)
  have hDv : ∀ (S : Finset ℕ) (s : ℕ), Dig k (wS α0 α1 M S ++ wd k L s) :=
    fun S s => (wS_dig hDα0 hDα1 M S).append (dig_wd hk0 L s)
  have hlenw : ∀ S, (wS α0 α1 M S).length = M * lb := fun S => wS_length α0 α1 hα0l hα1l M S
  obtain ⟨ζ0, hζ0⟩ : ∃ ζ0, ζ0 = ζ Tv := ⟨_, rfl⟩
  obtain ⟨hDζ0, hζ0ne, hcanζ0, hlenζ0⟩ :
      Dig k ζ0 ∧ ζ0 ≠ [] ∧ Canon (ζ0 ++ f) ∧ (ζ0 ++ f).length ≤ Bp := by
    have h := hζ _ (hDv ∅ s0)
    rw [htypv ∅ s0 (hA'A s0 hs0), ← hζ0] at h
    exact h
  have hDζf : Dig k (ζ0 ++ f) := hDζ0.append hDf
  have hζfne : ζ0 ++ f ≠ [] := by simp [hζ0ne]
  have hζflen : 1 ≤ (ζ0 ++ f).length := List.length_pos_iff.mpr hζfne
  obtain ⟨b, hb⟩ : ∃ b, b = Nat.ofDigits k (ζ0 ++ f) := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · have hd := U1b.digits_ofDigits_of_canon hk2 hDζf hcanζ0
      rw [← hb, h, Nat.digits_zero] at hd
      exact absurd hd.symm hζfne
    · exact h
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = k ^ (p + L) * b := ⟨_, rfl⟩
  -- stage 3: match the residues ($g$, $\varphi(s)$, and $S(s)$ by covering)
  obtain ⟨X0, hX0⟩ : ∃ X0, X0 =
      X + k ^ a * (Nat.ofDigits k α0 * ∑ j ∈ Finset.range M, (k ^ lb) ^ j) + Z := ⟨_, rfl⟩
  obtain ⟨g, hg, hgv, hgT⟩ := choose_g_odd (X0 + k ^ p * c) v Rr (by omega)
  have hσ := sig_ge_of_negOne hgT
  have hwSval : ∀ S : Finset ℕ, S ⊆ Finset.range M → ∀ s,
      X + k ^ a * Nat.ofDigits k (wS α0 α1 M S) + k ^ p * s + Z =
        X0 + k ^ p * s + k ^ a * (2 ^ v * Δ') * ∑ j ∈ S, U ^ j := by
    intro S hS s
    rw [ofDigits_wS k hα0l hα1l hlt01.le M hS, hΔ, hX0, hU]
    ring
  have hSex : ∀ s, ∃ S : Finset ℕ, s ∈ A' → S ⊆ Finset.range M ∧
      (X0 + k ^ p * s + k ^ a * (2 ^ v * Δ') * ∑ j ∈ S, U ^ j) % 2 ^ Rr = g := by
    intro s
    by_cases hs : s ∈ A'
    · have hsc := ((hmemA' s).1 hs).2
      have hmod : s ≡ c [MOD 2 ^ v] := by
        unfold Nat.ModEq; rw [hsc, Nat.mod_eq_of_lt hc]
      have h1 : (X0 + k ^ p * s) % 2 ^ v = (X0 + k ^ p * c) % 2 ^ v :=
        (hmod.mul_left (k ^ p)).add_left X0
      have hY : (X0 + k ^ p * s) % 2 ^ v = g % 2 ^ v := h1.trans hgv.symm
      obtain ⟨r, hr, hres⟩ :=
        solve_resid (kk := k ^ a) hkodd.pow hΔodd (show v ≤ Rr by omega) hY
      obtain ⟨S, hSM, hSr⟩ := hCU (Rr - v) M (by omega) hcovM r hr
      exact ⟨S, fun _ => ⟨hSM, by rw [hres _ hSr, Nat.mod_eq_of_lt hg]⟩⟩
    · exact ⟨∅, fun h => absurd h hs⟩
  choose Sf hSf using hSex
  -- the lower part $x_{\mathrm{low}}(S(s)) = Y(s) < k^p$
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ → ℕ,
      Y = fun s => X + k ^ a * Nat.ofDigits k (wS α0 α1 M (Sf s)) := ⟨_, rfl⟩
  have hYlt : ∀ s ∈ A', Y s < k ^ p := by
    intro s _
    have h := Nat.ofDigits_lt_base_pow_length hk1 (hDlu.append (wS_dig hDα0 hDα1 M (Sf s)))
    have e1 : Nat.ofDigits k (l ++ u ++ wS α0 α1 M (Sf s)) =
        X + k ^ a * Nat.ofDigits k (wS α0 α1 M (Sf s)) := by
      rw [Nat.ofDigits_append, hX, ha]
    have e2 : (l ++ u ++ wS α0 α1 M (Sf s)).length = p := by
      rw [List.length_append, ← ha, hlenw, hp]
    rw [e1, e2] at h
    simp only [hYdef]
    exact h
  have hxS : ∀ s ∈ A', (Y s + k ^ p * s + Z) % 2 ^ Rr = g := by
    intro s hs
    obtain ⟨hSM, hSg⟩ := hSf s hs
    simp only [hYdef]
    rw [hwSval (Sf s) hSM s]
    exact hSg
  have hgZ : g ≤ Z := by
    have h1 : Rr ≤ p + L := by omega
    calc g ≤ 2 ^ Rr := hg.le
      _ ≤ 2 ^ (p + L) := Nat.pow_le_pow_right (by norm_num) h1
      _ ≤ k ^ (p + L) := Nat.pow_le_pow_left hk2 _
      _ ≤ k ^ (p + L) * b := Nat.le_mul_of_pos_right _ hb1
      _ = Z := hZ.symm
  -- stages 4–6: a good $s$
  obtain ⟨s, hsA', hgood⟩ := good_s_odd hk3 hu hDu hcan (p := p) (L := L) (Bp := Bp) (Bq := Bq)
    W hg hvt0 ht0R hσ hW A' hA'lt hAc hsum Y Z hYlt hgZ hxS
  have hslt := hA'lt s hsA'
  obtain ⟨x, hxdef⟩ : ∃ x, x = Y s + k ^ p * s + Z := ⟨_, rfl⟩
  -- the digit list of $x$ is $l\,u\,w_S\,\mathrm{pad}_L(s)\,\zeta_0\,f$
  obtain ⟨vv, hvv⟩ : ∃ vv, vv = wS α0 α1 M (Sf s) ++ wd k L s := ⟨_, rfl⟩
  have hDvv : Dig k vv := by rw [hvv]; exact hDv (Sf s) s
  have hlist : l ++ u ++ vv ++ ζ (typ N k vv) ++ f = (l ++ u) ++ vv ++ (ζ0 ++ f) := by
    rw [hvv, htypv (Sf s) s (hA'A s hsA'), ← hζ0]
    simp
  have hxval : Nat.ofDigits k (l ++ u ++ vv ++ ζ (typ N k vv) ++ f) = x := by
    rw [hlist, hvv, seed_val k (l ++ u) _ (ζ0 ++ f) L s hslt, hlenw, ← hX, ← ha, ← hb, ← hp,
      hxdef, hZ]
    simp only [hYdef]
  have hdigx : Nat.digits k x = (l ++ u) ++ vv ++ (ζ0 ++ f) := by
    rw [← hxval, hlist]
    exact U1b.digits_ofDigits_of_canon hk2 ((hDlu.append hDvv).append hDζf)
      (U1b.canon_append_ne_nil hcanζ0 hζfne)
  have hvvlen : vv.length = M * lb + L := by rw [hvv, List.length_append, hlenw, wd_length]
  have hellx : (Nat.digits k x).length = p + L + (ζ0 ++ f).length := by
    rw [hdigx, List.length_append, List.length_append, ← ha, hvvlen]
    omega
  -- (E′): the position of $u$ in the window is $\ge p + L + B' \ge \ell(x)$, so there is no descent for $t \in [t_0, R]$
  have hno : ∀ t, t0 ≤ t → t ≤ Rr → ¬ R (T^[t] x) x := by
    intro t ht0' htR'
    obtain ⟨α, β, hd, hα⟩ := hgood t ht0' htR'
    rw [← hxdef] at hd
    have hlen : (l ++ u ++ vv ++ ζ (typ N k vv) ++ f).length ≤ α.length := by
      rw [hlist, List.length_append, List.length_append, ← ha, hvvlen]
      omega
    have h := hexc vv hDvv (T^[t] x) α β hd hlen
    rwa [hxval] at h
  -- stage 7: the lower bound on the value ($x \ge k^{p+L} \ge 2^v(B+1) + 2^R$)
  have hxmod : x % 2 ^ Rr = g := by rw [hxdef]; exact hxS s hsA'
  have hxge : k ^ (p + L) ≤ x := by
    rw [hxdef, hZ]
    calc k ^ (p + L) ≤ k ^ (p + L) * b := Nat.le_mul_of_pos_right _ hb1
      _ ≤ Y s + k ^ p * s + k ^ (p + L) * b := Nat.le_add_left _ _
  have hvalx : ∀ t, t ≤ Rr → B < T^[t] x := by
    intro t ht
    have h1 := value_lb hg hxmod (by omega) hσ t ht
    have h2 : 2 ^ v * (B + 1) < 2 ^ v * T^[t] x := by omega
    have h3 := Nat.lt_of_mul_lt_mul_left h2
    omega
  -- the shift lemma (S) (transitivity is used only here)
  obtain ⟨i, hi, hval', hno'⟩ := shift htrans ht01 ht0R hvalx hno
  have hpos : ∀ m, m < i → 1 ≤ T^[m] x := fun m hm => by have := hvalx m (by omega); omega
  obtain ⟨e1, e2⟩ := U4.ell_iter hk2 x i hpos
  unfold ell at e1 e2
  refine ⟨T^[i] x, Rr - i, ?_, ?_, ?_, hval', hno'⟩
  · omega
  · omega
  · have hr := rate_real (show 2 ≤ Nw by omega) hKr hrate
    calc Real.log 2 / (2 * (Kr : ℝ)) * Nw / Real.log Nw ≤ ((Rr - t0 + 1 : ℕ) : ℝ) := hr
      _ ≤ ((Rr - i : ℕ) : ℝ) := by exact_mod_cast (show Rr - t0 + 1 ≤ Rr - i by omega)

end Collatz.Buchi.R3.OddNL
