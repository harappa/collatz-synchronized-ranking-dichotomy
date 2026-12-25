/-
Module `U_U12` of R5A.
Evidence 3 for `r5C_4_stmt` (the second half of the corresponding part of the written proof):
take, by `cyl` of SD, a positive point $x$ that follows an expanding cycle of $\Gamma(R_{\le S_0})$ (length $m$, product of weights $\pi > 1$) $k$ times;
$km$ steps of the return map are $kT$ steps of $g$ ($T := \sum_{j<m}\sigma(c_j)$; $\sigma$ is constant on classes $\bmod p^KM'^{S_0}$),
and their slope is $\pi^k$; hence $\Lambda_{kT} \ge \pi^k$.
Difference from the written proof: the written proof bounds the number of steps of $g$ by $km \le T_k \le kmS_0$ and uses a subsequence for the limit $\gamma$. Here, using that $\sigma$ is constant on classes
(from `retLe_congr` and `sig_spec`; the auxiliary `UU12.sig_congr`), the number of steps is exactly $kT$, and $\gamma$ is not touched
($\gamma > 1$ is produced on the assembly side by `one_lt_gam_of_sub` of `U_U2`).
Upstream lemmas: `U_U0` `lam_add`, `U_U1` `retLe_congr` and `lamMax_spec`, `U_U7` `sig_spec` and `truncRet_slope`.
Uses `cyl`, `walk_rep`, `prodA_rep`, `prodD_rep`, `follow_pos`, `edge_src` of SD.
-/
import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.F7.Main
import CollatzProof.Buchi.R3.R5A.U_U0
import CollatzProof.Buchi.R3.R5A.U_U1
import CollatzProof.Buchi.R3.R5A.U_U2
import CollatzProof.Buchi.R3.R5A.U_U3
import CollatzProof.Buchi.R3.R5A.U_U4
import CollatzProof.Buchi.R3.R5A.U_U5
import CollatzProof.Buchi.R3.R5A.U_U6
import CollatzProof.Buchi.R3.R5A.U_U7
import CollatzProof.Buchi.R3.R5A.U_U8
import CollatzProof.Buchi.R3.R5A.U_U9
import CollatzProof.Buchi.R3.R5A.U_U10
import CollatzProof.Buchi.R3.R5A.U_U11

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU12

variable {p K M' : ℕ} (G : P2Map p K M')

/-- Repetition of a sum: $\sum_{i < kL} f(i \bmod L) = k\sum_{i<L}f(i)$. -/
lemma sum_rep {L : ℕ} (f : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range (k * L), f (i % L) = k * ∑ i ∈ Finset.range L, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x < L := Finset.mem_range.mp hx
    rw [mul_comm k L, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']

/-- $\sigma$ is constant on classes $\bmod p^KM'^{S_0}$ (at points with $\sigma \le S_0$). -/
lemma sig_congr (S0 u u' : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u') (hc : Nat.ModEq (p ^ K * M' ^ S0) u u')
    (hr : G.RetLe u S0) : G.sig u' = G.sig u := by
  have hr' : G.RetLe u' S0 := (G.retLe_congr S0 u u' hu hu' hc).mp hr
  obtain ⟨h1, h2, h3, h4⟩ := G.sig_spec u S0 hr
  obtain ⟨h1', h2', h3', h4'⟩ := G.sig_spec u' S0 hr'
  have hdvd : ∀ s, s ≤ S0 → p ^ K * M' ^ s ∣ p ^ K * M' ^ S0 :=
    fun s hs => Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hs)
  have a : G.RetLe u' (G.sig u) :=
    (G.retLe_congr (G.sig u) u u' hu hu' (Nat.ModEq.of_dvd (hdvd _ h2) hc)).mp ⟨G.sig u, h1, le_rfl, h3⟩
  have b : G.RetLe u (G.sig u') :=
    (G.retLe_congr (G.sig u') u u' hu hu' (Nat.ModEq.of_dvd (hdvd _ h2') hc)).mpr
      ⟨G.sig u', h1', le_rfl, h3'⟩
  obtain ⟨s, hs1, hs2, hs3⟩ := a
  obtain ⟨t, ht1, ht2, ht3⟩ := b
  have e1 : G.sig u' ≤ s := by
    by_contra hlt
    exact absurd hs3 (not_lt.mpr (h4' s hs1 (not_le.mp hlt)))
  have e2 : G.sig u ≤ t := by
    by_contra hlt
    exact absurd ht3 (not_lt.mpr (h4 t ht1 (not_le.mp hlt)))
  omega

/-- At a point following a walk, $n$ steps of the return map are $\tau_n := \sum_{i<n}\sigma(R^i(x))$ steps of $g$, and the slope is the product of the slopes of the edges. -/
lemma follow_ret (S0 : ℕ) (gR : FMap (p ^ K * M' ^ S0)) (hR : G.IsTruncRet S0 gR)
    (N : ℕ) (W : ℕ → Fin (p ^ K * M' ^ S0)) (hw : gR.Walk N W) (x : ℕ) (hx : 1 ≤ x)
    (hf : ∀ i ≤ N, gR.cls (gR.step^[i] x) = W i) :
    ∀ n ≤ N, G.step^[∑ i ∈ Finset.range n, G.sig (gR.step^[i] x)] x = gR.step^[n] x ∧
      G.lam x (∑ i ∈ Finset.range n, G.sig (gR.step^[i] x)) =
        ∏ i ∈ Finset.range n, ((gR.coefA (W i) : ℚ) / (gR.coefD (W i) : ℚ)) := by
  intro n
  induction n with
  | zero => intro _; simp [P2Map.lam]
  | succ n ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hy1 : 1 ≤ gR.step^[n] x := gR.follow_pos hw hx hf n (by omega)
    obtain ⟨β, hβ⟩ := gR.edge_src (hw n (by omega))
    have hβy : gR.br (gR.cls (gR.step^[n] x)) = some β := by rw [hf n (by omega)]; exact hβ
    have hret : G.RetLe (gR.step^[n] x) S0 := ((hR _ hy1).1).mp (by rw [hβy]; rfl)
    have hstep : gR.step (gR.step^[n] x) = G.retMap (gR.step^[n] x) := (hR _ hy1).2 hret
    have hslope := G.truncRet_slope S0 gR hR _ hy1 hret β hβy
    have hiter : ∀ a b : ℕ, G.step^[a + b] x = G.step^[b] (G.step^[a] x) := fun a b => by
      rw [add_comm, Function.iterate_add_apply]
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    refine ⟨?_, ?_⟩
    · rw [hiter, ih1, Function.iterate_succ_apply', hstep]
      rfl
    · rw [G.lam_add, ih2, ih1, ← hslope, gR.coefA_of hβ, gR.coefD_of hβ]

/-- The positive representative $c + M_R$ of the class $c$. -/
lemma cls_rep (S0 : ℕ) (gR : FMap (p ^ K * M' ^ S0)) (c : Fin (p ^ K * M' ^ S0)) :
    gR.cls ((c : ℕ) + p ^ K * M' ^ S0) = c := by
  apply Fin.ext
  show ((c : ℕ) + p ^ K * M' ^ S0) % (p ^ K * M' ^ S0) = c
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt c.2]

end UU12

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U12` Evidence 3 for `r5C_4_stmt` -/

lemma growth_of_expTrunc (h : G.ExpTrunc) :
    ∃ T, 1 ≤ T ∧ ∃ π : ℚ, 1 < π ∧ ∀ k, π ^ k ≤ G.LamMax (k * T) := by
  obtain ⟨S0, -, gR, hR, hne⟩ := h
  have hne' : ∃ m q, gR.ClosedWalk m q ∧ gR.prodD m q < gR.prodA m q := by
    by_contra hc
    apply hne
    intro m q hcw
    by_contra hlt
    exact hc ⟨m, q, hcw, not_le.mp hlt⟩
  obtain ⟨m, q, hcw, hgt⟩ := hne'
  obtain ⟨hm, hqm, hw⟩ := hcw
  have hMR : 0 < p ^ K * M' ^ S0 := gR.M_pos
  -- $\sigma$ of the positive representative of the class $q_j$.
  let sc : ℕ → ℕ := fun j => G.sig (((q j : Fin (p ^ K * M' ^ S0)) : ℕ) + p ^ K * M' ^ S0)
  -- representatives of active classes have $\sigma \le S_0$.
  have hrep : ∀ c : Fin (p ^ K * M' ^ S0), (gR.br c).isSome →
      1 ≤ (c : ℕ) + p ^ K * M' ^ S0 ∧ G.RetLe ((c : ℕ) + p ^ K * M' ^ S0) S0 := by
    intro c hc
    have h1 : 1 ≤ (c : ℕ) + p ^ K * M' ^ S0 := by omega
    refine ⟨h1, ((hR _ h1).1).mp ?_⟩
    rw [UU12.cls_rep S0 gR c]
    exact hc
  have hact : ∀ j < m, (gR.br (q j)).isSome := by
    intro j hj
    obtain ⟨β, hβ⟩ := gR.edge_src (hw j hj)
    rw [hβ]; rfl
  refine ⟨∑ j ∈ Finset.range m, sc j, ?_, (gR.prodA m q : ℚ) / (gR.prodD m q : ℚ), ?_, fun k => ?_⟩
  · -- $T \ge m \ge 1$.
    have hle : ∑ j ∈ Finset.range m, (1 : ℕ) ≤ ∑ j ∈ Finset.range m, sc j := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨h1, hr⟩ := hrep (q j) (hact j (Finset.mem_range.mp hj))
      exact (G.sig_spec _ S0 hr).1
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
    omega
  · -- $\pi > 1$.
    have hD : (0 : ℚ) < (gR.prodD m q : ℚ) := by exact_mod_cast gR.one_le_prodD m q
    rw [one_lt_div hD]
    exact_mod_cast hgt
  · -- the walk of $k$ rounds.
    set W : ℕ → Fin (p ^ K * M' ^ S0) := fun i => q (i % m) with hW
    have hwk : gR.Walk (k * m) W := gR.walk_rep ⟨hm, hqm, hw⟩ k
    obtain ⟨r, -, hcyl⟩ := gR.cyl (k * m) W hwk
    set Q : ℕ := p ^ K * M' ^ S0 * gR.prodD (k * m) W with hQ
    have hQ1 : 1 ≤ Q := Nat.mul_pos hMR (gR.one_le_prodD _ _)
    have hQz : (Q : ℤ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    set x : ℕ := (r % (Q : ℤ)).toNat + Q with hx
    have hx1 : 1 ≤ x := by omega
    have hxmod : (x : ℤ) ≡ r [ZMOD (Q : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      have hnn : 0 ≤ r % (Q : ℤ) := Int.emod_nonneg r hQz
      have hxz : (x : ℤ) = r % (Q : ℤ) + (Q : ℤ) := by
        rw [hx]; push_cast; rw [Int.toNat_of_nonneg hnn]
      refine ⟨r / (Q : ℤ) - 1, ?_⟩
      rw [hxz, Int.emod_def]
      ring
    have hf : ∀ i ≤ k * m, gR.cls (gR.step^[i] x) = W i := hcyl x hx1 hxmod
    obtain ⟨-, hlam⟩ := UU12.follow_ret G S0 gR hR (k * m) W hwk x hx1 hf (k * m) le_rfl
    -- number of steps $= kT$.
    have hsum : ∑ i ∈ Finset.range (k * m), G.sig (gR.step^[i] x) = k * ∑ j ∈ Finset.range m, sc j := by
      rw [← UU12.sum_rep sc k]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < k * m := Finset.mem_range.mp hi
      have hy1 : 1 ≤ gR.step^[i] x := gR.follow_pos hwk hx1 hf i hi'.le
      obtain ⟨β, hβ⟩ := gR.edge_src (hwk i hi')
      have hβy : gR.br (gR.cls (gR.step^[i] x)) = some β := by rw [hf i hi'.le]; exact hβ
      have hret : G.RetLe (gR.step^[i] x) S0 := ((hR _ hy1).1).mp (by rw [hβy]; rfl)
      have hcl : gR.cls (gR.step^[i] x) = gR.cls (((q (i % m) : Fin _) : ℕ) + p ^ K * M' ^ S0) := by
        rw [UU12.cls_rep S0 gR, hf i hi'.le]
      have hmod : Nat.ModEq (p ^ K * M' ^ S0) (gR.step^[i] x)
          (((q (i % m) : Fin _) : ℕ) + p ^ K * M' ^ S0) := congrArg Fin.val hcl
      exact (UU12.sig_congr G S0 _ _ hy1 (by omega) hmod hret).symm
    -- slope $= \pi^k$.
    have hprod : ∏ i ∈ Finset.range (k * m), ((gR.coefA (W i) : ℚ) / (gR.coefD (W i) : ℚ)) =
        ((gR.prodA m q : ℚ) / (gR.prodD m q : ℚ)) ^ k := by
      rw [Finset.prod_div_distrib, div_pow]
      have hA : (∏ i ∈ Finset.range (k * m), (gR.coefA (W i) : ℚ)) = ((gR.prodA m q : ℕ) : ℚ) ^ k := by
        rw [← Nat.cast_prod, ← Nat.cast_pow, ← gR.prodA_rep m q k]
        rfl
      have hD : (∏ i ∈ Finset.range (k * m), (gR.coefD (W i) : ℚ)) = ((gR.prodD m q : ℕ) : ℚ) ^ k := by
        rw [← Nat.cast_prod, ← Nat.cast_pow, ← gR.prodD_rep m q k]
        rfl
      rw [hA, hD]
    rw [hsum, hprod] at hlam
    rw [← hlam]
    exact (G.lamMax_spec _).1 x hx1

end P2Map

end Collatz.Buchi.R3.R5A
