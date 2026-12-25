/-
Module `U_U11` of R5A.
The case split for `r5I_stmt` (cases (α) and (β) of the written proof).

From a virtual sequence of points `ys` ($y_{n+1} \equiv y_n \pmod{M^n}$), take the levels $V_l := \iota_l(y_l)$, the slopes $\Lambda_l := \lambda_l(y_l)$,
and the classes $c_l := g^l(y_{l+1}) \bmod M$ (for $l \le n$, $\iota_l(y_n) = V_l$ and $\lambda_l(y_n) = \Lambda_l$; for $l < n$,
$g^l(y_n) \bmod M = c_l$: `UU11.ys_lev`, `UU11.ys_cls`). By hypothesis $\Lambda_l \ge r'^l$.

* Choice of times (`UU11.select_pair`): if there are infinitely many times with property $P$, there are $i < i'$ in the same class with $\Lambda_i < \Lambda_{i'}$
  (fix a class $s$ by the infinite pigeonhole principle, take one $i$, and an $i'$ beyond a $J$ with $r'^J > \Lambda_i$).
* Word (`UU11.pair_word`): $z := g^i(y_{i'+1})$ and $t := i' - i$ give a word of the class $c_i = c_{i'}$ with $\iota_l(z) = V_{i+l} - V_i$ and
  $\Lambda_i\lambda_t(z) = \Lambda_{i'}$.
* (β) (`expLoop_of_ladder`): ladder times ($V_l \ge V_k$ for $l \ge k$) are where $\min_{l \ge k}V_l$ beyond each $k$ is attained, and there are infinitely many.
  The word between two ladder times is a nonnegative loop with $\mu = \Lambda_{i'}/\Lambda_i > 1$.
* (α) (`witness_of_records`): there are infinitely many strict record times ($V_k < V_l$ for $l < k$). The word between two record times is minimal at the end
  ($\delta := \iota_t(z) < 0$, $\iota_l(z) \ge \delta$ for $l \le t$), and $\mu \ge 1$. `UU11.trunc_of_word` gives `ExpTrunc`:
  $S_0 := 2t$; assuming that $\Gamma(R_{\le 2t})$ has no expanding cycle, take $C, \rho$ of `trunc_decay` of `U_U8`, an $I$ with $C\rho^I < c_0$
  ($c_0 := \min_{l \le t}\lambda_l(z) > 0$), and a $u$ that follows the word $k = 2I + 2$ times by `repeat_word` of `U_U6`. At the return times
  $\tau_i = qt + r$ ($r < t$, $q \le 2i$), $\iota_{\tau_i}(u) = q\delta + \iota_r(z) \ge (q+1)\delta$ and $\iota_{(q+2)t}(u) = (q+2)\delta$, so
  the next return is within $2t$ (by induction up to $i \le I$). Then $c_0 \le \mu^q\lambda_r(z) = \lambda_{\tau_I}(u) \le C\rho^I < c_0$, a contradiction.
  (Instead of "the number of returns is at least $j/K$" of the written proof, it is shown by induction up to $I$ times that each return comes within $2t$. The rate of growth for $\mu > 1$
  is not used; only $\mu \ge 1$ is used.)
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

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU11

variable {p K M' : ℕ}

/-- Coherence of the virtual sequence of points: for $l \le n$, $y_n \equiv y_l \pmod{M^l}$. -/
lemma ys_mod (ys : ℕ → ℕ) (hco : ∀ n, Nat.ModEq ((p ^ K * M') ^ n) (ys (n + 1)) (ys n)) :
    ∀ l n, l ≤ n → Nat.ModEq ((p ^ K * M') ^ l) (ys n) (ys l) := by
  intro l n hln
  induction n, hln using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ n hln ih => exact ((hco n).of_dvd (pow_dvd_pow _ hln)).trans ih

/-- For $l \le n$, $\iota_l(y_n) = \iota_l(y_l)$ and $\lambda_l(y_n) = \lambda_l(y_l)$. -/
lemma ys_lev (G : P2Map p K M') (ys : ℕ → ℕ) (hys1 : ∀ n, 1 ≤ ys n)
    (hco : ∀ n, Nat.ModEq ((p ^ K * M') ^ n) (ys (n + 1)) (ys n)) (l n : ℕ) (hln : l ≤ n) :
    G.lev (ys n) l = G.lev (ys l) l ∧ G.lam (ys n) l = G.lam (ys l) l := by
  have h := G.lam_congr l (ys n) (ys l) (hys1 n) (hys1 l) (ys_mod ys hco l n hln)
  exact ⟨h.2, h.1⟩

/-- For $l < n$, $g^l(y_n) \bmod M = g^l(y_{l+1}) \bmod M$. -/
lemma ys_cls (G : P2Map p K M') (ys : ℕ → ℕ) (hys1 : ∀ n, 1 ≤ ys n)
    (hco : ∀ n, Nat.ModEq ((p ^ K * M') ^ n) (ys (n + 1)) (ys n)) (l n : ℕ) (hln : l < n) :
    G.cls (G.step^[l] (ys n)) = G.cls (G.step^[l] (ys (l + 1))) :=
  G.cls_det_pow (l + 1) (ys (l + 1)) (ys n) (hys1 _) (hys1 _) (ys_mod ys hco (l + 1) n hln).symm l
    (Nat.lt_succ_self l)

/-- The word between times $i < i'$ of the same class: $z := g^i(y_{i'+1})$, $t := i' - i$. -/
lemma pair_word (G : P2Map p K M') (ys : ℕ → ℕ) (hys1 : ∀ n, 1 ≤ ys n)
    (hco : ∀ n, Nat.ModEq ((p ^ K * M') ^ n) (ys (n + 1)) (ys n)) (i i' : ℕ) (hii : i < i')
    (hc : G.cls (G.step^[i] (ys (i + 1))) = G.cls (G.step^[i'] (ys (i' + 1)))) :
    ∃ z t, 1 ≤ z ∧ 1 ≤ t ∧ i + t = i' ∧ G.cls (G.step^[t] z) = G.cls z ∧
      (∀ l, l ≤ t → G.lev z l = G.lev (ys (i + l)) (i + l) - G.lev (ys i) i) ∧
      G.lam (ys i) i * G.lam z t = G.lam (ys i') i' := by
  set x := ys (i' + 1) with hx
  refine ⟨G.step^[i] x, i' - i, G.iterate_pos x (hys1 _) i, by omega, by omega, ?_, ?_, ?_⟩
  · rw [← Function.iterate_add_apply, show i' - i + i = i' by omega,
      ys_cls G ys hys1 hco i (i' + 1) (by omega), hc]
  · intro l hl
    have h1 := G.lev_add x i l
    rw [(ys_lev G ys hys1 hco (i + l) (i' + 1) (by omega)).1,
      (ys_lev G ys hys1 hco i (i' + 1) (by omega)).1] at h1
    linarith
  · have h1 := G.lam_add x i (i' - i)
    rw [show i + (i' - i) = i' by omega, (ys_lev G ys hys1 hco i' (i' + 1) (by omega)).2,
      (ys_lev G ys hys1 hco i (i' + 1) (by omega)).2] at h1
    exact h1.symm

/-- If there are infinitely many times with property $P$, there are times $i < i'$ with $P$, in the same class, with $\Lambda_i < \Lambda_{i'}$. -/
lemma select_pair (G : P2Map p K M') (ys : ℕ → ℕ) (r' : ℚ) (hr' : 1 < r')
    (hlam : ∀ l, r' ^ l ≤ G.lam (ys l) l) (P : ℕ → Prop) (hP : ∀ k, ∃ k', k ≤ k' ∧ P k') :
    ∃ i i', i < i' ∧ P i ∧ P i' ∧
      G.cls (G.step^[i] (ys (i + 1))) = G.cls (G.step^[i'] (ys (i' + 1))) ∧
      G.lam (ys i) i < G.lam (ys i') i' := by
  have hpig : ∃ s : Fin (p ^ K * M'), ∀ k, ∃ k', k ≤ k' ∧ P k' ∧
      G.cls (G.step^[k'] (ys (k' + 1))) = s := by
    by_contra hne
    push Not at hne
    choose f hf using hne
    obtain ⟨k', hk', hPk'⟩ := hP (Finset.univ.sup f)
    exact hf _ k' (le_trans (Finset.le_sup (Finset.mem_univ _)) hk') hPk' rfl
  obtain ⟨s, hs⟩ := hpig
  obtain ⟨i, -, hPi, hci⟩ := hs 0
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (G.lam (ys i) i) hr'
  obtain ⟨i', hi', hPi', hci'⟩ := hs (max J (i + 1))
  refine ⟨i, i', by have := le_max_right J (i + 1); omega, hPi, hPi', hci.trans hci'.symm, ?_⟩
  calc G.lam (ys i) i < r' ^ J := hJ
    _ ≤ r' ^ i' := pow_le_pow_right₀ hr'.le (le_trans (le_max_left _ _) hi')
    _ ≤ G.lam (ys i') i' := hlam i'

/-- Levels and slopes within a round: if $u$ follows the word of $z$ for $k$ rounds, then for $j < k$ and $l \le t$,
$\iota_l(g^{jt}(u)) = \iota_l(z)$ and $\lambda_l(g^{jt}(u)) = \lambda_l(z)$. -/
lemma in_round (G : P2Map p K M') (z t u k : ℕ)
    (hf : ∀ j < k, ∀ i < t, G.cls (G.step^[j * t + i] u) = G.cls (G.step^[i] z)) (j : ℕ) (hj : j < k)
    (l : ℕ) (hl : l ≤ t) :
    G.lev (G.step^[j * t] u) l = G.lev z l ∧ G.lam (G.step^[j * t] u) l = G.lam z l := by
  have hcl : ∀ m ∈ Finset.range l, G.cls (G.step^[m] (G.step^[j * t] u)) = G.cls (G.step^[m] z) := by
    intro m hm
    have hm' : m < t := lt_of_lt_of_le (Finset.mem_range.1 hm) hl
    rw [← Function.iterate_add_apply, Nat.add_comm m (j * t)]
    exact hf j hj m hm'
  constructor
  · simp only [P2Map.lev]
    exact Finset.sum_congr rfl (fun m hm => by rw [hcl m hm])
  · simp only [P2Map.lam]
    exact Finset.prod_congr rfl (fun m hm => by rw [hcl m hm])

/-- From a word that is minimal at the end ($\delta := \iota_t(z) < 0$, $\iota_l(z) \ge \delta$ for $l \le t$, $\mu := \lambda_t(z) \ge 1$),
an expanding cycle of $\Gamma(R_{\le 2t})$ (`ExpTrunc`). -/
lemma trunc_of_word (G : P2Map p K M') (z t : ℕ) (hz : 1 ≤ z) (ht : 1 ≤ t)
    (hcls : G.cls (G.step^[t] z) = G.cls z) (hneg : G.lev z t < 0)
    (hmin : ∀ l, l ≤ t → G.lev z t ≤ G.lev z l) (hmu : 1 ≤ G.lam z t) : G.ExpTrunc := by
  obtain ⟨gR, hR, hd⟩ := G.truncRet_exists (2 * t) (by omega)
  have hn := G.truncRet_noNeutral (2 * t) gR hR hd
  refine ⟨2 * t, by omega, gR, hR, fun hc => ?_⟩
  obtain ⟨C, ρ, hρ0, hρ1, hdec⟩ := G.trunc_decay (2 * t) gR hR hc hn
  -- $c_0 := \min_{l \le t}\lambda_l(z) > 0$
  have hne : (Finset.range (t + 1)).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  set c0 : ℚ := (Finset.range (t + 1)).inf' hne (fun l => G.lam z l) with hc0def
  have hc0 : 0 < c0 := (Finset.lt_inf'_iff hne).2 (fun l _ => G.lam_pos z l)
  have hc0le : ∀ l, l ≤ t → c0 ≤ G.lam z l :=
    fun l hl => Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  -- an $I$ with $C\rho^I < c_0$
  obtain ⟨I, hI⟩ : ∃ I : ℕ, C * ρ ^ I < c0 := by
    have hm : (0 : ℚ) < max C 1 := lt_max_of_lt_right one_pos
    obtain ⟨I, hI⟩ := exists_pow_lt_of_lt_one (div_pos hc0 hm) hρ1
    refine ⟨I, ?_⟩
    have hpow : 0 ≤ ρ ^ I := pow_nonneg hρ0.le I
    calc C * ρ ^ I ≤ max C 1 * ρ ^ I := mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
      _ < max C 1 * (c0 / max C 1) := mul_lt_mul_of_pos_left hI hm
      _ = c0 := by field_simp
  -- a $u$ that follows the word $k = 2I + 2$ times
  obtain ⟨u, hu, hf⟩ := G.repeat_word z t hz ht hcls
    (fun l hl => le_trans (min_le_right _ _) (hmin l hl)) (2 * I + 2)
  have hfl := G.follow_lev_lam z t u (2 * I + 2) hz hu hf
  have hlevu : ∀ j, j < 2 * I + 2 → ∀ l, l ≤ t →
      G.lev u (j * t + l) = (j : ℤ) * G.lev z t + G.lev z l := by
    intro j hj l hl
    rw [G.lev_add, (hfl j hj.le).1, (in_round G z t u _ hf j hj l hl).1]
  have hlamu : ∀ j, j < 2 * I + 2 → ∀ l, l ≤ t →
      G.lam u (j * t + l) = G.lam z t ^ j * G.lam z l := by
    intro j hj l hl
    rw [G.lam_add, (hfl j hj.le).2, (in_round G z t u _ hf j hj l hl).2]
  -- decomposition of the return times $\tau = qt + r$
  have hdecomp : ∀ τ : ℕ, τ = (τ / t) * t + τ % t ∧ τ % t < t := fun τ =>
    ⟨by rw [Nat.mul_comm]; exact (Nat.div_add_mod τ t).symm, Nat.mod_lt τ (by omega)⟩
  -- every return up to the $I$-th comes within $2t$
  have hret : ∀ i, i ≤ I → ∀ j < i, G.RetLe (G.step^[G.recT u j] u) (2 * t) := by
    intro i
    induction i with
    | zero => intro _ j hj; omega
    | succ i ih =>
      intro hi j hj
      have hP := ih (by omega)
      rcases Nat.lt_or_ge j i with hji | hji
      · exact hP j hji
      · obtain rfl : j = i := by omega
        obtain ⟨-, hτle, -⟩ := G.recT_spec u hu (2 * t) j hP
        set τ := G.recT u j with hτdef
        obtain ⟨hτ, hr⟩ := hdecomp τ
        set q := τ / t with hqdef
        set r := τ % t with hrdef
        have hq : q ≤ 2 * j := Nat.div_le_of_le_mul (by rw [show t * (2 * j) = j * (2 * t) by ring]; exact hτle)
        have h1 := hlevu q (by omega) r hr.le
        have h2 : G.lev u ((q + 2) * t) = (q : ℤ) * G.lev z t + 2 * G.lev z t := by
          rw [(hfl (q + 2) (by omega)).1]; push_cast; ring
        have hsum : τ + (2 * t - r) = (q + 2) * t := by
          rw [add_mul]
          generalize q * t = A at hτ ⊢
          omega
        have h3 := G.lev_add u τ (2 * t - r)
        rw [hsum, h2] at h3
        rw [← hτ] at h1
        have h4 := hmin r hr.le
        refine ⟨2 * t - r, by omega, by omega, ?_⟩
        linarith
  -- contradiction: $c_0 \le \lambda_{\tau_I}(u) \le C\rho^I < c_0$
  have hP := hret I le_rfl
  obtain ⟨-, hτle, -⟩ := G.recT_spec u hu (2 * t) I hP
  have hdecI := hdec u hu I hP
  set τ := G.recT u I with hτdef
  obtain ⟨hτ, hr⟩ := hdecomp τ
  have hq : τ / t ≤ 2 * I := Nat.div_le_of_le_mul (by rw [show t * (2 * I) = I * (2 * t) by ring]; exact hτle)
  have h1 := hlamu (τ / t) (by omega) (τ % t) hr.le
  rw [← hτ] at h1
  have h5 : c0 ≤ G.lam u τ := by
    rw [h1]
    exact le_trans (hc0le _ hr.le) (le_mul_of_one_le_left (G.lam_pos z _).le (one_le_pow₀ hmu))
  linarith

end UU11

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U11` The case split for `r5I_stmt` -/

lemma expLoop_of_ladder (ys : ℕ → ℕ) (r' : ℚ) (hr' : 1 < r')
    (hys : ∀ n, 1 ≤ ys n ∧ ∀ i ≤ n, r' ^ i ≤ G.lam (ys n) i)
    (hco : ∀ n, Nat.ModEq ((p ^ K * M') ^ n) (ys (n + 1)) (ys n))
    (hbdd : ∃ m : ℤ, ∀ n l, l ≤ n → m ≤ G.lev (ys n) l) : G.ExpLoop := by
  have hys1 : ∀ n, 1 ≤ ys n := fun n => (hys n).1
  have hlam : ∀ l, r' ^ l ≤ G.lam (ys l) l := fun l => (hys l).2 l le_rfl
  obtain ⟨m, hm⟩ := hbdd
  have hV : ∀ l, m ≤ G.lev (ys l) l := fun l => hm l l le_rfl
  -- there are infinitely many ladder times ($V_l \ge V_{k'}$ for $l \ge k'$)
  have hlad : ∀ k, ∃ k', k ≤ k' ∧ ∀ l, k' ≤ l → G.lev (ys k') k' ≤ G.lev (ys l) l := by
    intro k
    classical
    have hex : ∃ v : ℕ, ∃ l, k ≤ l ∧ G.lev (ys l) l - m = (v : ℤ) :=
      ⟨(G.lev (ys k) k - m).toNat, k, le_rfl, by have := hV k; omega⟩
    obtain ⟨l0, hkl0, hl0⟩ := Nat.find_spec hex
    refine ⟨l0, hkl0, fun l hl => ?_⟩
    have hmin := Nat.find_min' hex ⟨l, le_trans hkl0 hl,
      (Int.toNat_of_nonneg (by have := hV l; omega)).symm⟩
    have := hV l
    omega
  obtain ⟨i, i', hii, hPi, -, hc, hlt⟩ := UU11.select_pair G ys r' hr' hlam
    (fun k' => ∀ l, k' ≤ l → G.lev (ys k') k' ≤ G.lev (ys l) l) hlad
  obtain ⟨z, t, hz, ht, -, hcls, hlev, hlamz⟩ := UU11.pair_word G ys hys1 hco i i' hii hc
  refine ⟨z, t, hz, ⟨ht, fun l _ hlt' => ?_, hcls⟩, ?_⟩
  · rw [hlev l hlt']
    have := hPi (i + l) (by omega)
    linarith
  · have hpos := G.lam_pos (ys i) i
    by_contra hle
    push Not at hle
    have : G.lam (ys i) i * G.lam z t ≤ G.lam (ys i) i * 1 := mul_le_mul_of_nonneg_left hle hpos.le
    linarith

lemma witness_of_records (ys : ℕ → ℕ) (r' : ℚ) (hr' : 1 < r')
    (hys : ∀ n, 1 ≤ ys n ∧ ∀ i ≤ n, r' ^ i ≤ G.lam (ys n) i)
    (hco : ∀ n, Nat.ModEq ((p ^ K * M') ^ n) (ys (n + 1)) (ys n))
    (hunb : ∀ m : ℤ, ∃ n l, l ≤ n ∧ G.lev (ys n) l < m) : G.ExpLoop ∨ G.ExpTrunc := by
  right
  have hys1 : ∀ n, 1 ≤ ys n := fun n => (hys n).1
  have hlam : ∀ l, r' ^ l ≤ G.lam (ys l) l := fun l => (hys l).2 l le_rfl
  have hV : ∀ m : ℤ, ∃ l, G.lev (ys l) l < m := by
    intro m
    obtain ⟨n, l, hln, h⟩ := hunb m
    exact ⟨l, by rw [← (UU11.ys_lev G ys hys1 hco l n hln).1]; exact h⟩
  -- a lower bound on a finite range
  have hfin : ∀ k : ℕ, ∃ m0 : ℤ, ∀ l, l ≤ k → m0 ≤ G.lev (ys l) l := by
    intro k
    induction k with
    | zero => exact ⟨G.lev (ys 0) 0, fun l hl => by rw [Nat.le_zero.mp hl]⟩
    | succ k ih =>
      obtain ⟨m0, hm0⟩ := ih
      refine ⟨min m0 (G.lev (ys (k + 1)) (k + 1)), fun l hl => ?_⟩
      rcases Nat.lt_or_ge l (k + 1) with h | h
      · exact le_trans (min_le_left _ _) (hm0 l (by omega))
      · rw [show l = k + 1 by omega]
        exact min_le_right _ _
  -- there are infinitely many strict record times ($V_{k'} < V_l$ for $l < k'$)
  have hrec : ∀ k, ∃ k', k ≤ k' ∧ ∀ l, l < k' → G.lev (ys k') k' < G.lev (ys l) l := by
    intro k
    classical
    obtain ⟨m0, hm0⟩ := hfin k
    have hex := hV m0
    have hs := Nat.find_spec hex
    refine ⟨Nat.find hex, ?_, fun l hl => ?_⟩
    · by_contra h
      push Not at h
      have := hm0 _ h.le
      omega
    · have h2 := Nat.find_min hex hl
      push Not at h2
      omega
  obtain ⟨i, i', hii, -, hPi', hc, hlt⟩ := UU11.select_pair G ys r' hr' hlam
    (fun k' => ∀ l, l < k' → G.lev (ys k') k' < G.lev (ys l) l) hrec
  obtain ⟨z, t, hz, ht, hit, hcls, hlev, hlamz⟩ := UU11.pair_word G ys hys1 hco i i' hii hc
  have hδ : G.lev z t = G.lev (ys i') i' - G.lev (ys i) i := by rw [hlev t le_rfl, hit]
  have hneg : G.lev z t < 0 := by
    have := hPi' i hii
    linarith
  have hmin : ∀ l, l ≤ t → G.lev z t ≤ G.lev z l := by
    intro l hl
    rw [hδ, hlev l hl]
    rcases Nat.lt_or_ge l t with h | h
    · have := hPi' (i + l) (by omega)
      linarith
    · rw [show i + l = i' by omega]
  have hmu : 1 ≤ G.lam z t := by
    have hpos := G.lam_pos (ys i) i
    by_contra hle
    push Not at hle
    have : G.lam (ys i) i * G.lam z t ≤ G.lam (ys i) i * 1 :=
      mul_le_mul_of_nonneg_left hle.le hpos.le
    linarith
  exact UU11.trunc_of_word G z t hz ht hcls hneg hmin hmu

end P2Map

end Collatz.Buchi.R3.R5A
