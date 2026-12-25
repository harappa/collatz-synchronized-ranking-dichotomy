/-
Module `U_U6` of H1h (the main theorem with halting classes).
(c$_R$) ⇒ (b): decomposition at record times (only the decomposition part of the written proof;
the potential, $P_t$ and $\phi$ are not constructed).

Outline of the proof:
* `seg_bound`: choose one time $s_c$ witnessing $\rho$ for the class $c$ (a witness from `AllRhoFin`; it need not be the least). For $m$ satisfying the segment hypothesis
  (`ActPre m i`, levels $\ge 0$ at times $1, \dots, i-1$), $i \le s_c$: if $i > s_c$, then by Lemma 1 ($N = 0$, $s = s_c + 1$)
  the representative $u^*_c$ also stays at active points up to time $s_c$ with the same levels ($\ge 0$), contradicting the witness (negative level or halt). By the same Lemma 1,
  $g^i(m) = g^i(u^*_c) + \lambda_i(u^*_c)(m - u^*_c) \le \lceil\lambda_i(u^*_c)\rceil m + g^i(u^*_c)$.
  $\Lambda$ and $B$ are maxima over the classes and over $i \le s_c$.
* `decomp`: strong induction on $j$. If the class $c = n \bmod p^K$ is `RetCls` with $\sigma(c) \le j$, then $n$ is an active point of $g_R$ with
  $g_R(n) = g^{\sigma(c)}(n)$ (`IsReturnMap`), and induction on the remaining $j - \sigma(c)$ steps. Otherwise $l = 0$, $i = j$:
  if the class is not `RetCls` and the level at some time $k < j$ is negative, then `RetAt n k`, and `rep_indep` (iii) gives `RetCls`, a contradiction.
  If the class is `RetCls` with $j < \sigma(c)$, the minimality in `retCls_point`.
* `condB_of_condB_R`: $R^l(n) \le Cn + C$ from the decomposition, and `seg_bound`.
* `condC_R_to_condB`: the given $g_R$ equals the map of `lemma2` by `isReturnMap_eq` and has no neutral cycle. The theorem
  `condC_to_condA''` → `condA''_to_condA'` → `condA'_to_condA` → `condA_to_condB` gives (b) for $g_R$.
-/
import CollatzProof.Buchi.R3.H1h.Defs
import CollatzProof.Buchi.R3.H1h.U_U0
import CollatzProof.Buchi.R3.H1h.U_U1
import CollatzProof.Buchi.R3.H1h.U_U2
import CollatzProof.Buchi.R3.H1h.U_U3
import CollatzProof.Buchi.R3.H1h.U_U4
import CollatzProof.Buchi.R3.H1h.U_U5

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

namespace UU6

variable {p K : ℕ} (G : PMapH p K)

/-- Agreement of levels from agreement of classes. -/
lemma lev_eq_of_cls (u u' i : ℕ)
    (h : ∀ l < i, G.full.cls (G.full.step^[l] u') = G.full.cls (G.full.step^[l] u)) :
    G.full.lev u' i = G.full.lev u i := by
  unfold PMap.lev
  exact Finset.sum_congr rfl (fun l hl => by rw [h l (Finset.mem_range.mp hl)])

/-- Agreement of products of slopes from agreement of classes. -/
lemma lam_eq_of_cls (u u' i : ℕ)
    (h : ∀ l < i, G.full.cls (G.full.step^[l] u') = G.full.cls (G.full.step^[l] u)) :
    G.full.lam u' i = G.full.lam u i := by
  unfold PMap.lam
  exact Finset.prod_congr rfl (fun l hl => by rw [h l (Finset.mem_range.mp hl)])

/-- Apply Lemma 1 ($N = 0$) to $m$ and the representative $u^* = $ `rep (cls m)`. -/
lemma transfer (m i : ℕ) (hm : 1 ≤ m) (hpre : G.ActPre m i)
    (hnn : ∀ k, 1 ≤ k → k < i → 0 ≤ G.full.lev m k) :
    G.ActPre (G.full.rep (G.full.cls m)) i ∧
    (∀ l < i, G.full.cls (G.full.step^[l] (G.full.rep (G.full.cls m))) = G.full.cls (G.full.step^[l] m)) ∧
    ((G.full.step^[i] m : ℕ) : ℚ) - ((G.full.step^[i] (G.full.rep (G.full.cls m)) : ℕ) : ℚ) =
      G.full.lam m i * ((m : ℚ) - (G.full.rep (G.full.cls m) : ℚ)) := by
  have hu' : 1 ≤ G.full.rep (G.full.cls m) := G.full.rep_pos (G.full.cls m)
  have hmod : m % p ^ (K + 0) = G.full.rep (G.full.cls m) % p ^ (K + 0) := by
    have h := congrArg Fin.val (G.full.cls_rep (G.full.cls m))
    rw [Nat.add_zero]
    exact h.symm
  have hlev : ∀ l < i, -((0 : ℕ) : ℤ) ≤ G.full.lev m l := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      simp [G.full.lev_zero m]
    · have := hnn l hpos hl
      simpa using this
  obtain ⟨h1, h2, h3, -⟩ := PMapH.lemma1 p K G 0 i m _ hm hu' hmod hpre hlev
  exact ⟨h1, h2, h3 i le_rfl⟩

/-- A time witnessing $\rho$ for the class $c$ (one choice; it need not be the least). -/
noncomputable def sw (hρ : G.AllRhoFin) (c : Fin (p ^ K)) : ℕ := Classical.choose (hρ c)

lemma sw_spec (hρ : G.AllRhoFin) (c : Fin (p ^ K)) :
    G.RetAt (G.full.rep c) (sw G hρ c) ∨ G.HaltAt (G.full.rep c) (sw G hρ c) :=
  Classical.choose_spec (hρ c)

/-- For $m$ satisfying the segment hypothesis, $i$ is at most the witnessing time of its class. -/
lemma le_sw (hρ : G.AllRhoFin) (m i : ℕ) (hm : 1 ≤ m) (hpre : G.ActPre m i)
    (hnn : ∀ k, 1 ≤ k → k < i → 0 ≤ G.full.lev m k) : i ≤ sw G hρ (G.full.cls m) := by
  by_contra hlt
  push Not at hlt
  set s := sw G hρ (G.full.cls m) with hs
  have hpre' : G.ActPre m (s + 1) := G.actPre_mono (by omega) hpre
  have hnn' : ∀ k, 1 ≤ k → k < s + 1 → 0 ≤ G.full.lev m k := fun k h1 h2 => hnn k h1 (by omega)
  obtain ⟨hA, hcl, -⟩ := transfer G m (s + 1) hm hpre' hnn'
  rcases sw_spec G hρ (G.full.cls m) with ⟨hs1, -, hneg⟩ | ⟨-, hhalt⟩
  · have heq : G.full.lev (G.full.rep (G.full.cls m)) s = G.full.lev m s :=
      lev_eq_of_cls G m _ s (fun l hl => hcl l (by omega))
    have := hnn s hs1 hlt
    rw [← hs] at hneg
    omega
  · have hact := hA s (by omega)
    rw [← hs] at hhalt
    have h1 : (G.br (G.full.cls (G.full.step^[s] (G.full.rep (G.full.cls m))))).isSome := hact.2
    have h2 : G.br (G.full.cls (G.full.step^[s] (G.full.rep (G.full.cls m)))) = none := hhalt
    rw [h2] at h1
    exact absurd h1 (by simp)

end UU6

namespace PMapH

variable {p K : ℕ} (G : PMapH p K)

/-! ## `U_U6` (c$_R$) ⇒ (b) (decomposition at record times) -/

/-- Segment estimate: from $m$, at times $i$ not exceeding $\rho$, $g^i(m) \le \Lambda m + B$ (Lemma 1 with $N = 0$, and the finitely many
$\lambda_i$, $g^i(u^*)$ per class). -/
lemma seg_bound (hρ : G.AllRhoFin) : ∃ Λ B : ℕ, ∀ m i, 1 ≤ m → G.ActPre m i →
    (∀ k, 1 ≤ k → k < i → 0 ≤ G.full.lev m k) → G.full.step^[i] m ≤ Λ * m + B := by
  refine ⟨Finset.univ.sup fun c : Fin (p ^ K) =>
      (Finset.range (UU6.sw G hρ c + 1)).sup fun i => ⌈G.full.lam (G.full.rep c) i⌉₊,
    Finset.univ.sup fun c : Fin (p ^ K) =>
      (Finset.range (UU6.sw G hρ c + 1)).sup fun i => G.full.step^[i] (G.full.rep c), ?_⟩
  intro m i hm hpre hnn
  set c := G.full.cls m with hc
  have hi : i ∈ Finset.range (UU6.sw G hρ c + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (UU6.le_sw G hρ m i hm hpre hnn))
  have hΛ : ⌈G.full.lam (G.full.rep c) i⌉₊ ≤ Finset.univ.sup fun c : Fin (p ^ K) =>
      (Finset.range (UU6.sw G hρ c + 1)).sup fun i => ⌈G.full.lam (G.full.rep c) i⌉₊ :=
    (Finset.le_sup (f := fun i => ⌈G.full.lam (G.full.rep c) i⌉₊) hi).trans
      (Finset.le_sup (f := fun c : Fin (p ^ K) =>
        (Finset.range (UU6.sw G hρ c + 1)).sup fun i => ⌈G.full.lam (G.full.rep c) i⌉₊) (Finset.mem_univ c))
  have hB : G.full.step^[i] (G.full.rep c) ≤ Finset.univ.sup fun c : Fin (p ^ K) =>
      (Finset.range (UU6.sw G hρ c + 1)).sup fun i => G.full.step^[i] (G.full.rep c) :=
    (Finset.le_sup (f := fun i => G.full.step^[i] (G.full.rep c)) hi).trans
      (Finset.le_sup (f := fun c : Fin (p ^ K) =>
        (Finset.range (UU6.sw G hρ c + 1)).sup fun i => G.full.step^[i] (G.full.rep c)) (Finset.mem_univ c))
  set Λ := Finset.univ.sup fun c : Fin (p ^ K) =>
      (Finset.range (UU6.sw G hρ c + 1)).sup fun i => ⌈G.full.lam (G.full.rep c) i⌉₊ with hΛdef
  set B := Finset.univ.sup fun c : Fin (p ^ K) =>
      (Finset.range (UU6.sw G hρ c + 1)).sup fun i => G.full.step^[i] (G.full.rep c) with hBdef
  obtain ⟨-, hcl, hdiff⟩ := UU6.transfer G m i hm hpre hnn
  rw [← hc] at hcl hdiff
  have hlam : G.full.lam (G.full.rep c) i = G.full.lam m i := UU6.lam_eq_of_cls G m _ i hcl
  have hlam0 : 0 ≤ G.full.lam m i := (G.full.lam_pos m i).le
  have hlamΛ : G.full.lam m i ≤ (Λ : ℚ) := by
    rw [← hlam]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hΛ)
  have hu' : (1 : ℚ) ≤ (G.full.rep c : ℚ) := by exact_mod_cast G.full.rep_pos c
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := by positivity
  have h1 : G.full.lam m i * ((m : ℚ) - (G.full.rep c : ℚ)) ≤ G.full.lam m i * (m : ℚ) :=
    mul_le_mul_of_nonneg_left (by linarith) hlam0
  have h2 : G.full.lam m i * (m : ℚ) ≤ (Λ : ℚ) * (m : ℚ) := mul_le_mul_of_nonneg_right hlamΛ hm0
  have h3 : ((G.full.step^[i] (G.full.rep c) : ℕ) : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
  have key : ((G.full.step^[i] m : ℕ) : ℚ) ≤ (Λ : ℚ) * (m : ℚ) + (B : ℚ) := by linarith
  exact_mod_cast key

/-- Decomposition: $g^j(n) = g^i(R^l(n))$, where $R^0(n), \dots, R^{l-1}(n)$ are active points of $g_R$ and $i$ is inside a segment (the hypothesis of `seg_bound`). -/
lemma decomp (hρ : G.AllRhoFin) (gR : FMap (p ^ K)) (hR : G.IsReturnMap gR) (n j : ℕ) (hn : 1 ≤ n)
    (hj : G.ActPre n j) : ∃ l i, (∀ k < l, gR.Active (gR.step^[k] n)) ∧
      G.full.step^[j] n = G.full.step^[i] (gR.step^[l] n) ∧ G.ActPre (gR.step^[l] n) i ∧
      ∀ k, 1 ≤ k → k < i → 0 ≤ G.full.lev (gR.step^[l] n) k := by
  induction j using Nat.strong_induction_on generalizing n with
  | _ j ih =>
    by_cases hc : G.RetCls (G.full.cls n) ∧ G.full.sig (G.full.cls n) ≤ j
    · obtain ⟨hret, hsj⟩ := hc
      obtain ⟨hRet, -, -⟩ := G.retCls_point n hn hret
      have hσ1 : 1 ≤ G.full.sig (G.full.cls n) := hRet.1
      have hgs : gR.step n = G.full.step^[G.full.sig (G.full.cls n)] n := hR.2 n hn hret
      have hact : gR.Active n := ⟨hn, (hR.1 (G.full.cls n)).mpr hret⟩
      obtain ⟨j', hj'⟩ : ∃ j', j = G.full.sig (G.full.cls n) + j' := ⟨j - G.full.sig (G.full.cls n), by omega⟩
      rw [hj'] at hj
      have hpre' : G.ActPre (G.full.step^[G.full.sig (G.full.cls n)] n) j' :=
        ((G.actPre_add n (G.full.sig (G.full.cls n)) j').mp hj).2
      have hn' : 1 ≤ G.full.step^[G.full.sig (G.full.cls n)] n := G.full.iterate_pos n _ hn
      obtain ⟨l, i, hl, he, hpi, hni⟩ := ih j' (by omega) _ hn' hpre'
      refine ⟨l + 1, i, ?_, ?_, ?_, ?_⟩
      · intro k hk
        rcases k with _ | k
        · simpa using hact
        · rw [Function.iterate_succ_apply, hgs]
          exact hl k (by omega)
      · rw [Function.iterate_succ_apply, hgs, ← he, hj', Nat.add_comm (G.full.sig (G.full.cls n)) j',
          Function.iterate_add_apply]
      · rw [Function.iterate_succ_apply, hgs]
        exact hpi
      · rw [Function.iterate_succ_apply, hgs]
        exact hni
    · refine ⟨0, j, fun k hk => absurd hk (Nat.not_lt_zero _), rfl, hj, ?_⟩
      intro k hk1 hkj
      simp only [Function.iterate_zero, id]
      by_contra hneg
      push Not at hneg
      have hRetk : G.RetAt n k := ⟨hk1, G.actPre_mono hkj.le hj, hneg⟩
      by_cases hret : G.RetCls (G.full.cls n)
      · have hsj : ¬ G.full.sig (G.full.cls n) ≤ j := fun h => hc ⟨hret, h⟩
        obtain ⟨-, hnn, -⟩ := G.retCls_point n hn hret
        have := hnn k hk1 (by omega)
        omega
      · apply hret
        have hu' := G.full.rep_pos (G.full.cls n)
        have hcls : G.full.cls n = G.full.cls (G.full.rep (G.full.cls n)) := (G.full.cls_rep _).symm
        obtain ⟨-, -, h3, -⟩ := PMapH.rep_indep p K G n _ hn hu' hcls
        exact h3.mp ⟨k, hRetk⟩

lemma condB_of_condB_R (hρ : G.AllRhoFin) (gR : FMap (p ^ K)) (hR : G.IsReturnMap gR) :
    gR.CondB → G.CondB := by
  rintro ⟨C, hC⟩
  obtain ⟨Λ, B, hΛ⟩ := G.seg_bound hρ
  refine ⟨Λ * C + B, fun n j hn hj => ?_⟩
  obtain ⟨l, i, hl, he, hpi, hni⟩ := G.decomp hρ gR hR n j hn hj
  obtain ⟨t, ht, -⟩ := G.return_iterate gR hR n l hn hl
  have hm : 1 ≤ gR.step^[l] n := by
    rw [ht]
    exact G.full.iterate_pos n t hn
  have h1 := hΛ _ i hm hpi hni
  have h2 := hC n l hn hl
  rw [he]
  calc G.full.step^[i] (gR.step^[l] n) ≤ Λ * gR.step^[l] n + B := h1
    _ ≤ Λ * (C * n + C) + B := by gcongr
    _ ≤ (Λ * C + B) * n + (Λ * C + B) := by nlinarith [Nat.zero_le (B * n)]

/-- (c$_R$) ⇒ (b): $g_R$ has no neutral cycle (Lemma 2 and uniqueness), so the theorem `condC_to_condA''` gives (b) for $g_R$. -/
lemma condC_R_to_condB (hρ : G.AllRhoFin) (gR : FMap (p ^ K)) (hR : G.IsReturnMap gR) :
    gR.CondC → G.CondB := by
  intro hc
  obtain ⟨gR', hR', -, hnn⟩ := Collatz.Buchi.R3.H1h.lemma2 p K G hρ
  have heq : gR = gR' := G.isReturnMap_eq gR gR' hR hR'
  subst heq
  have hA'' := gR.condC_to_condA'' hnn hc
  have hB := gR.condA_to_condB (gR.condA'_to_condA (gR.condA''_to_condA' hA''))
  exact G.condB_of_condB_R hρ gR hR hB

end PMapH

end Collatz.Buchi.R3.H1h
