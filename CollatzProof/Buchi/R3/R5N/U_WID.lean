/-
Implementation of module `U_WID` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (group (ii)).
Declarations: `widB` (a definition), `pure_width`, `pure_lang_neg`.

Route:

* Key (`UWID.lev_lt_of_same`): on a pure window $[n, n')$ with $z_n \equiv z_{n'}$ and levels on the window at least $\min(\iota_n, \iota_{n'})$, `R5N.r5J`
  (`r5J`) gives $\lambda_{n'} < \lambda_n$, and purity (`lam_pure`) gives $\lambda_{n'}/\lambda_n = p^{\iota_{n'} - \iota_n}$, so $\iota_{n'} < \iota_n$.
  In particular the classes at two times of the bottom level $v$ are distinct (`UWID.cls_ne_of_bottom`).
* `pure_width` is by induction on $w$. For $w = 0$ every time of the window is at the bottom, so the classes are distinct and the number of points is
  $b - a + 1 \le M$. For $w + 1$, by induction on the size $n$ of the collection $S$ of classes at bottom times (`UWID.width_step`): before the first bottom
  time $t$ the levels lie in $[v + 1, v + 1 + w]$, so $t \le a + B + 1$ by the induction hypothesis for $w$; the bottom classes of the rest $[t + 1, b]$
  lie in the collection $S$ with the class of $t$ removed (Key). $b + 2 \le a + (n + 1)(B + 2)$, and with $n = M$, $b - a \le (M + 1)(B(w) + 2) = B(w + 1)$.
* `pure_lang_neg`: $H := (M - 1)e_{\max}$, $L_0 := B(2H) + 1$. If the sum of levels is nonnegative, the levels lie in $[-H, H]$ by `pure_height`, and
  `pure_width` gives $L_0 \le B(2H)$, a contradiction.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_JM
import CollatzProof.Buchi.R3.R5N.U_HGT

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

/-- An upper bound for the length of a pure interval staying in a band of width $w$: $B(0) = m$, $B(w+1) = (m+1)(B(w) + 2)$. -/
def widB (m : ℕ) : ℕ → ℕ
  | 0 => m
  | w + 1 => (m + 1) * (widB m w + 2)

namespace UWID

/-- Key: on a pure window $[n, n')$ with the same class, if the levels on the window are at least the smaller end level, the level strictly decreases (`R5N.r5J` and purity). -/
theorem lev_lt_of_same {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (z : ℕ) (hz : 1 ≤ z) (n n' : ℕ)
    (hnn : n < n') (hpure : ∀ l, n ≤ l → l < n' → IsPure G (G.cls (G.step^[l] z)))
    (hcls : G.cls (G.step^[n'] z) = G.cls (G.step^[n] z))
    (hwin : ∀ l, n ≤ l → l ≤ n' → min (G.lev z n) (G.lev z n') ≤ G.lev z l) :
    G.lev z n' < G.lev z n := by
  have hJ : G.lam z n' < G.lam z n := r5J p K M' G z n n' hO hz hnn hcls hwin
  obtain ⟨t, rfl⟩ : ∃ t, n' = n + t := ⟨n' - n, by omega⟩
  have hp : ∀ l < t, IsPure G (G.cls (G.step^[n + l] z)) :=
    fun l hl => hpure (n + l) (by omega) (by omega)
  have hlam := lam_pure G z n t hp
  rw [G.lam_add, hlam] at hJ
  rw [G.lev_add]
  by_contra hcon
  have h0 : 0 ≤ G.lev (G.step^[n] z) t := by linarith
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast G.prime.one_lt.le
  have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (G.lev (G.step^[n] z) t) := one_le_zpow₀ hp1 h0
  have hpos := G.lam_pos z n
  nlinarith

/-- The classes at two times of the bottom level $v$ are distinct. -/
theorem cls_ne_of_bottom {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (z : ℕ) (hz : 1 ≤ z) (a b : ℕ)
    (hpure : ∀ l, a ≤ l → l < b → IsPure G (G.cls (G.step^[l] z))) (v : ℤ)
    (hge : ∀ l, a ≤ l → l ≤ b → v ≤ G.lev z l) (n n' : ℕ) (han : a ≤ n) (hnn : n < n') (hnb : n' ≤ b)
    (hn : G.lev z n = v) (hn' : G.lev z n' = v) :
    G.cls (G.step^[n'] z) ≠ G.cls (G.step^[n] z) := by
  intro hc
  have := lev_lt_of_same G hO z hz n n' hnn (fun l h1 h2 => hpure l (by omega) (by omega)) hc
    (fun l h1 h2 => by rw [hn, hn', min_self]; exact hge l (by omega) (by omega))
  rw [hn, hn'] at this
  exact lt_irrefl _ this

/-- $w = 0$: on a pure interval of constant level the classes are distinct, so the number of points is at most $M$. -/
theorem width_zero {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (z : ℕ) (hz : 1 ≤ z) (a b : ℕ)
    (hpure : ∀ l, a ≤ l → l < b → IsPure G (G.cls (G.step^[l] z))) (v : ℤ)
    (hlev : ∀ l, a ≤ l → l ≤ b → G.lev z l = v) : b + 1 - a ≤ p ^ K * M' := by
  have hge : ∀ l, a ≤ l → l ≤ b → v ≤ G.lev z l := fun l h1 h2 => (hlev l h1 h2).ge
  have hcard := Finset.card_le_card_of_injOn (s := Finset.Icc a b)
    (t := (Finset.univ : Finset (Fin (p ^ K * M')))) (fun l => G.cls (G.step^[l] z))
    (fun l _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
      intro l1 hl1 l2 hl2 hc
      simp only [Finset.coe_Icc, Set.mem_Icc] at hl1 hl2
      rcases lt_trichotomy l1 l2 with h | h | h
      · exact absurd hc.symm (cls_ne_of_bottom G hO z hz a b hpure v hge l1 l2 hl1.1 h hl2.2
          (hlev l1 hl1.1 hl1.2) (hlev l2 hl2.1 hl2.2))
      · exact h
      · exact absurd hc (cls_ne_of_bottom G hO z hz a b hpure v hge l2 l1 hl2.1 h hl1.2
          (hlev l2 hl2.1 hl2.2) (hlev l1 hl1.1 hl1.2)))
  rw [Nat.card_Icc, Finset.card_fin] at hcard
  exact hcard

/-- The step $w + 1$: if the classes at bottom times lie in $S$ (of size at most $n$), then $b + 2 \le a + (n + 1)(B + 2)$.
`hIH` is the induction hypothesis for $w$ on pure intervals with levels in $[v + 1, v + 1 + w]$. -/
theorem width_step {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (z : ℕ) (hz : 1 ≤ z) (b : ℕ) (v : ℤ)
    (w B : ℕ)
    (hIH : ∀ a' b', a' ≤ b' → (∀ l, a' ≤ l → l < b' → IsPure G (G.cls (G.step^[l] z))) →
      (∀ l, a' ≤ l → l ≤ b' → v + 1 ≤ G.lev z l ∧ G.lev z l ≤ v + 1 + (w : ℤ)) → b' - a' ≤ B)
    (n : ℕ) : ∀ (S : Finset (Fin (p ^ K * M'))) (a : ℕ), S.card ≤ n → a ≤ b →
      (∀ l, a ≤ l → l < b → IsPure G (G.cls (G.step^[l] z))) →
      (∀ l, a ≤ l → l ≤ b → v ≤ G.lev z l ∧ G.lev z l ≤ v + 1 + (w : ℤ)) →
      (∀ l, a ≤ l → l ≤ b → G.lev z l = v → G.cls (G.step^[l] z) ∈ S) →
      b + 2 ≤ a + (n + 1) * (B + 2) := by
  classical
  -- The case with no bottom time
  have hnone : ∀ (a : ℕ) (n : ℕ), a ≤ b →
      (∀ l, a ≤ l → l < b → IsPure G (G.cls (G.step^[l] z))) →
      (∀ l, a ≤ l → l ≤ b → v ≤ G.lev z l ∧ G.lev z l ≤ v + 1 + (w : ℤ)) →
      ¬ (∃ t, a ≤ t ∧ t ≤ b ∧ G.lev z t = v) → b + 2 ≤ a + (n + 1) * (B + 2) := by
    intro a n hab hpure hlev hex
    have hba : b - a ≤ B := hIH a b hab hpure (fun l h1 h2 => by
      have h := hlev l h1 h2
      have hne : G.lev z l ≠ v := fun he => hex ⟨l, h1, h2, he⟩
      constructor
      · rcases lt_or_eq_of_le h.1 with h' | h'
        · linarith [show v + 1 ≤ G.lev z l from h']
        · exact absurd h'.symm hne
      · exact h.2)
    have : B + 2 ≤ (n + 1) * (B + 2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    omega
  induction n with
  | zero =>
    intro S a hS hab hpure hlev hmem
    by_cases hex : ∃ t, a ≤ t ∧ t ≤ b ∧ G.lev z t = v
    · exfalso
      obtain ⟨t, h1, h2, h3⟩ := hex
      have hc := hmem t h1 h2 h3
      have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
      rw [hS0] at hc
      exact Finset.notMem_empty _ hc
    · exact hnone a 0 hab hpure hlev hex
  | succ k ih =>
    intro S a hS hab hpure hlev hmem
    by_cases hex : ∃ t, a ≤ t ∧ t ≤ b ∧ G.lev z t = v
    · -- The first bottom time `t`
      have ht := Nat.find_spec hex
      set t := Nat.find hex with htdef
      obtain ⟨hat, htb, htv⟩ := ht
      have hbefore : ∀ l, l < t → a ≤ l → v + 1 ≤ G.lev z l := by
        intro l hl hal
        have hnot : ¬ (a ≤ l ∧ l ≤ b ∧ G.lev z l = v) := Nat.find_min hex hl
        have h := hlev l hal (by omega)
        have hne : G.lev z l ≠ v := fun he => hnot ⟨hal, by omega, he⟩
        rcases lt_or_eq_of_le h.1 with h' | h'
        · linarith [show v + 1 ≤ G.lev z l from h']
        · exact absurd h'.symm hne
      -- The interval before: $t \le a + B + 1$
      have hpre : t ≤ a + B + 1 := by
        rcases Nat.eq_or_lt_of_le hat with h | h
        · omega
        · have := hIH a (t - 1) (by omega) (fun l h1 h2 => hpure l h1 (by omega))
            (fun l h1 h2 => ⟨hbefore l (by omega) h1, (hlev l h1 (by omega)).2⟩)
          omega
      have hge : ∀ l, a ≤ l → l ≤ b → v ≤ G.lev z l := fun l h1 h2 => (hlev l h1 h2).1
      rcases Nat.eq_or_lt_of_le htb with htb' | htb'
      · -- `t = b`
        have : B + 3 ≤ (k + 1 + 1) * (B + 2) := by nlinarith
        omega
      · -- The interval after, $[t + 1, b]$
        have hcS : G.cls (G.step^[t] z) ∈ S := hmem t hat htb htv
        have hcard : (S.erase (G.cls (G.step^[t] z))).card ≤ k := by
          rw [Finset.card_erase_of_mem hcS]; omega
        have := ih (S.erase (G.cls (G.step^[t] z))) (t + 1) hcard (by omega)
          (fun l h1 h2 => hpure l (by omega) h2) (fun l h1 h2 => hlev l (by omega) h2)
          (fun l h1 h2 h3 => Finset.mem_erase.2
            ⟨cls_ne_of_bottom G hO z hz a b hpure v hge t l hat (by omega) h2 htv h3,
              hmem l (by omega) h2 h3⟩)
        have e : (k + 1 + 1) * (B + 2) = (k + 1) * (B + 2) + (B + 2) := by ring
        omega
    · exact hnone a (k + 1) hab hpure hlev hex

end UWID

/-- In $\mathcal O$, the length of a pure interval whose levels stay in $[v, v + w]$ is at most $B(w)$
(by induction: two times with the same class at the same lowest level contradict `R5N.r5J` and purity). -/
theorem pure_width {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (z : ℕ) (hz : 1 ≤ z) (a b : ℕ) (hab : a ≤ b)
    (hpure : ∀ l, a ≤ l → l < b → IsPure G (G.cls (G.step^[l] z))) (v : ℤ) (w : ℕ)
    (hlev : ∀ l, a ≤ l → l ≤ b → v ≤ G.lev z l ∧ G.lev z l ≤ v + w) : b - a ≤ widB (p ^ K * M') w := by
  induction w generalizing a b v with
  | zero =>
    have h := UWID.width_zero G hO z hz a b hpure v (fun l h1 h2 => by
      have := hlev l h1 h2; push_cast at this; linarith [this.1, this.2])
    show b - a ≤ p ^ K * M'
    omega
  | succ w ih =>
    have hIH : ∀ a' b', a' ≤ b' → (∀ l, a' ≤ l → l < b' → IsPure G (G.cls (G.step^[l] z))) →
        (∀ l, a' ≤ l → l ≤ b' → v + 1 ≤ G.lev z l ∧ G.lev z l ≤ v + 1 + (w : ℤ)) →
        b' - a' ≤ widB (p ^ K * M') w :=
      fun a' b' h1 h2 h3 => ih a' b' h1 h2 (v + 1) h3
    have h := UWID.width_step G hO z hz b v w (widB (p ^ K * M') w) hIH (p ^ K * M')
      Finset.univ a (by rw [Finset.card_fin]) hab hpure
      (fun l h1 h2 => by
        have := hlev l h1 h2; push_cast at this
        exact ⟨this.1, by linarith [this.2]⟩)
      (fun l _ _ _ => Finset.mem_univ _)
    show b - a ≤ (p ^ K * M' + 1) * (widB (p ^ K * M') w + 2)
    omega

/-- In $\mathcal O$, for some length $L_0 \ge 1$ every pure word of the language has negative level. -/
theorem pure_lang_neg {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) :
    ∃ L0, 1 ≤ L0 ∧ ∀ W ∈ LangLen G L0, (∀ s ∈ W, IsPure G s) → (W.map G.iota).sum < 0 := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ, (p ^ K * M' - 1) * emaxN G = H := ⟨_, rfl⟩
  refine ⟨widB (p ^ K * M') (2 * H) + 1, by omega, ?_⟩
  rintro W ⟨hlen, u, hu, hW⟩ hpureW
  rw [hlen] at hW
  subst hW
  set L := widB (p ^ K * M') (2 * H) + 1 with hL
  -- The sum of levels is `lev`
  have hsum : ((pathWord G u L).map G.iota).sum = G.lev u L := by
    simp only [pathWord, List.map_ofFn, List.sum_ofFn, Function.comp_def, R5E.orb, P2Map.lev]
    exact Fin.sum_univ_eq_sum_range (fun l => G.iota (G.cls (G.step^[l] u))) L
  -- Purity
  have hpure : ∀ l < L, IsPure G (G.cls (G.step^[l] u)) := by
    intro l hl
    have hl' : l < (pathWord G u L).length := by rw [hlen]; exact hl
    have hm := hpureW _ (List.getElem_mem hl')
    have he : (pathWord G u L)[l] = G.cls (G.step^[l] u) := by
      simp only [pathWord, List.getElem_ofFn, R5E.orb]
    rwa [he] at hm
  rw [hsum]
  by_contra hneg
  have hnn : 0 ≤ G.lev u L := by linarith
  have h00 : G.lev u 0 = 0 := by simp [P2Map.lev]
  -- The lower end: $-H$
  obtain ⟨l0, hl0L, hmin0, hup0⟩ := pure_height G hO u hu L hpure L le_rfl
  rw [hH] at hup0
  -- The upper end: $H$
  have hupper : ∀ N, N ≤ L → G.lev u N ≤ (H : ℤ) := by
    intro N hN
    obtain ⟨l1, hl1N, hmin1, hup1⟩ := pure_height G hO u hu L hpure N hN
    rw [hH] at hup1
    have := hmin1 0 (Nat.zero_le _)
    rw [h00] at this
    linarith
  have hw := pure_width G hO u hu 0 L (Nat.zero_le _) (fun l _ hl => hpure l hl) (-(H : ℤ)) (2 * H)
    (fun l _ hl => by
      have h1 := hmin0 l hl
      have h2 := hupper l hl
      push_cast
      constructor <;> linarith)
  omega

end Collatz.Buchi.R3.R5N
