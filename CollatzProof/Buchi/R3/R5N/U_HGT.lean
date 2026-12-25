/-
Implementation of module `U_HGT` for `R5N.r5N_*`, `R5N.r5O`, `R5N.r5Lp`, `R5N.r5Lpp_*`, `R5N.r5L_*` (combinatorial and measure forms).
The source in the written proof is Steps 1–3 of part 1 of Proposition `R5N.r5L_*`
and Lemma `R5N.r5J`.

* `lam_pure`: on a window passing through pure classes only ($A'_s = d'_s = 1$), the slope is $p^{\iota}$ ($\prod A' = \prod d' = 1$ by `lam_decomp` of `R5A`).
* `pure_lastMin_absent` (Step 1): if the class of the last time $m$ at which the level attains its minimum on the window
  $[a, b]$ appeared at a time $n'$ in $(m, b]$, Lemma `R5N.r5J` (`r5J`) would give $\lambda_{n'} < \lambda_m$, while purity
  gives $\lambda_{n'}/\lambda_m = p^{\iota_{n'} - \iota_m} \ge 1$, a contradiction. (Only `hmin` is used; `hlast` is not.)
* `pure_height` (Steps 2 and 3): the chain of minima from the right, written by induction on the number of classes in the rest of the
  chain (the auxiliary `UHGT.height_chain`). If time $m$ is the last time attaining the minimum on $[m, N]$, then $\iota_N - \iota_m \le (c(m) - 1)e_{\max}$
  ($c(m)$ is the number of classes at times $[m, N]$). At the next time $m'$ of the chain (the last time attaining the minimum on $[m + 1, N]$),
  $\iota_{m'} \le \iota_{m+1} \le \iota_m + e_{\max}$, and by Step 1 the class $s_m$ does not appear in $[m', N]$, so $c(m') + 1 \le c(m)$. Finally $c \le M$.
-/
import CollatzProof.Buchi.R3.R5N.Statements
import CollatzProof.Buchi.R3.R5A.Main
import CollatzProof.Buchi.R3.R5N.U_LANG
import CollatzProof.Buchi.R3.R5N.U_JM

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5N

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.R5A MeasureTheory Filter Topology

/-- $\max_s\max(\iota(s), 0)$. -/
noncomputable def emaxN {p K M' : ℕ} (G : P2Map p K M') : ℕ := Finset.univ.sup fun s => (G.iota s).toNat

/-- On pure classes the slope is $p^{\iota}$. -/
theorem lam_pure {p K M' : ℕ} (G : P2Map p K M') (z n t : ℕ)
    (hpure : ∀ l < t, IsPure G (G.cls (G.step^[n + l] z))) :
    G.lam (G.step^[n] z) t = (p : ℚ) ^ (G.lev (G.step^[n] z) t) := by
  rw [G.lam_decomp]
  have hA : G.apProd (G.step^[n] z) t = 1 := by
    unfold P2Map.apProd
    refine Finset.prod_eq_one fun m hm => ?_
    have h := (hpure m (Finset.mem_range.1 hm)).1
    rw [← Function.iterate_add_apply, add_comm]
    exact h
  have hD : G.dqProd (G.step^[n] z) t = 1 := by
    unfold P2Map.dqProd
    refine Finset.prod_eq_one fun m hm => ?_
    have h := (hpure m (Finset.mem_range.1 hm)).2
    rw [← Function.iterate_add_apply, add_comm]
    exact h
  rw [hA, hD]
  simp

/-- Step 1: the class of the last time $m$ at which the level attains its minimum on a pure window $[a, b]$ does not appear in $(m, b]$ ($\mathcal O$, `R5N.r5J`). -/
theorem pure_lastMin_absent {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (z : ℕ) (hz : 1 ≤ z) (a b m : ℕ)
    (ham : a ≤ m) (hmb : m ≤ b) (hpure : ∀ l, a ≤ l → l < b → IsPure G (G.cls (G.step^[l] z)))
    (hmin : ∀ l, a ≤ l → l ≤ b → G.lev z m ≤ G.lev z l) (hlast : ∀ l, m < l → l ≤ b → G.lev z m < G.lev z l)
    (n' : ℕ) (hmn : m < n') (hnb : n' ≤ b) : G.cls (G.step^[n'] z) ≠ G.cls (G.step^[m] z) := by
  intro hc
  have hJ : G.lam z n' < G.lam z m :=
    r5J p K M' G z m n' hO hz hmn hc
      (fun l hl1 hl2 => le_trans (min_le_left _ _) (hmin l (le_trans ham hl1) (le_trans hl2 hnb)))
  have hadd := G.lam_add z m (n' - m)
  rw [Nat.add_sub_cancel' hmn.le] at hadd
  have hpure' : ∀ l < n' - m, IsPure G (G.cls (G.step^[m + l] z)) :=
    fun l hl => hpure (m + l) (by omega) (by omega)
  rw [lam_pure G z m (n' - m) hpure'] at hadd
  have hlev := G.lev_add z m (n' - m)
  rw [Nat.add_sub_cancel' hmn.le] at hlev
  have hnn : 0 ≤ G.lev (G.step^[m] z) (n' - m) := by
    have := hmin n' (by omega) hnb
    linarith
  have hp1 : (1 : ℚ) ≤ (p : ℚ) ^ (G.lev (G.step^[m] z) (n' - m)) :=
    one_le_zpow₀ (by exact_mod_cast G.prime.one_lt.le) hnn
  have hpos := G.lam_pos z m
  have hle : G.lam z m ≤ G.lam z m * (p : ℚ) ^ (G.lev (G.step^[m] z) (n' - m)) :=
    le_mul_of_one_le_right hpos.le hp1
  rw [← hadd] at hle
  linarith

namespace UHGT

/-- There is a last time at which the level attains its minimum on the window $[a, b]$ ($a \le b$). -/
lemma exists_lastMin {p K M' : ℕ} (G : P2Map p K M') (z a b : ℕ) (hab : a ≤ b) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ (∀ l, a ≤ l → l ≤ b → G.lev z m ≤ G.lev z l) ∧
      (∀ l, m < l → l ≤ b → G.lev z m < G.lev z l) := by
  obtain ⟨l0, hl0, hmin0⟩ :=
    (Finset.Icc a b).exists_min_image (fun l => G.lev z l) ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩
  set T := (Finset.Icc a b).filter (fun l => G.lev z l ≤ G.lev z l0) with hT
  have hTne : T.Nonempty := ⟨l0, Finset.mem_filter.2 ⟨hl0, le_rfl⟩⟩
  have hmT := T.max'_mem hTne
  obtain ⟨hmI, hml0⟩ := Finset.mem_filter.1 hmT
  obtain ⟨ham, hmb⟩ := Finset.mem_Icc.1 hmI
  refine ⟨T.max' hTne, ham, hmb, fun l hl1 hl2 => le_trans hml0 (hmin0 l (Finset.mem_Icc.2 ⟨hl1, hl2⟩)), ?_⟩
  intro l hl1 hl2
  by_contra hcon'
  have hcon : G.lev z l ≤ G.lev z (T.max' hTne) := not_lt.1 hcon'
  have hlT : l ∈ T := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hl2⟩, le_trans hcon hml0⟩
  have := T.le_max' l hlT
  omega

/-- $\iota(s) \le e_{\max}$. -/
lemma iota_le_emaxN {p K M' : ℕ} (G : P2Map p K M') (s : Fin (p ^ K * M')) : G.iota s ≤ (emaxN G : ℤ) := by
  have h1 : (G.iota s).toNat ≤ emaxN G :=
    Finset.le_sup (f := fun s => (G.iota s).toNat) (Finset.mem_univ s)
  have h2 : G.iota s ≤ ((G.iota s).toNat : ℤ) := Int.self_le_toNat _
  have h3 : (((G.iota s).toNat : ℕ) : ℤ) ≤ (emaxN G : ℤ) := by exact_mod_cast h1
  linarith

/-- The set of classes at times $[m, N]$. -/
noncomputable def clsSet {p K M' : ℕ} (G : P2Map p K M') (z m N : ℕ) : Finset (Fin (p ^ K * M')) :=
  (Finset.Icc m N).image fun l => G.cls (G.step^[l] z)

/-- The induction of Steps 2 and 3: if $m$ is the last time attaining the minimum on $[m, N]$, then $\iota_N \le \iota_m + (c(m) - 1)e_{\max}$
($c(m)$ is the number of classes at times $[m, N]$). The induction is on $N - m$. -/
lemma height_chain {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (z : ℕ) (hz : 1 ≤ z) (N : ℕ)
    (hpure : ∀ l < N, IsPure G (G.cls (G.step^[l] z))) :
    ∀ d m, N - m = d → m ≤ N → (∀ l, m < l → l ≤ N → G.lev z m < G.lev z l) →
      G.lev z N ≤ G.lev z m + (((clsSet G z m N).card : ℤ) - 1) * (emaxN G : ℤ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hd hmN hlast
    have he : (0 : ℤ) ≤ (emaxN G : ℤ) := by positivity
    rcases Nat.lt_or_ge m N with hlt | hge
    · obtain ⟨m', h1, h2, hmin', hlast'⟩ := exists_lastMin G z (m + 1) N hlt
      have ih' := ih (N - m') (by omega) m' rfl h2 hlast'
      have hstep : G.lev z (m + 1) ≤ G.lev z m + (emaxN G : ℤ) := by
        have : G.lev z (m + 1) = G.lev z m + G.iota (G.cls (G.step^[m] z)) := by
          simp [P2Map.lev, Finset.sum_range_succ]
        rw [this]
        linarith [iota_le_emaxN G (G.cls (G.step^[m] z))]
      have hm'le : G.lev z m' ≤ G.lev z (m + 1) := hmin' (m + 1) le_rfl hlt
      have hnot : G.cls (G.step^[m] z) ∉ clsSet G z m' N := by
        intro hmem
        unfold clsSet at hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨n', hn', hcls⟩ := hmem
        rw [Finset.mem_Icc] at hn'
        exact pure_lastMin_absent G hO z hz m N m le_rfl hmN (fun l _ hl => hpure l hl)
          (fun l hl1 hl2 => by
            rcases Nat.eq_or_lt_of_le hl1 with h | h
            · rw [h]
            · exact (hlast l h hl2).le)
          hlast n' (by omega) hn'.2 hcls
      have hsub : insert (G.cls (G.step^[m] z)) (clsSet G z m' N) ⊆ clsSet G z m N := by
        intro x hx
        rw [Finset.mem_insert] at hx
        unfold clsSet
        rw [Finset.mem_image]
        rcases hx with hx | hx
        · exact ⟨m, Finset.mem_Icc.2 ⟨le_rfl, hmN⟩, hx.symm⟩
        · unfold clsSet at hx
          rw [Finset.mem_image] at hx
          obtain ⟨l, hl, hlx⟩ := hx
          rw [Finset.mem_Icc] at hl
          exact ⟨l, Finset.mem_Icc.2 ⟨by omega, hl.2⟩, hlx⟩
      have hcard : (clsSet G z m' N).card + 1 ≤ (clsSet G z m N).card := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hnot] at this
      have hcardZ : ((clsSet G z m' N).card : ℤ) ≤ ((clsSet G z m N).card : ℤ) - 1 := by
        have : ((clsSet G z m' N).card : ℤ) + 1 ≤ ((clsSet G z m N).card : ℤ) := by exact_mod_cast hcard
        linarith
      have hmul : ((clsSet G z m' N).card : ℤ) * (emaxN G : ℤ) ≤
          (((clsSet G z m N).card : ℤ) - 1) * (emaxN G : ℤ) :=
        mul_le_mul_of_nonneg_right hcardZ he
      nlinarith
    · have hmeq : m = N := le_antisymm hmN hge
      have hpos : 0 < (clsSet G z m N).card := by
        refine Finset.card_pos.2 ⟨G.cls (G.step^[m] z), ?_⟩
        unfold clsSet
        exact Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨le_rfl, hmN⟩)
      have h1 : (1 : ℤ) ≤ ((clsSet G z m N).card : ℤ) := by exact_mod_cast hpos
      have h2 : (0 : ℤ) ≤ (((clsSet G z m N).card : ℤ) - 1) * (emaxN G : ℤ) :=
        mul_nonneg (by linarith) he
      rw [hmeq] at h2 ⊢
      linarith

end UHGT

/-- Steps 2 and 3: in $\mathcal O$, the height at each time of a pure word is at most $(M - 1)\,e_{\max}$. -/
theorem pure_height {p K M' : ℕ} (G : P2Map p K M') (hO : G.InO) (z : ℕ) (hz : 1 ≤ z) (L : ℕ)
    (hpure : ∀ l < L, IsPure G (G.cls (G.step^[l] z))) (N : ℕ) (hN : N ≤ L) :
    ∃ l ≤ N, (∀ l' ≤ N, G.lev z l ≤ G.lev z l') ∧
      G.lev z N ≤ G.lev z l + (((p ^ K * M' - 1) * emaxN G : ℕ) : ℤ) := by
  obtain ⟨m, -, hmN, hmin, hlast⟩ := UHGT.exists_lastMin G z 0 N (Nat.zero_le N)
  refine ⟨m, hmN, fun l' hl' => hmin l' (Nat.zero_le _) hl', ?_⟩
  have hpN : ∀ l < N, IsPure G (G.cls (G.step^[l] z)) := fun l hl => hpure l (lt_of_lt_of_le hl hN)
  have h := UHGT.height_chain G hO z hz N hpN (N - m) m rfl hmN hlast
  have hM : 1 ≤ p ^ K * M' := UU0.M_pos_of G
  have hcard : (UHGT.clsSet G z m N).card ≤ p ^ K * M' := by
    have := Finset.card_le_univ (UHGT.clsSet G z m N)
    rwa [Fintype.card_fin] at this
  have hcardZ : ((UHGT.clsSet G z m N).card : ℤ) - 1 ≤ ((p ^ K * M' : ℕ) : ℤ) - 1 := by
    have : ((UHGT.clsSet G z m N).card : ℤ) ≤ ((p ^ K * M' : ℕ) : ℤ) := by exact_mod_cast hcard
    linarith
  have he : (0 : ℤ) ≤ (emaxN G : ℤ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcardZ he
  rw [Nat.cast_mul, Nat.cast_sub hM, Nat.cast_one]
  linarith

end Collatz.Buchi.R3.R5N
