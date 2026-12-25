import CollatzProof.Buchi.R3.H1.U_U9

/-!
# `R3/H1`, module `U_U11`

The examples of `e1_stmt`, `e2_stmt`, `t2_stmt` and the supplement `t2_noAffineMod2_stmt`. Main theorems `e1`, `e2`, `pow2_rel`, `t2`,
`t2_norank_false`, `t2_noAffineMod2`.

Outline:
* `e1`: odd numbers are fixed points, even numbers are halved. $\psi^i(n) \le n$. A nonnegative loop of length 1 at the class 1 (level 0).
* `e2`: $B(m) = 2m$ ($m \equiv 1 \bmod 4$), $m + 1$ ($m \equiv 3$), $m$ (even) does not increase along orbits, and
  $m \le B(m) \le 2m$. Hence $\psi^i(n) \le 2n$. A loop $1 \to 2 \to 1$ of length 2 at the class 1 (levels 1, 0).
* `t2`: $\sigma(0) = 1$, $\sigma(1) = 3$ ($1 \to 4 \to 2 \to 1$, levels $1, 0, -1$), the branches of the return map are $(1,0,2)$ and $(1,1,2)$;
  with the coefficients $(4, 12, 7, 12)$ modulo 4, $\Gamma_4$ is contracting (`fineContracting_of_coeff`) and there is a proportional rank
  modulo 4 (exceptions $\{1\}$). There is no linear rank modulo 2: adding the two inequalities for an odd $n$ and $2n$ gives $2a_0 < 0$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU11

/-! ## General auxiliary lemmas -/

lemma lev_succ {p K : ℕ} (G : PMap p K) (u i : ℕ) :
    G.lev u (i + 1) = G.lev u i + G.iota (G.cls (G.step^[i] u)) := by
  simp only [PMap.lev, Finset.sum_range_succ]

/-- Reading the first return time directly. -/
lemma sig_eq {p K : ℕ} (G : PMap p K) (c : Fin (p ^ K)) (s0 : ℕ) (h1 : 1 ≤ s0)
    (hneg : G.lev (G.rep c) s0 < 0) (hmin : ∀ s, 1 ≤ s → s < s0 → 0 ≤ G.lev (G.rep c) s) :
    G.sig c = s0 := by
  classical
  have h : G.HasReturn (G.rep c) := ⟨s0, h1, hneg⟩
  unfold PMap.sig
  rw [dif_pos h]
  apply le_antisymm (Nat.find_min' h ⟨h1, hneg⟩)
  by_contra hlt
  push Not at hlt
  obtain ⟨hs1, hs2⟩ := Nat.find_spec h
  have := hmin _ hs1 hlt
  omega

lemma not_mem_of_gt (F : Finset ℕ) (n : ℕ) (h : F.sup id < n) : n ∉ F := by
  intro hn
  have := Finset.le_sup (f := id) hn
  simp only [id] at this
  omega

/-! ## The example `e1` -/

/-- The map of the example `e1`. -/
def e1G : PMap 2 1 where
  br := e1Br
  prime := Nat.prime_two
  one_le_K := le_rfl
  G1 s := by fin_cases s <;> simp [e1Br]
  F2 s := by fin_cases s <;> simp [e1Br]
  F3 s := by fin_cases s <;> simp [e1Br]
  F4 s x hx hxs := by
    fin_cases s <;> simp [e1Br] at hxs ⊢ <;> omega

lemma e1_step (x : ℕ) : e1G.step x = if x % 2 = 0 then x / 2 else x := by
  unfold PMap.step brApp
  simp only [e1G, e1Br, PMap.cls, PMap.clsJ, pow_one, Nat.mod_mod]
  split_ifs <;> simp <;> omega

lemma e1_pow2 : IsPow2Mult e1G := by
  intro s
  fin_cases s
  · exact ⟨fun _ => rfl, fun h => by simp at h⟩
  · exact ⟨fun h => by simp at h, fun _ => ⟨rfl, 0, rfl⟩⟩

lemma e1_step_le (n : ℕ) : e1G.step n ≤ n := by
  rw [e1_step]; split_ifs <;> omega

lemma e1_iter_le (n i : ℕ) : e1G.step^[i] n ≤ n := by
  induction i generalizing n with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact le_trans (ih _) (e1_step_le n)

lemma e1_loop : e1G.NonnegLoop ⟨1, by norm_num⟩ 1 := by
  have hrep : e1G.rep ⟨1, by norm_num⟩ = 1 := by simp [PMap.rep]
  refine ⟨le_rfl, fun l hl1 hl2 => ?_, ?_⟩
  · obtain rfl : l = 1 := by omega
    rw [hrep, e1G.lev_one]
    simp [PMap.iota, PMap.cls, PMap.clsJ, e1G, e1Br]
  · rw [hrep]
    apply Fin.ext
    simp [e1_step, PMap.cls, PMap.clsJ]

lemma e1_not_reach : ¬ ReachFinite e1G := by
  rintro ⟨F, hF⟩
  set n := 2 * F.sup id + 1
  obtain ⟨i, hi⟩ := hF n (by omega)
  have hfix : e1G.step n = n := by rw [e1_step]; rw [if_neg (by omega)]
  rw [Function.iterate_fixed hfix] at hi
  exact not_mem_of_gt F n (by omega) hi

/-! ## The example `e2` -/

/-- The map of the example `e2`. -/
def e2G : PMap 2 2 where
  br := e2Br
  prime := Nat.prime_two
  one_le_K := by norm_num
  G1 s := by fin_cases s <;> simp [e2Br]
  F2 s := by fin_cases s <;> simp [e2Br]
  F3 s := by fin_cases s <;> simp [e2Br]
  F4 s x hx hxs := by
    fin_cases s <;> simp [e2Br] at hxs ⊢ <;> omega

lemma e2_step (x : ℕ) :
    e2G.step x = if x % 2 = 0 then x / 2 else if x % 4 = 1 then 2 * x else x + 1 := by
  unfold PMap.step brApp
  have h1 : x % 2 ^ 2 % 2 = x % 2 := by omega
  have h2 : x % 2 ^ 2 = x % 4 := by norm_num
  simp only [e2G, e2Br, PMap.cls, PMap.clsJ, h1, h2]
  split_ifs <;> simp <;> omega

lemma e2_pow2 : IsPow2Mult e2G := by
  intro s
  fin_cases s
  · exact ⟨fun _ => rfl, fun h => by simp at h⟩
  · exact ⟨fun h => by simp at h, fun _ => ⟨rfl, 1, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun h => by simp at h⟩
  · exact ⟨fun h => by simp at h, fun _ => ⟨rfl, 0, rfl⟩⟩

/-- A quantity that does not increase along orbits. -/
def e2B (m : ℕ) : ℕ := if m % 4 = 1 then 2 * m else if m % 4 = 3 then m + 1 else m

lemma e2B_step (m : ℕ) (hm : 1 ≤ m) : e2B (e2G.step m) ≤ e2B m := by
  rw [e2_step]
  unfold e2B
  split_ifs <;> omega

lemma e2B_iter (n : ℕ) (hn : 1 ≤ n) (i : ℕ) : e2B (e2G.step^[i] n) ≤ e2B n := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (e2B_step _ (e2G.iterate_pos n i hn)) ih

lemma e2_iter_le (n i : ℕ) (hn : 1 ≤ n) : e2G.step^[i] n ≤ 2 * n := by
  have h1 := e2B_iter n hn i
  have h2 : e2G.step^[i] n ≤ e2B (e2G.step^[i] n) := by unfold e2B; split_ifs <;> omega
  have h3 : e2B n ≤ 2 * n := by unfold e2B; split_ifs <;> omega
  omega

lemma e2_loop : e2G.NonnegLoop ⟨1, by norm_num⟩ 2 := by
  have hrep : e2G.rep ⟨1, by norm_num⟩ = 1 := by simp [PMap.rep]
  have hs1 : e2G.step 1 = 2 := by rw [e2_step]; norm_num
  have hs2 : e2G.step 2 = 1 := by rw [e2_step]; norm_num
  have hl1 : e2G.lev 1 1 = 1 := by
    rw [e2G.lev_one]
    simp [PMap.iota, PMap.cls, PMap.clsJ, e2G, e2Br]
  have hl2 : e2G.lev 1 2 = 0 := by
    rw [lev_succ, hl1]
    simp only [Function.iterate_one, hs1]
    simp [PMap.iota, PMap.cls, PMap.clsJ, e2G, e2Br]
  refine ⟨by norm_num, fun l hl1' hl2' => ?_, ?_⟩
  · rw [hrep]
    interval_cases l
    · rw [hl1]; norm_num
    · rw [hl2]
  · rw [hrep]
    apply Fin.ext
    simp [hs1, hs2, PMap.cls, PMap.clsJ]

/-! ## The example `t2` (general $G$ with branches `t2Br`) -/

section T2

variable (G : PMap 2 1) (hG : ∀ s, G.br s = t2Br s)
include hG

lemma t2_step (x : ℕ) : G.step x = if x % 2 = 0 then x / 2 else 2 * x + 2 := by
  unfold PMap.step brApp
  rw [hG]
  simp only [t2Br, PMap.cls, PMap.clsJ, pow_one, Nat.mod_mod]
  split_ifs <;> simp <;> omega

lemma t2_brA (x : ℕ) : (G.br (G.cls x)).A = if x % 2 = 0 then 1 else 2 := by
  rw [hG]
  simp only [t2Br, PMap.cls, PMap.clsJ, pow_one, Nat.mod_mod]
  split_ifs <;> rfl

lemma t2_brd (x : ℕ) : (G.br (G.cls x)).d = if x % 2 = 0 then 2 else 1 := by
  rw [hG]
  simp only [t2Br, PMap.cls, PMap.clsJ, pow_one, Nat.mod_mod]
  split_ifs <;> rfl

lemma t2_iota (x : ℕ) : G.iota (G.cls x) = if x % 2 = 0 then -1 else 1 := by
  unfold PMap.iota
  rw [hG]
  simp only [t2Br, PMap.cls, PMap.clsJ, pow_one, Nat.mod_mod]
  split_ifs <;> simp

lemma t2_pow2 : IsPow2Mult G := by
  intro s
  rw [hG]
  fin_cases s
  · exact ⟨fun _ => rfl, fun h => by simp at h⟩
  · exact ⟨fun h => by simp at h, fun _ => ⟨rfl, 1, rfl⟩⟩

lemma t2_sig0 : G.sig ⟨0, by norm_num⟩ = 1 := by
  have hrep : G.rep ⟨0, by norm_num⟩ = 2 := by simp [PMap.rep]
  refine sig_eq G _ 1 le_rfl ?_ (fun s h1 h2 => by omega)
  rw [hrep, G.lev_one, t2_iota G hG]
  norm_num

lemma t2_lev1 : G.lev 1 1 = 1 ∧ G.lev 1 2 = 0 ∧ G.lev 1 3 = -1 := by
  have hs1 : G.step 1 = 4 := by rw [t2_step G hG]; norm_num
  have hs4 : G.step 4 = 2 := by rw [t2_step G hG]; norm_num
  have hl1 : G.lev 1 1 = 1 := by rw [G.lev_one, t2_iota G hG]; norm_num
  have hl2 : G.lev 1 2 = 0 := by
    rw [lev_succ, hl1, Function.iterate_one, hs1, t2_iota G hG]; norm_num
  have hl3 : G.lev 1 3 = -1 := by
    rw [lev_succ, hl2]
    have : G.step^[2] 1 = 2 := by
      show G.step (G.step 1) = 2
      rw [hs1, hs4]
    rw [this, t2_iota G hG]; norm_num
  exact ⟨hl1, hl2, hl3⟩

lemma t2_sig1 : G.sig ⟨1, by norm_num⟩ = 3 := by
  have hrep : G.rep ⟨1, by norm_num⟩ = 1 := by simp [PMap.rep]
  obtain ⟨hl1, hl2, hl3⟩ := t2_lev1 G hG
  refine sig_eq G _ 3 (by norm_num) (by rw [hrep, hl3]; norm_num) (fun s h1 h2 => ?_)
  rw [hrep]
  interval_cases s
  · rw [hl1]; norm_num
  · rw [hl2]

omit hG in
lemma t2_cls (x : ℕ) : G.cls x = if x % 2 = 0 then ⟨0, by norm_num⟩ else ⟨1, by norm_num⟩ := by
  apply Fin.ext
  simp only [PMap.cls, PMap.clsJ, pow_one]
  split_ifs <;> simp <;> omega

lemma t2_all : G.AllSigmaFin := by
  intro c
  fin_cases c
  · refine ⟨1, le_rfl, ?_⟩
    have hrep : G.rep ⟨0, by norm_num⟩ = 2 := by simp [PMap.rep]
    simp only [Fin.zero_eta, Fin.isValue] at hrep ⊢
    rw [hrep, G.lev_one, t2_iota G hG]
    norm_num
  · refine ⟨3, by norm_num, ?_⟩
    have hrep : G.rep ⟨1, by norm_num⟩ = 1 := by simp [PMap.rep]
    simp only [Fin.mk_one, Fin.isValue] at hrep ⊢
    rw [hrep, (t2_lev1 G hG).2.2]
    norm_num

lemma t2_retMap (u : ℕ) : G.retMap u = if u % 2 = 0 then u / 2 else (u + 1) / 2 := by
  unfold PMap.retMap
  rw [t2_cls G]
  split_ifs with hu
  · rw [t2_sig0 G hG, Function.iterate_one, t2_step G hG, if_pos hu]
  · rw [t2_sig1 G hG]
    show G.step (G.step (G.step u)) = (u + 1) / 2
    have e1 : G.step u = 2 * u + 2 := by rw [t2_step G hG, if_neg hu]
    have e2 : G.step (2 * u + 2) = u + 1 := by rw [t2_step G hG, if_pos (by omega)]; omega
    have e3 : G.step (u + 1) = (u + 1) / 2 := by rw [t2_step G hG, if_pos (by omega)]
    rw [e1, e2, e3]

/-- The coefficients $(4, 12, 7, 12)$ modulo 4. -/
def ta : Fin (2 ^ 2) → ℕ := fun s => if (s : ℕ) = 0 then 4 else if (s : ℕ) = 2 then 7 else 12

omit hG in
lemma ta_val (n : ℕ) : ta (G.clsJ 2 n) = if n % 4 = 0 then 4 else if n % 4 = 2 then 7 else 12 := by
  unfold ta PMap.clsJ
  simp only [show (2 : ℕ) ^ 2 = 4 by norm_num]

lemma t2_fine : G.FineContracting 2 := by
  refine G.fineContracting_of_coeff 2 (by norm_num) ta (fun s => by unfold ta; split_ifs <;> omega) ?_
  intro x _
  rw [ta_val, ta_val, t2_brA G hG, t2_brd G hG]
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have hs : G.step x = x / 2 := by rw [t2_step G hG, if_pos h]
    rw [hs, if_pos h, if_pos h]
    split_ifs <;> omega
  · have hs : G.step x = 2 * x + 2 := by rw [t2_step G hG, if_neg (by omega)]
    have hne : ¬ (x % 2 = 0) := by omega
    rw [hs]
    simp only [hne, if_false]
    split_ifs <;> omega

lemma t2_condA''At2 : G.CondA''At 2 := by
  refine G.condA''At_of_prop 2 ta ?_ ⟨{1}, ?_⟩
  · intro v
    refine (Set.finite_Iic v).subset (fun n hn => ?_)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
    simp only [Set.mem_Iic]
    have : 1 ≤ ta (G.clsJ 2 n) := by unfold ta; split_ifs <;> omega
    rw [← hn]
    exact Nat.le_mul_of_pos_left n this
  · intro n hn hnF
    have hn1 : n ≠ 1 := fun h => hnF (by simp [h])
    rw [ta_val, ta_val]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have hs : G.step n = n / 2 := by rw [t2_step G hG, if_pos h]
      rw [hs]
      split_ifs <;> omega
    · have hs : G.step n = 2 * n + 2 := by rw [t2_step G hG, if_neg (by omega)]
      rw [hs]
      split_ifs <;> omega

lemma t2_condA' : G.CondA' := G.condA''At_to_condA' 2 (t2_condA''At2 G hG)

lemma t2_not_condA''At1 : ¬ G.CondA''At 1 := by
  rintro ⟨a, c, -, F, hF⟩
  set n := 2 * F.sup id + 1 with hn
  have hn1 := hF n (by omega) (not_mem_of_gt F n (by omega))
  have hn2 := hF (2 * n) (by omega) (not_mem_of_gt F (2 * n) (by omega))
  have hs1 : G.step n = 2 * n + 2 := by rw [t2_step G hG, if_neg (by omega)]
  have hs2 : G.step (2 * n) = n := by rw [t2_step G hG, if_pos (by omega)]; omega
  have hc : G.clsJ 1 (2 * n + 2) = G.clsJ 1 (2 * n) := by
    apply Fin.ext; simp only [PMap.clsJ, pow_one]; omega
  simp only [PMap.classAffJ] at hn1 hn2
  rw [hs1, hc] at hn1
  rw [hs2] at hn2
  have hcn : G.cls n = G.clsJ 1 n := rfl
  set X := a (G.clsJ 1 (2 * n))
  set Y := a (G.clsJ 1 n)
  set C0 := c (G.clsJ 1 (2 * n))
  set C1 := c (G.clsJ 1 n)
  nlinarith

end T2

/-- The map of the example `t2` (concrete). -/
def t2G : PMap 2 1 where
  br := t2Br
  prime := Nat.prime_two
  one_le_K := le_rfl
  G1 s := by fin_cases s <;> simp [t2Br]
  F2 s := by fin_cases s <;> simp [t2Br]
  F3 s := by fin_cases s <;> simp [t2Br]
  F4 s x hx hxs := by
    fin_cases s <;> simp [t2Br] at hxs ⊢ <;> omega

/-- The return map of the example `t2`. -/
def t2RG : FMap (2 ^ 1) where
  br s := some (t2RBr s)
  two_le := by norm_num
  F1 s β hβ := by
    cases hβ
    fin_cases s <;> simp [t2RBr]
  F2 s β hβ := by
    cases hβ
    fin_cases s <;> simp [t2RBr]
  F3 s β hβ := by
    cases hβ
    fin_cases s <;> simp [t2RBr]
  F4 s β hβ x hx hxs := by
    cases hβ
    fin_cases s <;> simp [t2RBr] at hxs ⊢ <;> omega

lemma t2RG_step (u : ℕ) : t2RG.step u = if u % 2 = 0 then u / 2 else (u + 1) / 2 := by
  unfold FMap.step
  simp only [t2RG, t2RBr, FMap.cls, pow_one, Nat.mod_mod]
  split_ifs <;> simp <;> omega

lemma t2RG_condC : t2RG.CondC := by
  intro L q _
  have hA : t2RG.prodA L q = 1 := by
    unfold FMap.prodA
    apply Finset.prod_eq_one
    intro i _
    unfold FMap.coefA
    simp only [t2RG]
    unfold t2RBr
    split_ifs <;> rfl
  rw [hA]
  exact t2RG.one_le_prodD L q

end UU11

/-- The example `e1_stmt`. -/
theorem e1 : e1_stmt := by
  refine ⟨UU11.e1G, fun _ => rfl, UU11.e1_pow2, fun n i _ => UU11.e1_iter_le n i, ⟨1, ?_⟩,
    UU11.e1_loop, UU11.e1G.loop_not_sigmaFin _ 1 UU11.e1_loop, UU11.e1_not_reach⟩
  intro n j _
  have := UU11.e1_iter_le n j
  omega

/-- The example `e2_stmt`. -/
theorem e2 : e2_stmt := by
  refine ⟨UU11.e2G, fun _ => rfl, UU11.e2_pow2, fun n i hn => UU11.e2_iter_le n i hn, ⟨2, ?_⟩,
    UU11.e2_loop, UU11.e2G.loop_not_sigmaFin _ 2 UU11.e2_loop⟩
  intro n j hn
  have := UU11.e2_iter_le n j hn
  omega

/-- The relation with the proposition `pow2-mult`. -/
theorem pow2_rel : pow2_rel_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro K G hP hall
    obtain ⟨a, hfib, hF⟩ := y5_2_J K G hP hall
    exact G.condA_to_condB (G.condA'_to_condA
      (G.condA''At_to_condA' _ (G.condA''At_of_prop _ a hfib hF)))
  · intro K G ⟨C, hC⟩ n hn
    exact ⟨C * n + C, fun i => hC n i hn⟩
  · intro h
    obtain ⟨G, hbr, hP, hle, -, -, hns, -⟩ := e1
    exact hns ((h 1 G hP (fun n hn => ⟨n, fun i => hle n i hn⟩)) _)

/-- The example `t2_stmt`. -/
theorem t2 : t2_stmt := by
  have hG : ∀ s, UU11.t2G.br s = t2Br s := fun _ => rfl
  refine ⟨UU11.t2G, hG, UU11.t2_pow2 _ hG, ?_, UU11.t2_sig0 _ hG, UU11.t2_sig1 _ hG, UU11.t2_all _ hG,
    ⟨UU11.t2RG, fun _ => rfl, ⟨fun _ => rfl, fun u _ => ?_⟩, UU11.t2RG_condC⟩,
    UU11.t2_fine _ hG, UU11.t2_condA' _ hG, UU11.t2_condA''At2 _ hG⟩
  · refine ⟨fun i => if i = 1 then ⟨0, by norm_num⟩ else ⟨1, by norm_num⟩, ⟨by norm_num, rfl, ?_⟩,
      rfl, rfl, ?_, ?_⟩
    · intro i hi
      interval_cases i
      · exact ⟨1, le_rfl, rfl, by
          apply Fin.ext; simp [UU11.t2_step _ hG, PMap.clsJ]⟩
      · exact ⟨2, by norm_num, rfl, by
          apply Fin.ext; simp [UU11.t2_step _ hG, PMap.clsJ]⟩
    · simp [PMap.finePA, Finset.prod_range_succ, PMap.fineBr, hG, t2Br, PMap.cls, PMap.clsJ]
    · simp [PMap.finePD, Finset.prod_range_succ, PMap.fineBr, hG, t2Br, PMap.cls, PMap.clsJ]
  · rw [UU11.t2RG_step, UU11.t2_retMap _ hG]

/-- The consequence of the example `t2_stmt`. -/
theorem t2_norank_false : t2_norank_false_stmt := by
  intro h
  obtain ⟨G, -, -, ⟨q, hw, -, -, hA, hD⟩, -, -, -, -, -, hA', -⟩ := t2
  exact h 2 1 G ⟨2, q, hw, by rw [hA, hD]⟩ (G.condA_to_condR (G.condA'_to_condA hA'))

/-- The supplement to the example `t2_stmt` (there is no linear rank modulo 2). -/
theorem t2_noAffineMod2 : t2_noAffineMod2_stmt :=
  fun G hG => ⟨UU11.t2_condA' G hG, UU11.t2_not_condA''At1 G hG⟩

end Collatz.Buchi.R3.H1
