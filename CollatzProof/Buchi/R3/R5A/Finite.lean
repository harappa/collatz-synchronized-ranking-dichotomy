/-
Statements that make "determined by a finite procedure" and "confirmable by a search that stops when it holds" for R5A
equivalent to the written proof. Items 1–4 are placed in the namespace `Collatz.Buchi.R3.R5A`, and the
corollary of `r5D_stmt` (item 5) is added.

* Item 1 `truncRet_check_stmt`: `IsTruncRet S0 gR` is equivalent to the finite check `IsTruncRetCheck` on the representatives $1 \le u \le 2p^KM'^{S_0}$ (two points per class).
  Proof: the representative $r \in [1, m]$ ($m = p^KM'^{S_0}$) of the class of $u$, and $r + m$. $\{\sigma \le S_0\}$ is a union of classes modulo $m$
  (`retLe_congr`), on a class $R(x) - R(r) = \lambda_\sigma(r)(x - r)$ (`UU7.ret_congr`), and the branches of `gR` are linear forms on classes
  (`FMap.step_spec`). Agreement at the two points $r, r + m$ gives agreement of the slopes, hence of the linear forms. $S_0 = 0$ is included.
* Item 2 `fineEdge_bound_stmt`: for $0 < N$, $M \mid N$, a witness $x$ of a realized edge can be replaced by $x' = (x - 1) \bmod Nd_s + 1 \le Nd_s \le NM$
  ($x' \equiv x \pmod{Nd_s}$, so the class $\bmod N$ and the branch are the same, and from $x - x' = Nd_sk$,
  $g(x) - g(x') = A_s(x - x')/d_s = A_sNk$ is a multiple of $N$. As the bound for the witness, $Nd_s \le NM$, smaller than $N(M + 1)$ of the written proof, suffices).
* Item 3 `FG_bound_stmt`: (FG) is determined by closed walks of length at most $N$. Proof: the vertices of a closed walk of length $L > N$ lie in $[0, N)$
  (the source of `FineEdge` is $x \bmod N$), so among $q_0, \dots, q_N$ there is a repetition $q_i = q_j$ ($i < j \le N$), and the walk splits into the cycle $q_i \dots q_j$ and
  the remaining closed walk (both of length $\ge 1$ and $< L$). `fA` and `fD` are products, so they split, and by strong induction the inequalities $<$ multiply.
* Item 4 `LamMax_spec_stmt`: from `lamMax_spec` of `U_U1`.
* Item 5 `r5D_cor_stmt` (the corollary of `r5D_stmt`: for $\mathcal O$, (a″) fails for every modulus): two lines from `r5D`.

Checks of non-vacuity are in `RF1Check` at the end: with the concrete map $x \mapsto \lceil x/2\rceil$ ($p = 2$, $K = 1$, $M' = 3$) and the identity map,
examples where both sides of each statement are true and examples where both are false ($S_0 = 0$ and $S_0 = 1$, $N = 6$, $L = 1$).
-/
import CollatzProof.Buchi.R3.R5A.Main

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

/-! ## §1 Statements (items 1–4, and item 5) -/

section Stmts

variable {p K M' : ℕ}

/-- The finite check for `IsTruncRet`: check only on the representatives $1 \le u \le 2p^KM'^{S_0}$ (two points per class). -/
def IsTruncRetCheck (G : P2Map p K M') (S0 : ℕ) (gR : FMap (p ^ K * M' ^ S0)) : Prop :=
  ∀ u, 1 ≤ u → u ≤ 2 * (p ^ K * M' ^ S0) →
    (((gR.br (gR.cls u)).isSome ↔ G.RetLe u S0) ∧ (G.RetLe u S0 → gR.step u = G.retMap u))

end Stmts

/-- Item 1: the characterization of $R_{\le S_0}$ is equivalent to a finite check ($\{\sigma \le S_0\}$ and the branches up to $\sigma$ are functions of the class modulo $p^KM'^{S_0}$,
and two affine maps on a class are equal if they agree at two points). This puts into the statement the step "$\gamma > 1$ is confirmable by a search that stops when it holds" of `r5I_stmt`. -/
def truncRet_check_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (S0 : ℕ) (gR : FMap (p ^ K * M' ^ S0)),
    G.IsTruncRet S0 gR ↔ IsTruncRetCheck G S0 gR

/-- Item 2: the realized edges of $\Gamma_N(g)$ are determined by a bounded search ($x = s + Ny$; only the residue of $y$ modulo $d_s$ matters). -/
def fineEdge_bound_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (N s t : ℕ), 0 < N → p ^ K * M' ∣ N →
    (G.FineEdge N s t ↔ ∃ x, 1 ≤ x ∧ x ≤ N * (p ^ K * M' + 1) ∧ x % N = s ∧ G.step x % N = t)

/-- Item 3: (FG) is determined by closed walks of length at most $N$. An auxiliary proposition not in the written proof. The length bound $N$ cannot in general
be lowered (there is a map for which the equivalence breaks if the bound is 1). -/
def FG_bound_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (N : ℕ), G.FG N ↔
    (0 < N ∧ p ^ K * M' ∣ N ∧ ∀ L, L ≤ N → ∀ (q : ℕ → ℕ), 1 ≤ L → q L = q 0 →
      (∀ i < L, G.FineEdge N (q i) (q (i + 1))) → G.fA L q < G.fD L q)

/-- Item 4 (a check of the reading of the definition): `LamMax` is the maximum of $\lambda_L$ over the positive integers (an upper bound attained at some positive integer). -/
def LamMax_spec_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M') (L : ℕ),
    (∀ u, 1 ≤ u → G.lam u L ≤ G.LamMax L) ∧ ∃ u, 1 ≤ u ∧ G.lam u L = G.LamMax L

/-- Item 5 (the corollary of `r5D_stmt`): for $\mathcal O$, (a″) fails for every modulus. -/
def r5D_cor_stmt : Prop :=
  ∀ (p K M' : ℕ) (G : P2Map p K M'), G.InO → ∀ N, ¬ G.CondA''Mod N

/-! ## §2 Proofs -/

namespace UF

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ### Item 1 -/

/-- The main part of item 1. -/
theorem truncRet_check_iff (S0 : ℕ) (gR : FMap (p ^ K * M' ^ S0)) :
    G.IsTruncRet S0 gR ↔ IsTruncRetCheck G S0 gR := by
  constructor
  · intro h u hu _
    exact h u hu
  · intro hc u hu
    have hm2 : 2 ≤ p ^ K * M' ^ S0 := UU7.MR_two_le G S0
    obtain ⟨hr1, hrm, hrmod⟩ := UU13.rep_bounds (p ^ K * M' ^ S0) u (by omega) hu
    obtain ⟨r, hrdef⟩ : ∃ r, r = (u - 1) % (p ^ K * M' ^ S0) + 1 := ⟨_, rfl⟩
    rw [← hrdef] at hr1 hrm hrmod
    have hcls : gR.cls r = gR.cls u := Fin.ext hrmod
    have hrr : G.RetLe r S0 ↔ G.RetLe u S0 := G.retLe_congr S0 r u hr1 hu hrmod
    obtain ⟨hi, hs⟩ := hc r hr1 (by omega)
    refine ⟨?_, ?_⟩
    · rw [← hcls, hi, hrr]
    · intro hU
      have hR : G.RetLe r S0 := hrr.mpr hU
      have hr2 : 1 ≤ r + p ^ K * M' ^ S0 := by omega
      have hmod2 : Nat.ModEq (p ^ K * M' ^ S0) r (r + p ^ K * M' ^ S0) := by
        unfold Nat.ModEq
        rw [Nat.add_mod_right]
      have hR2 : G.RetLe (r + p ^ K * M' ^ S0) S0 := (G.retLe_congr S0 _ _ hr1 hr2 hmod2).mp hR
      obtain ⟨-, hs2⟩ := hc (r + p ^ K * M' ^ S0) hr2 (by omega)
      have hcls2 : gR.cls (r + p ^ K * M' ^ S0) = gR.cls r := Fin.ext hmod2.symm
      obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp (hi.mpr hR)
      have hβu : gR.br (gR.cls u) = some β := by rw [← hcls]; exact hβ
      have hβ2 : gR.br (gR.cls (r + p ^ K * M' ^ S0)) = some β := by rw [hcls2]; exact hβ
      have e0 := (gR.step_spec r hr1 hβ).1
      have e1 := (gR.step_spec _ hr2 hβ2).1
      have eu := (gR.step_spec u hu hβu).1
      rw [hs hR] at e0
      rw [hs2 hR2] at e1
      obtain ⟨-, d1⟩ := UU7.ret_congr G S0 r (r + p ^ K * M' ^ S0) hr1 hr2 hmod2 hR
      obtain ⟨-, du⟩ := UU7.ret_congr G S0 r u hr1 hu hrmod hR
      have hd : (0 : ℚ) < (β.d : ℚ) := by exact_mod_cast (gR.F2 _ _ hβ).1
      have hmq : (0 : ℚ) < ((p ^ K * M' ^ S0 : ℕ) : ℚ) := by
        exact_mod_cast (show 0 < p ^ K * M' ^ S0 by omega)
      have q0 : (β.d : ℚ) * ((G.retMap r : ℕ) : ℚ) = (β.A : ℚ) * (r : ℚ) + (β.b : ℚ) := by
        exact_mod_cast e0
      have q1 : (β.d : ℚ) * ((G.retMap (r + p ^ K * M' ^ S0) : ℕ) : ℚ) =
          (β.A : ℚ) * ((r : ℚ) + ((p ^ K * M' ^ S0 : ℕ) : ℚ)) + (β.b : ℚ) := by
        have := e1
        push_cast at this ⊢
        exact_mod_cast this
      have qu : (β.d : ℚ) * ((gR.step u : ℕ) : ℚ) = (β.A : ℚ) * (u : ℚ) + (β.b : ℚ) := by
        exact_mod_cast eu
      have d1' : ((G.retMap r : ℕ) : ℚ) - ((G.retMap (r + p ^ K * M' ^ S0) : ℕ) : ℚ) =
          G.lam r (G.sig r) * ((r : ℚ) - ((r : ℚ) + ((p ^ K * M' ^ S0 : ℕ) : ℚ))) := by
        rw [d1]
        push_cast
        ring
      have key : (β.d : ℚ) * G.lam r (G.sig r) * ((p ^ K * M' ^ S0 : ℕ) : ℚ) =
          (β.A : ℚ) * ((p ^ K * M' ^ S0 : ℕ) : ℚ) := by
        linear_combination q1 - q0 + (β.d : ℚ) * d1'
      have hdl : (β.d : ℚ) * G.lam r (G.sig r) = (β.A : ℚ) := mul_right_cancel₀ hmq.ne' key
      have hfin : (β.d : ℚ) * ((G.retMap u : ℕ) : ℚ) = (β.d : ℚ) * ((gR.step u : ℕ) : ℚ) := by
        linear_combination q0 - qu - (β.d : ℚ) * du - ((r : ℚ) - (u : ℚ)) * hdl
      have := mul_left_cancel₀ hd.ne' hfin
      exact_mod_cast this.symm

/-! ### Item 2 -/

/-- The main part of item 2. -/
theorem fineEdge_bound_iff (N s t : ℕ) (hN : 0 < N) (hMN : p ^ K * M' ∣ N) :
    G.FineEdge N s t ↔ ∃ x, 1 ≤ x ∧ x ≤ N * (p ^ K * M' + 1) ∧ x % N = s ∧ G.step x % N = t := by
  constructor
  · rintro ⟨x, hx, hs, ht⟩
    have hd1 : 1 ≤ (G.br (G.cls x)).d := (G.F2 _).1
    have hdM : (G.br (G.cls x)).d ∣ p ^ K * M' := (G.F2 _).2
    have hdle : (G.br (G.cls x)).d ≤ p ^ K * M' := Nat.le_of_dvd (UU0.M_pos_of G) hdM
    have hNd : 0 < N * (G.br (G.cls x)).d := Nat.mul_pos hN (by omega)
    obtain ⟨h1, h2, hmod⟩ := UU13.rep_bounds (N * (G.br (G.cls x)).d) x hNd hx
    obtain ⟨x', hx'def⟩ : ∃ x', x' = (x - 1) % (N * (G.br (G.cls x)).d) + 1 := ⟨_, rfl⟩
    rw [← hx'def] at h1 h2 hmod
    have hmodN : Nat.ModEq N x' x := Nat.ModEq.of_mul_right _ hmod
    have hcls : G.cls x' = G.cls x := UU1.cls_eq_of_modEq G (Nat.ModEq.of_dvd hMN hmodN)
    refine ⟨x', h1, ?_, ?_, ?_⟩
    · calc x' ≤ N * (G.br (G.cls x)).d := h2
        _ ≤ N * (p ^ K * M') := Nat.mul_le_mul_left N hdle
        _ ≤ N * (p ^ K * M' + 1) := Nat.mul_le_mul_left N (Nat.le_succ _)
    · rw [← hs]; exact hmodN
    · rw [← ht]
      have e := (G.step_spec x hx).1
      have e' := (G.step_spec x' h1).1
      rw [hcls] at e'
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.mp hmod)
      have hd0 : ((G.br (G.cls x)).d : ℤ) ≠ 0 := by exact_mod_cast (show (G.br (G.cls x)).d ≠ 0 by omega)
      have hk' : (x : ℤ) - (x' : ℤ) = (N : ℤ) * ((G.br (G.cls x)).d : ℤ) * k := by
        rw [hk]; push_cast; ring
      have hmul : ((G.br (G.cls x)).d : ℤ) * ((G.step x : ℤ) - (G.step x' : ℤ)) =
          ((G.br (G.cls x)).d : ℤ) * (((G.br (G.cls x)).A : ℤ) * (N : ℤ) * k) := by
        linear_combination e - e' + ((G.br (G.cls x)).A : ℤ) * hk'
      have hdiff := mul_left_cancel₀ hd0 hmul
      have hmodS : Nat.ModEq N (G.step x') (G.step x) := by
        rw [Nat.modEq_iff_dvd]
        exact ⟨((G.br (G.cls x)).A : ℤ) * k, by rw [hdiff]; ring⟩
      exact hmodS
  · rintro ⟨x, hx, -, hs, ht⟩
    exact ⟨x, hx, hs, ht⟩

/-! ### Item 3 -/

/-- The source of a realized edge lies in $[0, N)$. -/
lemma fineEdge_src_lt (N s t : ℕ) (hN : 0 < N) (h : G.FineEdge N s t) : s < N := by
  obtain ⟨x, -, hs, -⟩ := h
  rw [← hs]
  exact Nat.mod_lt _ hN

/-- Splitting a product: $\prod_{k<L}F(k) = \prod_{k<j-i}F(i+k)\cdot\prod_{k<L-(j-i)}F(\text{remaining index})$. -/
lemma prod_split (F : ℕ → ℕ) (L i j : ℕ) (hij : i ≤ j) (hjL : j ≤ L) :
    ∏ k ∈ Finset.range L, F k =
      (∏ k ∈ Finset.range (j - i), F (i + k)) *
        ∏ k ∈ Finset.range (L - (j - i)), F (if k < i then k else k + (j - i)) := by
  have e1 : L = i + (j - i) + (L - j) := by omega
  have e2 : L - (j - i) = i + (L - j) := by omega
  rw [e2]
  conv_lhs => rw [e1]
  rw [Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add]
  have h1 : ∏ k ∈ Finset.range i, F (if k < i then k else k + (j - i)) = ∏ k ∈ Finset.range i, F k :=
    Finset.prod_congr rfl (fun k hk => by rw [ite_eq_left (Finset.mem_range.mp hk)])
  have h2 : ∏ k ∈ Finset.range (L - j), F (if i + k < i then i + k else i + k + (j - i)) =
      ∏ k ∈ Finset.range (L - j), F (i + (j - i) + k) :=
    Finset.prod_congr rfl (fun k _ => by rw [ite_eq_right (by omega)]; congr 1; omega)
  rw [h1, h2]
  ring

/-- If the product of weights is $< 1$ for every closed walk of length at most $N$, then it is $< 1$ for every closed walk. -/
theorem fG_of_bounded (N : ℕ) (hN : 0 < N)
    (hb : ∀ L, L ≤ N → ∀ (q : ℕ → ℕ), 1 ≤ L → q L = q 0 →
      (∀ i < L, G.FineEdge N (q i) (q (i + 1))) → G.fA L q < G.fD L q) :
    ∀ L (q : ℕ → ℕ), 1 ≤ L → q L = q 0 →
      (∀ i < L, G.FineEdge N (q i) (q (i + 1))) → G.fA L q < G.fD L q := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro q hL hcl he
  by_cases hLN : L ≤ N
  · exact hb L hLN q hL hcl he
  · replace hLN : N < L := not_le.mp hLN
    have hmaps : Set.MapsTo q ↑(Finset.range (N + 1)) ↑(Finset.range N) := by
      intro k hk
      have hk' : k < N + 1 := Finset.mem_range.mp hk
      exact Finset.mem_range.mpr (fineEdge_src_lt G N _ _ hN (he k (by omega)))
    obtain ⟨a, ha, b, hb', hab, hqab⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
    have ha' : a < N + 1 := Finset.mem_range.mp ha
    have hb'' : b < N + 1 := Finset.mem_range.mp hb'
    obtain ⟨i, j, hij, hjN, hq⟩ : ∃ i j, i < j ∧ j ≤ N ∧ q i = q j := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, by omega, hqab⟩
      · exact ⟨b, a, h, by omega, hqab.symm⟩
    -- the cycle $q_i, \dots, q_j$.
    have hc : G.fA (j - i) (fun k => q (i + k)) < G.fD (j - i) (fun k => q (i + k)) := by
      refine ih (j - i) (by omega) (fun k => q (i + k)) (by omega) ?_ ?_
      · show q (i + (j - i)) = q (i + 0)
        rw [Nat.add_sub_cancel' hij.le, add_zero]
        exact hq.symm
      · intro k hk
        show G.FineEdge N (q (i + k)) (q (i + (k + 1)))
        rw [← add_assoc]
        exact he (i + k) (by omega)
    -- the remaining closed walk.
    have hr : G.fA (L - (j - i)) (fun k => q (if k < i then k else k + (j - i))) <
        G.fD (L - (j - i)) (fun k => q (if k < i then k else k + (j - i))) := by
      refine ih (L - (j - i)) (by omega) _ (by omega) ?_ ?_
      · show q (if L - (j - i) < i then L - (j - i) else L - (j - i) + (j - i)) =
          q (if 0 < i then 0 else 0 + (j - i))
        rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega), hcl]
        by_cases hi : 0 < i
        · rw [ite_eq_left hi]
        · rw [ite_eq_right hi]
          have hi0 : i = 0 := by omega
          rw [hi0] at hq
          rw [hi0, zero_add, Nat.sub_zero]
          exact hq
      · intro k hk
        show G.FineEdge N (q (if k < i then k else k + (j - i)))
          (q (if k + 1 < i then k + 1 else k + 1 + (j - i)))
        by_cases h1 : k + 1 < i
        · rw [ite_eq_left (by omega), ite_eq_left h1]
          exact he k (by omega)
        · by_cases h2 : k < i
          · rw [ite_eq_left h2, ite_eq_right h1]
            have e : k + 1 + (j - i) = j := by omega
            rw [e, ← hq]
            have := he k (by omega)
            rwa [show k + 1 = i by omega] at this
          · rw [ite_eq_right h2, ite_eq_right h1]
            have := he (k + (j - i)) (by omega)
            rwa [show k + (j - i) + 1 = k + 1 + (j - i) by omega] at this
    have hA : G.fA L q = G.fA (j - i) (fun k => q (i + k)) *
        G.fA (L - (j - i)) (fun k => q (if k < i then k else k + (j - i))) :=
      prod_split (fun k => (G.br (G.cls (q k))).A) L i j hij.le (by omega)
    have hD : G.fD L q = G.fD (j - i) (fun k => q (i + k)) *
        G.fD (L - (j - i)) (fun k => q (if k < i then k else k + (j - i))) :=
      prod_split (fun k => (G.br (G.cls (q k))).d) L i j hij.le (by omega)
    rw [hA, hD]
    exact mul_lt_mul'' hc hr (Nat.zero_le _) (Nat.zero_le _)

/-- The main part of item 3. -/
theorem FG_bound_iff (N : ℕ) : G.FG N ↔
    (0 < N ∧ p ^ K * M' ∣ N ∧ ∀ L, L ≤ N → ∀ (q : ℕ → ℕ), 1 ≤ L → q L = q 0 →
      (∀ i < L, G.FineEdge N (q i) (q (i + 1))) → G.fA L q < G.fD L q) := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, fun L _ q hL hq he => h2 L q hL hq he⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, fG_of_bounded G N h0 h2⟩

end UF

/-! ## §3 Theorems -/

/-- Item 1. -/
theorem truncRet_check_thm : truncRet_check_stmt :=
  fun _ _ _ G S0 gR => UF.truncRet_check_iff G S0 gR

/-- Item 2. -/
theorem fineEdge_bound_thm : fineEdge_bound_stmt :=
  fun _ _ _ G N s t hN hMN => UF.fineEdge_bound_iff G N s t hN hMN

/-- Item 3. -/
theorem FG_bound_thm : FG_bound_stmt :=
  fun _ _ _ G N => UF.FG_bound_iff G N

/-- Item 4. -/
theorem LamMax_spec_thm : LamMax_spec_stmt := fun _ _ _ G L =>
  ⟨(G.lamMax_spec L).1, by
    obtain ⟨x, hx, -, hv⟩ := (G.lamMax_spec L).2
    exact ⟨x, hx, hv⟩⟩

/-- Item 5 (the corollary of `r5D_stmt`). -/
theorem r5D_cor_thm : r5D_cor_stmt := fun p K M' G hO N hN =>
  hO.2.1 ((r5D p K M' G).2.1.mp ⟨N, hN⟩)

/-! ## §4 Checks (non-vacuity)

With the concrete map $g_c(x) = \lceil x/2\rceil$ ($p = 2$, $K = 1$, $M' = 3$, $M = 6$, branches $(1, s \bmod 2, 2)$) and the identity map $g_{\mathrm{id}}$
(branches $(1, 0, 1)$), we build examples where both sides of each statement are true and examples where they are false. The boundary values $S_0 = 0$, $N = M$, $L = 1$ are included. -/

namespace RF1Check

/-- The branches $(1, s \bmod 2, 2)$ of $g_c$. -/
def brC (s : Fin (2 ^ 1 * 3)) : Branch := ⟨1, (((s : ℕ) % 2 : ℕ) : ℤ), 2⟩

/-- $g_c(x) = \lceil x/2\rceil$ as a `P2Map 2 1 3`. -/
def Gc : P2Map 2 1 3 where
  br := brC
  prime := Nat.prime_two
  one_le_K := le_rfl
  two_le_M' := by norm_num
  copM' := by norm_num
  G1 := fun _ => ⟨le_rfl, by simp [brC]⟩
  F2 := fun _ => ⟨by simp [brC], by simp [brC]⟩
  F3 := fun s => by simp only [brC]; push_cast; omega
  F4 := fun s x hx _ => by simp only [brC]; push_cast; omega
  P2 := fun _ => by simp [brC]

/-- The identity map as a `P2Map 2 1 3`. -/
def Gid : P2Map 2 1 3 where
  br := fun _ => ⟨1, 0, 1⟩
  prime := Nat.prime_two
  one_le_K := le_rfl
  two_le_M' := by norm_num
  copM' := by norm_num
  G1 := fun _ => ⟨le_rfl, by simp⟩
  F2 := fun _ => ⟨le_rfl, by simp⟩
  F3 := fun _ => by simp
  F4 := fun _ x hx _ => by simp only; push_cast; omega
  P2 := fun _ => by simp

lemma Gc_step (x : ℕ) : Gc.step x = (x + x % 2) / 2 := by
  simp only [P2Map.step, brApp, Gc, brC, P2Map.cls]
  push_cast
  omega

lemma Gid_step (x : ℕ) : Gid.step x = x := by
  simp [P2Map.step, brApp, Gid]

lemma Gc_lev_one (u : ℕ) : Gc.lev u 1 = -1 := by
  simp [P2Map.lev, P2Map.iota, Gc, brC]

/-- For $g_c$, $\sigma \equiv 1$. -/
lemma Gc_retLe_one (u : ℕ) : Gc.RetLe u 1 := ⟨1, le_rfl, le_rfl, by rw [Gc_lev_one]; norm_num⟩

lemma not_retLe_zero {p K M' : ℕ} (G : P2Map p K M') (u : ℕ) : ¬ G.RetLe u 0 := by
  rintro ⟨s, h1, h2, -⟩
  omega

lemma Gc_retMap (u : ℕ) : Gc.retMap u = Gc.step u := by
  obtain ⟨h1, h2, -, -⟩ := Gc.sig_spec u 1 (Gc_retLe_one u)
  have e : Gc.sig u = 1 := by omega
  simp [P2Map.retMap, e]

/-- The map modulo $2^1 \cdot 3^0$ all of whose classes are halt (the boundary $S_0 = 0$). -/
def gH0 : FMap (2 ^ 1 * 3 ^ 0) where
  br := fun _ => none
  two_le := by norm_num
  F1 := fun _ _ h => by cases h
  F2 := fun _ _ h => by cases h
  F3 := fun _ _ h => by cases h
  F4 := fun _ _ h => by cases h

/-- The map modulo $2^1 \cdot 3^1$ all of whose classes are halt. -/
def gH1 : FMap (2 ^ 1 * 3 ^ 1) where
  br := fun _ => none
  two_le := by norm_num
  F1 := fun _ _ h => by cases h
  F2 := fun _ _ h => by cases h
  F3 := fun _ _ h => by cases h
  F4 := fun _ _ h => by cases h

/-- $g_c$ itself modulo $2^1 \cdot 3^1$ ($R_{\le 1} = g_c$). -/
def gC1 : FMap (2 ^ 1 * 3 ^ 1) where
  br := fun c => some ⟨1, (((c : ℕ) % 2 : ℕ) : ℤ), 2⟩
  two_le := by norm_num
  F1 := fun _ β h => by cases h; exact ⟨le_rfl, by norm_num⟩
  F2 := fun _ β h => by cases h; exact ⟨by norm_num, by norm_num⟩
  F3 := fun s β h => by cases h; push_cast; omega
  F4 := fun s β h x hx _ => by cases h; push_cast; omega

lemma gC1_step (x : ℕ) : gC1.step x = (x + x % 2) / 2 := by
  simp only [FMap.step, gC1, FMap.cls]
  push_cast
  omega

/-! ### Item 1 -/

/-- $S_0 = 0$: the all-halt map passes the check, hence carries the branches of $R_{\le 0}$. -/
example : IsTruncRetCheck Gc 0 gH0 ∧ Gc.IsTruncRet 0 gH0 := by
  have hc : IsTruncRetCheck Gc 0 gH0 := fun u _ _ =>
    ⟨by simp [gH0, not_retLe_zero Gc u], fun h => absurd h (not_retLe_zero Gc u)⟩
  exact ⟨hc, (truncRet_check_thm 2 1 3 Gc 0 gH0).mpr hc⟩

/-- $S_0 = 1$: the all-halt map fails the check at $u = 1$ and does not carry the branches of $R_{\le 1}$. -/
example : ¬ IsTruncRetCheck Gc 1 gH1 ∧ ¬ Gc.IsTruncRet 1 gH1 := by
  have hn : ¬ IsTruncRetCheck Gc 1 gH1 := by
    intro h
    have := ((h 1 le_rfl (by norm_num)).1).mpr (Gc_retLe_one 1)
    simp [gH1] at this
  exact ⟨hn, fun h => hn ((truncRet_check_thm 2 1 3 Gc 1 gH1).mp h)⟩

/-- $S_0 = 1$: $g_c$ itself passes the check on the 12 representatives and (by the converse direction) carries the branches of $R_{\le 1}$ at every positive integer. -/
example : IsTruncRetCheck Gc 1 gC1 ∧ Gc.IsTruncRet 1 gC1 := by
  have hc : IsTruncRetCheck Gc 1 gC1 := fun u _ _ =>
    ⟨by simp [gC1, Gc_retLe_one u], fun _ => by rw [gC1_step, Gc_retMap, Gc_step]⟩
  exact ⟨hc, (truncRet_check_thm 2 1 3 Gc 1 gC1).mpr hc⟩

/-! ### Item 2 ($N = M = 6$) -/

/-- The edge $1 \to 1$ exists ($x = 1$). -/
example : Gc.FineEdge 6 1 1 ∧ ∃ x, 1 ≤ x ∧ x ≤ 6 * (2 ^ 1 * 3 + 1) ∧ x % 6 = 1 ∧ Gc.step x % 6 = 1 := by
  have h : Gc.FineEdge 6 1 1 := ⟨1, le_rfl, rfl, by rw [Gc_step]⟩
  exact ⟨h, (fineEdge_bound_thm 2 1 3 Gc 6 1 1 (by norm_num) (by norm_num)).mp h⟩

/-- The edge $1 \to 3$ does not exist (the bounded-search side is false). -/
example : ¬ Gc.FineEdge 6 1 3 := by
  intro h
  obtain ⟨x, -, -, h3, h4⟩ := (fineEdge_bound_thm 2 1 3 Gc 6 1 3 (by norm_num) (by norm_num)).mp h
  rw [Gc_step] at h4
  omega

/-! ### Item 3 (the boundary $N = 6$, $L = 1$) -/

/-- $g_c$: the check on closed walks of length at most 6 passes, and (by the converse direction) (FG) holds modulo 6. -/
example : Gc.FG 6 := by
  refine (FG_bound_thm 2 1 3 Gc 6).mpr ⟨by norm_num, by norm_num, fun L _ q hL _ _ => ?_⟩
  have hA : Gc.fA L q = 1 := by simp [P2Map.fA, Gc, brC]
  have hD : Gc.fD L q = 2 ^ L := by simp [P2Map.fD, Gc, brC]
  rw [hA, hD]
  exact Nat.one_lt_two_pow (by omega)

/-- The identity map: the check fails at the closed walk $1 \to 1$ of length 1, and (FG) fails modulo 6. -/
example : ¬ Gid.FG 6 := by
  intro h
  have he : Gid.FineEdge 6 1 1 := ⟨1, le_rfl, rfl, by rw [Gid_step]⟩
  have := ((FG_bound_thm 2 1 3 Gid 6).mp h).2.2 1 (by norm_num) (fun _ => 1) le_rfl rfl
    (fun i hi => by have : i = 0 := by omega
                    subst this; exact he)
  simp [P2Map.fA, P2Map.fD, Gid] at this

/-! ### Item 4 -/

/-- For $g_c$, $\lambda_L \equiv 2^{-L}$, so $\Lambda_L = 2^{-L}$. -/
example (L : ℕ) : Gc.LamMax L = (1 / 2 : ℚ) ^ L := by
  have hlam : ∀ u, Gc.lam u L = (1 / 2 : ℚ) ^ L := fun u => by
    simp [P2Map.lam, P2Map.slope, Gc, brC]
  obtain ⟨u, -, hu⟩ := (LamMax_spec_thm 2 1 3 Gc L).2
  rw [← hu, hlam]

end RF1Check

end Collatz.Buchi.R3.R5A
