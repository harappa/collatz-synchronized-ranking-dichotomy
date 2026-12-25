/-
Module `U_U9` of R5A.
A finite route to `r5D_stmt` ((a″) ⇒ $\gamma < 1$).

Route of `lamMax_lt_one_of_condA''Mod`:
$a_{\max} := \sum_{r<N}a_r$ ($a_r \ge 1$ from the finite fibres), $B := $ `bandLen N (2 a_max)`, $q := Ma_{\max}$,
$n_b := qa_{\max}$, $L := n_bB$. Assume $\Lambda_L \ge 1$ and take a positive $x$ with $\lambda_L(x) = \Lambda_L$.
$T_l := a_{x_l \bmod N}\lambda_l(x)$ does not increase by `edge_ineq`, $T_0 \le a_{\max}$, $T_L \ge 1$. A strictly decreasing step lowers
$qT$ by at least 1 (while $T \ge 1$), so $T$ is constant on one of the $n_b$ segments of length $B$. At the head of that segment
$u := x_{iB}$, $\lambda_j(u)\,a_{u_j \bmod N} = a_{u \bmod N}$ ($j \le B$), and by `lam_decomp` and `ratio_dvd`,
$\lvert\iota_j(u)\rvert \le a_{\max}$. Using `band_pigeonhole` on **classes $\bmod N$** (rather than on classes $\bmod M$ with segments of simple steps),
there are $l < l'$ with $\iota_l = \iota_{l'}$, minimal in between, and $u_l \equiv u_{l'} \pmod N$; since the values of $a$ agree,
$\lambda_{l'-l}(u_l) = 1$: a neutral loop. This contradicts `U_U6` `not_condR_of_neutral` and `U_U3` `condR_of_condA''Mod`.
(Since the pigeonhole principle is used on classes $\bmod N$, no counting of steps with $A' > 1$ or $d' > 1$ is needed.)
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

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU9

variable {p K M' : ℕ}

/-- The class $\bmod M$ is determined by the class $\bmod N$ ($M \mid N$). -/
lemma cls_mod (G : P2Map p K M') (N y : ℕ) (hMN : p ^ K * M' ∣ N) : G.cls (y % N) = G.cls y := by
  apply Fin.ext
  simp only [P2Map.cls]
  exact Nat.mod_mod_of_dvd y hMN

lemma cls_eq_of_mod (G : P2Map p K M') (N y z : ℕ) (hMN : p ^ K * M' ∣ N) (h : y % N = z % N) :
    G.cls y = G.cls z := by
  rw [← cls_mod G N y hMN, h, cls_mod G N z hMN]

/-- Core of the pigeonhole: if the value is $m$ (the lower end of the band) at $M + 1$ strictly increasing positions, there is a pair in the same class. -/
lemma pig_aux (M n0 E : ℕ) (m : ℤ) (ι : ℕ → ℤ) (c : ℕ → Fin M)
    (hb : ∀ l, n0 ≤ l → l ≤ n0 + E → m ≤ ι l)
    (pos : Fin (M + 1) → ℕ) (hmono : ∀ i i' : Fin (M + 1), i < i' → pos i < pos i')
    (hrange : ∀ i, n0 ≤ pos i ∧ pos i ≤ n0 + E) (hval : ∀ i, ι (pos i) = m) :
    ∃ l l', n0 ≤ l ∧ l < l' ∧ l' ≤ n0 + E ∧ c l = c l' ∧ ι l = ι l' ∧
      ∀ j, l ≤ j → j ≤ l' → ι l ≤ ι j := by
  obtain ⟨i, i', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (pos i)) (by simp)
  have key : ∀ i i' : Fin (M + 1), i < i' → c (pos i) = c (pos i') →
      ∃ l l', n0 ≤ l ∧ l < l' ∧ l' ≤ n0 + E ∧ c l = c l' ∧ ι l = ι l' ∧
        ∀ j, l ≤ j → j ≤ l' → ι l ≤ ι j := by
    intro i i' hlt hc
    refine ⟨pos i, pos i', (hrange i).1, hmono i i' hlt, (hrange i').2, hc, by rw [hval, hval], ?_⟩
    intro j hj1 hj2
    rw [hval]
    exact hb j (le_trans (hrange i).1 hj1) (le_trans hj2 (hrange i').2)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i i' h heq
  · exact key i' i h heq.symm

end UU9

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U9` `r5D_stmt` (finite proof) -/

lemma edge_ineq (N : ℕ) (a c : ℕ → ℕ) (F : Finset ℕ)
    (hF : ∀ n, 1 ≤ n → n ∉ F → affMod N a c (G.step n) < affMod N a c n)
    (hN : 0 < N ∧ p ^ K * M' ∣ N) (s t : ℕ) (he : G.FineEdge N s t) :
    a t * (G.br (G.cls s)).A ≤ (G.br (G.cls s)).d * a s := by
  obtain ⟨x, hx1, hxs, hxt⟩ := he
  have hcls : G.cls s = G.cls x := by rw [← hxs]; exact UU9.cls_mod G N x hN.2
  rw [hcls]
  have hd1 : 1 ≤ (G.br (G.cls x)).d := (G.F2 (G.cls x)).1
  have hclsk : ∀ k, G.cls (x + N * ((G.br (G.cls x)).d * k)) = G.cls x := by
    intro k
    apply UU9.cls_eq_of_mod G N _ _ hN.2
    rw [Nat.add_mul_mod_self_left]
  have hstepk : ∀ k, G.step (x + N * ((G.br (G.cls x)).d * k)) =
      G.step x + N * ((G.br (G.cls x)).A * k) := by
    intro k
    have h1 := (G.step_spec (x + N * ((G.br (G.cls x)).d * k)) (by omega)).1
    have h2 := (G.step_spec x hx1).1
    rw [hclsk k] at h1
    have hd0 : ((G.br (G.cls x)).d : ℤ) ≠ 0 := by exact_mod_cast (show (G.br (G.cls x)).d ≠ 0 by omega)
    have : ((G.br (G.cls x)).d : ℤ) * (G.step (x + N * ((G.br (G.cls x)).d * k)) : ℤ) =
        ((G.br (G.cls x)).d : ℤ) * ((G.step x + N * ((G.br (G.cls x)).A * k) : ℕ) : ℤ) := by
      push_cast at h1 ⊢
      linear_combination h1 - h2
    exact_mod_cast mul_left_cancel₀ hd0 this
  have hmodk : ∀ k, (x + N * ((G.br (G.cls x)).d * k)) % N = s := fun k => by
    rw [Nat.add_mul_mod_self_left, hxs]
  have hmodk' : ∀ k, G.step (x + N * ((G.br (G.cls x)).d * k)) % N = t := fun k => by
    rw [hstepk, Nat.add_mul_mod_self_left, hxt]
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ : ∃ k, k = F.sup id + a s * x + c s + 1 := ⟨_, rfl⟩
  have hkle : k ≤ N * ((G.br (G.cls x)).d * k) :=
    le_trans (Nat.le_mul_of_pos_left k (by omega)) (Nat.le_mul_of_pos_left _ hN.1)
  have hnF : x + N * ((G.br (G.cls x)).d * k) ∉ F := by
    intro hmem
    have := Finset.le_sup (f := id) hmem
    simp only [id] at this
    omega
  have h := hF _ (by omega) hnF
  unfold affMod at h
  rw [hmodk' k, hmodk k, hstepk k] at h
  have h3 : ((G.br (G.cls x)).d * a s + 1) * (N * k) ≤ a t * (G.br (G.cls x)).A * (N * k) :=
    Nat.mul_le_mul_right _ hlt
  have h4 : k ≤ N * k := Nat.le_mul_of_pos_left k hN.1
  nlinarith

/-- Arithmetic of a segment with ratio 1: if $p^{\Delta}A'y = D'x$ ($\Delta \ge 0$), $A'$ is coprime to $pD'$, and $D'$ is coprime to $p$, then
$D' \mid y$, $A' \mid x$, $p^\Delta \mid x$. -/
lemma ratio_dvd (p A' D' x y Δ : ℕ) (hp : p.Prime) (hA : Nat.Coprime A' (p * D')) (hD : Nat.Coprime D' p)
    (h : p ^ Δ * A' * y = D' * x) : D' ∣ y ∧ A' ∣ x ∧ p ^ Δ ∣ x := by
  have hAD : Nat.Coprime A' D' := Nat.Coprime.coprime_mul_left_right hA
  have hDpΔ : Nat.Coprime D' (p ^ Δ) := Nat.Coprime.pow_right Δ hD
  refine ⟨?_, ?_, ?_⟩
  · have hdv : D' ∣ y * (p ^ Δ * A') := ⟨x, by rw [← h]; ring⟩
    exact (Nat.Coprime.mul_right hDpΔ hAD.symm).dvd_of_dvd_mul_right hdv
  · have hdv : A' ∣ D' * x := ⟨p ^ Δ * y, by rw [← h]; ring⟩
    exact hAD.dvd_of_dvd_mul_left hdv
  · have hdv : p ^ Δ ∣ D' * x := ⟨A' * y, by rw [← h]; ring⟩
    exact hDpΔ.symm.dvd_of_dvd_mul_left hdv

/-- The length for the band pigeonhole. -/
def bandLen (M : ℕ) : ℕ → ℕ
  | 0 => M
  | D + 1 => (M + 1) * (bandLen M D + 1) + M

/-- Band pigeonhole: a sequence of length `bandLen M D + 1` lying in a band of width $D$ has two points with the same class and the same value, minimal in between. -/
lemma band_pigeonhole (M D n0 : ℕ) (m : ℤ) (ι : ℕ → ℤ) (c : ℕ → Fin M)
    (hb : ∀ l, n0 ≤ l → l ≤ n0 + bandLen M D → m ≤ ι l ∧ ι l ≤ m + D) :
    ∃ l l', n0 ≤ l ∧ l < l' ∧ l' ≤ n0 + bandLen M D ∧ c l = c l' ∧ ι l = ι l' ∧
      ∀ j, l ≤ j → j ≤ l' → ι l ≤ ι j := by
  induction D generalizing n0 m with
  | zero =>
    refine UU9.pig_aux M n0 (bandLen M 0) m ι c (fun l h1 h2 => (hb l h1 h2).1)
      (fun i => n0 + (i : ℕ)) ?_ ?_ ?_
    · intro i i' h
      have : (i : ℕ) < i' := h
      omega
    · intro i
      have := i.isLt
      simp only [bandLen]
      omega
    · intro i
      have := i.isLt
      have h := hb (n0 + i) (by omega) (by simp only [bandLen]; omega)
      push_cast at h
      omega
  | succ D ih =>
    have hBL : bandLen M (D + 1) = (M + 1) * (bandLen M D + 1) + M := rfl
    by_cases hcase : ∃ i : Fin (M + 1), ∀ j, j ≤ bandLen M D →
        ι (n0 + (i : ℕ) * (bandLen M D + 2) + j) ≠ m
    · obtain ⟨i, hi⟩ := hcase
      have hiM : (i : ℕ) ≤ M := Nat.lt_succ_iff.mp i.isLt
      have hP : (i : ℕ) * (bandLen M D + 2) ≤ M * (bandLen M D + 2) := Nat.mul_le_mul_right _ hiM
      have hE : (M + 1) * (bandLen M D + 1) + M = M * (bandLen M D + 2) + bandLen M D + 1 := by ring
      obtain ⟨l, l', h1, h2, h3, h4, h5, h6⟩ := ih (n0 + (i : ℕ) * (bandLen M D + 2)) (m + 1) (by
        intro l hl1 hl2
        have hlb : l ≤ n0 + bandLen M (D + 1) := by rw [hBL]; omega
        obtain ⟨hb1, hb2⟩ := hb l (by omega) hlb
        have hne := hi (l - (n0 + (i : ℕ) * (bandLen M D + 2))) (by omega)
        rw [show n0 + (i : ℕ) * (bandLen M D + 2) + (l - (n0 + (i : ℕ) * (bandLen M D + 2))) = l by
          omega] at hne
        push_cast at hb2 ⊢
        constructor <;> omega)
      refine ⟨l, l', by omega, h2, ?_, h4, h5, h6⟩
      rw [hBL]
      omega
    · push Not at hcase
      choose jf hjf using hcase
      have hE : (M + 1) * (bandLen M D + 1) + M = M * (bandLen M D + 2) + bandLen M D + 1 := by ring
      refine UU9.pig_aux M n0 (bandLen M (D + 1)) m ι c (fun l h1 h2 => (hb l h1 h2).1)
        (fun i => n0 + (i : ℕ) * (bandLen M D + 2) + jf i) ?_ ?_ (fun i => (hjf i).2)
      · intro i i' h
        have hii : (i : ℕ) + 1 ≤ i' := h
        have hP : ((i : ℕ) + 1) * (bandLen M D + 2) ≤ (i' : ℕ) * (bandLen M D + 2) :=
          Nat.mul_le_mul_right _ hii
        have hj := (hjf i).1
        have hexp : ((i : ℕ) + 1) * (bandLen M D + 2) = (i : ℕ) * (bandLen M D + 2) + (bandLen M D + 2) := by
          ring
        omega
      · intro i
        have hiM : (i : ℕ) ≤ M := Nat.lt_succ_iff.mp i.isLt
        have hP : (i : ℕ) * (bandLen M D + 2) ≤ M * (bandLen M D + 2) := Nat.mul_le_mul_right _ hiM
        have hj := (hjf i).1
        rw [hBL]
        constructor <;> omega

end P2Map

namespace UU9

variable {p K M' : ℕ}

/-- $T_l := a_{x_l \bmod N}\lambda_l(x)$. -/
def Tq (G : P2Map p K M') (N : ℕ) (a : ℕ → ℕ) (x l : ℕ) : ℚ := (a (G.step^[l] x % N) : ℚ) * G.lam x l

lemma lam_succ (G : P2Map p K M') (u l : ℕ) :
    G.lam u (l + 1) = G.lam u l * G.slope (G.cls (G.step^[l] u)) := by
  unfold P2Map.lam
  rw [Finset.prod_range_succ]

lemma lam_zero (G : P2Map p K M') (u : ℕ) : G.lam u 0 = 1 := by
  simp [P2Map.lam]

/-- The coefficients of (a″) are at least 1 on the representatives of the classes $\bmod N$ (from the finite fibres). -/
lemma a_pos (N : ℕ) (a c : ℕ → ℕ) (hN0 : 0 < N)
    (hfib : ∀ v, (P2Map.affMod N a c ⁻¹' {v}).Finite) : ∀ r, r < N → 1 ≤ a r := by
  intro r hr
  by_contra h0
  have ha0 : a r = 0 := by omega
  have hinj : Function.Injective (fun k : ℕ => r + N * k) := by
    intro k1 k2 hk
    simp only at hk
    exact Nat.eq_of_mul_eq_mul_left hN0 (Nat.add_left_cancel hk)
  have hmem : ∀ k : ℕ, (fun k : ℕ => r + N * k) k ∈ P2Map.affMod N a c ⁻¹' {c r} := by
    intro k
    simp only [Set.mem_preimage, Set.mem_singleton_iff, P2Map.affMod]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, ha0]
    simp
  exact (Set.infinite_of_injective_forall_mem hinj hmem) (hfib (c r))

/-- Each step of an orbit is an edge of $\Gamma_N$, and `edge_ineq` applies. -/
lemma edge_at (G : P2Map p K M') (N : ℕ) (a c : ℕ → ℕ) (F : Finset ℕ)
    (hF : ∀ n, 1 ≤ n → n ∉ F → P2Map.affMod N a c (G.step n) < P2Map.affMod N a c n)
    (hN : 0 < N ∧ p ^ K * M' ∣ N) (x : ℕ) (hx : 1 ≤ x) (l : ℕ) :
    a (G.step^[l + 1] x % N) * (G.br (G.cls (G.step^[l] x))).A ≤
      (G.br (G.cls (G.step^[l] x))).d * a (G.step^[l] x % N) := by
  have he : G.FineEdge N (G.step^[l] x % N) (G.step^[l + 1] x % N) :=
    ⟨G.step^[l] x, G.iterate_pos x hx l, rfl, by rw [Function.iterate_succ_apply']⟩
  have := G.edge_ineq N a c F hF hN _ _ he
  rwa [cls_mod G N _ hN.2] at this

lemma Tq_succ (G : P2Map p K M') (N : ℕ) (a : ℕ → ℕ) (x l : ℕ) :
    Tq G N a x (l + 1) = (a (G.step^[l + 1] x % N) : ℚ) * G.lam x l *
      ((G.br (G.cls (G.step^[l] x))).A : ℚ) / ((G.br (G.cls (G.step^[l] x))).d : ℚ) := by
  unfold Tq
  rw [lam_succ]
  unfold P2Map.slope
  ring

lemma Tq_succ_le (G : P2Map p K M') (N : ℕ) (a c : ℕ → ℕ) (F : Finset ℕ)
    (hF : ∀ n, 1 ≤ n → n ∉ F → P2Map.affMod N a c (G.step n) < P2Map.affMod N a c n)
    (hN : 0 < N ∧ p ^ K * M' ∣ N) (x : ℕ) (hx : 1 ≤ x) (l : ℕ) :
    Tq G N a x (l + 1) ≤ Tq G N a x l := by
  have hE := edge_at G N a c F hF hN x hx l
  rw [Tq_succ]
  have hd : (0 : ℚ) < ((G.br (G.cls (G.step^[l] x))).d : ℚ) := by
    exact_mod_cast (G.F2 _).1
  have hlam := G.lam_pos x l
  rw [div_le_iff₀ hd]
  have hE' : ((a (G.step^[l + 1] x % N) : ℕ) : ℚ) * ((G.br (G.cls (G.step^[l] x))).A : ℚ) ≤
      ((G.br (G.cls (G.step^[l] x))).d : ℚ) * ((a (G.step^[l] x % N) : ℕ) : ℚ) := by
    exact_mod_cast hE
  unfold Tq
  nlinarith

lemma Tq_antitone (G : P2Map p K M') (N : ℕ) (a c : ℕ → ℕ) (F : Finset ℕ)
    (hF : ∀ n, 1 ≤ n → n ∉ F → P2Map.affMod N a c (G.step n) < P2Map.affMod N a c n)
    (hN : 0 < N ∧ p ^ K * M' ∣ N) (x : ℕ) (hx : 1 ≤ x) :
    ∀ l l', l ≤ l' → Tq G N a x l' ≤ Tq G N a x l := by
  intro l l' hll'
  induction l', hll' using Nat.le_induction with
  | base => exact le_refl _
  | succ n _ ih => exact le_trans (Tq_succ_le G N a c F hF hN x hx n) ih

/-- A strictly decreasing step lowers $qT$ by at least 1 ($q = Ma_{\max}$, $T_l \ge 1$). -/
lemma Tq_strict (G : P2Map p K M') (N : ℕ) (a c : ℕ → ℕ) (F : Finset ℕ)
    (hF : ∀ n, 1 ≤ n → n ∉ F → P2Map.affMod N a c (G.step n) < P2Map.affMod N a c n)
    (hN : 0 < N ∧ p ^ K * M' ∣ N) (x : ℕ) (hx : 1 ≤ x) (amax : ℕ)
    (hale : ∀ r, r < N → a r ≤ amax) (l : ℕ)
    (h1 : 1 ≤ Tq G N a x l) (hlt : Tq G N a x (l + 1) < Tq G N a x l) :
    ((p ^ K * M' * amax : ℕ) : ℚ) * Tq G N a x (l + 1) + 1 ≤
      ((p ^ K * M' * amax : ℕ) : ℚ) * Tq G N a x l := by
  have hE := edge_at G N a c F hF hN x hx l
  have hne : a (G.step^[l + 1] x % N) * (G.br (G.cls (G.step^[l] x))).A ≠
      (G.br (G.cls (G.step^[l] x))).d * a (G.step^[l] x % N) := by
    intro heq
    have hd : ((G.br (G.cls (G.step^[l] x))).d : ℚ) ≠ 0 := by
      have := (G.F2 (G.cls (G.step^[l] x))).1
      exact_mod_cast (show (G.br (G.cls (G.step^[l] x))).d ≠ 0 by omega)
    have heq' : ((a (G.step^[l + 1] x % N) : ℕ) : ℚ) * ((G.br (G.cls (G.step^[l] x))).A : ℚ) =
        ((G.br (G.cls (G.step^[l] x))).d : ℚ) * ((a (G.step^[l] x % N) : ℕ) : ℚ) := by
      exact_mod_cast heq
    rw [Tq_succ] at hlt
    unfold Tq at hlt
    have : (a (G.step^[l + 1] x % N) : ℚ) * G.lam x l * ((G.br (G.cls (G.step^[l] x))).A : ℚ) /
        ((G.br (G.cls (G.step^[l] x))).d : ℚ) = (a (G.step^[l] x % N) : ℚ) * G.lam x l := by
      field_simp
      linear_combination G.lam x l * heq'
    linarith
  have hst : a (G.step^[l + 1] x % N) * (G.br (G.cls (G.step^[l] x))).A + 1 ≤
      (G.br (G.cls (G.step^[l] x))).d * a (G.step^[l] x % N) := by omega
  -- name the quantities
  obtain ⟨a1, ha1⟩ : ∃ v, v = a (G.step^[l + 1] x % N) := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ v, v = a (G.step^[l] x % N) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ v, v = (G.br (G.cls (G.step^[l] x))).A := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ v, v = (G.br (G.cls (G.step^[l] x))).d := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by rw [hd]; exact (G.F2 _).1
  have hdM : d ≤ p ^ K * M' := by
    rw [hd]; exact Nat.le_of_dvd G.M_pos (G.F2 _).2
  have ha0m : a0 ≤ amax := by rw [ha0]; exact hale _ (Nat.mod_lt _ hN.1)
  rw [← ha1, ← ha0, ← hA, ← hd] at hst
  have hT1 : 1 ≤ (a0 : ℚ) * G.lam x l := by unfold Tq at h1; rw [← ha0] at h1; exact h1
  rw [Tq_succ]
  unfold Tq
  rw [← ha1, ← ha0, ← hA, ← hd]
  have hlam := G.lam_pos x l
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd1
  have hst' : (a1 : ℚ) * (A : ℚ) + 1 ≤ (d : ℚ) * (a0 : ℚ) := by exact_mod_cast hst
  have hdM' : (d : ℚ) ≤ ((p ^ K * M' : ℕ) : ℚ) := by exact_mod_cast hdM
  have ha0m' : (a0 : ℚ) ≤ (amax : ℚ) := by exact_mod_cast ha0m
  push_cast
  push_cast at hdM'
  set Mq : ℚ := (p : ℚ) ^ K * (M' : ℚ) with hMq
  set lm0 := G.lam x l
  have hMq0 : 0 ≤ Mq := by positivity
  -- $d \le M \cdot a_{\max}\lambda$
  have hamlm : 1 ≤ (amax : ℚ) * lm0 := le_trans hT1 (mul_le_mul_of_nonneg_right ha0m' hlam.le)
  have key2 : (d : ℚ) ≤ Mq * (amax : ℚ) * lm0 := by
    calc (d : ℚ) ≤ Mq := hdM'
      _ = Mq * 1 := by ring
      _ ≤ Mq * ((amax : ℚ) * lm0) := mul_le_mul_of_nonneg_left hamlm hMq0
      _ = Mq * (amax : ℚ) * lm0 := by ring
  have key1 : (Mq * (amax : ℚ) * lm0) * ((a1 : ℚ) * (A : ℚ)) ≤
      (Mq * (amax : ℚ) * lm0) * ((d : ℚ) * (a0 : ℚ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have key3 : (Mq * (amax : ℚ) * lm0) * ((a1 : ℚ) * (A : ℚ)) ≤
      (d : ℚ) * (Mq * (amax : ℚ) * ((a0 : ℚ) * lm0) - 1) := by
    nlinarith
  have heq : Mq * (amax : ℚ) * ((a1 : ℚ) * lm0 * (A : ℚ) / (d : ℚ)) =
      ((Mq * (amax : ℚ) * lm0) * ((a1 : ℚ) * (A : ℚ))) / (d : ℚ) := by ring
  rw [heq, div_add_one (ne_of_gt hdq), div_le_iff₀ hdq]
  nlinarith

/-- $T$ is constant on one of the $n_b$ segments of length $B$ (a strict decrease lowers $qT$ by at least 1, $qT_0 \le n_b$, $T_L > 0$). -/
lemma block_exists (T : ℕ → ℚ) (q : ℚ) (hq : 0 < q) (nb B : ℕ)
    (hanti : ∀ l l', l ≤ l' → T l' ≤ T l)
    (hstrict : ∀ l, l < nb * B → T (l + 1) < T l → q * T (l + 1) + 1 ≤ q * T l)
    (h0 : q * T 0 ≤ nb) (hL : 0 < T (nb * B)) :
    ∃ i, i < nb ∧ ∀ j, j < B → T (i * B + j + 1) = T (i * B + j) := by
  by_contra hne
  push Not at hne
  have hind : ∀ i, i ≤ nb → q * T (i * B) + i ≤ q * T 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      obtain ⟨j, hj, hjne⟩ := hne i (by omega)
      have hlt : T (i * B + j + 1) < T (i * B + j) :=
        lt_of_le_of_ne (hanti _ _ (by omega)) hjne
      have hP : (i + 1) * B ≤ nb * B := Nat.mul_le_mul_right _ hi
      have hexp : (i + 1) * B = i * B + B := by ring
      have hs := hstrict (i * B + j) (by omega) hlt
      have h1 : T ((i + 1) * B) ≤ T (i * B + j + 1) := hanti _ _ (by omega)
      have h2 : T (i * B + j) ≤ T (i * B) := hanti _ _ (by omega)
      have h1' := mul_le_mul_of_nonneg_left h1 hq.le
      have h2' := mul_le_mul_of_nonneg_left h2 hq.le
      push_cast
      linarith
  have := hind nb le_rfl
  have hqL : 0 < q * T (nb * B) := mul_pos hq hL
  linarith

/-- On a constant segment, from the head $u$ of the segment, $\lambda_j(u)\,a_{u_j} = a_u$. -/
lemma rel_of_const (G : P2Map p K M') (N : ℕ) (a : ℕ → ℕ) (x n0 B : ℕ)
    (hc : ∀ j, j ≤ B → Tq G N a x (n0 + j) = Tq G N a x n0) :
    ∀ j, j ≤ B → G.lam (G.step^[n0] x) j * (a (G.step^[j] (G.step^[n0] x) % N) : ℚ) =
      (a (G.step^[n0] x % N) : ℚ) := by
  intro j hj
  have h := hc j hj
  unfold Tq at h
  rw [G.lam_add x n0 j, show n0 + j = j + n0 from Nat.add_comm _ _, Function.iterate_add_apply] at h
  have hlam := G.lam_pos x n0
  have : G.lam x n0 * (G.lam (G.step^[n0] x) j * (a (G.step^[j] (G.step^[n0] x) % N) : ℚ)) =
      G.lam x n0 * (a (G.step^[n0] x % N) : ℚ) := by linear_combination h
  exact mul_left_cancel₀ hlam.ne' this

lemma coprime_dqProd_p (G : P2Map p K M') (u l : ℕ) : Nat.Coprime (G.dqProd u l) p :=
  Nat.Coprime.prod_left fun _ _ => Nat.Coprime.coprime_dvd_left (G.dq_dvd _) G.copM'.symm

lemma dqProd_pos (G : P2Map p K M') (u l : ℕ) : 0 < G.dqProd u l :=
  Finset.prod_pos fun _ _ => Nat.pos_of_dvd_of_pos (G.dq_dvd _) (by have := G.two_le_M'; omega)

/-- If the ratio is 1, the level lies in the band $[-a_{\max}, a_{\max}]$ (`lam_decomp` and `ratio_dvd`). -/
lemma lev_bound (G : P2Map p K M') (u j a0 aj amax : ℕ) (ha0 : 1 ≤ a0) (haj : 1 ≤ aj)
    (ha0m : a0 ≤ amax) (hajm : aj ≤ amax) (h : G.lam u j * (aj : ℚ) = a0) :
    -(amax : ℤ) ≤ G.lev u j ∧ G.lev u j ≤ amax := by
  rw [G.lam_decomp] at h
  have hPD := dqProd_pos G u j
  have hPDq : ((G.dqProd u j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hPD.ne'
  have hcop := G.coprime_apProd_dqProd u j
  have hPDp := coprime_dqProd_p G u j
  have hp2 : 2 ≤ p := G.prime.two_le
  have hpow : ∀ Δ : ℕ, p ^ Δ ≤ amax → (Δ : ℤ) ≤ amax := by
    intro Δ hΔ
    have h2 : 2 ^ Δ ≤ p ^ Δ := Nat.pow_le_pow_left hp2 Δ
    have h3 : Δ < 2 ^ Δ := Nat.lt_two_pow_self
    omega
  rcases le_or_gt 0 (G.lev u j) with he | he
  · obtain ⟨Δ, hΔ⟩ := Int.eq_ofNat_of_zero_le he
    rw [hΔ, zpow_natCast] at h
    have h' : p ^ Δ * G.apProd u j * aj = G.dqProd u j * a0 := by
      have : ((p ^ Δ * G.apProd u j * aj : ℕ) : ℚ) = ((G.dqProd u j * a0 : ℕ) : ℚ) := by
        push_cast
        rw [div_mul_eq_mul_div, div_eq_iff hPDq] at h
        linear_combination h
      exact_mod_cast this
    obtain ⟨-, -, hdvd⟩ := P2Map.ratio_dvd p (G.apProd u j) (G.dqProd u j) a0 aj Δ G.prime hcop hPDp h'
    have := hpow Δ (le_trans (Nat.le_of_dvd ha0 hdvd) ha0m)
    constructor <;> omega
  · obtain ⟨Δ, hΔ⟩ := Int.exists_eq_neg_ofNat he.le
    rw [hΔ, zpow_neg, zpow_natCast] at h
    have hpq : ((p : ℚ) ^ Δ) ≠ 0 := by
      have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast G.prime.pos
      positivity
    have h' : p ^ Δ * G.dqProd u j * a0 = G.apProd u j * aj := by
      have : ((p ^ Δ * G.dqProd u j * a0 : ℕ) : ℚ) = ((G.apProd u j * aj : ℕ) : ℚ) := by
        push_cast
        field_simp at h
        linear_combination -h
      exact_mod_cast this
    have hA' : Nat.Coprime (G.dqProd u j) (p * G.apProd u j) :=
      Nat.Coprime.mul_right hPDp (Nat.Coprime.coprime_mul_left_right hcop).symm
    have hD' : Nat.Coprime (G.apProd u j) p := Nat.Coprime.coprime_mul_right_right hcop
    obtain ⟨-, -, hdvd⟩ := P2Map.ratio_dvd p (G.dqProd u j) (G.apProd u j) aj a0 Δ G.prime hA' hD' h'
    have := hpow Δ (le_trans (Nat.le_of_dvd haj hdvd) hajm)
    constructor <;> omega

lemma bandLen_ge (M D : ℕ) : M ≤ P2Map.bandLen M D := by
  cases D with
  | zero => simp [P2Map.bandLen]
  | succ D => simp only [P2Map.bandLen]; omega

end UU9

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

lemma lamMax_lt_one_of_condA''Mod (N : ℕ) (h : G.CondA''Mod N) : ∃ L, 1 ≤ L ∧ G.LamMax L < 1 := by
  have hR := G.condR_of_condA''Mod N h
  obtain ⟨hN0, hMN, a, c, hfib, F, hF⟩ := h
  have hN : 0 < N ∧ p ^ K * M' ∣ N := ⟨hN0, hMN⟩
  have ha1 := UU9.a_pos N a c hN0 hfib
  obtain ⟨amax, hamax⟩ : ∃ v, v = ∑ r ∈ Finset.range N, a r := ⟨_, rfl⟩
  have hale : ∀ r, r < N → a r ≤ amax := fun r hr => by
    rw [hamax]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
  have hamax1 : 1 ≤ amax := le_trans (ha1 0 hN0) (hale 0 hN0)
  have hM0 : 0 < p ^ K * M' := G.M_pos
  obtain ⟨B, hB⟩ : ∃ v, v = bandLen N (2 * amax) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; exact le_trans hN0 (UU9.bandLen_ge N _)
  obtain ⟨q, hq⟩ : ∃ v, v = p ^ K * M' * amax := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.mul_pos hM0 hamax1
  obtain ⟨nb, hnb⟩ : ∃ v, v = q * amax := ⟨_, rfl⟩
  have hnb1 : 1 ≤ nb := by rw [hnb]; exact Nat.mul_pos hq1 hamax1
  refine ⟨nb * B, Nat.mul_pos hnb1 hB1, ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨x, hx1, -, hxL⟩ := (G.lamMax_spec (nb * B)).2
  have hanti := UU9.Tq_antitone G N a c F hF hN x hx1
  have hTL : 1 ≤ UU9.Tq G N a x (nb * B) := by
    unfold UU9.Tq
    rw [hxL]
    have : (1 : ℚ) ≤ (a (G.step^[nb * B] x % N) : ℚ) := by
      exact_mod_cast ha1 _ (Nat.mod_lt _ hN0)
    have h0 : (0 : ℚ) ≤ G.LamMax (nb * B) := le_trans zero_le_one hge
    nlinarith
  have hqq : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq1
  have hT0 : (q : ℚ) * UU9.Tq G N a x 0 ≤ (nb : ℚ) := by
    unfold UU9.Tq
    rw [UU9.lam_zero, Function.iterate_zero_apply, mul_one, hnb]
    push_cast
    have : (a (x % N) : ℚ) ≤ (amax : ℚ) := by exact_mod_cast hale _ (Nat.mod_lt _ hN0)
    exact mul_le_mul_of_nonneg_left this hqq.le
  obtain ⟨i, hi, hconst⟩ := UU9.block_exists (UU9.Tq G N a x) (q : ℚ) hqq nb B hanti
    (fun l hl hlt => by
      have := UU9.Tq_strict G N a c F hF hN x hx1 amax hale l
        (le_trans hTL (hanti _ _ hl.le)) hlt
      rw [← hq] at this
      exact this)
    hT0 (lt_of_lt_of_le zero_lt_one hTL)
  -- $T$ is constant on the segment
  have hc2 : ∀ j, j ≤ B → UU9.Tq G N a x (i * B + j) = UU9.Tq G N a x (i * B) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [← Nat.add_assoc, hconst j (by omega), ih (by omega)]
  have hrel := UU9.rel_of_const G N a x (i * B) B hc2
  have hu1 : 1 ≤ G.step^[i * B] x := G.iterate_pos x hx1 _
  -- the band of levels
  have hlev : ∀ j, j ≤ B → -(amax : ℤ) ≤ G.lev (G.step^[i * B] x) j ∧
      G.lev (G.step^[i * B] x) j ≤ amax := by
    intro j hj
    exact UU9.lev_bound G _ j _ _ amax (ha1 _ (Nat.mod_lt _ hN0)) (ha1 _ (Nat.mod_lt _ hN0))
      (hale _ (Nat.mod_lt _ hN0)) (hale _ (Nat.mod_lt _ hN0)) (hrel j hj)
  -- band pigeonhole (classes $\bmod N$)
  obtain ⟨l, l', -, hll', hl'B, hcl, hιl, hmin⟩ := band_pigeonhole N (2 * amax) 0 (-(amax : ℤ))
    (G.lev (G.step^[i * B] x)) (fun j => ⟨G.step^[j] (G.step^[i * B] x) % N, Nat.mod_lt _ hN0⟩)
    (by
      intro l _ hl
      rw [Nat.zero_add, ← hB] at hl
      obtain ⟨h1, h2⟩ := hlev l hl
      push_cast
      constructor <;> omega)
  rw [Nat.zero_add, ← hB] at hl'B
  have hmodeq : G.step^[l] (G.step^[i * B] x) % N = G.step^[l'] (G.step^[i * B] x) % N := by
    have := congrArg Fin.val hcl
    simpa using this
  -- a neutral loop
  apply G.not_condR_of_neutral _ hR
  refine ⟨G.step^[l] (G.step^[i * B] x), l' - l, G.iterate_pos _ hu1 _, ⟨by omega, ?_, ?_⟩, ?_⟩
  · intro j hj1 hj2
    have hadd := G.lev_add (G.step^[i * B] x) l j
    have := hmin (l + j) (by omega) (by omega)
    linarith
  · rw [← Function.iterate_add_apply, show l' - l + l = l' by omega]
    exact UU9.cls_eq_of_mod G N _ _ hMN hmodeq.symm
  · have hadd := G.lam_add (G.step^[i * B] x) l (l' - l)
    rw [show l + (l' - l) = l' by omega] at hadd
    have hr1 := hrel l (by omega)
    have hr2 := hrel l' hl'B
    rw [hmodeq] at hr1
    have hpos : (0 : ℚ) < (a (G.step^[l'] (G.step^[i * B] x) % N) : ℚ) := by
      exact_mod_cast ha1 _ (Nat.mod_lt _ hN0)
    have heq : G.lam (G.step^[i * B] x) l = G.lam (G.step^[i * B] x) l' := by
      have : G.lam (G.step^[i * B] x) l * (a (G.step^[l'] (G.step^[i * B] x) % N) : ℚ) =
          G.lam (G.step^[i * B] x) l' * (a (G.step^[l'] (G.step^[i * B] x) % N) : ℚ) := by
        rw [hr1, hr2]
      exact mul_right_cancel₀ hpos.ne' this
    have hlpos := G.lam_pos (G.step^[i * B] x) l
    rw [hadd] at heq
    have : G.lam (G.step^[i * B] x) l * G.lam (G.step^[l] (G.step^[i * B] x)) (l' - l) =
        G.lam (G.step^[i * B] x) l * 1 := by rw [mul_one]; exact heq.symm
    exact mul_left_cancel₀ hlpos.ne' this

end P2Map

end Collatz.Buchi.R3.R5A
