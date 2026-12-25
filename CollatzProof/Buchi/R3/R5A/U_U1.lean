/-
Module `U_U1` of R5A.
Lemma 1′, and the fact that the quantities are functions of the class ((L1b)).
Uses the lemmas of `U_U0`; `M_pos` is not used.
-/
import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.F7.Main
import CollatzProof.Buchi.R3.R5A.U_U0

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU1

variable {p K M' : ℕ} (G : P2Map p K M')

/-- $d'_s \ge 1$. -/
lemma dq_pos (s : Fin (p ^ K * M')) : 1 ≤ G.dq s := by
  have hd := (G.F2 s).1
  have h : p ^ padicValNat p (G.br s).d * ((G.br s).d / p ^ padicValNat p (G.br s).d) = (G.br s).d :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  unfold P2Map.dq
  rcases Nat.eq_zero_or_pos ((G.br s).d / p ^ padicValNat p (G.br s).d) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

/-- $D'_l \ne 0$. -/
lemma dqProd_ne_zero (u l : ℕ) : G.dqProd u l ≠ 0 := by
  unfold P2Map.dqProd
  refine Finset.prod_ne_zero_iff.mpr fun m _ => ?_
  have := dq_pos G (G.cls (G.step^[m] u))
  omega

/-- $D'_l \mid M'^l$. -/
lemma dqProd_dvd (u l : ℕ) : G.dqProd u l ∣ M' ^ l := by
  unfold P2Map.dqProd
  have h := Finset.prod_dvd_prod_of_dvd (s := Finset.range l)
    (fun m => G.dq (G.cls (G.step^[m] u))) (fun _ => M') (fun m _ => G.dq_dvd _)
  simpa [Finset.prod_const, Finset.card_range] using h

/-- If $l + 1 \le n$, then $M'D'_l \mid M'^n$. -/
lemma mul_dqProd_dvd (u l n : ℕ) (h : l + 1 ≤ n) : M' * G.dqProd u l ∣ M' ^ n := by
  have h1 : M' * G.dqProd u l ∣ M' ^ (l + 1) := by
    rw [pow_succ']
    exact mul_dvd_mul_left M' (dqProd_dvd G u l)
  exact dvd_trans h1 (pow_dvd_pow M' h)

/-- $\iota_l \ge -lK$. -/
lemma lev_ge (u l : ℕ) : -((l : ℤ) * (K : ℤ)) ≤ G.lev u l := by
  unfold P2Map.lev
  have h : ∑ m ∈ Finset.range l, (-(K : ℤ)) ≤ ∑ m ∈ Finset.range l, G.iota (G.cls (G.step^[m] u)) :=
    Finset.sum_le_sum fun m _ => G.iota_ge _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

/-- If the sequences of classes agree below $i$, the levels agree. -/
lemma lev_eq_of_cls (u u' i : ℕ) (h : ∀ l < i, G.cls (G.step^[l] u') = G.cls (G.step^[l] u)) :
    G.lev u' i = G.lev u i := by
  unfold P2Map.lev
  exact Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl)]

/-- If the sequences of classes agree below $i$, the slopes agree. -/
lemma lam_eq_of_cls (u u' i : ℕ) (h : ∀ l < i, G.cls (G.step^[l] u') = G.cls (G.step^[l] u)) :
    G.lam u' i = G.lam u i := by
  unfold P2Map.lam
  exact Finset.prod_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl)]

/-- Congruence modulo $M$ implies the same class. -/
lemma cls_eq_of_modEq {x y : ℕ} (h : Nat.ModEq (p ^ K * M') x y) : G.cls x = G.cls y := by
  unfold P2Map.cls
  exact Fin.ext h

/-- Formula for the difference after one step: for positive points $x, x'$ of the same class, $g(x) - g(x') = (A_s/d_s)(x - x')$. -/
lemma step_diff (x x' : ℕ) (hx : 1 ≤ x) (hx' : 1 ≤ x') (h : G.cls x' = G.cls x) :
    ((G.step x : ℕ) : ℚ) - ((G.step x' : ℕ) : ℚ) = G.slope (G.cls x) * ((x : ℚ) - (x' : ℚ)) := by
  have e1 := (G.step_spec x hx).1
  have e2 := (G.step_spec x' hx').1
  rw [h] at e2
  have hd0 : (G.br (G.cls x)).d ≠ 0 := by have := (G.F2 (G.cls x)).1; omega
  have hd : ((G.br (G.cls x)).d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have q1 : ((G.br (G.cls x)).d : ℚ) * ((G.step x : ℕ) : ℚ) =
      ((G.br (G.cls x)).A : ℚ) * (x : ℚ) + ((G.br (G.cls x)).b : ℚ) := by exact_mod_cast e1
  have q2 : ((G.br (G.cls x)).d : ℚ) * ((G.step x' : ℕ) : ℚ) =
      ((G.br (G.cls x)).A : ℚ) * (x' : ℚ) + ((G.br (G.cls x)).b : ℚ) := by exact_mod_cast e2
  unfold P2Map.slope
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  linear_combination q1 - q2

/-- Induction step of Lemma 1′: if the difference is $p^{\iota}P/D\cdot(u - u')$ with $\iota \ge -N_p$, $M'D \mid Q$, and
$u \equiv u' \pmod{p^{K+N_p}Q}$, then $x \equiv x' \pmod M$. -/
lemma cls_eq_of_diff (ι : ℤ) (Np Q D P x x' u u' : ℕ) (hD : D ≠ 0) (hι : -(Np : ℤ) ≤ ι)
    (hQ : M' * D ∣ Q) (hc : Nat.ModEq (p ^ (K + Np) * Q) u u')
    (hdiff : (x : ℚ) - (x' : ℚ) = (p : ℚ) ^ ι * (P : ℚ) / (D : ℚ) * ((u : ℚ) - (u' : ℚ))) :
    G.cls x' = G.cls x := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast G.prime.ne_zero
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 hc
  obtain ⟨c, hcQ⟩ := hQ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ι + Np := ⟨(ι + Np).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hkq : (u' : ℚ) - (u : ℚ) = (p : ℚ) ^ (K + Np) * ((M' : ℚ) * (D : ℚ) * (c : ℚ)) * (k : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hk
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul] at this
    rw [this, hcQ]; push_cast; ring
  have hzp : (p : ℚ) ^ ι * (p : ℚ) ^ (K + Np) = (p : ℚ) ^ n * (p : ℚ) ^ K := by
    rw [← zpow_natCast (p : ℚ) (K + Np), ← zpow_natCast (p : ℚ) n, ← zpow_natCast (p : ℚ) K,
      ← zpow_add₀ hp0, ← zpow_add₀ hp0]
    congr 1
    push_cast
    omega
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hq : (x' : ℚ) - (x : ℚ) =
      ((p ^ K * M' : ℕ) : ℚ) * ((p : ℚ) ^ n * (P : ℚ) * (c : ℚ) * (k : ℚ)) := by
    have e : (x' : ℚ) - (x : ℚ) = (p : ℚ) ^ ι * (P : ℚ) / (D : ℚ) * ((u' : ℚ) - (u : ℚ)) := by
      linear_combination (-1 : ℚ) * hdiff
    rw [e, hkq]
    push_cast
    field_simp
    linear_combination ((P : ℚ) * (M' : ℚ) * (c : ℚ) * (k : ℚ)) * hzp
  have hz : ((x' : ℕ) : ℤ) - ((x : ℕ) : ℤ) =
      ((p ^ K * M' : ℕ) : ℤ) * ((p : ℤ) ^ n * (P : ℤ) * (c : ℤ) * k) := by
    exact_mod_cast hq
  have hmod : Nat.ModEq (p ^ K * M') x' x := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨-((p : ℤ) ^ n * (P : ℤ) * (c : ℤ) * k), ?_⟩
    linear_combination (-1 : ℤ) * hz
  exact cls_eq_of_modEq G hmod

end UU1

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U1` Lemma 1′ and functions of the class -/

/-- Lemma 1′ (the proof of `lemma1p_stmt` itself). -/
lemma lemma1p (Np Q i u u' : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (hQ : ∀ l < i, M' * G.dqProd u l ∣ Q) (hN : ∀ l < i, -(Np : ℤ) ≤ G.lev u l)
    (hc : Nat.ModEq (p ^ (K + Np) * Q) u u') :
    (∀ l < i, G.cls (G.step^[l] u') = G.cls (G.step^[l] u)) ∧
    (∀ l ≤ i, ((G.step^[l] u : ℕ) : ℚ) - ((G.step^[l] u' : ℕ) : ℚ) = G.lam u l * ((u : ℚ) - (u' : ℚ))) := by
  have key : ∀ l, l ≤ i → (∀ m < l, G.cls (G.step^[m] u') = G.cls (G.step^[m] u)) ∧
      ((G.step^[l] u : ℕ) : ℚ) - ((G.step^[l] u' : ℕ) : ℚ) = G.lam u l * ((u : ℚ) - (u' : ℚ)) := by
    intro l
    induction l with
    | zero =>
      intro _
      exact ⟨fun m hm => absurd hm (Nat.not_lt_zero _), by simp [lam]⟩
    | succ l ih =>
      intro hl
      have hli : l < i := by omega
      obtain ⟨hcl, hdiff⟩ := ih (by omega)
      have hcls : G.cls (G.step^[l] u') = G.cls (G.step^[l] u) := by
        refine UU1.cls_eq_of_diff G (G.lev u l) Np Q (G.dqProd u l) (G.apProd u l)
          (G.step^[l] u) (G.step^[l] u') u u' (UU1.dqProd_ne_zero G u l) (hN l hli) (hQ l hli) hc ?_
        rw [hdiff, G.lam_decomp]
      refine ⟨fun m hm => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact hcl m hm
        · exact hcls
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          UU1.step_diff G _ _ (G.iterate_pos u hu l) (G.iterate_pos u' hu' l) hcls, hdiff]
        have hl1 : G.lam u (l + 1) = G.lam u l * G.slope (G.cls (G.step^[l] u)) := by
          simp [lam, Finset.prod_range_succ]
        rw [hl1]
        ring
  exact ⟨fun l hl => (key (l + 1) hl).1 l (Nat.lt_succ_self l), fun l hl => (key l hl).2⟩

/-- Modulo $M^L$, the branches of $L$ steps are determined. -/
lemma cls_det_pow (L u u' : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (hc : Nat.ModEq ((p ^ K * M') ^ L) u u') :
    ∀ l < L, G.cls (G.step^[l] u') = G.cls (G.step^[l] u) := by
  rcases L with _ | L
  · intro l hl; exact absurd hl (Nat.not_lt_zero _)
  · have hc' : Nat.ModEq (p ^ (K + L * K) * M' ^ (L + 1)) u u' := by
      have e : (p ^ K * M') ^ (L + 1) = p ^ (K + L * K) * M' ^ (L + 1) := by
        rw [mul_pow, ← pow_mul]
        congr 2
        ring
      rwa [e] at hc
    refine (G.lemma1p (L * K) (M' ^ (L + 1)) (L + 1) u u' hu hu'
      (fun l hl => UU1.mul_dqProd_dvd G u l (L + 1) hl) (fun l hl => ?_) hc').1
    have h := UU1.lev_ge G u l
    have hle : (l : ℤ) * (K : ℤ) ≤ (L : ℤ) * (K : ℤ) := by
      have : l * K ≤ L * K := Nat.mul_le_mul_right K (by omega)
      exact_mod_cast this
    push_cast
    linarith

lemma lam_congr (L u u' : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (hc : Nat.ModEq ((p ^ K * M') ^ L) u u') : G.lam u L = G.lam u' L ∧ G.lev u L = G.lev u' L := by
  have h := G.cls_det_pow L u u' hu hu' hc
  exact ⟨(UU1.lam_eq_of_cls G u u' L h).symm, (UU1.lev_eq_of_cls G u u' L h).symm⟩

lemma lamMax_spec (L : ℕ) :
    (∀ x, 1 ≤ x → G.lam x L ≤ G.LamMax L) ∧
      ∃ x, 1 ≤ x ∧ x ≤ (p ^ K * M') ^ L ∧ G.lam x L = G.LamMax L := by
  have hN : 0 < (p ^ K * M') ^ L :=
    pow_pos (Nat.mul_pos (pow_pos G.prime.pos K) (by have := G.two_le_M'; omega)) L
  have hne : (Finset.range ((p ^ K * M') ^ L)).Nonempty := ⟨0, Finset.mem_range.mpr hN⟩
  have hdef : G.LamMax L = (Finset.range ((p ^ K * M') ^ L)).sup' hne (fun n => G.lam (n + 1) L) := rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · set n := (x - 1) % (p ^ K * M') ^ L with hn
    have hmem : n ∈ Finset.range ((p ^ K * M') ^ L) := Finset.mem_range.mpr (Nat.mod_lt _ hN)
    have hmod : Nat.ModEq ((p ^ K * M') ^ L) (n + 1) x := by
      have := (Nat.mod_modEq (x - 1) ((p ^ K * M') ^ L)).add_right 1
      rwa [Nat.sub_add_cancel hx] at this
    rw [← (G.lam_congr L (n + 1) x (Nat.le_add_left 1 n) hx hmod).1, hdef]
    exact Finset.le_sup' (fun n => G.lam (n + 1) L) hmem
  · obtain ⟨n, hn, hval⟩ := Finset.exists_mem_eq_sup' hne (fun n => G.lam (n + 1) L)
    refine ⟨n + 1, by omega, Finset.mem_range.1 hn, ?_⟩
    rw [hdef, hval]

lemma lamMax_pos (L : ℕ) : 0 < G.LamMax L :=
  lt_of_lt_of_le (G.lam_pos 1 L) ((G.lamMax_spec L).1 1 le_rfl)

lemma lamMax_submul (L L' : ℕ) : G.LamMax (L + L') ≤ G.LamMax L * G.LamMax L' := by
  obtain ⟨x, hx, -, hval⟩ := (G.lamMax_spec (L + L')).2
  rw [← hval, G.lam_add]
  exact mul_le_mul ((G.lamMax_spec L).1 x hx)
    ((G.lamMax_spec L').1 _ (G.iterate_pos x hx L)) (G.lam_pos _ _).le (G.lamMax_pos L).le

end P2Map

namespace UU1

variable {p K M' : ℕ} (G : P2Map p K M')

/-- One direction of `retLe_congr`. -/
lemma retLe_of (S u u' : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (hc : Nat.ModEq (p ^ K * M' ^ S) u u') (h : G.RetLe u S) : G.RetLe u' S := by
  classical
  have hex : ∃ s, 1 ≤ s ∧ G.lev u s < 0 := by
    obtain ⟨s, h1, -, h3⟩ := h
    exact ⟨s, h1, h3⟩
  obtain ⟨hs1, hs⟩ := Nat.find_spec hex
  have hsS : Nat.find hex ≤ S := by
    obtain ⟨s, h1, h2, h3⟩ := h
    exact le_trans (Nat.find_min' hex ⟨h1, h3⟩) h2
  have hnn : ∀ l < Nat.find hex, 0 ≤ G.lev u l := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp [P2Map.lev]
    · by_contra hneg
      exact Nat.find_min hex hl ⟨hl0, not_le.mp hneg⟩
  have hc' : Nat.ModEq (p ^ (K + 0) * M' ^ S) u u' := by rwa [Nat.add_zero]
  obtain ⟨hcl, -⟩ := G.lemma1p 0 (M' ^ S) (Nat.find hex) u u' hu hu'
    (fun l hl => mul_dqProd_dvd G u l S (by omega)) (fun l hl => by simpa using hnn l hl) hc'
  refine ⟨Nat.find hex, hs1, hsS, ?_⟩
  rw [lev_eq_of_cls G u u' _ hcl]
  exact hs

end UU1

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-- $\{\sigma \le S\}$ is a union of classes modulo $p^KM'^S$. -/
lemma retLe_congr (S u u' : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (hc : Nat.ModEq (p ^ K * M' ^ S) u u') : G.RetLe u S ↔ G.RetLe u' S :=
  ⟨UU1.retLe_of G S u u' hu hu' hc, UU1.retLe_of G S u' u hu' hu hc.symm⟩

/-- A nonnegative loop is a property of classes modulo $p^KM'^{t+1}$ (with the same slope). -/
lemma nonnegLoop_congr (u u' t : ℕ) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (hc : Nat.ModEq (p ^ K * M' ^ (t + 1)) u u') (h : G.NonnegLoopAt u t) :
    G.NonnegLoopAt u' t ∧ G.lam u' t = G.lam u t := by
  obtain ⟨ht, hnn, hloop⟩ := h
  have hc' : Nat.ModEq (p ^ (K + 0) * M' ^ (t + 1)) u u' := by rwa [Nat.add_zero]
  have hN : ∀ l < t + 1, -((0 : ℕ) : ℤ) ≤ G.lev u l := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp [lev]
    · simpa using hnn l hl0 (by omega)
  obtain ⟨hcl, -⟩ := G.lemma1p 0 (M' ^ (t + 1)) (t + 1) u u' hu hu'
    (fun l hl => UU1.mul_dqProd_dvd G u l (t + 1) (by omega)) hN hc'
  have hcl' : ∀ l ≤ t, ∀ m < l, G.cls (G.step^[m] u') = G.cls (G.step^[m] u) :=
    fun l hl m hm => hcl m (by omega)
  refine ⟨⟨ht, fun l hl1 hlt => ?_, ?_⟩, UU1.lam_eq_of_cls G u u' t (hcl' t le_rfl)⟩
  · rw [UU1.lev_eq_of_cls G u u' l (hcl' l hlt)]
    exact hnn l hl1 hlt
  · have h0 := hcl 0 (by omega)
    simp only [Function.iterate_zero, id_eq] at h0
    rw [hcl t (by omega), hloop, h0]

end P2Map

end Collatz.Buchi.R3.R5A
