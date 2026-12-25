import CollatzProof.Buchi.R3.H1.U_U6a

/-!
# `R3/H1`, module `U_U6b`

The coefficients, (c$_R$)⇒(a″), and contraction for a finer modulus ("$\phi$ is determined by a modulus", the coefficients, and the end of the written proof).
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H1.UU6b`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace UU6b

variable {p K : ℕ} (G : PMap p K)

lemma recT_strictMono (hall : G.AllSigmaFin) (n : ℕ) : StrictMono (G.recT n) :=
  strictMono_nat_of_lt_succ fun l => (G.recT_gap hall n l).1

/-- The positive representative of the class $s$ modulo $p^J$ ($s$ itself, or $p^J$ if $s = 0$). -/
def repJ (J : ℕ) (s : Fin (p ^ J)) : ℕ := if (s : ℕ) = 0 then p ^ J else s

include G in
lemma repJ_pos (J : ℕ) (s : Fin (p ^ J)) : 1 ≤ repJ (p := p) J s := by
  unfold repJ
  split_ifs with h
  · exact Nat.one_le_iff_ne_zero.mpr (pow_pos G.prime.pos J).ne'
  · omega

lemma repJ_mod (J : ℕ) (s : Fin (p ^ J)) : repJ (p := p) J s % p ^ J = (s : ℕ) := by
  unfold repJ
  split_ifs with h
  · rw [Nat.mod_self, h]
  · exact Nat.mod_eq_of_lt s.isLt

/-- If the classes modulo $p^J$ ($J \ge K$) agree, so do the classes modulo $p^K$. -/
lemma cls_of_clsJ (J : ℕ) (hJ : K ≤ J) (x : ℕ) : G.cls ((G.clsJ J x : Fin (p ^ J)) : ℕ) = G.cls x := by
  apply Fin.ext
  show (x % p ^ J) % p ^ K = x % p ^ K
  exact Nat.mod_mod_of_dvd x (pow_dvd_pow p hJ)

/-- The rational version of the one-step formula: $g(x) = (A x + b)/d$. -/
lemma step_q (x : ℕ) (hx : 1 ≤ x) :
    (G.step x : ℚ) = ((G.br (G.cls x)).A * (x : ℚ) + ((G.br (G.cls x)).b : ℚ)) / ((G.br (G.cls x)).d : ℚ) := by
  have h := (G.step_spec x hx).1
  have hd : (0 : ℚ) < ((G.br (G.cls x)).d : ℚ) := by exact_mod_cast (G.F2 (G.cls x)).1
  have hq : ((G.br (G.cls x)).d : ℚ) * (G.step x : ℚ) =
      ((G.br (G.cls x)).A : ℚ) * (x : ℚ) + ((G.br (G.cls x)).b : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at this
    exact this
  rw [eq_div_iff hd.ne', mul_comm]
  exact hq

end UU6b

namespace PMap

variable {p K : ℕ} (G : PMap p K)

/-- $\psi$ is determined by $n \bmod p^{K+N}$ ($N$ is the lower bound on the levels up to the $j$-th record; the class of the last record is
not needed when $\iota_{\tau_j} \ge -N$ or when $h$ is constant). -/
lemma psi_mod (h : Fin (p ^ K) → ℕ) (r q0 : ℚ) (j : ℕ) (H : G.PotHyp h r q0 j) (N : ℕ)
    (hN : ∀ n, 1 ≤ n → ∀ l < G.recT n j, -(N : ℤ) ≤ G.lev n l)
    (hlast : (∀ n, 1 ≤ n → -(N : ℤ) ≤ G.lev n (G.recT n j)) ∨ (∀ c c', h c = h c'))
    (n n' : ℕ) (hn : 1 ≤ n) (hn' : 1 ≤ n') (hc : n % p ^ (K + N) = n' % p ^ (K + N)) :
    G.psi h r j n = G.psi h r j n' := by
  set s := G.recT n j with hs
  obtain ⟨hcls, -, hcls_s⟩ := lemma1 p K G N s n n' hn hn' hc (hN n hn)
  have hlev : ∀ l ≤ s, G.lev n' l = G.lev n l := by
    intro l hl
    unfold lev
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcls i (by have := Finset.mem_range.mp hi; omega)]
  have hlam : ∀ l ≤ s, G.lam n' l = G.lam n l := by
    intro l hl
    unfold lam
    apply Finset.prod_congr rfl
    intro i hi
    rw [hcls i (by have := Finset.mem_range.mp hi; omega)]
  have hmono := UU6b.recT_strictMono G H.hall n
  have hrec : ∀ i ≤ j, G.recT n' i = G.recT n i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hi' := ih (by omega)
      show G.recT n' i + G.sig (G.cls (G.step^[G.recT n' i] n')) =
        G.recT n i + G.sig (G.cls (G.step^[G.recT n i] n))
      have hlt : G.recT n i < s := hmono (by omega)
      rw [hi', hcls _ hlt]
  have hrj : G.recT n' j = s := hrec j le_rfl
  unfold psi
  apply Finset.sup'_congr
  · rw [hrj]
  · intro L hL
    have hLs : L ≤ s := by have := Finset.mem_range.mp hL; omega
    unfold wt
    rw [hlam L hLs]
    congr 2
    rcases Nat.lt_or_ge L s with hlt | hge
    · rw [hcls L hlt]
    · have hLeq : L = s := le_antisymm hLs hge
      subst hLeq
      rcases hlast with hl | hconst
      · rw [hcls_s (hl n hn)]
      · exact_mod_cast hconst _ _

/-- The coefficients: $a(n) = \lceil\Lambda\psi(n)\rceil$ is a function of the class $\bmod p^J$, and $a(g(x))A/d \le a(x) - 1$. -/
lemma coeff_of_psi (h : Fin (p ^ K) → ℕ) (r q0 : ℚ) (j : ℕ) (H : G.PotHyp h r q0 j) (J : ℕ)
    (hdet : ∀ n n', 1 ≤ n → 1 ≤ n' → n % p ^ J = n' % p ^ J → G.psi h r j n = G.psi h r j n') :
    ∃ a : Fin (p ^ J) → ℕ, (∀ s, 1 ≤ a s) ∧
      ∀ x, 1 ≤ x → (a (G.clsJ J (G.step x)) : ℚ) * G.slope (G.cls x) ≤ (a (G.clsJ J x) : ℚ) - 1 := by
  set Ψ : Fin (p ^ J) → ℚ := fun s => G.psi h r j (UU6b.repJ J s) with hΨ
  have hslope0 : ∀ c, 0 ≤ G.slope c := fun c => by unfold slope; positivity
  set Ssl : ℚ := ∑ c, G.slope c with hSsl
  have hSsl0 : 0 ≤ Ssl := Finset.sum_nonneg fun c _ => hslope0 c
  have hslopeS : ∀ c, G.slope c ≤ Ssl := fun c =>
    Finset.single_le_sum (f := G.slope) (fun c _ => hslope0 c) (Finset.mem_univ c)
  have hr0 := H.r0
  have hr1 := H.r1
  have h1r : 0 < 1 - r := by linarith
  set Λ : ℚ := (1 + Ssl) / (1 - r) with hΛ
  have hΛ0 : 0 < Λ := by rw [hΛ]; apply div_pos <;> linarith
  have hΛr : Λ * (1 - r) = 1 + Ssl := by rw [hΛ]; field_simp
  have hpsi1 : ∀ n, (1 : ℚ) ≤ G.psi h r j n := fun n =>
    le_trans (by exact_mod_cast H.h1 _) (G.psi_ge h r q0 j H n)
  have hΨeq : ∀ x, 1 ≤ x → G.psi h r j x = Ψ (G.clsJ J x) := by
    intro x hx
    apply hdet x _ hx (UU6b.repJ_pos G J _)
    rw [UU6b.repJ_mod]
    rfl
  refine ⟨fun s => ⌈Λ * Ψ s⌉₊, ?_, ?_⟩
  · intro s
    apply Nat.one_le_iff_ne_zero.mpr
    apply (Nat.ceil_pos.mpr _).ne'
    exact mul_pos hΛ0 (lt_of_lt_of_le one_pos (hpsi1 _))
  · intro x hx
    have hm := (G.step_spec x hx).2
    show (⌈Λ * Ψ (G.clsJ J (G.step x))⌉₊ : ℚ) * G.slope (G.cls x) ≤ (⌈Λ * Ψ (G.clsJ J x)⌉₊ : ℚ) - 1
    rw [← hΨeq x hx, ← hΨeq _ hm]
    have hdesc := G.psi_desc h r q0 j H x hx
    have hc1 : (⌈Λ * G.psi h r j (G.step x)⌉₊ : ℚ) ≤ Λ * G.psi h r j (G.step x) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hΛ0.le (le_trans zero_le_one (hpsi1 _)))).le
    have hc2 : Λ * G.psi h r j x ≤ (⌈Λ * G.psi h r j x⌉₊ : ℚ) := Nat.le_ceil _
    have hsl := hslope0 (G.cls x)
    have hsl' := hslopeS (G.cls x)
    have hψx := hpsi1 x
    calc (⌈Λ * G.psi h r j (G.step x)⌉₊ : ℚ) * G.slope (G.cls x)
        ≤ (Λ * G.psi h r j (G.step x) + 1) * G.slope (G.cls x) := by gcongr
      _ = Λ * (G.psi h r j (G.step x) * G.slope (G.cls x)) + G.slope (G.cls x) := by ring
      _ ≤ Λ * (r * G.psi h r j x) + G.slope (G.cls x) := by gcongr
      _ ≤ Λ * G.psi h r j x - 1 := by
          have : (1 + Ssl) * 1 ≤ (1 + Ssl) * G.psi h r j x := by gcongr
          nlinarith
      _ ≤ (⌈Λ * G.psi h r j x⌉₊ : ℚ) - 1 := by linarith

/-- From the coefficients to a proportional rank (constant term 0, exceptions $n \le a_{\max}\max\lvert b\rvert$). -/
lemma condA''At_of_coeff (J : ℕ) (a : Fin (p ^ J) → ℕ) (ha : ∀ s, 1 ≤ a s)
    (hd : ∀ x, 1 ≤ x → (a (G.clsJ J (G.step x)) : ℚ) * G.slope (G.cls x) ≤ (a (G.clsJ J x) : ℚ) - 1) :
    (∀ v, ((fun n => a (G.clsJ J n) * n) ⁻¹' {v}).Finite) ∧
    ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → a (G.clsJ J (G.step n)) * G.step n < a (G.clsJ J n) * n := by
  refine ⟨?_, ?_⟩
  · intro v
    apply (Finset.range (v + 1)).finite_toSet.subset
    intro n hn
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
    simp only [Finset.coe_range, Set.mem_Iio]
    have := ha (G.clsJ J n)
    nlinarith
  · set Sa : ℕ := ∑ s, a s with hSa
    set Sb : ℕ := ∑ c, (G.br c).b.natAbs with hSb
    refine ⟨Finset.range (Sa * Sb + 1), ?_⟩
    intro n hn hnF
    simp only [Finset.mem_range, not_lt] at hnF
    set cm := G.clsJ J (G.step n)
    set cx := G.clsJ J n
    set β := G.br (G.cls n)
    have hd1 : (1 : ℚ) ≤ (β.d : ℚ) := by exact_mod_cast (G.F2 (G.cls n)).1
    have hd0 : (0 : ℚ) < (β.d : ℚ) := by linarith
    have hstep := UU6b.step_q G n hn
    have hdn := hd n hn
    have hα0 : (0 : ℚ) ≤ (a cm : ℚ) := by positivity
    have hαS : (a cm : ℚ) ≤ (Sa : ℚ) := by
      exact_mod_cast Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ cm)
    have hbS : (β.b.natAbs : ℚ) ≤ (Sb : ℚ) := by
      exact_mod_cast Finset.single_le_sum (f := fun c => (G.br c).b.natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (G.cls n))
    have hbabs : (β.b : ℚ) ≤ (β.b.natAbs : ℚ) := by
      have : (β.b : ℚ) ≤ |(β.b : ℚ)| := le_abs_self _
      rw [Nat.cast_natAbs, Int.cast_abs]; exact this
    have hbd : (β.b : ℚ) / β.d ≤ (β.b.natAbs : ℚ) := by
      rw [div_le_iff₀ hd0]
      have : (0 : ℚ) ≤ (β.b.natAbs : ℚ) := by positivity
      nlinarith
    have hnq : ((Sa * Sb : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast hnF
    push_cast at hnq
    have hn0 : (0 : ℚ) ≤ n := by positivity
    have key : (a cm : ℚ) * (G.step n : ℚ) < (a cx : ℚ) * (n : ℚ) := by
      rw [hstep]
      have e : (a cm : ℚ) * ((β.A * (n : ℚ) + (β.b : ℚ)) / (β.d : ℚ)) =
          ((a cm : ℚ) * G.slope (G.cls n)) * n + (a cm : ℚ) * ((β.b : ℚ) / β.d) := by
        unfold slope; rw [show G.br (G.cls n) = β from rfl]; field_simp
      rw [e]
      have h1 : ((a cm : ℚ) * G.slope (G.cls n)) * n ≤ ((a cx : ℚ) - 1) * n :=
        mul_le_mul_of_nonneg_right hdn hn0
      have h2 : (a cm : ℚ) * ((β.b : ℚ) / β.d) ≤ (Sa : ℚ) * Sb := by
        calc (a cm : ℚ) * ((β.b : ℚ) / β.d) ≤ (a cm : ℚ) * (β.b.natAbs : ℚ) := by gcongr
          _ ≤ (Sa : ℚ) * Sb := by gcongr
      nlinarith
    exact_mod_cast key

/-- A proportional rank is (a″) (a classwise linear form with constant term 0). -/
lemma condA''At_of_prop (J : ℕ) (a : Fin (p ^ J) → ℕ)
    (hfib : ∀ v, ((fun n => a (G.clsJ J n) * n) ⁻¹' {v}).Finite)
    (hF : ∃ F : Finset ℕ, ∀ n, 1 ≤ n → n ∉ F → a (G.clsJ J (G.step n)) * G.step n < a (G.clsJ J n) * n) :
    G.CondA''At J := by
  have e : G.classAffJ J a (fun _ => 0) = fun n => a (G.clsJ J n) * n := by
    funext n; simp [classAffJ]
  refine ⟨a, fun _ => 0, ?_, ?_⟩
  · rw [e]; exact hfib
  · obtain ⟨F, hF⟩ := hF
    refine ⟨F, fun n hn hnF => ?_⟩
    have := hF n hn hnF
    simpa [classAffJ] using this

/-- From the coefficients, every cycle of the graph for a finer modulus is contracting ($J \ge K$). The hypothesis is the strict inequality on each edge,
$a(g(x))A < a(x)d$ (it follows from the form of `coeff_of_psi`; it is also applied to the coefficients $(4, 12, 7, 12)$ of the example `t2`). -/
lemma fineContracting_of_coeff (J : ℕ) (hJ : K ≤ J) (a : Fin (p ^ J) → ℕ) (ha : ∀ s, 1 ≤ a s)
    (hd : ∀ x, 1 ≤ x → a (G.clsJ J (G.step x)) * (G.br (G.cls x)).A < a (G.clsJ J x) * (G.br (G.cls x)).d) :
    G.FineContracting J := by
  intro L q ⟨hL, hq, hedge⟩
  have hedge' : ∀ i ∈ Finset.range L,
      a (q (i + 1)) * (G.fineBr J (q i)).A < a (q i) * (G.fineBr J (q i)).d := by
    intro i hi
    obtain ⟨x, hx, hxq, hxq'⟩ := hedge i (Finset.mem_range.mp hi)
    have hfb : G.fineBr J (q i) = G.br (G.cls x) := by
      unfold fineBr; rw [← hxq, UU6b.cls_of_clsJ G J hJ x]
    rw [hfb, ← hxq, ← hxq']
    exact hd x hx
  have hpos : ∀ i ∈ Finset.range L, 0 < a (q (i + 1)) * (G.fineBr J (q i)).A := by
    intro i _
    have h1 := ha (q (i + 1))
    have h2 := (G.G1 (G.cls ((q i : Fin (p ^ J)) : ℕ))).1
    unfold fineBr
    positivity
  have hne : (Finset.range L).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hlt := Finset.prod_lt_prod_of_nonempty₀ hpos hedge' hne
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hlt
  -- The products of the vertex coefficients agree by cyclic shift
  have hcyc : ∏ i ∈ Finset.range L, a (q (i + 1)) = ∏ i ∈ Finset.range L, a (q i) := by
    have e1 := Finset.prod_range_succ' (fun i => a (q i)) L
    have e2 := Finset.prod_range_succ (fun i => a (q i)) L
    rw [e2, hq] at e1
    have h0 : 0 < a (q 0) := ha _
    exact (Nat.eq_of_mul_eq_mul_right h0 e1).symm
  rw [hcyc] at hlt
  have hP : 0 < ∏ i ∈ Finset.range L, a (q i) := Finset.prod_pos fun i _ => ha _
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- (c$_R$)⇒"for some $J \ge K$, (a″) and contracting" (assembling `U_U5.lean` and `U_U6a.lean`, $J = (j+1)K$). -/
lemma condC_R_to_fine (hall : G.AllSigmaFin) (gR : FMap (p ^ K)) (hR : G.IsReturnMap gR) (hc : gR.CondC) :
    ∃ J, K ≤ J ∧ G.CondA''At J ∧ G.FineContracting J := by
  obtain ⟨h, h1, q0, hq0, hq1, hedge⟩ := G.edge_of_condC hall gR hR hc
  obtain ⟨r, j, H⟩ := G.exists_params hall h h1 q0 hq0 hq1 hedge
  set N := j * K with hNdef
  have hN : ∀ n, 1 ≤ n → ∀ l < G.recT n j, -(N : ℤ) ≤ G.lev n l := by
    intro n hn l hl
    have := (G.recT_lev_bound hall n hn j H.j1).1 l hl
    have hK : (0 : ℤ) ≤ K := by positivity
    rw [hNdef]; push_cast
    nlinarith
  have hlast : ∀ n, 1 ≤ n → -(N : ℤ) ≤ G.lev n (G.recT n j) := by
    intro n hn
    have := (G.recT_lev_bound hall n hn j H.j1).2
    rw [hNdef]; push_cast; exact this
  have hdet : ∀ n n', 1 ≤ n → 1 ≤ n' → n % p ^ (K + N) = n' % p ^ (K + N) →
      G.psi h r j n = G.psi h r j n' := fun n n' hn hn' hc =>
    G.psi_mod h r q0 j H N hN (Or.inl hlast) n n' hn hn' hc
  obtain ⟨a, ha, hda⟩ := G.coeff_of_psi h r q0 j H (K + N) hdet
  have hco := G.condA''At_of_coeff (K + N) a ha hda
  refine ⟨K + N, by omega, G.condA''At_of_prop (K + N) a hco.1 hco.2, ?_⟩
  apply G.fineContracting_of_coeff (K + N) (by omega) a ha
  intro x hx
  have h1' := hda x hx
  have hd0 : (0 : ℚ) < ((G.br (G.cls x)).d : ℚ) := by exact_mod_cast (G.F2 (G.cls x)).1
  have key : ((a (G.clsJ (K + N) (G.step x)) * (G.br (G.cls x)).A : ℕ) : ℚ) <
      ((a (G.clsJ (K + N) x) * (G.br (G.cls x)).d : ℕ) : ℚ) := by
    push_cast
    unfold slope at h1'
    rw [mul_div_assoc', div_le_iff₀ hd0] at h1'
    nlinarith
  exact_mod_cast key

end PMap

end Collatz.Buchi.R3.H1
