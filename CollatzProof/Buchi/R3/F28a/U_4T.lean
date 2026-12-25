/-
Implementation of module `U_4T` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: stages 1 and 2 and the assembly of the proof of lemma `F28a.chain4T_stmt` in the written proof, and corollary `F28a.chain4TEx_stmt`.
The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28a.U4T`.

Assembly: for each chain point $k \in s$ choose witnesses $m_k$, $n_{1,k} \le n_{2,k} \le n_{3,k}$ of (P4), and split $s$ into three parts.
- $\mathcal K_A$ ($n_1 = n_3$, i.e. all three are equal): $\lvert 2^{m_k} - 3^{n_1+1}\rvert \le cx$; by `F28a.chainDioInh_stmt` ($\gamma = 1$, $L = n_1 + 1$), at most
  $1 + \max(0, g(t; a, c))$ elements.
- $\mathcal K_B$ ($n_1 < n_3$, $3^{n_1} \le M_\Delta x$): $\lvert 2^{m_k} - 3^{n_2} - 3^{n_3}\rvert \le (c + M_\Delta)x$; using `F28a.chain3T_stmt`
  ($c$ replaced by $c + M_\Delta$, $\alpha = \beta = 1$) once with this $t$, at most $\varphi_3(t; a, b, c + M_\Delta, 1, 1)$ elements.
- $\mathcal K_C$ ($n_1 < n_3$, $3^{n_1} > M_\Delta x$): `p4_KC_count` of module `U_4TC`.
The nonnegativity of the rate and $\varphi_4(t)/t \to 0$ come from `phi4o_spec` of module `U_RATE4`.
Corollary `F28a.chain4TEx_stmt` checks (P4) ($a = 1$, $b = 0$, $c = 1$) by reordering the exponents.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.R3.F28a.U_4TC
import CollatzProof.Buchi.R3.F28a.U_3T
import CollatzProof.Buchi.R3.F28a.U_DIO2A
import CollatzProof.Buchi.R3.F28a.U_DIO2B
import CollatzProof.Buchi.R3.F28a.U_RATE4
import CollatzProof.Buchi.R3.TransCh.U_Count

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a.U4T

/-- Reordering three exponents: $3^p + 3^q + 3^r = 3^{n_1} + 3^{n_2} + 3^{n_3}$ with $n_1 \le n_2 \le n_3$. -/
theorem sort3 (p q r : ℕ) : ∃ n1 n2 n3 : ℕ, n1 ≤ n2 ∧ n2 ≤ n3 ∧
    (3 : ℝ) ^ p + (3 : ℝ) ^ q + (3 : ℝ) ^ r = (3 : ℝ) ^ n1 + (3 : ℝ) ^ n2 + (3 : ℝ) ^ n3 := by
  rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
    rcases le_total p r with h3 | h3 <;>
    first
    | exact ⟨p, q, r, by omega, by omega, by ring⟩
    | exact ⟨p, r, q, by omega, by omega, by ring⟩
    | exact ⟨q, p, r, by omega, by omega, by ring⟩
    | exact ⟨q, r, p, by omega, by omega, by ring⟩
    | exact ⟨r, p, q, by omega, by omega, by ring⟩
    | exact ⟨r, q, p, by omega, by omega, by ring⟩

end Collatz.Buchi.R3.F28a.U4T

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

theorem chain4T_thm : chain4T_stmt := by
  intro hM D a b c hD ha hb0 hb hc H hP4
  obtain ⟨hnn, htend⟩ := phi4o_spec (a := a) hD ha hc
  refine ⟨hnn, htend, ?_⟩
  intro x t y ht hch s hs hsH
  classical
  -- the witnesses of (P4) at each point.
  have hex : ∀ k, ∃ mk n1k n2k n3k : ℕ, k ∈ s → (n1k ≤ n2k ∧ n2k ≤ n3k ∧
      |(y k : ℝ) - a * (2 : ℝ) ^ mk| ≤ b * (x + 1) ∧
      |(2 : ℝ) ^ mk - (3 : ℝ) ^ n1k - (3 : ℝ) ^ n2k - (3 : ℝ) ^ n3k| ≤ c * x) := by
    intro k
    by_cases hk : k ∈ s
    · have hk' := Finset.mem_Icc.mp (hs hk)
      obtain ⟨mk, n1k, n2k, n3k, h⟩ := hP4 (y k) x (hsH k hk) (isChain_FD hch k hk'.1 hk'.2)
      exact ⟨mk, n1k, n2k, n3k, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hk⟩
  choose m n1 n2 n3 hw using hex
  have hM0 : (0 : ℝ) ≤ c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1) := by positivity
  set KA := s.filter (fun k => n1 k = n3 k) with hKAdef
  set KB := s.filter (fun k => n1 k ≠ n3 k ∧
    (3 : ℝ) ^ n1 k ≤ c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1) * x) with hKBdef
  set KC := s.filter (fun k => n1 k ≠ n3 k ∧
    ¬ (3 : ℝ) ^ n1 k ≤ c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1) * x) with hKCdef
  have hKAs : KA ⊆ s := Finset.filter_subset _ _
  have hKBs : KB ⊆ s := Finset.filter_subset _ _
  have hKCs : KC ⊆ s := Finset.filter_subset _ _
  have hcov : s ⊆ KA ∪ KB ∪ KC := by
    intro k hk
    simp only [hKAdef, hKBdef, hKCdef, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : n1 k = n3 k
    · exact Or.inl (Or.inl ⟨hk, h1⟩)
    · by_cases h2 : (3 : ℝ) ^ n1 k ≤ c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1) * x
      · exact Or.inl (Or.inr ⟨hk, h1, h2⟩)
      · exact Or.inr ⟨hk, h1, h2⟩
  have hc3 : s.card ≤ KA.card + KB.card + KC.card :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  -- stage 1 ($\mathcal K_A$): `F28a.chainDioInh_stmt` ($\gamma = 1$, $L = n_1 + 1$).
  have hA : (KA.card : ℝ) ≤ 1 + max 0 (gO D t a c) := by
    have hwA : ∀ k ∈ KA, |(y k : ℝ) - a * (2 : ℝ) ^ m k| ≤ b * (x + 1) ∧
        |(2 : ℝ) ^ m k - 1 * (3 : ℝ) ^ (n1 k + 1)| ≤ c * x := by
      intro k hk
      have hks := hKAs hk
      have h13 : n1 k = n3 k := (Finset.mem_filter.mp hk).2
      obtain ⟨h12, h23, hy, he⟩ := hw k hks
      have h12' : n2 k = n1 k := by omega
      have h13' : n3 k = n1 k := by omega
      refine ⟨hy, ?_⟩
      have e : (2 : ℝ) ^ m k - 1 * (3 : ℝ) ^ (n1 k + 1) =
          (2 : ℝ) ^ m k - (3 : ℝ) ^ n1 k - (3 : ℝ) ^ n2 k - (3 : ℝ) ^ n3 k := by
        rw [h12', h13', pow_succ]; ring
      rw [e]; exact he
    exact (chainDioInh_thm hM D a b 1 c hD ha hb0 hb one_pos hc x t y ht hch KA m
      (fun k => n1 k + 1) (hKAs.trans hs) hwA).2
  -- stage 2 ($\mathcal K_B$): `F28a.chain3T_stmt` ($c + M_\Delta$, $\alpha = \beta = 1$), once with this $t$.
  have hB : (KB.card : ℝ) ≤ phi3o D a (c + c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1)) 1 1 t := by
    let HB : ℕ → ℕ → Prop := fun yy xx => ∃ mm nn nn' : ℕ,
      |(yy : ℝ) - a * (2 : ℝ) ^ mm| ≤ b * (xx + 1) ∧
        |(2 : ℝ) ^ mm - ((1 : ℤ) : ℝ) * (3 : ℝ) ^ nn - ((1 : ℤ) : ℝ) * (3 : ℝ) ^ nn'| ≤
          (c + c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1)) * xx
    have hP3 : CondP3 D a b (c + c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1)) 1 1 HB :=
      fun yy xx h _ => h
    have hβ : ¬ (3 : ℤ) ∣ 1 := by norm_num
    have hsp := chain3T_thm hM D a b (c + c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1)) 1 1 hD ha hb0 hb
      (by positivity) hβ hβ HB hP3
    refine hsp.2.2 x t y ht hch KB (hKBs.trans hs) ?_
    intro k hk
    have hks := hKBs hk
    have hsmall : (3 : ℝ) ^ n1 k ≤ c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1) * x :=
      (Finset.mem_filter.mp hk).2.2
    obtain ⟨-, -, hy, he⟩ := hw k hks
    refine ⟨m k, n2 k, n3 k, hy, ?_⟩
    have e : (2 : ℝ) ^ m k - ((1 : ℤ) : ℝ) * (3 : ℝ) ^ n2 k - ((1 : ℤ) : ℝ) * (3 : ℝ) ^ n3 k =
        ((2 : ℝ) ^ m k - (3 : ℝ) ^ n1 k - (3 : ℝ) ^ n2 k - (3 : ℝ) ^ n3 k) + (3 : ℝ) ^ n1 k := by
      push_cast; ring
    rw [e]
    have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ n1 k := by positivity
    calc |((2 : ℝ) ^ m k - (3 : ℝ) ^ n1 k - (3 : ℝ) ^ n2 k - (3 : ℝ) ^ n3 k) + (3 : ℝ) ^ n1 k|
        ≤ |(2 : ℝ) ^ m k - (3 : ℝ) ^ n1 k - (3 : ℝ) ^ n2 k - (3 : ℝ) ^ n3 k| +
            |(3 : ℝ) ^ n1 k| := abs_add_le _ _
      _ ≤ c * x + c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1) * x := by
          rw [abs_of_nonneg h3pos]; linarith
      _ = (c + c * (6 * (2 * (D : ℝ)) ^ Delta4 t + 1)) * x := by ring
  -- stages 3 and 4 ($\mathcal K_C$): module `U_4TC`.
  have hC := p4_KC_count hM hD ha hb0 hb hc ht hch KC (hKCs.trans hs) m n1 n2 n3
    (fun k hk => hw k (hKCs hk))
    (fun k hk => by
      have h13 : n1 k ≠ n3 k := (Finset.mem_filter.mp hk).2.1
      obtain ⟨h12, h23, -, -⟩ := hw k (hKCs hk)
      omega)
    (fun k hk => not_le.mp (Finset.mem_filter.mp hk).2.2)
  have hc3R : (s.card : ℝ) ≤ (KA.card : ℝ) + KB.card + KC.card := by exact_mod_cast hc3
  show (s.card : ℝ) ≤ phi4o D a c t
  simp only [phi4o]
  linarith

theorem chain4TEx_thm : chain4TEx_stmt := by
  intro hM D hD H hH
  refine chain4T_thm hM D 1 0 1 hD le_rfl le_rfl (by positivity) one_pos H ?_
  intro yy xx hyx _
  obtain ⟨mm, p, q, r, hy, hle⟩ := hH yy xx hyx
  obtain ⟨n1, n2, n3, h12, h23, hsum⟩ := U4T.sort3 p q r
  refine ⟨mm, n1, n2, n3, h12, h23, ?_, ?_⟩
  · rw [hy]; push_cast; simp
  · have hR : |(2 : ℝ) ^ mm - (3 : ℝ) ^ p - (3 : ℝ) ^ q - (3 : ℝ) ^ r| ≤ (xx : ℝ) := by
      exact_mod_cast hle
    have e : (2 : ℝ) ^ mm - (3 : ℝ) ^ n1 - (3 : ℝ) ^ n2 - (3 : ℝ) ^ n3 =
        (2 : ℝ) ^ mm - (3 : ℝ) ^ p - (3 : ℝ) ^ q - (3 : ℝ) ^ r := by linarith
    rw [e, one_mul]; exact hR

end Collatz.Buchi.R3.F28a
