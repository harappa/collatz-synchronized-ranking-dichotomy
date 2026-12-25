/-
Implementation of module `U_K2` of `R3/F28a` (additive cells over `TransCh.transCh`).
Source: the lemma of module `U_K2` in the written proof (stages 1–4). The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.F28a.UK2`.
It uses module `U_GOOD` (`rich_thm`) and module `U_K3` (`k3_family_rich`).

Difference from the written proof (stage 4): the written proof obtains the richness of $\{w_m\}$ by "the same argument as in the proof of the lemma of module `U_K3` (using the auxiliary part with $\omega$)". Here
the index is changed to $n := \omega r$, it is shown that $\{\omega(k - P) \mid k \in M^{(d,\rho)},\ k \ge P\}$ is 2-adically dense in a class
(`UK2.dense_scale_shift`: $\omega = 2^e\omega'$, and the inverse of $\omega'$ modulo $2^j$), and the main part `k3_family_rich` of `U_K3`
($\gamma := c_0$, $\beta := a2^L3^{q(s_0)}$, $\varepsilon := 0$) is used as it is. $L$ is $L := \rho + dP - s_0$
($P := s_0 + B + 2$, with $B$ an upper bound for $\lvert\mathrm{num}_1(\gamma, \cdot)\rvert$), which satisfies the written proof's $L \equiv \rho - s_0 \pmod d$ and
$a2^{L+1} > B_\gamma + 2$.
-/
import CollatzProof.Buchi.R3.F28a.Statements
import CollatzProof.Buchi.AutoWF2e
import CollatzProof.Buchi.R3.F28a.U_GOOD
import CollatzProof.Buchi.R3.F28a.U_K3

set_option autoImplicit false

namespace Collatz.Buchi.R3.F28a

open Collatz.Buchi
open Collatz.Buchi.R3.TransCh

universe u v

namespace UK2

/-- A set dense in a class has arbitrarily large elements in each class (using the top subclass modulo $2^{j+N+1}$). -/
theorem dense_large {M : ℕ → Prop} {c : ℕ} {r1 : ℤ}
    (hM : ∀ j : ℕ, c ≤ j → ∀ r' : ℤ, r' ≡ r1 [ZMOD 2 ^ c] →
      ∃ n : ℕ, M n ∧ (n : ℤ) ≡ r' [ZMOD 2 ^ j])
    {j : ℕ} (hj : c ≤ j) {r' : ℤ} (hr' : r' ≡ r1 [ZMOD 2 ^ c]) (N : ℕ) :
    ∃ n : ℕ, M n ∧ (n : ℤ) ≡ r' [ZMOD 2 ^ j] ∧ N ≤ n := by
  have h2j : (0 : ℤ) < 2 ^ j := by positivity
  have hpw : (2 : ℤ) ^ (j + (N + 1)) = 2 ^ j * 2 ^ (N + 1) := pow_add _ _ _
  have hdvd : (2 : ℤ) ^ j ∣ 2 ^ (j + (N + 1)) := pow_dvd_pow 2 (by omega)
  have hlo : 0 ≤ r' % 2 ^ j := Int.emod_nonneg _ (ne_of_gt h2j)
  have hhi : r' % 2 ^ j < 2 ^ j := Int.emod_lt_of_pos _ h2j
  have hed := Int.emod_add_mul_ediv r' (2 ^ j)
  have hmod : r' % 2 ^ j + 2 ^ (j + (N + 1)) - 2 ^ j ≡ r' [ZMOD 2 ^ j] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨r' / 2 ^ j - 2 ^ (N + 1) + 1, ?_⟩
    rw [hpw]
    linear_combination -hed
  have hcj : (2 : ℤ) ^ c ∣ 2 ^ j := pow_dvd_pow 2 hj
  obtain ⟨n, hMn, hn⟩ := hM (j + (N + 1)) (by omega) _ ((hmod.of_dvd hcj).trans hr')
  refine ⟨n, hMn, (hn.of_dvd hdvd).trans hmod, ?_⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hn
  rw [hpw] at hk
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hQ : (0 : ℤ) < 2 ^ j * 2 ^ (N + 1) := by positivity
  have hk0 : k ≤ 0 := by
    by_contra hk1
    have h1k : (1 : ℤ) ≤ k := by omega
    have : (2 : ℤ) ^ j * 2 ^ (N + 1) ≤ 2 ^ j * 2 ^ (N + 1) * k :=
      le_mul_of_one_le_right hQ.le h1k
    linarith
  have hN1 : ((N + 1 : ℕ) : ℤ) < 2 ^ (N + 1) := by exact_mod_cast Nat.lt_two_pow_self
  push_cast at hN1
  have h1j : (0 : ℤ) ≤ 2 ^ j - 1 := by
    have : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    linarith
  have hprod : (0 : ℤ) ≤ (2 ^ j - 1) * (2 ^ (N + 1) - 1) := mul_nonneg h1j (by linarith)
  have hneg : 2 ^ j * 2 ^ (N + 1) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hQ.le hk0
  have : (N : ℤ) ≤ n := by nlinarith
  exact_mod_cast this

/-- By every-step descent and transitivity, the later part of an orbit passing through points greater than $2$ is also $\prec x$ (part (a) of the chain lemma of the accompanying paper). -/
theorem chain_below {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, 2 < n → R (T n) n) {y x J : ℕ} (hy : R y x)
    (hbig : ∀ s, s < J → 2 < T^[s] y) : ∀ s, s ≤ J → R (T^[s] y) x := by
  intro s
  induction s with
  | zero => intro _; simpa using hy
  | succ s ih =>
    intro hs
    rw [Function.iterate_succ_apply']
    exact htrans _ _ _ (hdesc _ (hbig s (by omega))) (ih (by omega))

/-- An upper bound for the absolute values of the first $t + 1$ terms of the orbit of the numerator. -/
theorem prefix_bdd (γ : ℤ) (t : ℕ) : ∃ G : ℕ, ∀ s, s ≤ t → |Drift2.num γ 1 s| ≤ G := by
  refine ⟨∑ s ∈ Finset.range (t + 1), (Drift2.num γ 1 s).natAbs, fun s hs => ?_⟩
  have h1 : (Drift2.num γ 1 s).natAbs ≤ ∑ s ∈ Finset.range (t + 1), (Drift2.num γ 1 s).natAbs :=
    Finset.single_le_sum (f := fun s => (Drift2.num γ 1 s).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1

/-- If $m \bmod d = \rho$ and $k = (m - \rho)/d$, then $m = \rho + dk$. -/
theorem mod_eq_decomp {d ρ m k : ℕ} (hd : 1 ≤ d) (hm : m % d = ρ) (hk : k = (m - ρ) / d) :
    m = ρ + d * k := by
  have h1 := Nat.div_add_mod m d
  rw [hm] at h1
  have h2 : m - ρ = d * (m / d) := by omega
  rw [hk, h2, Nat.mul_div_cancel_left _ (by omega)]
  omega

end UK2

/-- A thick set is infinite ($d = 1$, $\rho = 0$ gives $M^{(1,0)} = M$). -/
theorem thick_infinite {M : ℕ → Prop} (hM : Thick M) : ∀ N : ℕ, ∃ m, M m ∧ N ≤ m := by
  intro N
  obtain ⟨ρ, hρ, c, r1, hd⟩ := hM 1 le_rfl
  obtain ⟨n, ⟨m, hm, _, hnm⟩, _, hn⟩ := UK2.dense_large hd (le_refl c) (Int.ModEq.refl r1) N
  have hρ0 : ρ = 0 := by omega
  subst hρ0
  refine ⟨m, hm, ?_⟩
  rw [hnm] at hn
  simpa using hn

/-- (S) in the proof of the lemma of module `U_K2`: if $z = \gamma + a2^m$, then for $s \le m$, $T^s(z) = \mathrm{num}_1(\gamma, s) + 3^{q(s)}a2^{m-s}$
(`Drift2.shadow`, `Drift2.num_nat`). -/
theorem k2_shadow {γ : ℤ} {a m z : ℕ} (hz : (z : ℤ) = γ + a * 2 ^ m) (s : ℕ) (hs : s ≤ m) :
    (T^[s] z : ℤ) = Drift2.num γ 1 s + 3 ^ Drift2.q γ 1 s * (a * 2 ^ (m - s)) := by
  rw [← Drift2.num_nat z s, hz]
  have hp : (2 : ℤ) ^ m = 2 ^ s * 2 ^ (m - s) := by rw [← pow_add, Nat.add_sub_cancel' hs]
  have h : γ + (a : ℤ) * 2 ^ m = γ + 2 ^ s * ((a : ℤ) * 2 ^ (m - s)) := by rw [hp]; ring
  rw [h]
  exact Drift2.shadow 1 (by norm_num) s γ _

namespace UK2

/-- A lower bound from (S): $T^s(z) \ge 2^{m-s} - B$ ($\lvert\mathrm{num}_1(\gamma, s)\rvert \le B$, $a \ge 1$). -/
theorem shadow_lb {γ : ℤ} {a m z : ℕ} (ha : 1 ≤ a) (hz : (z : ℤ) = γ + a * 2 ^ m) {B : ℕ} {s : ℕ}
    (hB : |Drift2.num γ 1 s| ≤ B) (hs : s ≤ m) :
    (2 : ℤ) ^ (m - s) - B ≤ (T^[s] z : ℤ) := by
  rw [k2_shadow hz s hs]
  have h1 : (1 : ℤ) ≤ 3 ^ Drift2.q γ 1 s := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℤ) ≤ 2 ^ (m - s) := by positivity
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have h3a : (2 : ℤ) ^ (m - s) ≤ a * 2 ^ (m - s) := le_mul_of_one_le_left h2 ha'
  have h3b : (a : ℤ) * 2 ^ (m - s) ≤ 3 ^ Drift2.q γ 1 s * (a * 2 ^ (m - s)) :=
    le_mul_of_one_le_left (by positivity) h1
  have h5 : -(B : ℤ) ≤ Drift2.num γ 1 s := by linarith [neg_abs_le (Drift2.num γ 1 s)]
  linarith

end UK2

/-- Stage 1 of the proof of the lemma of module `U_K2`: boundedness of the upward drift (condition (BD) of the drift theorem of the accompanying paper, $K = C$). -/
theorem k2_drift {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, 2 < n → R (T n) n) {C x : ℕ} (hexc : ∀ z, R z x → Y2U.Exc C z)
    {a : ℕ} (ha : 1 ≤ a) {γ : ℤ} {M : ℕ → Prop} (hinf : ∀ N : ℕ, ∃ m, M m ∧ N ≤ m) {z : ℕ → ℕ}
    (hz : ∀ m, M m → (z m : ℤ) = γ + a * 2 ^ m) (hzx : ∀ m, M m → R (z m) x) :
    ∀ i t, i ≤ t → 3 ^ (Drift2.q γ 1 t - Drift2.q γ 1 i) ≤ C * 2 ^ (t - i) := by
  intro i t hit
  obtain ⟨G, hG⟩ := UK2.prefix_bdd γ t
  obtain ⟨m, hMm, hmN⟩ := hinf (t + (C * (G + 1) + G + 2) + 1)
  have hmt : t ≤ m := by omega
  have hP : C * (G + 1) + G + 2 < 2 ^ (m - t) := lt_trans (by omega) Nat.lt_two_pow_self
  have hP' : ((C * (G + 1) + G + 2 : ℕ) : ℤ) < 2 ^ (m - t) := by exact_mod_cast hP
  push_cast at hP'
  have hzm := hz m hMm
  have hG0 : (0 : ℤ) ≤ G := by positivity
  have hC0 : (0 : ℤ) ≤ C := by positivity
  -- for $s < t$, $T^s(z_m) \ge 2^{m-t} - G > 2$.
  have hbig : ∀ s, s < t → 2 < T^[s] (z m) := by
    intro s hs
    have h1 := UK2.shadow_lb ha hzm (hG s hs.le) (by omega : s ≤ m)
    have h2 : (2 : ℤ) ^ (m - t) ≤ 2 ^ (m - s) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (0 : ℤ) ≤ C * G := mul_nonneg hC0 hG0
    have : (2 : ℤ) < (T^[s] (z m) : ℤ) := by linarith
    exact_mod_cast this
  have hchain := UK2.chain_below htrans hdesc (hzx m hMm) hbig
  have hE := hexc _ (hchain i hit) (t - i)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hit] at hE
  have hE' : (T^[t] (z m) : ℤ) ≤ C * ((T^[i] (z m) : ℤ) + 1) := by exact_mod_cast hE
  rw [k2_shadow hzm t hmt, k2_shadow hzm i (by omega)] at hE'
  by_contra hcon
  have hcon' : C * 2 ^ (t - i) + 1 ≤ 3 ^ (Drift2.q γ 1 t - Drift2.q γ 1 i) := by omega
  have hcz : (C : ℤ) * 2 ^ (t - i) + 1 ≤ 3 ^ (Drift2.q γ 1 t - Drift2.q γ 1 i) := by
    exact_mod_cast hcon'
  have hqm : Drift2.q γ 1 i ≤ Drift2.q γ 1 t := Drift2.q_mono γ 1 hit
  have e1 : (3 : ℤ) ^ Drift2.q γ 1 t =
      3 ^ Drift2.q γ 1 i * 3 ^ (Drift2.q γ 1 t - Drift2.q γ 1 i) := by
    rw [← pow_add, Nat.add_sub_cancel' hqm]
  have e2 : (2 : ℤ) ^ (m - i) = 2 ^ (t - i) * 2 ^ (m - t) := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2] at hE'
  have hgt := hG t le_rfl
  have hgi := hG i hit
  have hX : (1 : ℤ) ≤ 3 ^ Drift2.q γ 1 i := one_le_pow₀ (by norm_num)
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hP0 : (0 : ℤ) ≤ 2 ^ (m - t) := by positivity
  have hW0 : (0 : ℤ) ≤ 3 ^ Drift2.q γ 1 i * (a * 2 ^ (m - t)) := by positivity
  have h1 : 3 ^ Drift2.q γ 1 i * (a * 2 ^ (m - t)) * ((C : ℤ) * 2 ^ (t - i) + 1) ≤
      3 ^ Drift2.q γ 1 i * (a * 2 ^ (m - t)) * 3 ^ (Drift2.q γ 1 t - Drift2.q γ 1 i) :=
    mul_le_mul_of_nonneg_left hcz hW0
  have h2a : (2 : ℤ) ^ (m - t) ≤ a * 2 ^ (m - t) := le_mul_of_one_le_left hP0 ha'
  have h2 : (a : ℤ) * 2 ^ (m - t) ≤ 3 ^ Drift2.q γ 1 i * (a * 2 ^ (m - t)) :=
    le_mul_of_one_le_left (by positivity) hX
  have h3 : (C : ℤ) * Drift2.num γ 1 i ≤ C * G :=
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hgi) hC0
  have h4 : -(G : ℤ) ≤ Drift2.num γ 1 t := by linarith [neg_abs_le (Drift2.num γ 1 t)]
  linarith

/-- Stage 2 of the proof of the lemma of module `U_K2` (part (d) of the identity lemma): if $g(s_0 + d) = g(s_0)$, it repeats with period $d$, and $q$ grows linearly. -/
theorem num_periodic {γ : ℤ} {s0 d : ℕ} (h : Drift2.num γ 1 (s0 + d) = Drift2.num γ 1 s0) :
    ∀ r : ℕ, Drift2.num γ 1 (s0 + d * r) = Drift2.num γ 1 s0 ∧
      Drift2.q γ 1 (s0 + d * r) = Drift2.q γ 1 s0 + (Drift2.q γ 1 (s0 + d) - Drift2.q γ 1 s0) * r := by
  have hω : Drift2.q γ 1 (s0 + d) = Drift2.q γ 1 s0 + Drift2.q (Drift2.num γ 1 s0) 1 d :=
    Drift2.q_add γ 1 s0 d
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e : s0 + d * (r + 1) = (s0 + d * r) + d := by ring
    have hn : Drift2.num γ 1 ((s0 + d * r) + d) = Drift2.num γ 1 s0 := by
      rw [Drift2.num_add, ih1, ← Drift2.num_add, h]
    have hqq : Drift2.q γ 1 ((s0 + d * r) + d) =
        Drift2.q γ 1 (s0 + d * r) + Drift2.q (Drift2.num γ 1 s0) 1 d := by
      rw [Drift2.q_add, ih1]
    rw [e]
    refine ⟨hn, ?_⟩
    rw [hqq, ih2, hω, Nat.add_sub_cancel_left]
    ring

/-- Stage 3 of the proof of the lemma of module `U_K2` ($\omega = 0$): if all steps of the period are even, then $\gamma = 0$. -/
theorem k2_omega_zero {γ : ℤ} {s0 d : ℕ} (hd : 1 ≤ d) (h : Drift2.num γ 1 (s0 + d) = Drift2.num γ 1 s0)
    (hq : Drift2.q γ 1 (s0 + d) = Drift2.q γ 1 s0) : γ = 0 := by
  have hq' : Drift2.q (Drift2.num γ 1 s0) 1 d = 0 := by
    have := Drift2.q_add γ 1 s0 d
    omega
  have hn : Drift2.num (Drift2.num γ 1 s0) 1 d = Drift2.num γ 1 s0 := by
    rw [← Drift2.num_add]; exact h
  have hid := Drift2.identity (Drift2.num γ 1 s0) 1 (by norm_num) d
  rw [Drift2.S_eq_zero _ 1 d hq', hq', hn] at hid
  norm_num at hid
  have h2 : (1 : ℤ) < 2 ^ d := one_lt_pow₀ (by norm_num) (by omega)
  have hc00 : Drift2.num γ 1 s0 = 0 := by
    have : Drift2.num γ 1 s0 * (2 ^ d - 1) = 0 := by linear_combination hid
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · linarith
  -- trace back that $\mathrm{num}_1(n) = 0$ implies $n = 0$.
  have back : ∀ s, Drift2.num γ 1 s = 0 → γ = 0 := by
    intro s
    induction s with
    | zero => intro h0; simpa [Drift2.num] using h0
    | succ s ih =>
      intro h0
      apply ih
      rw [Drift2.num_succ] at h0
      unfold Drift2.step at h0
      split_ifs at h0 with hpar <;> omega
  exact back s0 hc00

namespace UK2

/-- An orbit of the numerator with a period is bounded. -/
theorem num_bdd {γ : ℤ} {s0 d : ℕ} (hd : 1 ≤ d) (h : Drift2.num γ 1 (s0 + d) = Drift2.num γ 1 s0) :
    ∃ B : ℕ, ∀ s, |Drift2.num γ 1 s| ≤ B := by
  obtain ⟨G, hG⟩ := prefix_bdd γ (s0 + d)
  refine ⟨G, fun s => ?_⟩
  by_cases hs : s ≤ s0 + d
  · exact hG s hs
  · have h1 := Nat.div_add_mod (s - s0) d
    have h2 := Nat.mod_lt (s - s0) (show 0 < d by omega)
    generalize (s - s0) / d = r at h1
    generalize (s - s0) % d = k at h1 h2
    have hs' : s = (s0 + d * r) + k := by omega
    rw [hs', Drift2.num_add, (num_periodic h r).1, ← Drift2.num_add]
    exact hG _ (by omega)

/-- The set obtained from a set 2-adically dense in a class by shifting by $P$ and multiplying by $\omega \ge 1$ is also 2-adically dense in a class
($\omega = 2^e\omega'$, and the inverse of $\omega'$ modulo $2^j$). -/
theorem dense_scale_shift {M : ℕ → Prop} (hM : ClassDense2 M) (ω P : ℕ) (hω : 1 ≤ ω) :
    ClassDense2 (fun n => ∃ k, M k ∧ P ≤ k ∧ n = ω * (k - P)) := by
  obtain ⟨c, r1, hd⟩ := hM
  obtain ⟨e, ω', hω'odd, hωe⟩ := Nat.exists_eq_two_pow_mul_odd (n := ω) (by omega)
  have hωe' : (ω : ℤ) = 2 ^ e * ω' := by exact_mod_cast hωe
  refine ⟨c + e, (ω : ℤ) * (r1 - P), ?_⟩
  intro j hj r' hr'
  obtain ⟨y, hy⟩ := Int.modEq_iff_dvd.mp hr'
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = ω' * (r1 - P) - 2 ^ c * y := ⟨_, rfl⟩
  have hcop : IsCoprime (ω' : ℤ) (2 ^ j) := by
    obtain ⟨k0, hk0⟩ := hω'odd
    have h2 : IsCoprime (ω' : ℤ) 2 := ⟨1, -(k0 : ℤ), by rw [hk0]; push_cast; ring⟩
    exact h2.pow_right
  obtain ⟨u, v, huv⟩ := hcop
  have hcj : c ≤ j := by omega
  have h2j : (2 : ℤ) ^ j = 2 ^ c * 2 ^ (j - c) := by rw [← pow_add, Nat.add_sub_cancel' hcj]
  have hrk : (P : ℤ) + u * t ≡ r1 [ZMOD 2 ^ c] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨v * 2 ^ (j - c) * (r1 - P) + u * y, ?_⟩
    rw [ht]
    linear_combination (-((r1 : ℤ) - P)) * huv + ((r1 : ℤ) - P) * v * h2j
  obtain ⟨k, hMk, hk, hPk⟩ := dense_large hd hcj hrk P
  refine ⟨ω * (k - P), ⟨k, hMk, hPk, rfl⟩, ?_⟩
  rw [Int.modEq_iff_dvd]
  obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hk
  refine ⟨2 ^ e * (v * t + ω' * w), ?_⟩
  push_cast [Nat.cast_sub hPk]
  linear_combination (-1 : ℤ) * hy + (ω : ℤ) * hw - 2 ^ e * t * huv +
    ((r1 : ℤ) - P - u * t + 2 ^ j * w) * hωe' - 2 ^ e * ht

end UK2

/-- Stage 4 of the proof of the lemma of module `U_K2` ($\omega \ge 1$ does not occur): the family $w_m := T^J(z_m)$ after the period is 2-adically rich (`pow3_dense` with $\omega$),
contradicting `F28a.rich_stmt`. -/
theorem k2_omega_pos_false {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, 2 < n → R (T n) n) {C x : ℕ} (hexc : ∀ z, R z x → Y2U.Exc C z)
    {a : ℕ} (ha : 1 ≤ a) {γ : ℤ} {M : ℕ → Prop} (hM : Thick M) {z : ℕ → ℕ}
    (hz : ∀ m, M m → (z m : ℤ) = γ + a * 2 ^ m) (hzx : ∀ m, M m → R (z m) x)
    {s0 d : ℕ} (hd : 1 ≤ d) (h : Drift2.num γ 1 (s0 + d) = Drift2.num γ 1 s0)
    (hq : Drift2.q γ 1 s0 < Drift2.q γ 1 (s0 + d)) : False := by
  obtain ⟨ω, hω⟩ : ∃ ω, ω = Drift2.q γ 1 (s0 + d) - Drift2.q γ 1 s0 := ⟨_, rfl⟩
  have hω1 : 1 ≤ ω := by omega
  have hper : ∀ r, Drift2.num γ 1 (s0 + d * r) = Drift2.num γ 1 s0 ∧
      Drift2.q γ 1 (s0 + d * r) = Drift2.q γ 1 s0 + ω * r := by
    intro r
    obtain ⟨h1, h2⟩ := num_periodic h r
    exact ⟨h1, by rw [h2, hω]⟩
  obtain ⟨B, hB⟩ := UK2.num_bdd hd h
  obtain ⟨ρ, hρ, hdense⟩ := hM d hd
  obtain ⟨P, hPdef⟩ : ∃ P, P = s0 + B + 2 := ⟨_, rfl⟩
  have hdP : P ≤ d * P := Nat.le_mul_of_pos_left P (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = ρ + d * P - s0 := ⟨_, rfl⟩
  have hLB : B + 2 ≤ L := by omega
  have hM' := UK2.dense_scale_shift hdense ω P hω1
  -- elements of the family: $n = \omega r$, $k = r + P$, $m = \rho + dk$, $J = s_0 + dr$, $w = T^J(z_m) = c_0 + a2^L3^{q(s_0)}3^n$.
  have hfam : ∀ n, (∃ k, (∃ m, M m ∧ m % d = ρ ∧ k = (m - ρ) / d) ∧ P ≤ k ∧ n = ω * (k - P)) →
      ((T^[s0 + d * (n / ω)] (z (ρ + d * (n / ω + P))) : ℕ) : ℤ) =
          Drift2.num γ 1 s0 + ((a : ℤ) * 2 ^ L * 3 ^ Drift2.q γ 1 s0) * 3 ^ n + (fun _ => (0 : ℤ)) n ∧
        R (T^[s0 + d * (n / ω)] (z (ρ + d * (n / ω + P)))) x := by
    rintro n ⟨k, ⟨m', hMm', hm'd, hk⟩, hPk, hn⟩
    have hm' : m' = ρ + d * k := UK2.mod_eq_decomp hd hm'd hk
    obtain ⟨r, hr⟩ : ∃ r, r = k - P := ⟨_, rfl⟩
    have hnω : n / ω = r := by rw [hn, ← hr, Nat.mul_div_cancel_left _ (by omega)]
    have hk' : r + P = k := by omega
    rw [hnω, hk', ← hm']
    have hzm := hz m' hMm'
    have hdk : d * k = d * r + d * P := by rw [← hk', Nat.mul_add]
    have hJ : s0 + d * r ≤ m' := by omega
    have hmJ : m' - (s0 + d * r) = L := by omega
    refine ⟨?_, ?_⟩
    · rw [k2_shadow hzm _ hJ, hmJ, (hper r).1, (hper r).2, hn, ← hr]
      ring
    · refine UK2.chain_below htrans hdesc (J := s0 + d * r) (hzx m' hMm') (fun s hs => ?_) _ le_rfl
      have h1 := UK2.shadow_lb ha hzm (hB s) (by omega : s ≤ m')
      have h2 : B + 3 ≤ m' - s := by omega
      have h3 : m' - s < 2 ^ (m' - s) := Nat.lt_two_pow_self
      have h4 : ((B + 3 : ℕ) : ℤ) < (2 : ℤ) ^ (m' - s) := by exact_mod_cast lt_of_le_of_lt h2 h3
      push_cast at h4
      have h5 : (2 : ℤ) < (T^[s] (z m') : ℤ) := by linarith
      exact_mod_cast h5
  have hβ : (a : ℤ) * 2 ^ L * 3 ^ Drift2.q γ 1 s0 ≠ 0 := by
    have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero _ two_ne_zero)) (pow_ne_zero _ three_ne_zero)
  have hrich := k3_family_rich (γ := Drift2.num γ 1 s0) (β := (a : ℤ) * 2 ^ L * 3 ^ Drift2.q γ 1 s0)
    hβ hM' (ε := fun _ => (0 : ℤ)) (by intro j; simp)
    (z := fun n => T^[s0 + d * (n / ω)] (z (ρ + d * (n / ω + P)))) (fun n hn => (hfam n hn).1)
  exact rich_thm R C x _ (by rintro w ⟨n, hn, rfl⟩; exact (hfam n hn).2) hrich hexc

/-- The lemma of module `U_K2` (stage 1 and `Drift2.no_bounded_upward_drift` give the period; then stages 3 and 4). -/
theorem k2_thm : k2_stmt := by
  intro R htrans hdesc C x hexc a ha γ M hM z hz hzx
  have hinf := thick_infinite hM
  have hK := k2_drift htrans hdesc hexc ha hinf hz hzx
  by_contra hγ
  apply Drift2.no_bounded_upward_drift γ 1 (by norm_num) (by norm_num) C hK
  intro s t hst heq
  obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, by omega⟩
  have hd : 1 ≤ d := by omega
  have hper : Drift2.num γ 1 (s + d) = Drift2.num γ 1 s := heq.symm
  rcases Nat.lt_or_ge (Drift2.q γ 1 s) (Drift2.q γ 1 (s + d)) with hlt | hge
  · exact k2_omega_pos_false htrans hdesc hexc ha hM hz hzx hd hper hlt
  · have hqeq : Drift2.q γ 1 (s + d) = Drift2.q γ 1 s :=
      le_antisymm hge (Drift2.q_mono γ 1 (by omega))
    exact hγ (k2_omega_zero hd hper hqeq)

end Collatz.Buchi.R3.F28a
