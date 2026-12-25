/-
Shared definitions for `SRUp` and `SRUp.rho*_eq` (no `sorry`). The namespace is `Collatz.Buchi.R3.SRUp`.
The statements are in `R3/SRUp/Statements.lean`. Builds on `R3/LexMax/Defs.lean` (`TwoStageState`, `carryDFA`, `ValRecognizedBy`) and
`R3/LexMax/U_B4b.lean` (`UB4b.tsDFA`).

Assembly of the machine (modules `U_MQ`, `U_MS`, `U_CD`):
* `srFull`: the two-stage machine `UB4b.tsDFA` of `R3/LexMax` applied to SR (stage 1 keeps all pairs of prefix values; the number of states is $\sum 4^i$, too many).
* `srQuot`: maps the pair of prefix values $(a, b)$ of stage 1 to the pair of profiles $(\pi_a, \pi_b)$ (stage 2 unchanged). The profile `prof m δ D i u` is
  $u' \mapsto \alpha_{u + 2^iu'}$ ($u' < 2^{m-i}$). This is the state of stage 1 in the written proof.
* `SRState`: the target type of `srQuot`. The type `ProfT` of profiles of layer $i$ is a range of values (`Set.range`), so its size is bounded both by $2^i$ and
  by the number $(i+1)^32^{m-i}$ of keys $(J, a_J, a_i, T^i(u) \bmod 2^{m-i})$. The index of stage 2 is a pair of values of $\alpha$ (`AVT`,
  of size at most $V$), and the threshold lies in $[-H, H]$.

Other definitions: `preMax`, `max1` (maxima of parts of $\psi$, module `U_TR`), `badSet`, `goodCls` (bad and good classes, modules `U_FG` and `U_FD`),
`WindowBound` (the form of the hypothesis for assembling the corollary, modules `U_K2b`, `U_K3`, `U_COR`; `c` takes $c^*(2,\cdot)$ and $c^*_{\mathrm{aff}}(2,\cdot)$).
-/
import CollatzProof.Buchi.R3.SRUp.Statements
import CollatzProof.Buchi.R3.LexMax.U_B4b

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-- The profile of layer `i`: $\pi_u(u') = \alpha_{u + 2^iu'}$ ($u' < 2^{m-i}$). -/
noncomputable def prof (m : ℕ) (δ : ℝ) (D : ℕ) (i u : ℕ) : Fin (2 ^ (m - i)) → ℕ :=
  fun u' => alphaSR m δ D (u + 2 ^ i * (u' : ℕ))

/-- The type of profiles of layer `i` (the range of the profiles of $u < 2^i$). -/
abbrev ProfT (m : ℕ) (δ : ℝ) (D : ℕ) (i : ℕ) : Type :=
  ↥(Set.range (fun u : Fin (2 ^ i) => prof m δ D i (u : ℕ)))

/-- The type of values of $\alpha$ (the range of $\alpha_r$ for $r < 2^m$). -/
abbrev AVT (m : ℕ) (δ : ℝ) (D : ℕ) : Type :=
  ↥(Set.range (fun r : Fin (2 ^ m) => alphaSR m δ D (r : ℕ)))

/-- The type of indices of stage 2. -/
abbrev SRIdx (m : ℕ) (δ : ℝ) (D : ℕ) : Type := AVT m δ D × AVT m δ D

/-- The type of states of the machine for SR (stage 1: pairs of profiles of layers `i < m`; stage 2: pairs of values of $\alpha$ and a threshold in $[-H, H]$).
The range of thresholds differs from $[-A_0, B_0 + 1]$ of the written proof, but it suffices, because the thresholds $t$ reachable from $t = 0$ stay in $[-A_0, B_0]$
($\lceil(t + B_0)/2\rceil \le B_0$, $\lceil(t - A_0)/2\rceil \ge -A_0$). -/
abbrev SRState (m : ℕ) (δ : ℝ) (D : ℕ) : Type :=
  (Σ i : Fin m, ProfT m δ D i × ProfT m δ D i) ⊕
    (SRIdx m δ D × Set.Icc (-(srH m δ D : ℤ)) (srH m δ D))

/-- The index of stage 2: $(\alpha_r, \alpha_s)$ for the pair `(r, s)` of classes of the lower `m` digits. -/
noncomputable def srIdx (m : ℕ) (δ : ℝ) (D : ℕ) (r s : ℕ) : SRIdx m δ D :=
  (⟨alphaSR m δ D (r % 2 ^ m), ⟨⟨r % 2 ^ m, Nat.mod_lt _ (by positivity)⟩, rfl⟩⟩,
    ⟨alphaSR m δ D (s % 2 ^ m), ⟨⟨s % 2 ^ m, Nat.mod_lt _ (by positivity)⟩, rfl⟩⟩)

/-- The two-stage machine of `R3/LexMax` applied to SR (stage 1 keeps all pairs of prefix values). The coefficients are $(\alpha_r, \alpha_s)$ and the threshold is 0. -/
noncomputable def srFull (m : ℕ) (δ : ℝ) (D : ℕ) (hm : 1 ≤ m) :
    DFA (ℕ × ℕ) (TwoStageState m (srH m δ D) (SRIdx m δ D)) :=
  UB4b.tsDFA m (srH m δ D) hm (SRIdx m δ D) (srIdx m δ D) (fun p => (p.1 : ℕ)) (fun p => (p.2 : ℕ))
    (fun _ _ => 0) (srRel m δ D)

/-- Maps the pair of prefix values of stage 1 to the pair of profiles (stage 2 unchanged). -/
noncomputable def srQuot (m : ℕ) (δ : ℝ) (D : ℕ) :
    TwoStageState m (srH m δ D) (SRIdx m δ D) → SRState m δ D
  | Sum.inl ⟨i, (a, b)⟩ =>
    Sum.inl ⟨i, (⟨prof m δ D i a, ⟨a, rfl⟩⟩, ⟨prof m δ D i b, ⟨b, rfl⟩⟩)⟩
  | Sum.inr q => Sum.inr q

/-- The maximum so far within the window, $\max_{0 \le j \le i}(S_j(u) + \delta j)$ (the first component of the key of a profile). -/
noncomputable def preMax (δ : ℝ) (i u : ℕ) : ℝ :=
  (Finset.range (i + 1)).sup' Finset.nonempty_range_add_one (fun j => srTerm δ u j)

/-- $\mathrm{Max}_1(w) = \max_{1 \le i \le m+1}(S_i(w) + \delta i)$ (as in the written proof). -/
noncomputable def max1 (m : ℕ) (δ : ℝ) (w : ℕ) : ℝ :=
  (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun j => srTerm δ w (j + 1))

/-- Candidate classes for failure (modulo $2^{m+1}$): $S_{m+1}(w) + \delta(m+1) > 0$. -/
noncomputable def badSet (m : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.range (2 ^ (m + 1))).filter (fun w => 0 < srTerm δ w (m + 1))

/-- Good classes ($\lambda\alpha_{r'} < \alpha_r$, $\lambda = 3^{w \bmod 2}/2$). -/
def goodCls (m : ℕ) (δ : ℝ) (D : ℕ) (w : ℕ) : Prop :=
  3 ^ (w % 2) * alphaSR m δ D (Collatz.Buchi.T w % 2 ^ m) < 2 * alphaSR m δ D (w % 2 ^ m)

/-- Window estimate (the entry to assembling the corollary): the infimum `c N` over the class ($c^*(2,N)$ or $c^*_{\mathrm{aff}}(2,N)$) is at most
$\Pr(S_{m+1} + \delta(m+1) > 0)$ for each window that SR enters with at most `N` states. The first line of the proof of the corollary in the written proof (combining `SRUp.sr_fail` and 3). -/
def WindowBound (c : ℕ → ℝ) : Prop :=
  ∀ (N m : ℕ) (δ : ℝ) (D : ℕ), 1 ≤ m → 0 < δ → δ < Real.log (4 / 3) / 2 → 1 / δ ≤ (D : ℝ) →
    srBound m (srH m δ D) ≤ N → c N ≤ tailPr (m + 1) (-(δ * ((m : ℝ) + 1)))

end Collatz.Buchi.R3.SRUp
