import CollatzProof.Buchi.All

/-!
# The results of the paper under their numbers

Root module of the formalization. It imports all other files of `CollatzProof/Buchi` (through
`CollatzProof.Buchi.All`) and restates each kernel-checked result of the paper under the paper's
numbering, as `theorem paper_<kind>_<section>_<number>[_<suffix>] : <statement> := <existing theorem>`
with `<kind>` one of `thm`, `prop`, `lem`, `cor` (Theorems A to D of the introduction: `paper_thm_A`
to `paper_thm_D`). The statement of each alias is a copy of the statement of the existing theorem,
written in the same scope (the `open ... in` prefix repeats the namespace and the `open` commands in
force at the existing theorem, and the section variables it uses are written out as binders); that the
proof term `<existing theorem> <arguments>` is accepted by the kernel confirms that the two
statements agree. The elaborated statements are identical up to the names of bound variables,
except for Lemma 3.3 (`paper_lem_3_3`): there the lattice structure on `ℕ` used by `Finset.sup` is
found through a different instance path than in `General.lean`, since this module imports more of
Mathlib; the two statements are definitionally equal, which the kernel checks. Where a result of
the paper is formalized by several Lean theorems, the suffix tells them apart. Auxiliary lemmas
named in the paper get no alias.

`lake env leanchecker --fresh CollatzProof.Buchi.Paper` rechecks every declaration of the import
closure of this module, hence of the whole formalization.
-/

set_option autoImplicit false

namespace Collatz.Buchi.Paper

/-! ## Introduction: Theorems A to D -/

/-- **Theorem A**: no automatic well-founded descent for $T$ in any base $k \ge 2$ (Theorem 5.16).
  Lean: `Collatz.Buchi.autoWF_all`. -/
theorem paper_thm_A {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n :=
  Collatz.Buchi.autoWF_all hk hN htrans hwf

open Collatz.Buchi.AutoWFAcc Collatz.Buchi in
/-- **Theorem B**: returns to residue classes: no automatic well-founded descent of the return maps
  $T_D$ (Theorem 6.4). Lean: `Collatz.Buchi.AutoWFAcc.autoWF_acc`. -/
theorem paper_thm_B {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsReturn D n j → R (T^[j] n) n :=
  Collatz.Buchi.AutoWFAcc.autoWF_acc hk hN htrans hwf hper hodd

open Collatz.Buchi.AutoWFAcc Collatz.Buchi in
/-- **Theorem B**: the Syracuse map (Corollary 6.5). Lean: `Collatz.Buchi.AutoWFAcc.autoWF_syr`. -/
theorem paper_thm_B_syr {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, n % 2 = 1 → 3 ≤ n → R (syr n) n :=
  Collatz.Buchi.AutoWFAcc.autoWF_syr hk hN htrans hwf

/-- **Theorem C**: synchronized rankings bound excursions (Theorem 3.4). Lean:
  `Collatz.Buchi.excursion_bound`. -/
theorem paper_thm_C {σ : Type*} [Fintype σ] {k : ℕ} {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k)
    (hM : GraphRecognizedBy k Φ M) (f : ℕ → ℕ) (F : Finset ℕ) {c : ℕ} (hc : 1 ≤ c)
    (H1 : ∀ n, n ∉ F → Φ (f n) < Φ n) (H2 : ∀ n, n ≤ c * f n) (n j : ℕ)
    (hout : ∀ i, i < j → f^[i] n ∉ F) :
    f^[j] n < k ^ Fintype.card σ * (k * (k ^ Fintype.card σ * (k * n + 1)) + 1) :=
  Collatz.Buchi.excursion_bound hk hM f F hc H1 H2 n j hout

/-- **Theorem C**: no synchronized ranking for $T$ (Corollary 3.5). Lean:
  `Collatz.Buchi.lemmaB_via_general`. -/
theorem paper_thm_C_T {σ : Type*} [Fintype σ] {k : ℕ} {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k)
    (hM : GraphRecognizedBy k Φ M) : ¬ ∀ n, 2 < n → Φ (T n) < Φ n :=
  Collatz.Buchi.lemmaB_via_general hk hM

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Theorem D**: the dichotomy, maps without neutral cycle (Theorem 4.3). Lean:
  `Collatz.SyncDicho.FMap.sync_dicho_strong`. -/
theorem paper_thm_D {M : ℕ} (g : FMap M) (hn : g.NoNeutral) :
    (g.CondA ↔ g.CondB) ∧ (g.CondB ↔ g.CondC) ∧ (g.CondA ↔ g.CondA') ∧
      (g.CondA ↔ g.CondA'') :=
  Collatz.SyncDicho.FMap.sync_dicho_strong g hn

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Theorem D**: the dichotomy, maps that halt at every positive integer (Theorem 4.3). Lean:
  `Collatz.SyncDicho.FMap.sync_dicho`. -/
theorem paper_thm_D_halt {M : ℕ} (g : FMap M) (hh : g.AllHalt) :
    (g.CondA ↔ g.CondB) ∧ (g.CondB ↔ g.CondC) ∧ (g.CondA ↔ g.CondA') ∧
      (g.CondA ↔ g.CondA'') :=
  Collatz.SyncDicho.FMap.sync_dicho g hh

open Collatz.SyncDicho.FMap Collatz.SyncDicho FirstOrder FirstOrder.Language in
/-- **Theorem D**: Presburger-definable rankings: (a) holds iff a ranking with Presburger-definable
  graph exists (Corollary 4.9 (ii)). Lean: `Collatz.SyncDicho.FMap.sync_dicho_pres`. -/
theorem paper_thm_D_pres {M : ℕ} (g : FMap M) (hn : g.NoNeutral) : g.CondA ↔ g.CondAPres :=
  Collatz.SyncDicho.FMap.sync_dicho_pres g hn

/-! ## Section 2: preliminaries -/

open List in
/-- **Lemma 2.2**: from digits to values. Lean: `Collatz.Buchi.lt_of_len_le`. -/
theorem paper_lem_2_2 {k a b s : ℕ} (hk : 2 ≤ k)
    (h : (Nat.digits k a).length ≤ (Nat.digits k b).length + s) :
    a < k ^ s * (k * b + 1) :=
  Collatz.Buchi.lt_of_len_le hk h

open Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWF in
/-- **Lemma 2.3**: pumping inside a region, with $\lvert V_1V_2V_3\rvert = N$. Lean:
  `Collatz.Buchi.AutoWF2e.pump_region_len`. -/
theorem paper_lem_2_3 {α σ : Type*} [Fintype σ] (M : DFA α σ) {u v : List α}
    (hacc : u ++ v ∈ M.accepts) (hlen : Fintype.card σ < v.length) :
    ∃ a b c r, v = a ++ b ++ c ++ r ∧ b ≠ [] ∧ r ≠ [] ∧
      (a ++ b ++ c).length = Fintype.card σ ∧
      ∀ t : ℕ, u ++ (a ++ List.flatten (List.replicate t b) ++ c ++ r) ∈ M.accepts :=
  Collatz.Buchi.AutoWF2e.pump_region_len M hacc hlen

open List in
/-- **Lemma 2.3**: pumping inside a region, without the length equation. Lean:
  `Collatz.Buchi.pump_region`. -/
theorem paper_lem_2_3_weak {α σ : Type*} [Fintype σ] (M : DFA α σ) {u v : List α}
    (hacc : u ++ v ∈ M.accepts) (hlen : Fintype.card σ < v.length) :
    ∃ a b c r, v = a ++ b ++ c ++ r ∧ b ≠ [] ∧ r ≠ [] ∧
      ∀ t : ℕ, u ++ (a ++ List.flatten (List.replicate t b) ++ c ++ r) ∈ M.accepts :=
  Collatz.Buchi.pump_region M hacc hlen

open List in
/-- **Lemma 2.4**: pumping the padded part. Lean: `Collatz.Buchi.pump_pad`. -/
theorem paper_lem_2_4 {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (M : DFA (ℕ × ℕ) σ) {X Y : ℕ}
    (hacc : encPair k X Y ∈ M.accepts)
    (hlen : (Nat.digits k Y).length + Fintype.card σ < (Nat.digits k X).length) :
    ∃ f : ℕ → ℕ, (∀ t, encPair k (f t) Y ∈ M.accepts) ∧ (∀ t, t ≤ (Nat.digits k (f t)).length) ∧
      (Nat.digits k (f 0)).length < (Nat.digits k X).length :=
  Collatz.Buchi.pump_pad hk M hacc hlen

open Collatz.Buchi.AutoWF List in
/-- **Lemma 2.5**: pumping with an explicit recurrence. Lean: `Collatz.Buchi.AutoWF.pump_pad_val`.
  -/
theorem paper_lem_2_5 {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (M : DFA (ℕ × ℕ) σ) {X Y : ℕ}
    (hacc : encPair k X Y ∈ M.accepts)
    (hlen : (Nat.digits k Y).length + Fintype.card σ < (Nat.digits k X).length) :
    ∃ f : ℕ → ℕ, ∃ β p : ℕ, 0 < β ∧ 1 ≤ p ∧ (∀ t, encPair k (f t) Y ∈ M.accepts) ∧
      ∀ t, f (t + 1) = f t + β * k ^ (p * t) :=
  Collatz.Buchi.AutoWF.pump_pad_val hk M hacc hlen

open Collatz.Buchi.AutoWF List in
/-- **Lemma 2.6**: a finite lower set bounds the digits below it. Lean:
  `Collatz.Buchi.AutoWF.len_le_of_rel_fin`. -/
theorem paper_lem_2_6 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) {x : ℕ} (hfin : {y | R y x}.Finite)
    {y : ℕ} (hyx : R y x) :
    (Nat.digits k y).length ≤ (Nat.digits k x).length + Fintype.card τ :=
  Collatz.Buchi.AutoWF.len_le_of_rel_fin hk hN hfin hyx

/-- **Lemma 2.6**: the same, when every lower set is finite. Lean: `Collatz.Buchi.len_lt_of_rel`. -/
theorem paper_lem_2_6_allFin {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) (hfin : ∀ x, {y | R y x}.Finite)
    {y x : ℕ} (hyx : R y x) :
    (Nat.digits k y).length ≤ (Nat.digits k x).length + Fintype.card τ :=
  Collatz.Buchi.len_lt_of_rel hk hN hfin hyx

open Collatz.Buchi.AutoWF in
/-- **Lemma 2.7 (a)**: elementary facts on $T$: lower bound for iterates. Lean:
  `Collatz.Buchi.AutoWF.le_two_pow_T_iter`. -/
theorem paper_lem_2_7_a (i : ℕ) : ∀ n, n ≤ 2 ^ i * T^[i] n :=
  Collatz.Buchi.AutoWF.le_two_pow_T_iter i

open Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWF in
/-- **Lemma 2.7 (c)**: elementary facts on $T$: iterates of small numbers stay small. Lean:
  `Collatz.Buchi.AutoWF2e.iter_small`. -/
theorem paper_lem_2_7_c (z : ℕ) (hz : z ≤ 2) : ∀ i, T^[i] z ≤ 2 :=
  Collatz.Buchi.AutoWF2e.iter_small z hz

open Collatz.Buchi.AutoWF in
/-- **Lemma 2.7 (d)**: elementary facts on $T$: iterates of $\lambda 2^m - 1$. Lean:
  `Collatz.Buchi.AutoWF.T_iter_mersenne_mul`. -/
theorem paper_lem_2_7_d (a q : ℕ) (hq : 1 ≤ q) :
    ∀ j, j ≤ a → T^[j] (2 ^ a * q - 1) = 3 ^ j * 2 ^ (a - j) * q - 1 :=
  Collatz.Buchi.AutoWF.T_iter_mersenne_mul a q hq

open List in
/-- **Lemma 2.7 (d)**: the case $\lambda = 1$. Lean: `Collatz.Buchi.T_iter_mersenne`. -/
theorem paper_lem_2_7_d_one (a : ℕ) : ∀ j, j ≤ a → T^[j] (2 ^ a - 1) = 3 ^ j * 2 ^ (a - j) - 1 :=
  Collatz.Buchi.T_iter_mersenne a

open List in
/-- **Lemma 2.7 (d)**: the case $\lambda = 1$, lower bound. Lean: `Collatz.Buchi.two_pow_le_T_iter`.
  -/
theorem paper_lem_2_7_d_ge (a : ℕ) (j : ℕ) (hj : j ≤ a) : 2 ^ a - 1 ≤ T^[j] (2 ^ a - 1) :=
  Collatz.Buchi.two_pow_le_T_iter a j hj

open List in
/-- **Lemma 2.7 (e)**: elementary facts on $T$: powers of $3$. Lean:
  `Collatz.Buchi.exists_three_pow_gt`. -/
theorem paper_lem_2_7_e (K : ℕ) : ∃ a, 2 ≤ a ∧ K * 2 ^ a < 3 ^ a - 1 :=
  Collatz.Buchi.exists_three_pow_gt K

open Collatz.Buchi.AutoWF in
/-- **Lemma 2.8**: Terras translation. Lean: `Collatz.Buchi.AutoWF.T_iter_add`. -/
theorem paper_lem_2_8 (j : ℕ) : ∀ n, ∃ e, ∀ m, T^[j] (n + 2 ^ j * m) = T^[j] n + 3 ^ e * m :=
  Collatz.Buchi.AutoWF.T_iter_add j

open Collatz.Buchi.AutoWF List in
/-- **Lemma 2.9 (a)**: chains of descents. Lean: `Collatz.Buchi.AutoWF.rel_iter_chain`. -/
theorem paper_lem_2_9_a {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, 2 < n → R (T n) n) (z J : ℕ) (hJ : ∀ i, i < J → 2 < T^[i] z) :
    ∀ j, 1 ≤ j → j ≤ J → R (T^[j] z) z :=
  Collatz.Buchi.AutoWF.rel_iter_chain htrans hdesc z J hJ

/-- **Lemma 2.9 (b)**: chains of descents along $2^m - 1$. Lean: `Collatz.Buchi.rel_iter_mersenne`.
  -/
theorem paper_lem_2_9_b {R : ℕ → ℕ → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    {Φ : ℕ → ℕ} (hdesc : ∀ n, 2 < n → R (Φ (T n)) (Φ n)) (a : ℕ) (ha : 2 ≤ a) :
    ∀ j, 1 ≤ j → j ≤ a → R (Φ (T^[j] (2 ^ a - 1))) (Φ (2 ^ a - 1)) :=
  Collatz.Buchi.rel_iter_mersenne htrans hdesc a ha

open Collatz.Buchi.AutoWF in
/-- **Lemma 2.10 (a)**: $2$-adic covering: the sums $g_s$. Lean: `Collatz.Buchi.AutoWF.gs_add`. -/
theorem paper_lem_2_10_a (u s : ℕ) : ∀ r, gs u (s + r) = gs u s + u ^ s * gs u r :=
  Collatz.Buchi.AutoWF.gs_add u s

open Collatz.Buchi.AutoWF in
/-- **Lemma 2.10 (a)**: $2$-adic covering: lower bound. Lean: `Collatz.Buchi.AutoWF.le_gs`. -/
theorem paper_lem_2_10_a_ge (u : ℕ) (hu : 1 ≤ u) : ∀ s, s ≤ gs u s :=
  Collatz.Buchi.AutoWF.le_gs u hu

open Collatz.Buchi.AutoWF in
/-- **Lemma 2.10 (b)**: $2$-adic covering: powers of $2$. Lean: `Collatz.Buchi.AutoWF.gs_two_pow`.
  -/
theorem paper_lem_2_10_b (u : ℕ) (hu : u % 4 = 1) :
    ∀ j, ∃ w, w % 2 = 1 ∧ gs u (2 ^ j) = 2 ^ j * w :=
  Collatz.Buchi.AutoWF.gs_two_pow u hu

open Collatz.Buchi.AutoWF in
/-- **Lemma 2.10 (c)**: $2$-adic covering. Lean: `Collatz.Buchi.AutoWF.cover`. -/
theorem paper_lem_2_10_c (u : ℕ) (hu : u % 4 = 1) (a b : ℕ) (ha : a % 2 = 1) :
    ∀ M S0, ∃ s, S0 ≤ s ∧ 2 ^ M ∣ a * gs u s + b :=
  Collatz.Buchi.AutoWF.cover u hu a b ha

/-! ## Section 3: synchronized rankings bound excursions -/

open List in
/-- **Lemma 3.1**: upper digit bound. Lean: `Collatz.Buchi.len_phi_le`. -/
theorem paper_lem_3_1 {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ}
    {M : DFA (ℕ × ℕ) σ} (hM : GraphRecognizedBy k Φ M) (m : ℕ) :
    (Nat.digits k (Φ m)).length ≤ (Nat.digits k m).length + Fintype.card σ :=
  Collatz.Buchi.len_phi_le hk hM m

/-- **Lemma 3.1**: upper bound on values. Lean: `Collatz.Buchi.phi_lt`. -/
theorem paper_lem_3_1_val {σ : Type*} [Fintype σ] {k : ℕ} {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k) (hM : GraphRecognizedBy k Φ M)
    (m : ℕ) : Φ m < k ^ Fintype.card σ * (k * m + 1) :=
  Collatz.Buchi.phi_lt hk hM m

open List in
/-- **Lemma 3.2 (a)**: lower digit bound. Lean: `Collatz.Buchi.len_le_len_phi`. -/
theorem paper_lem_3_2_a {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ}
    {M : DFA (ℕ × ℕ) σ} (hM : GraphRecognizedBy k Φ M)
    (htend : ∀ B, ∃ N, ∀ n, N ≤ n → B < Φ n) (m : ℕ) :
    (Nat.digits k m).length ≤ (Nat.digits k (Φ m)).length + Fintype.card σ :=
  Collatz.Buchi.len_le_len_phi hk hM htend m

/-- **Lemma 3.2 (b)**: finite fibres force growth. Lean: `Collatz.Buchi.tendsto_of_fibers`. -/
theorem paper_lem_3_2_b {Φ : ℕ → ℕ} (hfib : ∀ v, (Φ ⁻¹' {v}).Finite) :
    ∀ B, ∃ N, ∀ n, N ≤ n → B < Φ n :=
  Collatz.Buchi.tendsto_of_fibers hfib

/-- **Lemma 3.2 (b)**: lower bound on values. Lean: `Collatz.Buchi.lt_phi`. -/
theorem paper_lem_3_2_b_val {σ : Type*} [Fintype σ] {k : ℕ} {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k) (hM : GraphRecognizedBy k Φ M)
    (hfib : ∀ v, (Φ ⁻¹' {v}).Finite) (m : ℕ) :
    m < k ^ Fintype.card σ * (k * Φ m + 1) :=
  Collatz.Buchi.lt_phi hk hM hfib m

/-- **Lemma 3.3**: finite fibres. Lean: `Collatz.Buchi.le_pow_rank`. -/
theorem paper_lem_3_3 (f : ℕ → ℕ) (F : Finset ℕ) {c : ℕ} (hc : 1 ≤ c) {Φ : ℕ → ℕ}
    (H1 : ∀ n, n ∉ F → Φ (f n) < Φ n) (H2 : ∀ n, n ≤ c * f n) :
    ∀ m, m ≤ c ^ Φ m * F.sup id :=
  Collatz.Buchi.le_pow_rank f F hc H1 H2

/-- **Theorem 3.4**: synchronized rankings bound excursions. Lean: `Collatz.Buchi.excursion_bound`.
  -/
theorem paper_thm_3_4 {σ : Type*} [Fintype σ] {k : ℕ} {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k)
    (hM : GraphRecognizedBy k Φ M) (f : ℕ → ℕ) (F : Finset ℕ) {c : ℕ} (hc : 1 ≤ c)
    (H1 : ∀ n, n ∉ F → Φ (f n) < Φ n) (H2 : ∀ n, n ≤ c * f n) (n j : ℕ)
    (hout : ∀ i, i < j → f^[i] n ∉ F) :
    f^[j] n < k ^ Fintype.card σ * (k * (k ^ Fintype.card σ * (k * n + 1)) + 1) :=
  Collatz.Buchi.excursion_bound hk hM f F hc H1 H2 n j hout

/-- **Corollary 3.5**: no synchronized ranking for $T$. Lean: `Collatz.Buchi.lemmaB_via_general`. -/
theorem paper_cor_3_5 {σ : Type*} [Fintype σ] {k : ℕ} {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hk : 2 ≤ k)
    (hM : GraphRecognizedBy k Φ M) : ¬ ∀ n, 2 < n → Φ (T n) < Φ n :=
  Collatz.Buchi.lemmaB_via_general hk hM

open List in
/-- **Corollary 3.5**: the same, direct proof. Lean: `Collatz.Buchi.lemmaB`. -/
theorem paper_cor_3_5_direct {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ}
    {M : DFA (ℕ × ℕ) σ} (hM : GraphRecognizedBy k Φ M) :
    ¬ ∀ n, 2 < n → Φ (T n) < Φ n :=
  Collatz.Buchi.lemmaB hk hM

open List in
/-- **Corollary 3.5**: the same, with the automaton existentially quantified. Lean:
  `Collatz.Buchi.lemmaB_recognizable`. -/
theorem paper_cor_3_5_exists {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ} (hΦ : KRecognizable k Φ) :
    ¬ ∀ n, 2 < n → Φ (T n) < Φ n :=
  Collatz.Buchi.lemmaB_recognizable hk hΦ

open List in
/-- **Lemma 3.6 (a)**: the identity is synchronized (two-state automaton `eqDFA`). Lean:
  `Collatz.Buchi.id_graphRecognized`. -/
theorem paper_lem_3_6_a {k : ℕ} (_hk : 2 ≤ k) : GraphRecognizedBy k id eqDFA :=
  Collatz.Buchi.id_graphRecognized _hk

/-- **Lemma 3.6 (b)**: the order $<$ is automatic (two-state automaton `ltDFA`). Lean:
  `Collatz.Buchi.lt_relRecognized`. -/
theorem paper_lem_3_6_b {k : ℕ} (hk : 2 ≤ k) : RelRecognizedBy k (· < ·) ltDFA :=
  Collatz.Buchi.lt_relRecognized hk

/-- **Theorem 3.7**: the order form. Lean: `Collatz.Buchi.lemmaB_order`. -/
theorem paper_thm_3_7 {σ τ : Type*} [Fintype σ] [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {Φ : ℕ → ℕ} {M : DFA (ℕ × ℕ) σ} (hM : GraphRecognizedBy k Φ M)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hfin : ∀ x, {y | R y x}.Finite) :
    ¬ ∀ n, 2 < n → R (Φ (T n)) (Φ n) :=
  Collatz.Buchi.lemmaB_order hk hM hN hirr htrans hfin

/-- **Corollary 3.8 (b)**: two special cases. Lean: `Collatz.Buchi.lemmaB_via_order`. -/
theorem paper_cor_3_8_b {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {Φ : ℕ → ℕ}
    {M : DFA (ℕ × ℕ) σ} (hM : GraphRecognizedBy k Φ M) :
    ¬ ∀ n, 2 < n → Φ (T n) < Φ n :=
  Collatz.Buchi.lemmaB_via_order hk hM

/-! ## Section 4: a dichotomy for synchronized rankings of generalized Collatz maps -/

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Theorem 4.3**: the dichotomy, maps without neutral cycle. Lean:
  `Collatz.SyncDicho.FMap.sync_dicho_strong`. -/
theorem paper_thm_4_3 {M : ℕ} (g : FMap M) (hn : g.NoNeutral) :
    (g.CondA ↔ g.CondB) ∧ (g.CondB ↔ g.CondC) ∧ (g.CondA ↔ g.CondA') ∧
      (g.CondA ↔ g.CondA'') :=
  Collatz.SyncDicho.FMap.sync_dicho_strong g hn

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Theorem 4.3**: the dichotomy, maps that halt at every positive integer. Lean:
  `Collatz.SyncDicho.FMap.sync_dicho`. -/
theorem paper_thm_4_3_halt {M : ℕ} (g : FMap M) (hh : g.AllHalt) :
    (g.CondA ↔ g.CondB) ∧ (g.CondB ↔ g.CondC) ∧ (g.CondA ↔ g.CondA') ∧
      (g.CondA ↔ g.CondA'') :=
  Collatz.SyncDicho.FMap.sync_dicho g hh

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Proposition 4.4 (i)**: halting at every positive integer excludes neutral cycles. Lean:
  `Collatz.SyncDicho.FMap.noNeutral_of_allHalt`. -/
theorem paper_prop_4_4_i {M : ℕ} (g : FMap M) (hh : g.AllHalt) : g.NoNeutral :=
  Collatz.SyncDicho.FMap.noNeutral_of_allHalt g hh

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Proposition 4.4 (ii)**: divisors at least $2$ exclude neutral cycles. Lean:
  `Collatz.SyncDicho.FMap.noNeutral_of_two_le_d`. -/
theorem paper_prop_4_4_ii {M : ℕ} (g : FMap M) (hd : ∀ s β, g.br s = some β → 2 ≤ β.d) : g.NoNeutral :=
  Collatz.SyncDicho.FMap.noNeutral_of_two_le_d g hd

open Collatz.SyncDicho.FMap Collatz.SyncDicho in
/-- **Proposition 4.5**: a neutral cycle excludes every ranking function. Lean:
  `Collatz.SyncDicho.FMap.norank_of_neutral`. -/
theorem paper_prop_4_5 {M : ℕ} (g : FMap M) (h : ¬ g.NoNeutral) :
    ¬ ∃ (Φ : ℕ → ℕ) (F : Finset ℕ), ∀ n, g.Active n → n ∉ F → Φ (g.step n) < Φ n :=
  Collatz.SyncDicho.FMap.norank_of_neutral g h

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Lemma 4.6**: the step on active points. Lean: `Collatz.SyncDicho.FMap.step_spec`. -/
theorem paper_lem_4_6 {M : ℕ} (g : FMap M) (x : ℕ) (hx : 1 ≤ x) {β : Branch} (hβ : g.br (g.cls x) = some β) :
    (β.d : ℤ) * (g.step x : ℤ) = β.A * x + β.b ∧ 1 ≤ g.step x :=
  Collatz.SyncDicho.FMap.step_spec g x hx hβ

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Lemma 4.6**: a step follows an edge of the graph. Lean: `Collatz.SyncDicho.FMap.edge_of_step`.
  -/
theorem paper_lem_4_6_edge {M : ℕ} (g : FMap M) (x : ℕ) (hx : g.Active x) (ht : g.ActiveClass (g.cls (g.step x))) :
    g.Edge (g.cls x) (g.cls (g.step x)) :=
  Collatz.SyncDicho.FMap.edge_of_step g x hx ht

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Lemma 4.7 (i)**: cylinders. Lean: `Collatz.SyncDicho.FMap.cyl`. -/
theorem paper_lem_4_7_i {M : ℕ} (g : FMap M) : ∀ (L : ℕ) (p : ℕ → Fin M), g.Walk L p → ∃ r : ℤ,
    r ≡ ((p 0 : ℕ) : ℤ) [ZMOD (M : ℤ)] ∧
    ∀ x : ℕ, 1 ≤ x → (x : ℤ) ≡ r [ZMOD ((M * g.prodD L p : ℕ) : ℤ)] →
      ∀ i ≤ L, g.cls (g.step^[i] x) = p i :=
  Collatz.SyncDicho.FMap.cyl g

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Lemma 4.7 (i)**: positivity of the iterates. Lean: `Collatz.SyncDicho.FMap.follow_pos`. -/
theorem paper_lem_4_7_i_pos {M : ℕ} (g : FMap M) {L : ℕ} {p : ℕ → Fin M} (hw : g.Walk L p) {x : ℕ} (hx : 1 ≤ x)
    (hf : ∀ i ≤ L, g.cls (g.step^[i] x) = p i) :
    ∀ i ≤ L, 1 ≤ g.step^[i] x :=
  Collatz.SyncDicho.FMap.follow_pos g hw hx hf

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Lemma 4.7 (i)**: activity of the iterates. Lean: `Collatz.SyncDicho.FMap.follow_active`. -/
theorem paper_lem_4_7_i_active {M : ℕ} (g : FMap M) {L : ℕ} {p : ℕ → Fin M} (hw : g.Walk L p) {x : ℕ} (hx : 1 ≤ x)
    (hf : ∀ i ≤ L, g.cls (g.step^[i] x) = p i) :
    ∀ i < L, g.Active (g.step^[i] x) :=
  Collatz.SyncDicho.FMap.follow_active g hw hx hf

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Lemma 4.7 (ii)**: differences along a walk. Lean: `Collatz.SyncDicho.FMap.follow_diff`. -/
theorem paper_lem_4_7_ii {M : ℕ} (g : FMap M) {L : ℕ} {p : ℕ → Fin M} (hw : g.Walk L p) {x x' : ℕ} (hx : 1 ≤ x)
    (hx' : 1 ≤ x') (hf : ∀ i ≤ L, g.cls (g.step^[i] x) = p i)
    (hf' : ∀ i ≤ L, g.cls (g.step^[i] x') = p i) :
    ∀ n ≤ L, (g.prodD n p : ℤ) * ((g.step^[n] x' : ℤ) - (g.step^[n] x : ℤ)) =
      (g.prodA n p : ℤ) * ((x' : ℤ) - (x : ℤ)) :=
  Collatz.SyncDicho.FMap.follow_diff g hw hx hx' hf hf'

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Proposition 4.8**: (a) implies (b). Lean: `Collatz.SyncDicho.FMap.condA_to_condB`. -/
theorem paper_prop_4_8 {M : ℕ} (g : FMap M) : g.CondA → g.CondB :=
  Collatz.SyncDicho.FMap.condA_to_condB g

open Collatz.SyncDicho.FMap Collatz.SyncDicho FirstOrder FirstOrder.Language in
/-- **Corollary 4.9 (i)**: Presburger rankings: a ranking with Presburger-definable graph implies
  (b). Lean: `Collatz.SyncDicho.FMap.condAPres_to_condB`. -/
theorem paper_cor_4_9_i {M : ℕ} (g : FMap M) : g.CondAPres → g.CondB :=
  Collatz.SyncDicho.FMap.condAPres_to_condB g

open Collatz.SyncDicho.FMap Collatz.SyncDicho FirstOrder FirstOrder.Language in
/-- **Corollary 4.9 (ii)**: Presburger rankings: without neutral cycle, (a) iff a ranking with
  Presburger-definable graph exists. Lean: `Collatz.SyncDicho.FMap.sync_dicho_pres`. -/
theorem paper_cor_4_9_ii {M : ℕ} (g : FMap M) (hn : g.NoNeutral) : g.CondA ↔ g.CondAPres :=
  Collatz.SyncDicho.FMap.sync_dicho_pres g hn

open Collatz.SyncDicho.FMap Collatz.SyncDicho FirstOrder FirstOrder.Language in
/-- **Corollary 4.9 (ii)**: class-wise affine rankings are Presburger-definable. Lean:
  `Collatz.SyncDicho.FMap.condA''_to_condAPres`. -/
theorem paper_cor_4_9_ii_affine {M : ℕ} (g : FMap M) : g.CondA'' → g.CondAPres :=
  Collatz.SyncDicho.FMap.condA''_to_condAPres g

open Collatz.SyncDicho.FMap Collatz.SyncDicho in
/-- **Corollary 4.10**: all maps of the family: (a), (a'), (a'') and the Presburger form each iff no
  expanding and no neutral cycle. Lean: `Collatz.SyncDicho.FMap.dicho_all`. -/
theorem paper_cor_4_10 {M : ℕ} (g : FMap M) :
    (g.CondA ↔ g.NoExpanding ∧ g.NoNeutral) ∧ (g.CondA' ↔ g.NoExpanding ∧ g.NoNeutral) ∧
      (g.CondA'' ↔ g.NoExpanding ∧ g.NoNeutral) ∧ (g.CondAPres ↔ g.NoExpanding ∧ g.NoNeutral) :=
  Collatz.SyncDicho.FMap.dicho_all g

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Proposition 4.11**: (b) implies (c). Lean: `Collatz.SyncDicho.FMap.condB_to_condC`. -/
theorem paper_prop_4_11 {M : ℕ} (g : FMap M) : g.CondB → g.CondC :=
  Collatz.SyncDicho.FMap.condB_to_condC g

open scoped Classical in
open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Lemma 4.12**: the potential. Lean: `Collatz.SyncDicho.FMap.potential`. -/
theorem paper_lem_4_12 {M : ℕ} (g : FMap M) (hc : g.NoExpanding) (hn : g.NoNeutral) :
    ∃ a : Fin M → ℕ, (∀ s, 1 ≤ a s) ∧
      ∀ s t β, g.br s = some β → g.Edge s t → β.A * a t < β.d * a s :=
  Collatz.SyncDicho.FMap.potential g hc hn

open Collatz.SyncDicho.FMap Collatz.SyncDicho Collatz.Buchi in
/-- **Proposition 4.13**: (c) implies (a''). Lean: `Collatz.SyncDicho.FMap.condC_to_condA''`. -/
theorem paper_prop_4_13 {M : ℕ} (g : FMap M) (hn : g.NoNeutral) : g.CondC → g.CondA'' :=
  Collatz.SyncDicho.FMap.condC_to_condA'' g hn

open Collatz.SyncDicho Collatz.Buchi in
/-- **Lemma 4.14**: class-wise affine functions are synchronized. Lean:
  `Collatz.SyncDicho.classAffine_recognizable`. -/
theorem paper_lem_4_14 {M k : ℕ} (hM : 0 < M) (hk : 2 ≤ k) (a c : Fin M → ℕ) :
    KRecognizable k (fun n => a ⟨n % M, Nat.mod_lt _ hM⟩ * n + c ⟨n % M, Nat.mod_lt _ hM⟩) :=
  Collatz.SyncDicho.classAffine_recognizable hM hk a c

/-! ## Section 5: no automatic well-founded descent in any base -/

open Collatz.Buchi in
/-- **Theorem 5.1**: bases $2^e$. Lean: `autoWF_pow2`. -/
theorem paper_thm_5_1 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n :=
  _root_.autoWF_pow2 he hN htrans hwf

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.3 (a)**: the identity for the numerator. Lean: `Collatz.Buchi.Drift2.identity`. -/
theorem paper_lem_5_3_a (a b : ℤ) (hb : b % 2 = 1) :
    ∀ t, (2 : ℤ) ^ t * num a b t = 3 ^ q a b t * a + b * S a b t :=
  Collatz.Buchi.Drift2.identity a b hb

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.3 (b)**: the sum $S$: recurrence. Lean: `Collatz.Buchi.Drift2.S_succ`. -/
theorem paper_lem_5_3_b (a b : ℤ) (t : ℕ) :
    S a b (t + 1) = if odd a b t then 3 * S a b t + 2 ^ t else S a b t :=
  Collatz.Buchi.Drift2.S_succ a b t

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.3 (b)**: the sum $S$: upper bound. Lean: `Collatz.Buchi.Drift2.S_le`. -/
theorem paper_lem_5_3_b_le (a b : ℤ) : ∀ t, S a b t ≤ 3 ^ q a b t * 2 ^ t :=
  Collatz.Buchi.Drift2.S_le a b

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.3 (b)**: the sum $S$: vanishing. Lean: `Collatz.Buchi.Drift2.S_eq_zero`. -/
theorem paper_lem_5_3_b_zero (a b : ℤ) : ∀ t, q a b t = 0 → S a b t = 0 :=
  Collatz.Buchi.Drift2.S_eq_zero a b

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.3 (b)**: the sum $S$ modulo $3$. Lean: `Collatz.Buchi.Drift2.S_mod_three`. -/
theorem paper_lem_5_3_b_mod3 (a b : ℤ) : ∀ t, 1 ≤ q a b t → ¬ 3 ∣ S a b t :=
  Collatz.Buchi.Drift2.S_mod_three a b

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.3 (c)**: the numerator at $a = 0$. Lean: `Collatz.Buchi.Drift2.num_zero_left`. -/
theorem paper_lem_5_3_c (b : ℤ) : ∀ i, num 0 b i = 0 :=
  Collatz.Buchi.Drift2.num_zero_left b

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.3 (c)**: the count $q$ at $a = 0$. Lean: `Collatz.Buchi.Drift2.q_zero_left`. -/
theorem paper_lem_5_3_c_q (b : ℤ) : ∀ i, q 0 b i = 0 :=
  Collatz.Buchi.Drift2.q_zero_left b

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.3 (d)**: additivity of the numerator. Lean: `Collatz.Buchi.Drift2.num_add`. -/
theorem paper_lem_5_3_d (a b : ℤ) (i m : ℕ) : num a b (i + m) = num (num a b i) b m :=
  Collatz.Buchi.Drift2.num_add a b i m

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.3 (d)**: additivity of $q$. Lean: `Collatz.Buchi.Drift2.q_add`. -/
theorem paper_lem_5_3_d_q (a b : ℤ) (i : ℕ) : ∀ m, q a b (i + m) = q a b i + q (num a b i) b m :=
  Collatz.Buchi.Drift2.q_add a b i

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.3 (d)**: monotonicity of $q$. Lean: `Collatz.Buchi.Drift2.q_mono`. -/
theorem paper_lem_5_3_d_mono (a b : ℤ) {i t : ℕ} (h : i ≤ t) : q a b i ≤ q a b t :=
  Collatz.Buchi.Drift2.q_mono a b h

open Collatz.Buchi.Drift2 in
/-- **Theorem 5.4**: no bounded upward drift. Lean: `Collatz.Buchi.Drift2.no_bounded_upward_drift`.
  -/
theorem paper_thm_5_4 (a b : ℤ) (hb : b % 2 = 1) (hbpos : 0 < b) (K : ℕ)
    (hK : ∀ i t, i ≤ t → 3 ^ (q a b t - q a b i) ≤ K * 2 ^ (t - i))
    (hinj : ∀ s t, s < t → num a b s ≠ num a b t) : False :=
  Collatz.Buchi.Drift2.no_bounded_upward_drift a b hb hbpos K hK hinj

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.5 (a)**: the shadow. Lean: `Collatz.Buchi.Drift2.shadow`. -/
theorem paper_lem_5_5_a (b : ℤ) (hb : b % 2 = 1) :
    ∀ J (A D : ℤ), num (A + 2 ^ J * D) b J = num A b J + 3 ^ (q A b J) * D :=
  Collatz.Buchi.Drift2.shadow b hb

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.5 (b)**: parities agree. Lean: `Collatz.Buchi.Drift2.odd_agree`. -/
theorem paper_lem_5_5_b (b : ℤ) (hb : b % 2 = 1) (A D : ℤ) (E m : ℕ) (hm : m < E) :
    odd (A + 2 ^ E * D) b m ↔ odd A b m :=
  Collatz.Buchi.Drift2.odd_agree b hb A D E m hm

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.5 (b)**: the counts agree. Lean: `Collatz.Buchi.Drift2.q_agree`. -/
theorem paper_lem_5_5_b_q (b : ℤ) (hb : b % 2 = 1) (A D : ℤ) (E m : ℕ) (hm : m ≤ E) :
    q (A + 2 ^ E * D) b m = q A b m :=
  Collatz.Buchi.Drift2.q_agree b hb A D E m hm

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.5 (c)**: scaling the step. Lean: `Collatz.Buchi.Drift2.step_mul`. -/
theorem paper_lem_5_5_c (b : ℤ) (hb : b % 2 = 1) (y : ℕ) : step b (b * y) = b * (T y : ℤ) :=
  Collatz.Buchi.Drift2.step_mul b hb y

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.5 (c)**: scaling the numerator. Lean: `Collatz.Buchi.Drift2.num_mul`. -/
theorem paper_lem_5_5_c_num (b : ℤ) (hb : b % 2 = 1) (y : ℕ) : ∀ m, num (b * y) b m = b * (T^[m] y : ℤ) :=
  Collatz.Buchi.Drift2.num_mul b hb y

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.5 (c)**: scaling $q$. Lean: `Collatz.Buchi.Drift2.q_mul`. -/
theorem paper_lem_5_5_c_q (b : ℤ) (hb : b % 2 = 1) (y : ℕ) (m : ℕ) : q (b * y) b m = q (y : ℤ) 1 m :=
  Collatz.Buchi.Drift2.q_mul b hb y m

open Collatz.Buchi.Drift2 in
/-- **Lemma 5.5 (c)**: the numerator is a natural number. Lean: `Collatz.Buchi.Drift2.num_nat`. -/
theorem paper_lem_5_5_c_nat (y : ℕ) (m : ℕ) : num (y : ℤ) 1 m = (T^[m] y : ℤ) :=
  Collatz.Buchi.Drift2.num_nat y m

open Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWF in
/-- **Lemma 5.6**: pumping the top digits. Lean: `Collatz.Buchi.AutoWF2e.pump_top_val`. -/
theorem paper_lem_5_6 {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (M : DFA (ℕ × ℕ) σ) {X Y : ℕ}
    (hacc : encPair k X Y ∈ M.accepts)
    (hlen : (Nat.digits k Y).length + Fintype.card σ + 1 ≤ (Nat.digits k X).length) :
    ∃ f : ℕ → ℕ, ∃ l p P Bv Cv : ℕ, 1 ≤ p ∧ p ≤ Fintype.card σ ∧
      (Nat.digits k X).length ≤ l + Fintype.card σ + 1 ∧ 0 < Cv ∧
      (∀ t, encPair k (f t) Y ∈ M.accepts) ∧ f 1 = X ∧
      (∀ t, (k ^ p - 1) * f t + k ^ l * Bv =
        (k ^ p - 1) * P + k ^ (l + p * t) * (Bv + (k ^ p - 1) * Cv)) ∧
      (∀ t, k ^ (l + p * t) ≤ f t) :=
  Collatz.Buchi.AutoWF2e.pump_top_val hk M hacc hlen

open Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWF in
/-- **Lemma 5.7**: the family bound. Lean: `Collatz.Buchi.AutoWF2e.family_bound`. -/
theorem paper_lem_5_7 (C b : ℕ) (hbodd : b % 2 = 1) (a : ℤ) (β₀ : ℕ) (hβ : 0 < β₀)
    (g h : ℕ) (hh : 1 ≤ h) (f : ℕ → ℕ)
    (hfam : ∀ t, (b : ℤ) * (f t : ℤ) = a + 2 ^ (g + h * t) * (β₀ : ℤ))
    (hlow : ∀ t, 2 ^ (g + h * t) ≤ f t)
    (hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ C * (T^[J] (f t) + 1)) :
    ∃ Q, 3 ^ Q ≤ b ∧ ∀ t, Drift2.q a b t ≤ Q :=
  Collatz.Buchi.AutoWF2e.family_bound C b hbodd a β₀ hβ g h hh f hfam hlow hB

open Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWF in
/-- **Lemma 5.8**: the key lemma. Lean: `Collatz.Buchi.AutoWF2e.key`. -/
theorem paper_lem_5_8 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1))) <
      (2 ^ e) ^ Fintype.card τ :=
  Collatz.Buchi.AutoWF2e.key he hN htrans hdesc C x hx y hy hlen

open Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWF in
/-- **Lemma 5.9**: long orbits. Lean: `Collatz.Buchi.AutoWF2e.long_orbit`. -/
theorem paper_lem_5_9 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    ∀ m, T^[m] y ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) + KM :=
  Collatz.Buchi.AutoWF2e.long_orbit he hN htrans hdesc C x hx KM hKM y hy hlen

open Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWF in
/-- **Lemma 5.10 (a)**: orbits hit $\{1,2\}$. Lean: `Collatz.Buchi.AutoWF2e.orbit_hits`. -/
theorem paper_lem_5_10_a {R : ℕ → ℕ → Prop} (hwf : WellFounded R) (hdesc : ∀ n, 2 < n → R (T n) n) :
    ∀ z, ∃ j, T^[j] z ≤ 2 :=
  Collatz.Buchi.AutoWF2e.orbit_hits hwf hdesc

open Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWF in
/-- **Lemma 5.10 (b)**: orbits are bounded. Lean: `Collatz.Buchi.AutoWF2e.orbit_bdd`. -/
theorem paper_lem_5_10_b {R : ℕ → ℕ → Prop} (hwf : WellFounded R) (hdesc : ∀ n, 2 < n → R (T n) n) :
    ∀ z, ∃ B, ∀ m, T^[m] z ≤ B :=
  Collatz.Buchi.AutoWF2e.orbit_bdd hwf hdesc

open Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWF in
/-- **Lemma 5.10 (c)**: orbits are bounded uniformly up to a bound. Lean:
  `Collatz.Buchi.AutoWF2e.orbit_bdd_upto`. -/
theorem paper_lem_5_10_c {R : ℕ → ℕ → Prop} (hwf : WellFounded R)
    (hdesc : ∀ n, 2 < n → R (T n) n) : ∀ M, ∃ K, ∀ z, z ≤ M → ∀ m, T^[m] z ≤ K :=
  Collatz.Buchi.AutoWF2e.orbit_bdd_upto hwf hdesc

open Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWF in
/-- **Lemma 5.11**: the excursion step. Lean: `Collatz.Buchi.AutoWF2e.exc_step`. -/
theorem paper_lem_5_11 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (x : ℕ)
    (hx : ∀ z, R z x → ∀ i,
      T^[i] z ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (z + 1)) :
    ∀ i, T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) :=
  Collatz.Buchi.AutoWF2e.exc_step he hN htrans hdesc KM hKM x hx

open Collatz.Buchi.AutoWF in
/-- **Theorem 5.12**: odd bases. Lean: `Collatz.Buchi.autoWF_odd`. -/
theorem paper_thm_5_12 {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hodd : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n :=
  Collatz.Buchi.autoWF_odd hk3 hodd hN htrans hwf

open Collatz.Buchi.AutoWFEven Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 5.13**: finite lower sets bound excursions. Lean: `Collatz.Buchi.AutoWFEven.exc_of_fin`.
  -/
theorem paper_lem_5_13 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hdesc : ∀ n, 2 < n → R (T n) n)
    {z : ℕ} (hfin : {y | R y z}.Finite) :
    ∀ i, T^[i] z ≤ (k ^ Fintype.card τ * k) * (z + 1) :=
  Collatz.Buchi.AutoWFEven.exc_of_fin hk hN htrans hdesc hfin

open Collatz.Buchi.AutoWFEven Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 5.14**: families in even bases. Lean: `Collatz.Buchi.AutoWFEven.family_even`. -/
theorem paper_lem_5_14 (C b : ℕ) (hbodd : b % 2 = 1) (a : ℤ) (β₀ w : ℕ) (hβ : 0 < β₀)
    (hw3 : 3 ≤ w) (hwodd : w % 2 = 1)
    (h : ℕ) (hh : 1 ≤ h) (f : ℕ → ℕ)
    (hfam : ∀ t, (b : ℤ) * (f t : ℤ) = a + 2 ^ (h * t) * ((β₀ : ℤ) * (w : ℤ) ^ t))
    (hlow : ∀ t, 2 ^ (h * t) ≤ f t)
    (hB : ∀ t J, (∀ m < J, 2 < T^[m] (f t)) →
      ∀ i, T^[i] (T^[J] (f t)) ≤ C * (T^[J] (f t) + 1)) : False :=
  Collatz.Buchi.AutoWFEven.family_even C b hbodd a β₀ w hβ hw3 hwodd h hh f hfam hlow hB

open Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e Collatz.Buchi.AutoWFEven in
/-- **Theorem 5.15**: even bases that are not powers of $2$. Lean: `Collatz.Buchi.autoWF_even`. -/
theorem paper_thm_5_15 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n :=
  Collatz.Buchi.autoWF_even hk hev hnp hN htrans hwf

/-- **Theorem 5.16**: no automatic well-founded descent in any base. Lean:
  `Collatz.Buchi.autoWF_all`. -/
theorem paper_thm_5_16 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, 2 < n → R (T n) n :=
  Collatz.Buchi.autoWF_all hk hN htrans hwf

/-! ## Section 6.1: return maps and the Syracuse map -/

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.2 (a)**: returns: one step outside $D$. Lean:
  `Collatz.Buchi.AutoWFAccAux.two_mul_T_of_notD`. -/
theorem paper_lem_6_2_a {D : Set ℕ} (hodd : ∀ n, n % 2 = 1 → n ∈ D) {v : ℕ} (hv : v ∉ D) : 2 * T v = v :=
  Collatz.Buchi.AutoWFAccAux.two_mul_T_of_notD hodd hv

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.2 (a)**: returns: iterates outside $D$. Lean:
  `Collatz.Buchi.AutoWFAccAux.iter_le_of_notD`. -/
theorem paper_lem_6_2_a_iter {D : Set ℕ} (hodd : ∀ n, n % 2 = 1 → n ∈ D) (w s : ℕ)
    (h : ∀ m < s, T^[m] w ∉ D) : ∀ m ≤ s, T^[m] w ≤ w :=
  Collatz.Buchi.AutoWFAccAux.iter_le_of_notD hodd w s h

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.2 (b)**: returns: $T(n) \le 2n + 1$. Lean:
  `Collatz.Buchi.AutoWFAccAux.T_le_two_mul_add_one`. -/
theorem paper_lem_6_2_b (v : ℕ) : T v ≤ 2 * v + 1 :=
  Collatz.Buchi.AutoWFAccAux.T_le_two_mul_add_one v

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.2 (b)**: returns: iterates after a return. Lean:
  `Collatz.Buchi.AutoWFAccAux.iter_le_after`. -/
theorem paper_lem_6_2_b_after {D : Set ℕ} (hodd : ∀ n, n % 2 = 1 → n ∈ D) (w s : ℕ)
    (h : ∀ m, 1 ≤ m → m < s → T^[m] w ∉ D) : T^[s] w ≤ 2 * w + 1 :=
  Collatz.Buchi.AutoWFAccAux.iter_le_after hodd w s h

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.2 (b)**: returns: bound from a gap. Lean: `Collatz.Buchi.AutoWFAccAux.bound_from_gap`.
  -/
theorem paper_lem_6_2_b_gap {D : Set ℕ} (hodd : ∀ n, n % 2 = 1 → n ∈ D) (z s i : ℕ) (hsi : s ≤ i)
    (hgap : ∀ m, s < m → m < i → T^[m] z ∉ D) : T^[i] z ≤ 2 * T^[s] z + 1 :=
  Collatz.Buchi.AutoWFAccAux.bound_from_gap hodd z s i hsi hgap

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.2 (c)**: returns: the orbit enters $D$. Lean: `Collatz.Buchi.AutoWFAccAux.exists_D`.
  -/
theorem paper_lem_6_2_c {D : Set ℕ} (hodd : ∀ n, n % 2 = 1 → n ∈ D) (w : ℕ) (hw : 1 ≤ w) : ∃ s, T^[s] w ∈ D :=
  Collatz.Buchi.AutoWFAccAux.exists_D hodd w hw

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.2 (c)**: returns: a return time exists. Lean:
  `Collatz.Buchi.AutoWFAccAux.exists_return`. -/
theorem paper_lem_6_2_c_return {D : Set ℕ} (hodd : ∀ n, n % 2 = 1 → n ∈ D) (n : ℕ) (hn : 1 ≤ n) : ∃ j, IsRet D n j :=
  Collatz.Buchi.AutoWFAccAux.exists_return hodd n hn

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.2 (c)**: returns: the return time is unique. Lean:
  `Collatz.Buchi.AutoWFAccAux.isRet_unique`. -/
theorem paper_lem_6_2_c_unique {D : Set ℕ} {n j j' : ℕ} (h : IsRet D n j) (h' : IsRet D n j') : j = j' :=
  Collatz.Buchi.AutoWFAccAux.isRet_unique h h'

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.2 (d)**: returns: the last visit to $D$. Lean: `Collatz.Buchi.AutoWFAccAux.lastD`. -/
theorem paper_lem_6_2_d {D : Set ℕ} (z i : ℕ) (hz : z ∈ D) :
    ∃ s ≤ i, T^[s] z ∈ D ∧ ∀ m, s < m → m ≤ i → T^[m] z ∉ D :=
  Collatz.Buchi.AutoWFAccAux.lastD z i hz

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.3**: the Syracuse map is a return map. Lean: `Collatz.Buchi.AutoWFAccAux.syr_isRet`.
  -/
theorem paper_lem_6_3 (n : ℕ) (hn : n % 2 = 1) :
    IsRet {m | m % 2 = 1} n (padicValNat 2 (3 * n + 1)) ∧
      T^[padicValNat 2 (3 * n + 1)] n = (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1) :=
  Collatz.Buchi.AutoWFAccAux.syr_isRet n hn

open Collatz.Buchi.AutoWFAcc Collatz.Buchi in
/-- **Theorem 6.4**: returns to residue classes. Lean: `Collatz.Buchi.AutoWFAcc.autoWF_acc`. -/
theorem paper_thm_6_4 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsReturn D n j → R (T^[j] n) n :=
  Collatz.Buchi.AutoWFAcc.autoWF_acc hk hN htrans hwf hper hodd

open Collatz.Buchi.AutoWFAcc Collatz.Buchi in
/-- **Theorem 6.4**: returns to residue classes, bases $2^e$. Lean:
  `Collatz.Buchi.AutoWFAcc.autoWF_acc_pow2`. -/
theorem paper_thm_6_4_pow2 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsReturn D n j → R (T^[j] n) n :=
  Collatz.Buchi.AutoWFAcc.autoWF_acc_pow2 he hN htrans hwf hper hodd

open Collatz.Buchi.AutoWFAcc Collatz.Buchi in
/-- **Theorem 6.4**: returns to residue classes, odd bases. Lean:
  `Collatz.Buchi.AutoWFAcc.autoWF_acc_odd`. -/
theorem paper_thm_6_4_odd {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hodd_k : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) (hodd : ∀ n, n % 2 = 1 → n ∈ D) :
    ¬ ∀ n, n ∈ D → 2 < n → ∀ j, IsReturn D n j → R (T^[j] n) n :=
  Collatz.Buchi.AutoWFAcc.autoWF_acc_odd hk3 hodd_k hN htrans hwf hper hodd

open Collatz.Buchi.AutoWFAcc Collatz.Buchi in
/-- **Corollary 6.5**: the Syracuse map. Lean: `Collatz.Buchi.AutoWFAcc.autoWF_syr`. -/
theorem paper_cor_6_5 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) :
    ¬ ∀ n, n % 2 = 1 → 3 ≤ n → R (syr n) n :=
  Collatz.Buchi.AutoWFAcc.autoWF_syr hk hN htrans hwf

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.6**: restriction to $D \times D$. Lean:
  `Collatz.Buchi.AutoWFAccAux.restrict_recognized`. -/
theorem paper_lem_6_6 {τ : Type*} {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) {D : Set ℕ} {c : ℕ} (hper : ∀ n, n ∈ D ↔ n % 2 ^ c ∈ D) :
    RelRecognizedBy k (fun y x => R y x ∧ y ∈ D ∧ x ∈ D) (interH N (dDFA k c D)) :=
  Collatz.Buchi.AutoWFAccAux.restrict_recognized hN hper

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.7**: chains of returns. Lean: `Collatz.Buchi.AutoWFAccAux.chain`. -/
theorem paper_lem_6_7 {D : Set ℕ} {R : ℕ → ℕ → Prop} (hodd : ∀ n, n % 2 = 1 → n ∈ D) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) :
    ∀ s z, z ∈ D → 1 ≤ s → T^[s] z ∈ D → (∀ m < s, 2 < T^[m] z) → R (T^[s] z) z :=
  Collatz.Buchi.AutoWFAccAux.chain hodd htrans hdesc

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.7**: chains of returns, second statement. Lean: `Collatz.Buchi.AutoWFAccAux.chain'`.
  -/
theorem paper_lem_6_7_later {D : Set ℕ} {R : ℕ → ℕ → Prop} (hodd : ∀ n, n % 2 = 1 → n ∈ D) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n)
    {s z : ℕ} (hz : z ∈ D) (hs : 1 ≤ s) (hsD : T^[s] z ∈ D) (h2 : 2 < T^[s] z) :
    R (T^[s] z) z :=
  Collatz.Buchi.AutoWFAccAux.chain' hodd htrans hdesc hz hs hsD h2

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.8 (a)**: orbits hit $\{1,2\}$. Lean: `Collatz.Buchi.AutoWFAccAux.orbit_hits`. -/
theorem paper_lem_6_8_a {D : Set ℕ} {R : ℕ → ℕ → Prop} (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hwf : WellFounded R)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) :
    ∀ z, ∃ j, T^[j] z ≤ 2 :=
  Collatz.Buchi.AutoWFAccAux.orbit_hits hodd hwf hdesc

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.8 (b)**: orbits are bounded (from (a)). Lean:
  `Collatz.Buchi.AutoWFAccAux.orbit_bdd_of_hits`. -/
theorem paper_lem_6_8_b (hhit : ∀ z, ∃ j, T^[j] z ≤ 2) : ∀ z, ∃ B, ∀ m, T^[m] z ≤ B :=
  Collatz.Buchi.AutoWFAccAux.orbit_bdd_of_hits hhit

open Collatz.Buchi.AutoWF2eX0 Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.8 (c)**: orbits are bounded uniformly up to a bound (general form, applied to (b)).
  Lean: `Collatz.Buchi.AutoWF2eX0.orbit_bdd_upto_of`. -/
theorem paper_lem_6_8_c (hbdd : ∀ z, ∃ B, ∀ m, T^[m] z ≤ B) :
    ∀ M, ∃ K, ∀ z, z ≤ M → ∀ m, T^[m] z ≤ K :=
  Collatz.Buchi.AutoWF2eX0.orbit_bdd_upto_of hbdd

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.9**: from returns to all points. Lean: `Collatz.Buchi.AutoWFAccAux.excT`. -/
theorem paper_lem_6_9 {D : Set ℕ} (hodd : ∀ n, n % 2 = 1 → n ∈ D) (C z : ℕ)
    (h : ∀ s, T^[s] z ∈ D → 2 < T^[s] z → ∀ i, T^[i] (T^[s] z) ≤ C * (T^[s] z + 1)) :
    ∀ J i, T^[i] (T^[J] z) ≤ (C + 2) * (T^[J] z + 1) :=
  Collatz.Buchi.AutoWFAccAux.excT hodd C z h

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.10 (a)**: the key lemma for returns. Lean: `Collatz.Buchi.AutoWFAccAux.key_acc`. -/
theorem paper_lem_6_10_a {D : Set ℕ} {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n)
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1))) <
      (2 ^ e) ^ Fintype.card τ :=
  Collatz.Buchi.AutoWFAccAux.key_acc he hN htrans hodd hRD hdesc C x hx y hy hlen

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.10 (b)**: long orbits for returns. Lean: `Collatz.Buchi.AutoWFAccAux.long_orbit_acc`.
  -/
theorem paper_lem_6_10_b {D : Set ℕ} {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n)
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    ∀ m, T^[m] y ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) + KM :=
  Collatz.Buchi.AutoWFAccAux.long_orbit_acc he hN htrans hodd hRD hdesc C x hx KM hKM y hy hlen

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.11**: the excursion step for returns. Lean: `Collatz.Buchi.AutoWFAccAux.exc_step_acc`.
  -/
theorem paper_lem_6_11 {D : Set ℕ} {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (x : ℕ) (hxD : x ∈ D)
    (hx : ∀ z, R z x → ∀ i,
      T^[i] z ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (z + 1)) :
    ∀ i, T^[i] x ≤ (2 * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM) * (x + 1) :=
  Collatz.Buchi.AutoWFAccAux.exc_step_acc he hN htrans hodd hRD hdesc KM hKM x hxD hx

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.12**: bases $2^e$. Lean: `Collatz.Buchi.AutoWFAccAux.core_pow2`. -/
theorem paper_lem_6_12 {D : Set ℕ} {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) : False :=
  Collatz.Buchi.AutoWFAccAux.core_pow2 he hN htrans hwf hodd hRD hdesc

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.13**: finite lower sets bound excursions. Lean:
  `Collatz.Buchi.AutoWFAccAux.exc_of_fin_acc`. -/
theorem paper_lem_6_13 {D : Set ℕ} {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n)
    {z : ℕ} (hzD : z ∈ D) (hfin : {y | R y z}.Finite) :
    ∀ i, T^[i] z ≤ (2 * k ^ Fintype.card τ * k + 2) * (z + 1) :=
  Collatz.Buchi.AutoWFAccAux.exc_of_fin_acc hk hN htrans hodd hdesc hzD hfin

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.14**: all lower sets finite. Lean: `Collatz.Buchi.AutoWFAccAux.contra_allfin`. -/
theorem paper_lem_6_14 {D : Set ℕ} {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hodd : ∀ n, n % 2 = 1 → n ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n)
    (hG : ∀ x, {y | R y x}.Finite) : False :=
  Collatz.Buchi.AutoWFAccAux.contra_allfin hk hN htrans hodd hdesc hG

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.15**: odd bases. Lean: `Collatz.Buchi.AutoWFAccAux.core_odd`. -/
theorem paper_lem_6_15 {D : Set ℕ} {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hoddk : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) : False :=
  Collatz.Buchi.AutoWFAccAux.core_odd hk3 hoddk hN htrans hwf hodd hRD hdesc

open Collatz.Buchi.AutoWFAccAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.16**: even bases that are not powers of $2$. Lean:
  `Collatz.Buchi.AutoWFAccAux.core_even`. -/
theorem paper_lem_6_16 {D : Set ℕ} {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (hodd : ∀ n, n % 2 = 1 → n ∈ D) (hRD : ∀ y x, R y x → y ∈ D ∧ x ∈ D)
    (hdesc : ∀ n, n ∈ D → 2 < n → ∀ j, IsRet D n j → R (T^[j] n) n) : False :=
  Collatz.Buchi.AutoWFAccAux.core_even hk hev hnp hN htrans hwf hodd hRD hdesc

/-! ## Section 6.2: bounded waiting rules and thresholds -/

open Collatz.Buchi.AutoWFWindow Collatz.Buchi in
/-- **Theorem 6.18**: bounded waiting. Lean: `Collatz.Buchi.AutoWFWindow.autoWF_window`. -/
theorem paper_thm_6_18 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (B r : ℕ) (hr : 1 ≤ r) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x :=
  Collatz.Buchi.AutoWFWindow.autoWF_window hk hN htrans hwf B r hr

open Collatz.Buchi.AutoWFWindow Collatz.Buchi in
/-- **Theorem 6.18**: bounded waiting, bases $2^e$. Lean:
  `Collatz.Buchi.AutoWFWindow.autoWF_window_pow2`. -/
theorem paper_thm_6_18_pow2 {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (B r : ℕ) (hr : 1 ≤ r) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x :=
  Collatz.Buchi.AutoWFWindow.autoWF_window_pow2 he hN htrans hwf B r hr

open Collatz.Buchi.AutoWFWindow Collatz.Buchi in
/-- **Theorem 6.18**: bounded waiting, odd bases. Lean:
  `Collatz.Buchi.AutoWFWindow.autoWF_window_odd`. -/
theorem paper_thm_6_18_odd {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hodd_k : k % 2 = 1)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    (B r : ℕ) (hr : 1 ≤ r) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x :=
  Collatz.Buchi.AutoWFWindow.autoWF_window_odd hk3 hodd_k hN htrans hwf B r hr

open Collatz.Buchi.AutoWFWindow Collatz.Buchi in
/-- **Corollary 6.19**: descent beyond a threshold. Lean:
  `Collatz.Buchi.AutoWFWindow.autoWF_X0_all`. -/
theorem paper_cor_6_19 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (X0 : ℕ) :
    ¬ ∀ n, X0 ≤ n → R (T n) n :=
  Collatz.Buchi.AutoWFWindow.autoWF_X0_all hk hN htrans hwf X0

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.20**: climbs within $r$ steps. Lean: `Collatz.Buchi.AutoWFWindowAux.iter_succ_le`. -/
theorem paper_lem_6_20 (j : ℕ) : ∀ v, T^[j] v + 1 ≤ 2 ^ j * (v + 1) :=
  Collatz.Buchi.AutoWFWindowAux.iter_succ_le j

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.20**: climbs within $r$ steps, iterated. Lean:
  `Collatz.Buchi.AutoWFWindowAux.iter_le_pow`. -/
theorem paper_lem_6_20_r (j r : ℕ) (hj : j ≤ r) (v : ℕ) : T^[j] v + 1 ≤ 2 ^ r * (v + 1) :=
  Collatz.Buchi.AutoWFWindowAux.iter_le_pow j r hj v

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.21**: chains of good times. Lean: `Collatz.Buchi.AutoWFWindowAux.chainW`. -/
theorem paper_lem_6_21 {R : ℕ → ℕ → Prop} {B r : ℕ} (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x) (z : ℕ) :
    ∀ J, (∀ m, m ≤ J → B < T^[m] z) → ∃ s, s ≤ J ∧ J < s + r ∧ (s = 0 ∨ R (T^[s] z) z) :=
  Collatz.Buchi.AutoWFWindowAux.chainW htrans hr hdesc z

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.22 (a)**: orbits fall to $B$ or below. Lean:
  `Collatz.Buchi.AutoWFWindowAux.orbit_hitsW`. -/
theorem paper_lem_6_22_a {R : ℕ → ℕ → Prop} {B r : ℕ} (hwf : WellFounded R)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x) :
    ∀ z, ∃ j, T^[j] z < B + 1 :=
  Collatz.Buchi.AutoWFWindowAux.orbit_hitsW hwf hdesc

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.22 (b)**: orbits are bounded (general form, applied with $B + 1$). Lean:
  `Collatz.Buchi.AutoWFWindowAux.bdd_of_hits`. -/
theorem paper_lem_6_22_b (X0 : ℕ) (hhit : ∀ z, ∃ j, T^[j] z < X0) : ∀ z, ∃ K, ∀ m, T^[m] z ≤ K :=
  Collatz.Buchi.AutoWFWindowAux.bdd_of_hits X0 hhit

open Collatz.Buchi.AutoWF2eX0 Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.22 (c)**: orbits are bounded uniformly up to a bound (general form; same Lean theorem
  as Lemma 6.8 (c)). Lean: `Collatz.Buchi.AutoWF2eX0.orbit_bdd_upto_of`. -/
theorem paper_lem_6_22_c (hbdd : ∀ z, ∃ B, ∀ m, T^[m] z ≤ B) :
    ∀ M, ∃ K, ∀ z, z ≤ M → ∀ m, T^[m] z ≤ K :=
  Collatz.Buchi.AutoWF2eX0.orbit_bdd_upto_of hbdd

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.23**: from good times to all points. Lean: `Collatz.Buchi.AutoWFWindowAux.excW`. -/
theorem paper_lem_6_23 {R : ℕ → ℕ → Prop} {B r : ℕ} (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') (C z : ℕ)
    (h : ∀ s, (s = 0 ∨ R (T^[s] z) z) → ∀ i, T^[i] (T^[s] z) ≤ C * (T^[s] z + 1)) :
    ∀ J i, T^[i] (T^[J] z) ≤ (C * 2 ^ r + K') * (T^[J] z + 1) :=
  Collatz.Buchi.AutoWFWindowAux.excW htrans hr hdesc K' hK' C z h

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.24 (a)**: the key lemma for bounded waiting. Lean:
  `Collatz.Buchi.AutoWFWindowAux.key_W`. -/
theorem paper_lem_6_24_a {R : ℕ → ℕ → Prop} {B r : ℕ} {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    3 ^ Drift2.q (y : ℤ) 1 (e * ((Nat.digits (2 ^ e) y).length - (Fintype.card τ + 1))) <
      (2 ^ e) ^ Fintype.card τ :=
  Collatz.Buchi.AutoWFWindowAux.key_W he hN htrans hr hdesc K' hK' C x hx y hy hlen

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.24 (b)**: long orbits for bounded waiting. Lean:
  `Collatz.Buchi.AutoWFWindowAux.long_orbit_W`. -/
theorem paper_lem_6_24_b {R : ℕ → ℕ → Prop} {B r : ℕ} {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    (C x : ℕ) (hx : ∀ z, R z x → ∀ i, T^[i] z ≤ C * (z + 1)) (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (y : ℕ) (hy : R y x)
    (hlen : (Nat.digits (2 ^ e) x).length + Fintype.card τ + 1 ≤ (Nat.digits (2 ^ e) y).length) :
    ∀ m, T^[m] y ≤ (2 ^ e) ^ Fintype.card τ * (y + 1) + KM :=
  Collatz.Buchi.AutoWFWindowAux.long_orbit_W he hN htrans hr hdesc K' hK' C x hx KM hKM y hy hlen

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.25**: the excursion step for bounded waiting. Lean:
  `Collatz.Buchi.AutoWFWindowAux.exc_step_W`. -/
theorem paper_lem_6_25 {R : ℕ → ℕ → Prop} {B r : ℕ} {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') (KM : ℕ)
    (hKM : ∀ z, z ≤ (2 ^ e) ^ Fintype.card τ * ((2 ^ e) ^ (Fintype.card τ + 1) + 1) →
      ∀ m, T^[m] z ≤ KM)
    (x : ℕ)
    (hx : ∀ z, R z x → ∀ i,
      T^[i] z ≤ (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (z + 1)) :
    ∀ i, T^[i] x ≤ (2 ^ r * (2 ^ e) ^ (2 * Fintype.card τ + 2) + KM + K') * (x + 1) :=
  Collatz.Buchi.AutoWFWindowAux.exc_step_W he hN htrans hr hdesc K' hK' KM hKM x hx

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.26**: bases $2^e$. Lean: `Collatz.Buchi.AutoWFWindowAux.core_pow2_W`. -/
theorem paper_lem_6_26 {R : ℕ → ℕ → Prop} {B r : ℕ} {τ : Type*} [Fintype τ] {e : ℕ} (he : 1 ≤ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x) : False :=
  Collatz.Buchi.AutoWFWindowAux.core_pow2_W he hN htrans hwf hr hdesc

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.27**: finite lower sets bound excursions. Lean:
  `Collatz.Buchi.AutoWFWindowAux.exc_of_fin_W`. -/
theorem paper_lem_6_27 {R : ℕ → ℕ → Prop} {B r : ℕ} {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    {z : ℕ} (hfin : {y | R y z}.Finite) :
    ∀ i, T^[i] z ≤ (2 ^ r * k ^ Fintype.card τ * k + K') * (z + 1) :=
  Collatz.Buchi.AutoWFWindowAux.exc_of_fin_W hk hN htrans hr hdesc K' hK' hfin

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.28**: all lower sets finite. Lean: `Collatz.Buchi.AutoWFWindowAux.contra_allfin_W`. -/
theorem paper_lem_6_28 {R : ℕ → ℕ → Prop} {B r : ℕ} {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K')
    (hG : ∀ x, {y | R y x}.Finite) : False :=
  Collatz.Buchi.AutoWFWindowAux.contra_allfin_W hk hN htrans hr hdesc K' hK' hG

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.29**: odd bases. Lean: `Collatz.Buchi.AutoWFWindowAux.core_odd_W`. -/
theorem paper_lem_6_29 {R : ℕ → ℕ → Prop} {B r : ℕ} {τ : Type*} [Fintype τ] {k : ℕ} (hk3 : 3 ≤ k) (hoddk : k % 2 = 1)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') : False :=
  Collatz.Buchi.AutoWFWindowAux.core_odd_W hk3 hoddk hN htrans hwf hr hdesc K' hK'

open Collatz.Buchi.AutoWFWindowAux Collatz.Buchi Collatz.Buchi.AutoWF Collatz.Buchi.AutoWF2e in
/-- **Lemma 6.30**: even bases that are not powers of $2$. Lean:
  `Collatz.Buchi.AutoWFWindowAux.core_even_W`. -/
theorem paper_lem_6_30 {R : ℕ → ℕ → Prop} {B r : ℕ} {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hev : k % 2 = 0)
    (hnp : ¬ ∃ e, k = 2 ^ e)
    {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R) (hr : 1 ≤ r)
    (hdesc : ∀ x, (∀ i, i ≤ r → B < T^[i] x) → ∃ d, 1 ≤ d ∧ d ≤ r ∧ R (T^[d] x) x)
    (K' : ℕ) (hK' : ∀ z, z ≤ B → ∀ m, T^[m] z ≤ K') : False :=
  Collatz.Buchi.AutoWFWindowAux.core_even_W hk hev hnp hN htrans hwf hr hdesc K' hK'

end Collatz.Buchi.Paper
