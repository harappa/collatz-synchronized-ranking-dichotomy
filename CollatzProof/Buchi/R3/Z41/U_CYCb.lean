/-
Implementation of the module `U_CYCb` of `R3/Z41` (`Z41.z41B`, `Z41.z41C`, typicality in the family).

Source: (2) of theorem `Z41.z41C` in the written proof.
Route: expand $Y^2$ into a sum over pairs of sequences $(s, s')$, and for each pair
$\Pr(A_s \wedge A_{s'}) \le \Pr(A_s)\Pr(A_{s'}) + [s' \text{ follows } s]\Pr(A_s) + G(U)$
($U$ is the union of the vertices of the two sequences, $G(U) = [U \text{ contains two elements of the same pair}]\,N^{-\lvert U\rvert}$).
Pairs sharing no vertex are independent (`prθ_indep`); following pairs are at most $\ell$ rotations (the lengths are equal);
for the remaining pairs, the two successors of the branching vertex are the two elements of the same pair, with probability at most $N^{-\lvert U\rvert}$ (`prθ_coords`).
The sum of $G$ is grouped by $U$ (each fibre has at most $\lvert U\rvert^{\ell+\ell'}$ elements), and with the number of $p$-element sets containing two elements
of the same pair $\le 4N(2N)^{p-2}$, it is $\le 2^p/N$.
-/
import CollatzProof.Buchi.R3.Z41.Statements
import CollatzProof.Buchi.R3.Z41.U_PROB
import CollatzProof.Buchi.R3.Z41.U_PAIR
import CollatzProof.Buchi.R3.Z41.U_CYCa

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z41

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD
open Filter Topology
open Classical

namespace UCYCb

/-! ### §1 Sequences and edges -/

/-- The next index (in the form used by `Appears`). -/
def nx {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ := ⟨((i : ℕ) + 1) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩

/-- At odd vertices, the edges are determined by the values of $\theta$. -/
lemma gEdge_odd {d : ℕ} {θ : Om d} {a b : Fin (2 ^ (d + 2))} (ha : (a : ℕ) % 2 = 1) :
    GEdge d θ a b ↔ (θ a : ℕ) = (b : ℕ) % 2 ^ (d + 1) := by
  unfold GEdge gS
  split_ifs with h0
  · omega
  · exact eq_comm

/-- The edge $a \to b$ depends only on $\theta_a$. -/
lemma gEdge_congr' {d : ℕ} {θ θ' : Om d} {a b : Fin (2 ^ (d + 2))} (h : θ a = θ' a) :
    GEdge d θ a b ↔ GEdge d θ' a b := by
  unfold GEdge gS
  rw [h]

lemma app_congr {d ℓ : ℕ} {θ θ' : Om d} {s : Fin ℓ → Fin (2 ^ (d + 2))}
    (h : ∀ i, θ (s i) = θ' (s i)) : Appears d ℓ θ s ↔ Appears d ℓ θ' s := by
  unfold Appears
  exact forall_congr' fun i => gEdge_congr' (h i)

lemma mem_cyc {d ℓ : ℕ} {s : Fin ℓ → Fin (2 ^ (d + 2))} :
    s ∈ cycSeqs d ℓ ↔ Function.Injective s ∧ ∀ i, (s i : ℕ) % 2 = 1 := by
  simp [cycSeqs]

lemma app_val {d ℓ : ℕ} {θ : Om d} {s : Fin ℓ → Fin (2 ^ (d + 2))} (hodd : ∀ i, (s i : ℕ) % 2 = 1)
    (h : Appears d ℓ θ s) (i : Fin ℓ) : (θ (s i) : ℕ) = (s (nx i) : ℕ) % 2 ^ (d + 1) :=
  (gEdge_odd (hodd i)).1 (h i)

/-! ### §2 Probabilities and expectations -/

lemma prθ_eq_sum (d : ℕ) (P : Om d → Prop) :
    prθ d P = (∑ θ, if P θ then (1 : ℝ) else 0) / (Fintype.card (Om d) : ℝ) := by
  unfold prθ
  rw [Finset.natCast_card_filter]

/-- The indicator function of the appearance of a sequence. -/
noncomputable def ind (d ℓ : ℕ) (s : Fin ℓ → Fin (2 ^ (d + 2))) (θ : Om d) : ℝ :=
  if Appears d ℓ θ s then 1 else 0

lemma sum_div' {ι : Type*} (I : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ I, f i) / c = ∑ i ∈ I, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

lemma Eθ_sum {d : ℕ} {ι : Type} (I : Finset ι) (f : ι → Om d → ℝ) :
    Eθ d (fun θ => ∑ i ∈ I, f i θ) = ∑ i ∈ I, Eθ d (f i) := by
  unfold Eθ
  rw [Finset.sum_comm, sum_div']

lemma Eθ_div {d : ℕ} (f : Om d → ℝ) (c : ℝ) : Eθ d (fun θ => f θ / c) = Eθ d f / c := by
  unfold Eθ
  rw [← sum_div']
  ring

lemma Eθ_ind (d ℓ : ℕ) (s : Fin ℓ → Fin (2 ^ (d + 2))) :
    Eθ d (ind d ℓ s) = prθ d (fun θ => Appears d ℓ θ s) := by
  rw [prθ_eq_sum]
  rfl

lemma Eθ_ind_mul (d ℓ ℓ' : ℕ) (s : Fin ℓ → Fin (2 ^ (d + 2))) (s' : Fin ℓ' → Fin (2 ^ (d + 2))) :
    Eθ d (fun θ => ind d ℓ s θ * ind d ℓ' s' θ) =
      prθ d (fun θ => Appears d ℓ θ s ∧ Appears d ℓ' θ s') := by
  rw [prθ_eq_sum]
  unfold Eθ ind
  congr 1
  refine Finset.sum_congr rfl fun θ _ => ?_
  by_cases ha : Appears d ℓ θ s <;> by_cases hb : Appears d ℓ' θ s' <;> simp [ha, hb]

lemma ycyc_eq (d L : ℕ) (θ : Om d) :
    Ycyc d L θ = ∑ ℓ ∈ Finset.Icc 1 L, (∑ s ∈ cycSeqs d ℓ, ind d ℓ s θ) / ℓ := by
  unfold Ycyc ind
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.natCast_card_filter]

/-- $a_\ell := \sum_s \Pr(A_s)$. -/
noncomputable def aSum (d ℓ : ℕ) : ℝ := ∑ s ∈ cycSeqs d ℓ, prθ d (fun θ => Appears d ℓ θ s)

/-- The sum over pairs $\sum_{s, s'}\Pr(A_s \wedge A_{s'})$. -/
noncomputable def tSum (d ℓ ℓ' : ℕ) : ℝ :=
  ∑ s ∈ cycSeqs d ℓ, ∑ s' ∈ cycSeqs d ℓ', prθ d (fun θ => Appears d ℓ θ s ∧ Appears d ℓ' θ s')

lemma eY (d L : ℕ) : Eθ d (Ycyc d L) = ∑ ℓ ∈ Finset.Icc 1 L, aSum d ℓ / ℓ := by
  have h : Ycyc d L = fun θ => ∑ ℓ ∈ Finset.Icc 1 L, (∑ s ∈ cycSeqs d ℓ, ind d ℓ s θ) / ℓ :=
    funext (ycyc_eq d L)
  rw [h, Eθ_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Eθ_div (fun θ => ∑ s ∈ cycSeqs d ℓ, ind d ℓ s θ), Eθ_sum]
  unfold aSum
  congr 1
  exact Finset.sum_congr rfl fun s _ => Eθ_ind d ℓ s

lemma eY2 (d L : ℕ) : Eθ d (fun θ => Ycyc d L θ ^ 2) =
    ∑ ℓ ∈ Finset.Icc 1 L, ∑ ℓ' ∈ Finset.Icc 1 L, tSum d ℓ ℓ' / ((ℓ : ℝ) * ℓ') := by
  have h : (fun θ => Ycyc d L θ ^ 2) = fun θ => ∑ ℓ ∈ Finset.Icc 1 L, ∑ ℓ' ∈ Finset.Icc 1 L,
      (∑ s ∈ cycSeqs d ℓ, ∑ s' ∈ cycSeqs d ℓ', ind d ℓ s θ * ind d ℓ' s' θ) / ((ℓ : ℝ) * ℓ') := by
    funext θ
    rw [ycyc_eq, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun ℓ' _ => ?_
    rw [div_mul_div_comm, Finset.sum_mul_sum]
  rw [h, Eθ_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Eθ_sum]
  refine Finset.sum_congr rfl fun ℓ' _ => ?_
  rw [Eθ_div (fun θ => ∑ s ∈ cycSeqs d ℓ, ∑ s' ∈ cycSeqs d ℓ', ind d ℓ s θ * ind d ℓ' s' θ), Eθ_sum]
  unfold tSum
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Eθ_sum]
  exact Finset.sum_congr rfl fun s' _ => Eθ_ind_mul d ℓ ℓ' s s'

/-! ### §3 Classification of pairs -/

/-- $s'$ follows $s$: they share a vertex, and at shared vertices they always go to the same successor. -/
def Follow {d ℓ ℓ' : ℕ} (s : Fin ℓ → Fin (2 ^ (d + 2))) (s' : Fin ℓ' → Fin (2 ^ (d + 2))) : Prop :=
  (∃ i j, s' j = s i) ∧ ∀ i j, s' j = s i → s' (nx j) = s (nx i)

/-- The union of the vertices of two sequences. -/
def U2 {d ℓ ℓ' : ℕ} (s : Fin ℓ → Fin (2 ^ (d + 2))) (s' : Fin ℓ' → Fin (2 ^ (d + 2))) :
    Finset (Fin (2 ^ (d + 2))) :=
  Finset.univ.image s ∪ Finset.univ.image s'

/-- $U$ contains two distinct elements of the same pair. -/
def HasPair (d : ℕ) (U : Finset (Fin (2 ^ (d + 2)))) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ (x : ℕ) % 2 ^ (d + 1) = (y : ℕ) % 2 ^ (d + 1)

/-- The weight $[\text{HasPair}]\,N^{-\lvert U\rvert}$ of the sharing pairs that differ. -/
noncomputable def G (d : ℕ) (U : Finset (Fin (2 ^ (d + 2)))) : ℝ :=
  if HasPair d U then ((1 : ℝ) / 2 ^ (d + 1)) ^ U.card else 0

lemma G_nonneg (d : ℕ) (U : Finset (Fin (2 ^ (d + 2)))) : 0 ≤ G d U := by
  unfold G
  split_ifs
  · positivity
  · exact le_rfl

/-- The inequality for each pair. -/
lemma pair_le {d ℓ ℓ' : ℕ} {s : Fin ℓ → Fin (2 ^ (d + 2))} {s' : Fin ℓ' → Fin (2 ^ (d + 2))}
    (hs : s ∈ cycSeqs d ℓ) (hs' : s' ∈ cycSeqs d ℓ') :
    prθ d (fun θ => Appears d ℓ θ s ∧ Appears d ℓ' θ s') ≤
      prθ d (fun θ => Appears d ℓ θ s) * prθ d (fun θ => Appears d ℓ' θ s') +
      (if Follow s s' then prθ d (fun θ => Appears d ℓ θ s) else 0) + G d (U2 s s') := by
  have hodd := (mem_cyc.1 hs).2
  have hodd' := (mem_cyc.1 hs').2
  have h1 := prθ_nonneg d (fun θ => Appears d ℓ θ s)
  have h2 := prθ_nonneg d (fun θ => Appears d ℓ' θ s')
  have h12 := mul_nonneg h1 h2
  have hG := G_nonneg d (U2 s s')
  have hF : 0 ≤ (if Follow s s' then prθ d (fun θ => Appears d ℓ θ s) else 0) := by
    split_ifs
    · exact h1
    · exact le_rfl
  by_cases hdisj : ∀ i j, s' j ≠ s i
  · -- No shared vertex: independent
    have hind := prθ_indep d (Finset.univ.image s) (fun θ => Appears d ℓ θ s)
      (fun θ => Appears d ℓ' θ s')
      (fun θ θ' h => app_congr fun i => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      (fun θ θ' h => app_congr fun j => h _ (fun hm => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm
        exact hdisj i j hi.symm))
    rw [hind]
    linarith
  by_cases hfol : Follow s s'
  · -- Following pairs
    rw [ite_eq_left hfol]
    have := prθ_mono d (fun θ => Appears d ℓ θ s ∧ Appears d ℓ' θ s') (fun θ => Appears d ℓ θ s)
      (fun θ h => h.1)
    linarith
  -- Sharing pairs that differ
  rw [ite_eq_right hfol]
  push Not at hdisj
  obtain ⟨i0, j0, h0⟩ := hdisj
  have hbad : ∃ i j, s' j = s i ∧ s' (nx j) ≠ s (nx i) := by
    by_contra hc
    push Not at hc
    exact hfol ⟨⟨i0, j0, h0⟩, hc⟩
  obtain ⟨i, j, hij, hne⟩ := hbad
  by_cases hpos : ∃ θ0, Appears d ℓ θ0 s ∧ Appears d ℓ' θ0 s'
  swap
  · push Not at hpos
    have : prθ d (fun θ => Appears d ℓ θ s ∧ Appears d ℓ' θ s') = 0 := by
      have hno : ∀ θ, ¬ (Appears d ℓ θ s ∧ Appears d ℓ' θ s') := fun θ hθ => hpos θ hθ.1 hθ.2
      rw [prθ_eq_sum]
      simp [hno]
    rw [this]
    linarith
  obtain ⟨θ0, ha0, ha0'⟩ := hpos
  have hpair : HasPair d (U2 s s') := by
    refine ⟨s' (nx j), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      s (nx i), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hne, ?_⟩
    rw [← app_val hodd' ha0' j, ← app_val hodd ha0 i, hij]
  have hle : prθ d (fun θ => Appears d ℓ θ s ∧ Appears d ℓ' θ s') ≤
      prθ d (fun θ => ∀ x ∈ U2 s s', θ x ∈ ({θ0 x} : Finset (Fin (2 ^ (d + 1))))) := by
    apply prθ_mono
    rintro θ ⟨ha, ha'⟩ x hx
    rw [Finset.mem_singleton]
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      exact Fin.ext ((app_val hodd ha k).trans (app_val hodd ha0 k).symm)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      exact Fin.ext ((app_val hodd' ha' k).trans (app_val hodd' ha0' k).symm)
  rw [prθ_coords] at hle
  simp only [Finset.card_singleton, Nat.cast_one] at hle
  rw [Finset.prod_const] at hle
  have hGv : G d (U2 s s') = ((1 : ℝ) / 2 ^ (d + 1)) ^ (U2 s s').card := ite_eq_left hpair
  linarith

/-! ### §4 Following pairs are rotations (the lengths are equal) -/

/-- The periodic reading: $s(n \bmod \ell)$. -/
def ev {α : Type} {ℓ : ℕ} (hℓ : 0 < ℓ) (s : Fin ℓ → α) (n : ℕ) : α := s ⟨n % ℓ, Nat.mod_lt n hℓ⟩

lemma ev_succ {α : Type} {ℓ : ℕ} (hℓ : 0 < ℓ) (s : Fin ℓ → α) (n : ℕ) :
    ev hℓ s (n + 1) = s (nx ⟨n % ℓ, Nat.mod_lt n hℓ⟩) := by
  unfold ev nx
  congr 1
  ext
  simp [Nat.mod_add_mod]

lemma ev_fin {α : Type} {ℓ : ℕ} (hℓ : 0 < ℓ) (s : Fin ℓ → α) (i : Fin ℓ) : ev hℓ s i = s i := by
  unfold ev
  congr 1
  ext
  simp [Nat.mod_eq_of_lt i.isLt]

lemma ev_period {α : Type} {ℓ : ℕ} (hℓ : 0 < ℓ) (s : Fin ℓ → α) (n : ℕ) :
    ev hℓ s (n + ℓ) = ev hℓ s n := by
  unfold ev
  congr 1
  ext
  simp

lemma follow_run {d ℓ ℓ' : ℕ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') {s : Fin ℓ → Fin (2 ^ (d + 2))}
    {s' : Fin ℓ' → Fin (2 ^ (d + 2))} (hf : ∀ i j, s' j = s i → s' (nx j) = s (nx i))
    (a b : ℕ) (h : ev hℓ' s' b = ev hℓ s a) : ∀ k, ev hℓ' s' (b + k) = ev hℓ s (a + k) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← add_assoc, ← add_assoc, ev_succ, ev_succ]
    exact hf _ _ ih

lemma dvd_of_ev {α : Type} {ℓ m : ℕ} (hℓ : 0 < ℓ) {s : Fin ℓ → α} (hinj : Function.Injective s)
    (b : ℕ) (h : ev hℓ s (b + m) = ev hℓ s b) : ℓ ∣ m := by
  have h1 := congrArg Fin.val (hinj h)
  simp only at h1
  have h2 : b + m ≡ b + 0 [MOD ℓ] := by simpa [Nat.ModEq] using h1
  exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' _ h2)

lemma follow_len {d ℓ ℓ' : ℕ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') {s : Fin ℓ → Fin (2 ^ (d + 2))}
    {s' : Fin ℓ' → Fin (2 ^ (d + 2))} (hinj : Function.Injective s) (hinj' : Function.Injective s')
    (hfol : Follow s s') : ℓ = ℓ' := by
  obtain ⟨⟨i0, j0, h0⟩, hf⟩ := hfol
  have h0' : ev hℓ' s' j0 = ev hℓ s i0 := by rw [ev_fin, ev_fin]; exact h0
  have run := follow_run hℓ hℓ' hf i0 j0 h0'
  have e1 : ev hℓ' s' (j0 + ℓ) = ev hℓ' s' j0 := by rw [run ℓ, ev_period, h0']
  have e2 : ev hℓ s (i0 + ℓ') = ev hℓ s i0 := by rw [← run ℓ', ev_period, h0']
  exact Nat.dvd_antisymm (dvd_of_ev hℓ hinj _ e2) (dvd_of_ev hℓ' hinj' _ e1)

lemma follow_rot {d ℓ ℓ' : ℕ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') {s : Fin ℓ → Fin (2 ^ (d + 2))}
    {s' : Fin ℓ' → Fin (2 ^ (d + 2))} (hfol : Follow s s') :
    ∃ r ∈ Finset.range ℓ, (fun k : Fin ℓ' => s ⟨(r + k) % ℓ, Nat.mod_lt _ hℓ⟩) = s' := by
  obtain ⟨⟨i0, j0, h0⟩, hf⟩ := hfol
  have h0' : ev hℓ' s' j0 = ev hℓ s i0 := by rw [ev_fin, ev_fin]; exact h0
  have run := follow_run hℓ hℓ' hf i0 j0 h0'
  refine ⟨((i0 : ℕ) + (ℓ' - j0)) % ℓ, Finset.mem_range.2 (Nat.mod_lt _ hℓ), ?_⟩
  funext k
  have hk := run (ℓ' - j0 + k)
  have e : (j0 : ℕ) + (ℓ' - j0 + k) = k + ℓ' := by have := j0.isLt; omega
  rw [e, ev_period, ev_fin] at hk
  rw [hk]
  unfold ev
  congr 1
  ext
  simp only [Nat.mod_add_mod, add_assoc]

lemma follow_card {d ℓ ℓ' : ℕ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') {s : Fin ℓ → Fin (2 ^ (d + 2))}
    (hs : s ∈ cycSeqs d ℓ) :
    ((((cycSeqs d ℓ').filter fun s' => Follow s s').card : ℕ) : ℝ) ≤ if ℓ = ℓ' then (ℓ : ℝ) else 0 := by
  split_ifs with h
  · have hsub : (cycSeqs d ℓ').filter (fun s' => Follow s s') ⊆
        (Finset.range ℓ).image (fun r => fun k : Fin ℓ' => s ⟨(r + k) % ℓ, Nat.mod_lt _ hℓ⟩) := by
      intro s' hs'
      rw [Finset.mem_filter] at hs'
      obtain ⟨r, hr, e⟩ := follow_rot hℓ hℓ' hs'.2
      exact Finset.mem_image.2 ⟨r, hr, e⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    exact_mod_cast this
  · have : (cycSeqs d ℓ').filter (fun s' => Follow s s') = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro s' hs' hf
      exact h (follow_len hℓ hℓ' (mem_cyc.1 hs).1 (mem_cyc.1 hs').1 hf)
    rw [this]
    simp

/-! ### §5 The sum over sharing pairs that differ (grouped by the union) -/

/-- There are at most $4N$ ordered pairs of distinct elements of the same pair. -/
lemma pp_card (d : ℕ) :
    ((Finset.univ : Finset (Fin (2 ^ (d + 2)) × Fin (2 ^ (d + 2)))).filter
      (fun xy => xy.1 ≠ xy.2 ∧ (xy.1 : ℕ) % 2 ^ (d + 1) = (xy.2 : ℕ) % 2 ^ (d + 1))).card ≤
      2 ^ (d + 3) := by
  have hN : 0 < 2 ^ (d + 1) := by positivity
  have h2 : (2 : ℕ) ^ (d + 2) = 2 ^ (d + 1) * 2 := pow_succ 2 (d + 1)
  calc _ ≤ ((Finset.univ : Finset (Fin (2 ^ (d + 2)))) ×ˢ Finset.range 2).card := by
        apply Finset.card_le_card_of_injOn (fun xy => (xy.1, (xy.2 : ℕ) / 2 ^ (d + 1)))
        · intro xy _
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
          rw [Nat.div_lt_iff_lt_mul hN]
          have := xy.2.isLt
          omega
        · intro xy hxy xy' hxy' he
          simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hxy hxy'
          simp only [Prod.mk.injEq] at he
          obtain ⟨he1, he2⟩ := he
          have : (xy.2 : ℕ) = xy'.2 := by
            rw [← Nat.div_add_mod (xy.2 : ℕ) (2 ^ (d + 1)), ← Nat.div_add_mod (xy'.2 : ℕ) (2 ^ (d + 1)),
              he2, ← hxy.2, ← hxy'.2, he1]
          exact Prod.ext he1 (Fin.ext this)
    _ = 2 ^ (d + 3) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range]
        ring

/-- There are at most $4N(2N)^q$ sets of $q+2$ elements containing two elements of the same pair. -/
lemma pair_sets_card (d q : ℕ) :
    (((Finset.univ : Finset (Fin (2 ^ (d + 2)))).powersetCard (q + 2)).filter (HasPair d)).card ≤
      2 ^ (d + 3) * (2 ^ (d + 2)) ^ q := by
  set PP := ((Finset.univ : Finset (Fin (2 ^ (d + 2)) × Fin (2 ^ (d + 2)))).filter
      (fun xy => xy.1 ≠ xy.2 ∧ (xy.1 : ℕ) % 2 ^ (d + 1) = (xy.2 : ℕ) % 2 ^ (d + 1))) with hPP
  have hsub : ((Finset.univ : Finset (Fin (2 ^ (d + 2)))).powersetCard (q + 2)).filter (HasPair d) ⊆
      PP.biUnion (fun xy => ((Finset.univ : Finset (Fin (2 ^ (d + 2)))).powersetCard (q + 2)).filter
        (fun U => xy.1 ∈ U ∧ xy.2 ∈ U)) := by
    intro U hU
    rw [Finset.mem_filter] at hU
    obtain ⟨hUc, x, hx, y, hy, hne, hm⟩ := hU
    rw [Finset.mem_biUnion]
    refine ⟨(x, y), ?_, Finset.mem_filter.2 ⟨hUc, hx, hy⟩⟩
    rw [hPP, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hne, hm⟩
  have hin : ∀ xy ∈ PP, (((Finset.univ : Finset (Fin (2 ^ (d + 2)))).powersetCard (q + 2)).filter
        (fun U => xy.1 ∈ U ∧ xy.2 ∈ U)).card ≤ (2 ^ (d + 2)) ^ q := by
    intro xy hxy
    rw [hPP, Finset.mem_filter] at hxy
    have hne : xy.2 ≠ xy.1 := fun h => hxy.2.1 h.symm
    calc _ ≤ ((Finset.univ : Finset (Fin (2 ^ (d + 2)))).powersetCard q).card := by
          apply Finset.card_le_card_of_injOn (fun U => (U.erase xy.1).erase xy.2)
          · intro U hU
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hU
            obtain ⟨⟨-, hc⟩, hx, hy⟩ := hU
            rw [Finset.mem_coe, Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, ?_⟩
            have hyx : xy.2 ∈ U.erase xy.1 := Finset.mem_erase.2 ⟨hne, hy⟩
            rw [Finset.card_erase_of_mem hyx, Finset.card_erase_of_mem hx, hc]
            omega
          · intro U hU V hV he
            rw [Finset.mem_coe, Finset.mem_filter] at hU hV
            have he' : (U.erase xy.1).erase xy.2 = (V.erase xy.1).erase xy.2 := he
            have hyU : xy.2 ∈ U.erase xy.1 := Finset.mem_erase.2 ⟨hne, hU.2.2⟩
            have hyV : xy.2 ∈ V.erase xy.1 := Finset.mem_erase.2 ⟨hne, hV.2.2⟩
            calc U = insert xy.1 (insert xy.2 ((U.erase xy.1).erase xy.2)) := by
                  rw [Finset.insert_erase hyU, Finset.insert_erase hU.2.1]
              _ = insert xy.1 (insert xy.2 ((V.erase xy.1).erase xy.2)) := by rw [he']
              _ = V := by rw [Finset.insert_erase hyV, Finset.insert_erase hV.2.1]
      _ ≤ (2 ^ (d + 2)) ^ q := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          exact Nat.choose_le_pow _ _
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _xy ∈ PP, (2 ^ (d + 2)) ^ q := Finset.sum_le_sum hin
    _ = PP.card * (2 ^ (d + 2)) ^ q := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (pp_card d)

/-- The sum over the layer of size $p$ is at most $2^p/N$. -/
lemma G_layer (d p : ℕ) :
    ∑ U ∈ (Finset.univ : Finset (Fin (2 ^ (d + 2)))).powersetCard p, G d U ≤
      (2 : ℝ) ^ p / 2 ^ (d + 1) := by
  have hrw : ∀ U ∈ (Finset.univ : Finset (Fin (2 ^ (d + 2)))).powersetCard p,
      G d U = if HasPair d U then ((1 : ℝ) / 2 ^ (d + 1)) ^ p else 0 := by
    intro U hU
    rw [Finset.mem_powersetCard] at hU
    unfold G
    rw [hU.2]
  rw [Finset.sum_congr rfl hrw, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  rcases Nat.lt_or_ge p 2 with hp | hp
  · have hem : ((Finset.univ : Finset (Fin (2 ^ (d + 2)))).powersetCard p).filter (HasPair d) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro U hU hpU
      obtain ⟨x, hx, y, hy, hne, -⟩ := hpU
      have h1 := Finset.one_lt_card.2 ⟨x, hx, y, hy, hne⟩
      rw [(Finset.mem_powersetCard.1 hU).2] at h1
      omega
    rw [hem, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have hc := pair_sets_card d q
    have hc' : ((((Finset.univ : Finset (Fin (2 ^ (d + 2)))).powersetCard (q + 2)).filter
        (HasPair d)).card : ℝ) ≤ (2 : ℝ) ^ (d + 3) * ((2 : ℝ) ^ (d + 2)) ^ q := by
      exact_mod_cast hc
    calc _ ≤ (2 : ℝ) ^ (d + 3) * ((2 : ℝ) ^ (d + 2)) ^ q * ((1 : ℝ) / 2 ^ (d + 1)) ^ (q + 2) := by
          gcongr
      _ = (2 : ℝ) ^ (q + 2) / 2 ^ (d + 1) := by
          rw [← pow_mul, div_pow, one_pow, ← pow_mul, mul_one_div, ← pow_add,
            div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add]
          congr 1
          ring

/-- The sum over sharing pairs that differ: $\le K^K (K+1) 2^K / N$ ($K = \ell + \ell'$). -/
lemma bad_sum (d ℓ ℓ' : ℕ) :
    ∑ s ∈ cycSeqs d ℓ, ∑ s' ∈ cycSeqs d ℓ', G d (U2 s s') ≤
      ((ℓ + ℓ' : ℕ) : ℝ) ^ (ℓ + ℓ') * (((ℓ + ℓ' + 1 : ℕ) : ℝ) * 2 ^ (ℓ + ℓ')) / 2 ^ (d + 1) := by
  -- Extend to all pairs of functions
  have step1 : ∑ s ∈ cycSeqs d ℓ, ∑ s' ∈ cycSeqs d ℓ', G d (U2 s s') ≤
      ∑ st ∈ (Finset.univ : Finset (Fin ℓ → Fin (2 ^ (d + 2)))) ×ˢ
        (Finset.univ : Finset (Fin ℓ' → Fin (2 ^ (d + 2)))), G d (U2 st.1 st.2) := by
    rw [Finset.sum_product]
    calc _ ≤ ∑ s ∈ cycSeqs d ℓ, ∑ s' : Fin ℓ' → Fin (2 ^ (d + 2)), G d (U2 s s') :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => G_nonneg _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => G_nonneg _ _
  refine step1.trans ?_
  set S := (Finset.univ : Finset (Fin ℓ → Fin (2 ^ (d + 2)))) ×ˢ
        (Finset.univ : Finset (Fin ℓ' → Fin (2 ^ (d + 2)))) with hS
  set g : (Fin ℓ → Fin (2 ^ (d + 2))) × (Fin ℓ' → Fin (2 ^ (d + 2))) → Finset (Fin (2 ^ (d + 2))) :=
    fun st => U2 st.1 st.2 with hg
  rw [Finset.sum_comp (G d) g]
  -- The union has size at most $K$, and each fibre has at most $K^K$ elements
  have hcard : ∀ b ∈ S.image g, b.card ≤ ℓ + ℓ' := by
    intro b hb
    obtain ⟨st, -, rfl⟩ := Finset.mem_image.1 hb
    calc (g st).card ≤ (Finset.univ.image st.1).card + (Finset.univ.image st.2).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin ℓ)).card + (Finset.univ : Finset (Fin ℓ')).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = ℓ + ℓ' := by rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hfib : ∀ b ∈ S.image g, ((S.filter fun st => g st = b).card : ℝ) ≤
      ((ℓ + ℓ' : ℕ) : ℝ) ^ (ℓ + ℓ') := by
    intro b hb
    have hsub : S.filter (fun st => g st = b) ⊆
        (Fintype.piFinset fun _ : Fin ℓ => b) ×ˢ (Fintype.piFinset fun _ : Fin ℓ' => b) := by
      intro st h
      rw [Finset.mem_filter] at h
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rw [← h.2]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · rw [← h.2]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const,
      Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
      ← pow_add] at h1
    have h2 : b.card ^ (ℓ + ℓ') ≤ (ℓ + ℓ') ^ (ℓ + ℓ') := Nat.pow_le_pow_left (hcard b hb) _
    exact_mod_cast h1.trans h2
  calc ∑ b ∈ S.image g, (S.filter fun st => g st = b).card • G d b
      ≤ ∑ b ∈ S.image g, ((ℓ + ℓ' : ℕ) : ℝ) ^ (ℓ + ℓ') * G d b := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hfib b hb) (G_nonneg _ _)
    _ = ((ℓ + ℓ' : ℕ) : ℝ) ^ (ℓ + ℓ') * ∑ b ∈ S.image g, G d b := by rw [Finset.mul_sum]
    _ ≤ ((ℓ + ℓ' : ℕ) : ℝ) ^ (ℓ + ℓ') * (((ℓ + ℓ' + 1 : ℕ) : ℝ) * 2 ^ (ℓ + ℓ') / 2 ^ (d + 1)) := by
        gcongr
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (ℓ + ℓ' + 1))
          (fun b hb => Finset.mem_range.2 (Nat.lt_succ_of_le (hcard b hb)))]
        calc _ ≤ ∑ p ∈ Finset.range (ℓ + ℓ' + 1), (2 : ℝ) ^ (ℓ + ℓ') / 2 ^ (d + 1) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp' : p ≤ ℓ + ℓ' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
              calc _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin (2 ^ (d + 2)))).powersetCard p, G d U := by
                    apply Finset.sum_le_sum_of_subset_of_nonneg
                    · intro b hb
                      rw [Finset.mem_filter] at hb
                      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hb.2⟩
                    · exact fun _ _ _ => G_nonneg _ _
                _ ≤ (2 : ℝ) ^ p / 2 ^ (d + 1) := G_layer d p
                _ ≤ (2 : ℝ) ^ (ℓ + ℓ') / 2 ^ (d + 1) := by
                    gcongr
                    · norm_num
          _ = _ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              ring
    _ = _ := by ring

/-! ### §6 The sum for each pair of lengths -/

/-- The constant $K^K(K+1)2^K$ for sharing pairs that differ ($K = \ell + \ell'$). -/
noncomputable def Kb (ℓ ℓ' : ℕ) : ℝ :=
  ((ℓ + ℓ' : ℕ) : ℝ) ^ (ℓ + ℓ') * (((ℓ + ℓ' + 1 : ℕ) : ℝ) * 2 ^ (ℓ + ℓ'))

lemma tSum_le {d ℓ ℓ' : ℕ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') :
    tSum d ℓ ℓ' ≤ aSum d ℓ * aSum d ℓ' + (if ℓ = ℓ' then (ℓ : ℝ) * aSum d ℓ else 0) +
      Kb ℓ ℓ' / 2 ^ (d + 1) := by
  unfold tSum
  have hsplit : ∑ s ∈ cycSeqs d ℓ, ∑ s' ∈ cycSeqs d ℓ',
      (prθ d (fun θ => Appears d ℓ θ s) * prθ d (fun θ => Appears d ℓ' θ s') +
        (if Follow s s' then prθ d (fun θ => Appears d ℓ θ s) else 0) + G d (U2 s s')) =
      aSum d ℓ * aSum d ℓ' +
        (∑ s ∈ cycSeqs d ℓ, ∑ s' ∈ cycSeqs d ℓ',
          if Follow s s' then prθ d (fun θ => Appears d ℓ θ s) else 0) +
        ∑ s ∈ cycSeqs d ℓ, ∑ s' ∈ cycSeqs d ℓ', G d (U2 s s') := by
    simp only [Finset.sum_add_distrib]
    unfold aSum
    rw [Finset.sum_mul_sum]
  have hfol : (∑ s ∈ cycSeqs d ℓ, ∑ s' ∈ cycSeqs d ℓ',
      if Follow s s' then prθ d (fun θ => Appears d ℓ θ s) else 0) ≤
      if ℓ = ℓ' then (ℓ : ℝ) * aSum d ℓ else 0 := by
    calc _ = ∑ s ∈ cycSeqs d ℓ, ((((cycSeqs d ℓ').filter fun s' => Follow s s').card : ℕ) : ℝ) *
          prθ d (fun θ => Appears d ℓ θ s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ cycSeqs d ℓ, (if ℓ = ℓ' then (ℓ : ℝ) else 0) * prθ d (fun θ => Appears d ℓ θ s) :=
          Finset.sum_le_sum fun s hs =>
            mul_le_mul_of_nonneg_right (follow_card hℓ hℓ' hs) (prθ_nonneg _ _)
      _ = if ℓ = ℓ' then (ℓ : ℝ) * aSum d ℓ else 0 := by
          rw [← Finset.mul_sum]
          unfold aSum
          split_ifs
          · rfl
          · exact zero_mul _
  calc _ ≤ ∑ s ∈ cycSeqs d ℓ, ∑ s' ∈ cycSeqs d ℓ',
        (prθ d (fun θ => Appears d ℓ θ s) * prθ d (fun θ => Appears d ℓ' θ s') +
          (if Follow s s' then prθ d (fun θ => Appears d ℓ θ s) else 0) + G d (U2 s s')) :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun s' hs' => pair_le hs hs'
    _ = _ := hsplit
    _ ≤ _ := by
        have hb := bad_sum d ℓ ℓ'
        unfold Kb
        linarith

end UCYCb

open UCYCb in
/-- **(2) of theorem `Z41.z41C`**: $E[Y_L^2] \le E[Y_L]^2 + E[Y_L] + C_L/N$ (pairs with nothing shared are independent; sharing pairs that differ
have at most $N^{v-1}$ labellings, each of probability $N^{-v}$). -/
theorem cycY_sq (L : ℕ) : ∃ C : ℝ, ∀ d : ℕ,
    Eθ d (fun θ => Ycyc d L θ ^ 2) ≤ Eθ d (Ycyc d L) ^ 2 + Eθ d (Ycyc d L) + C / (2 : ℝ) ^ (d + 1) := by
  refine ⟨∑ ℓ ∈ Finset.Icc 1 L, ∑ ℓ' ∈ Finset.Icc 1 L, Kb ℓ ℓ' / ((ℓ : ℝ) * ℓ'), fun d => ?_⟩
  rw [eY2, eY]
  have hA : ∑ ℓ ∈ Finset.Icc 1 L, ∑ ℓ' ∈ Finset.Icc 1 L, aSum d ℓ / ℓ * (aSum d ℓ' / ℓ') =
      (∑ ℓ ∈ Finset.Icc 1 L, aSum d ℓ / ℓ) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have hB : ∑ ℓ ∈ Finset.Icc 1 L, ∑ ℓ' ∈ Finset.Icc 1 L, (if ℓ = ℓ' then aSum d ℓ / ℓ else 0) =
      ∑ ℓ ∈ Finset.Icc 1 L, aSum d ℓ / ℓ := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left hℓ]
  have hC : ∑ ℓ ∈ Finset.Icc 1 L, ∑ ℓ' ∈ Finset.Icc 1 L, Kb ℓ ℓ' / ((ℓ : ℝ) * ℓ') / 2 ^ (d + 1) =
      (∑ ℓ ∈ Finset.Icc 1 L, ∑ ℓ' ∈ Finset.Icc 1 L, Kb ℓ ℓ' / ((ℓ : ℝ) * ℓ')) / 2 ^ (d + 1) := by
    rw [sum_div']
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [sum_div']
  calc _ ≤ ∑ ℓ ∈ Finset.Icc 1 L, ∑ ℓ' ∈ Finset.Icc 1 L,
        (aSum d ℓ / ℓ * (aSum d ℓ' / ℓ') + (if ℓ = ℓ' then aSum d ℓ / ℓ else 0) +
          Kb ℓ ℓ' / ((ℓ : ℝ) * ℓ') / 2 ^ (d + 1)) := by
        refine Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun ℓ' hℓ' => ?_
        have hl : 0 < ℓ := (Finset.mem_Icc.1 hℓ).1
        have hl' : 0 < ℓ' := (Finset.mem_Icc.1 hℓ').1
        have hr : (0 : ℝ) < ℓ := by exact_mod_cast hl
        have hr' : (0 : ℝ) < ℓ' := by exact_mod_cast hl'
        have ht := tSum_le (d := d) hl hl'
        calc tSum d ℓ ℓ' / ((ℓ : ℝ) * ℓ') ≤ (aSum d ℓ * aSum d ℓ' +
              (if ℓ = ℓ' then (ℓ : ℝ) * aSum d ℓ else 0) + Kb ℓ ℓ' / 2 ^ (d + 1)) / ((ℓ : ℝ) * ℓ') :=
              div_le_div_of_nonneg_right ht (by positivity)
          _ = _ := by
              split_ifs with h
              · subst h
                field_simp
              · field_simp
                ring
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [hA, hB, hC]

end Collatz.Buchi.R3.Z41
