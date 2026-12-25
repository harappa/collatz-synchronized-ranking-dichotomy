import CollatzProof.Buchi.R3.F56.UF
import CollatzProof.Buchi.R3.F56.UA
import CollatzProof.Buchi.R3.F56.UE

/-!
# `thm2_stmt`: the modification of `core_even`

Proves `thm2_stmt`.

Assembly:
1. Restrict the relation to `D × D` (`restrict_recognized`), and take the class `r_κ` of `lemmaR` for the class of `d0 ∈ D`.
   If all lower sets are finite, `lemmaQ` (proved in `UE.lean`).
2. Otherwise, pump below a minimal `x0` with infinite lower set and, as in the first half of `core_even`, build the family
   `b F(t) = a + 2^{ht} β₀ w^t`.
3. The family lemma `f56g_family` (a modification of `AutoWFEven.family_even`): call a time `m` a "`D`-time" if the class `cls m`
   (`T^m(F t) mod 2^c`, independent of `t` for large `t`) of the limit orbit at time `m` lies in `D`.
   - Between `D`-times, (BD) (`hBD`) by (H$_D$) and the bound on the number of digits.
   - A segment outside `D` is a walk in the outer graph. A walk avoiding the strongly connected components `V_E` of expanding cycles is a walk of `D ∪ V_E`
     (type T1), so `W1i` applies; to one avoiding the components `V_C` of contracting cycles, `W1ii`. By (a), every walk avoids one of them (`f56g_dich`).
   - If there are infinitely many `D`-times, (BD) in every window (`f56g_drift_inf`). If finitely many, the tail walk eventually passes only through vertices
     that occur infinitely often; if a vertex of `V_E` is among them, it is periodic by (b), otherwise (BD) (`f56g_tail`).
   - In either case the numerators of the limit orbit are equal at two times (`no_bounded_upward_drift` or `window_congr`).
   - The family of updates of the periodic point and `cover` give a point of the orbit in the class `r_κ`.
4. That point lies below `x0` by (H$_D$) and transitivity, and its lower set is finite, contradicting `lemmaQ`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi

/-! ## Lemmas on the outer graph -/

section f56g_graph

variable {D : Set ℕ} {c : ℕ}

/-- The vertices in the same strongly connected component as an expanding cycle. -/
def f56g_VE (D : Set ℕ) (c v : ℕ) : Prop :=
  ∃ L p, OutCycle D c L p ∧ Expanding L p ∧ OutReach D c v (p 0) ∧ OutReach D c (p 0) v

/-- The vertices in the same strongly connected component as a contracting cycle. -/
def f56g_VC (D : Set ℕ) (c v : ℕ) : Prop :=
  ∃ L p, OutCycle D c L p ∧ Contracting L p ∧ OutReach D c v (p 0) ∧ OutReach D c (p 0) v

/-- `D ∪ V_E` (a union of classes). -/
def f56g_DE (D : Set ℕ) (c : ℕ) : Set ℕ := {n | n ∈ D ∨ f56g_VE D c (n % 2 ^ c)}

lemma f56g_DE_class (hper : ClassUnion D c) : ClassUnion (f56g_DE D c) c := by
  intro n
  show n ∈ D ∨ f56g_VE D c (n % 2 ^ c) ↔ n % 2 ^ c ∈ D ∨ f56g_VE D c (n % 2 ^ c % 2 ^ c)
  rw [Nat.mod_mod, ← hper n]

lemma f56g_three_pow_ne (q L : ℕ) (hL : 1 ≤ L) : 3 ^ q ≠ 2 ^ L := by
  intro h
  have h1 : (3 ^ q) % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h2 : (2 ^ L) % 2 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
    rw [pow_succ, Nat.mul_mod_left]
  omega

lemma f56g_edge_of_DE {s u : ℕ} (h : OutEdge (f56g_DE D c) c s u) : OutEdge D c s u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, fun h => h3 (Or.inl h), fun h => h4 (Or.inl h), h5⟩

/-- `D ∪ V_E` is of type T1. -/
lemma f56g_DE_T1 : TypeT1 (f56g_DE D c) c := by
  rintro L p ⟨hL, hp, hw⟩
  have hw' : OutWalk D c L p := fun i hi => f56g_edge_of_DE (hw i hi)
  by_contra hcon
  have hle : 2 ^ L ≤ 3 ^ oddCount L p := not_lt.mp hcon
  have hne := f56g_three_pow_ne (oddCount L p) L hL
  have hexp : Expanding L p := lt_of_le_of_ne hle (Ne.symm hne)
  have h0 := hw 0 (by omega)
  apply h0.2.2.1
  right
  rw [Nat.mod_eq_of_lt h0.1]
  exact ⟨L, p, ⟨hL, hp, hw'⟩, hexp, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

lemma f56g_walk_DE {L : ℕ} {p : ℕ → ℕ} (hw : OutWalk D c L p)
    (hav : ∀ i, i ≤ L → ¬ f56g_VE D c (p i)) : OutWalk (f56g_DE D c) c L p := by
  intro i hi
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw i hi
  refine ⟨h1, h2, ?_, ?_, h5⟩
  · rintro (h | h)
    · exact h3 h
    · rw [Nat.mod_eq_of_lt h1] at h; exact hav i (by omega) h
  · rintro (h | h)
    · exact h4 h
    · rw [Nat.mod_eq_of_lt h2] at h; exact hav (i + 1) (by omega) h

lemma f56g_walk_reach {L : ℕ} {p : ℕ → ℕ} (hw : OutWalk D c L p) :
    ∀ a n, a + n ≤ L → OutReach D c (p a) (p (a + n)) := by
  intro a n
  induction n with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ n ih => intro h; exact (ih (by omega)).tail (hw (a + n) (by omega))

lemma f56g_VE_not_T1 (h1 : TypeT1 D c) {v : ℕ} (hv : f56g_VE D c v) : False := by
  obtain ⟨L, p, hcy, he, -, -⟩ := hv
  have := h1 L p hcy
  unfold Expanding at he; unfold Contracting at this; omega

/-- From (a): every walk avoids `V_E` or avoids `V_C`. -/
lemma f56g_dich (hT : TypeT012 D c) {L : ℕ} {p : ℕ → ℕ} (hw : OutWalk D c L p) :
    (∀ i, i ≤ L → ¬ f56g_VE D c (p i)) ∨ (∀ i, i ≤ L → ¬ f56g_VC D c (p i)) := by
  rcases hT with h1 | ⟨h2a, -⟩
  · left; intro i _ hv; exact f56g_VE_not_T1 h1 hv
  · by_contra hcon
    push Not at hcon
    obtain ⟨⟨i, hi, hvi⟩, ⟨j, hj, hvj⟩⟩ := hcon
    obtain ⟨L1, p1, hc1, he1, hr1, hr1'⟩ := hvi
    obtain ⟨L2, p2, hc2, hc2', hr2, hr2'⟩ := hvj
    have hab := h2a L1 p1 L2 p2 hc1 he1 hc2 hc2'
    rcases le_total i j with hij | hji
    · apply hab.1
      have hr := f56g_walk_reach hw i (j - i) (by omega)
      rw [show i + (j - i) = j by omega] at hr
      exact hr1'.trans (hr.trans hr2)
    · apply hab.2
      have hr := f56g_walk_reach hw j (i - j) (by omega)
      rw [show j + (i - j) = i by omega] at hr
      exact hr2'.trans (hr.trans hr1)

/-- From (b): the strongly connected component of an expanding cycle is the cycle itself. -/
lemma f56g_cycle_scc (h2b : TypeT2b D c) {L : ℕ} {p : ℕ → ℕ} (hcy : OutCycle D c L p)
    (he : Expanding L p) {v : ℕ} (h1 : OutReach D c (p 0) v) (h2 : OutReach D c v (p 0)) :
    ∃ i, i < L ∧ v = p i := by
  revert h2
  induction h1 with
  | refl => intro _; exact ⟨0, hcy.1, rfl⟩
  | @tail v1 v2 _ hbc ih =>
    intro h2
    obtain ⟨i, hi, rfl⟩ := ih (Relation.ReflTransGen.head hbc h2)
    have hu := h2b L p hcy he i hi _ hbc h2
    by_cases hlt : i + 1 < L
    · exact ⟨i + 1, hlt, hu⟩
    · refine ⟨0, hcy.1, ?_⟩
      rw [hu, show i + 1 = L by omega, hcy.2.1]

/-- An infinite outer walk eventually avoids `V_E` or becomes periodic. -/
lemma f56g_tail (hT : TypeT012 D c) (w : ℕ → ℕ) (hw : ∀ l, OutEdge D c (w l) (w (l + 1))) :
    (∃ T0, ∀ l, T0 ≤ l → ¬ f56g_VE D c (w l)) ∨
      (∃ T0 d, 1 ≤ d ∧ ∀ l, T0 ≤ l → w (l + d) = w l) := by
  classical
  have hreach : ∀ a n, OutReach D c (w a) (w (a + n)) := by
    intro a n
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih => exact ih.tail (hw (a + n))
  let Nv : ℕ → ℕ := fun v => if hx : ∃ n, ∀ l, n ≤ l → w l ≠ v then Nat.find hx else 0
  let T0 := ∑ v ∈ Finset.range (2 ^ c), Nv v
  have hIO : ∀ l, T0 ≤ l → ∀ n, ∃ l', n ≤ l' ∧ w l' = w l := by
    intro l hl n
    by_contra hcon
    push Not at hcon
    have hex : ∃ n, ∀ l', n ≤ l' → w l' ≠ w l := ⟨n, hcon⟩
    have hlt : w l < 2 ^ c := (hw l).1
    have h1 : Nv (w l) ≤ T0 :=
      Finset.single_le_sum (f := Nv) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
    have h2 : Nv (w l) = Nat.find hex := by simp [Nv, hex]
    exact Nat.find_spec hex l (by omega) rfl
  have hmut : ∀ l1 l2, T0 ≤ l1 → T0 ≤ l2 → OutReach D c (w l1) (w l2) := by
    intro l1 l2 _ h2
    obtain ⟨l', hl', he⟩ := hIO l2 h2 l1
    have := hreach l1 (l' - l1)
    rwa [show l1 + (l' - l1) = l' by omega, he] at this
  by_cases hE : ∃ l, T0 ≤ l ∧ f56g_VE D c (w l)
  · right
    obtain ⟨l0, hl0, L, p, hcy, he, hr1, hr2⟩ := hE
    have hT1 : ¬ TypeT1 D c := fun h1 => f56g_VE_not_T1 h1 ⟨L, p, hcy, he, hr1, hr2⟩
    have h2b : TypeT2b D c := by
      rcases hT with h | ⟨_, h⟩
      · exact absurd h hT1
      · exact h
    have hon : ∀ l, T0 ≤ l → ∃ i, i < L ∧ w l = p i := fun l hl =>
      f56g_cycle_scc h2b hcy he (hr2.trans (hmut l0 l hl0 hl)) ((hmut l l0 hl hl0).trans hr1)
    have hsucc : ∀ l, T0 ≤ l → ∀ i, i < L → w l = p i → w (l + 1) = p (i + 1) := by
      intro l hl i hi hwl
      have hedge := hw l
      rw [hwl] at hedge
      have hback : OutReach D c (w (l + 1)) (p 0) :=
        (hmut (l + 1) l0 (by omega) hl0).trans hr1
      exact h2b L p hcy he i hi _ hedge hback
    have hrun : ∀ l, T0 ≤ l → ∀ i n, i + n ≤ L → w l = p i → w (l + n) = p (i + n) := by
      intro l hl i n
      induction n with
      | zero => intro _ h; simpa using h
      | succ n ih =>
        intro hin h
        have h1 := ih (by omega) h
        rw [← Nat.add_assoc, ← Nat.add_assoc]
        exact hsucc (l + n) (by omega) (i + n) (by omega) h1
    refine ⟨T0, L, hcy.1, fun l hl => ?_⟩
    obtain ⟨i, hi, hwi⟩ := hon l hl
    have h1 := hrun l hl i (L - i) (by omega) hwi
    rw [show i + (L - i) = L by omega, hcy.2.1] at h1
    have h2 := hrun (l + (L - i)) (by omega) 0 i (by omega) h1
    rw [Nat.zero_add, show l + (L - i) + i = l + L by omega] at h2
    rw [h2, hwi]
  · left
    push Not at hE
    exact ⟨T0, hE⟩

end f56g_graph

/-! ## Estimates of the stretch over windows (`Q` is the cumulative number of odd steps) -/

section f56g_growth

/-- The upper bound on the climb over the window `[i, j)`: `3^{Q j - Q i} ≤ K 2^{j-i}`. -/
def f56g_Bd (Q : ℕ → ℕ) (i j K : ℕ) : Prop := 3 ^ (Q j - Q i) ≤ K * 2 ^ (j - i)

/-- The lower bound on the stretch over the window `[i, j)`: `2^{j-i} ≤ K 3^{Q j - Q i}`. -/
def f56g_Lb (Q : ℕ → ℕ) (i j K : ℕ) : Prop := 2 ^ (j - i) ≤ K * 3 ^ (Q j - Q i)

variable {Q : ℕ → ℕ}

lemma f56g_Q_le (hQs : ∀ m, Q m ≤ Q (m + 1) ∧ Q (m + 1) ≤ Q m + 1) {i j : ℕ} (hij : i ≤ j) :
    Q i ≤ Q j ∧ Q j ≤ Q i + (j - i) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = i + n := ⟨j - i, by omega⟩
  rw [show i + n - i = n by omega]
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hQs (i + n)
    have h2 := ih (by omega)
    rw [← Nat.add_assoc]
    omega

lemma f56g_Bd_mono {i j K K' : ℕ} (hK : K ≤ K') (h : f56g_Bd Q i j K) : f56g_Bd Q i j K' :=
  le_trans h (Nat.mul_le_mul_right _ hK)

lemma f56g_Lb_mono {i j K K' : ℕ} (hK : K ≤ K') (h : f56g_Lb Q i j K) : f56g_Lb Q i j K' :=
  le_trans h (Nat.mul_le_mul_right _ hK)

lemma f56g_Bd_trans (hQs : ∀ m, Q m ≤ Q (m + 1) ∧ Q (m + 1) ≤ Q m + 1) {i m j K1 K2 : ℕ}
    (him : i ≤ m) (hmj : m ≤ j) (h1 : f56g_Bd Q i m K1) (h2 : f56g_Bd Q m j K2) :
    f56g_Bd Q i j (K1 * K2) := by
  have q1 := f56g_Q_le hQs him
  have q2 := f56g_Q_le hQs hmj
  unfold f56g_Bd at *
  rw [show Q j - Q i = (Q m - Q i) + (Q j - Q m) by omega, show j - i = (m - i) + (j - m) by omega,
    pow_add, pow_add]
  calc 3 ^ (Q m - Q i) * 3 ^ (Q j - Q m) ≤ (K1 * 2 ^ (m - i)) * (K2 * 2 ^ (j - m)) :=
        Nat.mul_le_mul h1 h2
    _ = K1 * K2 * (2 ^ (m - i) * 2 ^ (j - m)) := by ring

lemma f56g_Lb_trans (hQs : ∀ m, Q m ≤ Q (m + 1) ∧ Q (m + 1) ≤ Q m + 1) {i m j K1 K2 : ℕ}
    (him : i ≤ m) (hmj : m ≤ j) (h1 : f56g_Lb Q i m K1) (h2 : f56g_Lb Q m j K2) :
    f56g_Lb Q i j (K1 * K2) := by
  have q1 := f56g_Q_le hQs him
  have q2 := f56g_Q_le hQs hmj
  unfold f56g_Lb at *
  rw [show Q j - Q i = (Q m - Q i) + (Q j - Q m) by omega, show j - i = (m - i) + (j - m) by omega,
    pow_add, pow_add]
  calc 2 ^ (m - i) * 2 ^ (j - m) ≤ (K1 * 3 ^ (Q m - Q i)) * (K2 * 3 ^ (Q j - Q m)) :=
        Nat.mul_le_mul h1 h2
    _ = K1 * K2 * (3 ^ (Q m - Q i) * 3 ^ (Q j - Q m)) := by ring

/-- The trivial upper bound: `3^{Δq} ≤ 3^{j-i} 2^{j-i}`. -/
lemma f56g_Bd_triv (hQs : ∀ m, Q m ≤ Q (m + 1) ∧ Q (m + 1) ≤ Q m + 1) {i j : ℕ} (hij : i ≤ j) :
    f56g_Bd Q i j (3 ^ (j - i)) := by
  have q1 := f56g_Q_le hQs hij
  unfold f56g_Bd
  calc 3 ^ (Q j - Q i) ≤ 3 ^ (j - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ 3 ^ (j - i) * 2 ^ (j - i) := Nat.le_mul_of_pos_right _ (by positivity)

lemma f56g_Bd_short (hQs : ∀ m, Q m ≤ Q (m + 1) ∧ Q (m + 1) ≤ Q m + 1) {i j : ℕ} (hij : i ≤ j)
    (h2 : j - i ≤ 2) : f56g_Bd Q i j 4 := by
  have q1 := f56g_Q_le hQs hij
  unfold f56g_Bd
  have h3 : 3 ^ (Q j - Q i) ≤ 3 ^ (j - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 3 ^ (j - i) ≤ 4 * 2 ^ (j - i) := by
    generalize j - i = n at h2
    interval_cases n <;> norm_num
  omega

lemma f56g_Lb_short {i j : ℕ} (h2 : j - i ≤ 2) : f56g_Lb Q i j 4 := by
  unfold f56g_Lb
  have h3 : 2 ^ (j - i) ≤ 4 := by
    generalize j - i = n at h2
    interval_cases n <;> norm_num
  have h4 : 1 ≤ 3 ^ (Q j - Q i) := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

/-- From an upper bound on an inner window to the window extended by one step at each end. -/
lemma f56g_Bd_ext (hQs : ∀ m, Q m ≤ Q (m + 1) ∧ Q (m + 1) ≤ Q m + 1) {A B K : ℕ} (hK : 1 ≤ K)
    (hin : ∀ x y, A ≤ x → x ≤ y → y ≤ B → f56g_Bd Q x y K) :
    ∀ x y, A ≤ x + 1 → x ≤ y → y ≤ B + 1 → f56g_Bd Q x y (16 * K) := by
  intro x y hx hxy hy
  by_cases hs : y - x ≤ 2
  · exact f56g_Bd_mono (by omega) (f56g_Bd_short hQs hxy hs)
  · have h1 := f56g_Bd_short hQs (i := x) (j := max A x) (by omega) (by omega)
    have h2 := hin (max A x) (min y B) (by omega) (by omega) (by omega)
    have h3 := f56g_Bd_short hQs (i := min y B) (j := y) (by omega) (by omega)
    have h12 := f56g_Bd_trans hQs (by omega) (by omega) h1 h2
    have h123 := f56g_Bd_trans hQs (by omega) (by omega) h12 h3
    exact f56g_Bd_mono (by nlinarith) h123

lemma f56g_Lb_ext (hQs : ∀ m, Q m ≤ Q (m + 1) ∧ Q (m + 1) ≤ Q m + 1) {A B K : ℕ} (hK : 1 ≤ K)
    (hin : ∀ x y, A ≤ x → x ≤ y → y ≤ B → f56g_Lb Q x y K) :
    ∀ x y, A ≤ x + 1 → x ≤ y → y ≤ B + 1 → f56g_Lb Q x y (16 * K) := by
  intro x y hx hxy hy
  by_cases hs : y - x ≤ 2
  · exact f56g_Lb_mono (by omega) (f56g_Lb_short hs)
  · have h1 := f56g_Lb_short (Q := Q) (i := x) (j := max A x) (by omega)
    have h2 := hin (max A x) (min y B) (by omega) (by omega) (by omega)
    have h3 := f56g_Lb_short (Q := Q) (i := min y B) (j := y) (by omega)
    have h12 := f56g_Lb_trans hQs (by omega) (by omega) h1 h2
    have h123 := f56g_Lb_trans hQs (by omega) (by omega) h12 h3
    exact f56g_Lb_mono (by nlinarith) h123

/-- An upper bound on the middle window from (BD) at both ends and the lower bounds on the stretch on both sides. -/
lemma f56g_sandwich (hQs : ∀ m, Q m ≤ Q (m + 1) ∧ Q (m + 1) ≤ Q m + 1) {s x y s' C K1 K2 : ℕ}
    (hsx : s ≤ x) (hxy : x ≤ y) (hys : y ≤ s') (hC : f56g_Bd Q s s' C)
    (h1 : f56g_Lb Q s x K1) (h2 : f56g_Lb Q y s' K2) : f56g_Bd Q x y (C * K1 * K2) := by
  have q1 := f56g_Q_le hQs hsx
  have q2 := f56g_Q_le hQs hxy
  have q3 := f56g_Q_le hQs hys
  unfold f56g_Bd f56g_Lb at *
  have eQ : Q s' - Q s = (Q x - Q s) + (Q y - Q x) + (Q s' - Q y) := by omega
  have eT : s' - s = (x - s) + (y - x) + (s' - y) := by omega
  rw [eQ, eT, pow_add, pow_add, pow_add, pow_add] at hC
  have hpos : 0 < 2 ^ (x - s) * 2 ^ (s' - y) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc 3 ^ (Q y - Q x) * (2 ^ (x - s) * 2 ^ (s' - y))
      ≤ 3 ^ (Q y - Q x) * ((K1 * 3 ^ (Q x - Q s)) * (K2 * 3 ^ (Q s' - Q y))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = K1 * K2 * (3 ^ (Q x - Q s) * 3 ^ (Q y - Q x) * 3 ^ (Q s' - Q y)) := by ring
    _ ≤ K1 * K2 * (C * (2 ^ (x - s) * 2 ^ (y - x) * 2 ^ (s' - y))) := Nat.mul_le_mul_left _ hC
    _ = C * K1 * K2 * 2 ^ (y - x) * (2 ^ (x - s) * 2 ^ (s' - y)) := by ring

end f56g_growth

lemma f56g_oddCount_succ (L : ℕ) (p : ℕ → ℕ) :
    oddCount (L + 1) p = oddCount L p + if p L % 2 = 1 then 1 else 0 := by
  unfold oddCount
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

/-! ## The combinatorial step on the sequence of classes: (BD) in every window, or periodicity of the sequence of classes -/

theorem f56g_drift_or_per {D : Set ℕ} {c : ℕ} (hT : TypeT012 D c) (cls Q : ℕ → ℕ)
    (hQ : ∀ m, Q (m + 1) = Q m + (if cls m % 2 = 1 then 1 else 0))
    (hedge : ∀ m, cls m ∉ D → cls (m + 1) ∉ D → OutEdge D c (cls m) (cls (m + 1)))
    (hD0 : cls 0 ∈ D) (C : ℕ) (hC : 1 ≤ C)
    (hDD : ∀ i j, i ≤ j → cls i ∈ D → cls j ∈ D → f56g_Bd Q i j C) :
    (∃ K, ∀ i j, i ≤ j → f56g_Bd Q i j K) ∨
      (∃ s d, 1 ≤ d ∧ ∀ m, s ≤ m → cls (m + d) = cls m) := by
  classical
  have hQs : ∀ m, Q m ≤ Q (m + 1) ∧ Q (m + 1) ≤ Q m + 1 := by
    intro m; rw [hQ m]; split_ifs <;> omega
  have hcnt : ∀ i L, oddCount L (fun l => cls (i + l)) = Q (i + L) - Q i := by
    intro i L
    induction L with
    | zero => simp [oddCount]
    | succ L ih =>
      rw [f56g_oddCount_succ, ih, ← Nat.add_assoc, hQ (i + L)]
      have := (f56g_Q_le hQs (Nat.le_add_right i L)).1
      split_ifs <;> omega
  obtain ⟨K0, a0, b0, hK0, hab, hW⟩ := W1i (f56g_DE_T1 (D := D) (c := c))
  set K1 := 2 ^ (2 ^ c) with hK1
  have hK11 : 1 ≤ K1 := Nat.one_le_two_pow
  -- Upper bound on an outer walk avoiding `V_E` (`W1i` applied to `D ∪ V_E`)
  have hBdE : ∀ x L, (∀ l, l < L → OutEdge D c (cls (x + l)) (cls (x + l + 1))) →
      (∀ l, l ≤ L → ¬ f56g_VE D c (cls (x + l))) → f56g_Bd Q x (x + L) K0 := by
    intro x L hw hav
    have hw' : OutWalk D c L (fun l => cls (x + l)) := fun l hl => hw l hl
    have h := hW L _ (f56g_walk_DE hw' hav)
    rw [hcnt] at h
    have hb1 : 1 ≤ b0 ^ L := Nat.one_le_pow _ _ (by omega)
    have hab' : a0 ^ L ≤ b0 ^ L := Nat.pow_le_pow_left hab.le L
    unfold f56g_Bd
    rw [show x + L - x = L by omega]
    have h2 : 3 ^ (Q (x + L) - Q x) * b0 ^ L ≤ K0 * 2 ^ L * b0 ^ L :=
      le_trans h (Nat.mul_le_mul_left _ hab')
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  -- Lower bound on an outer walk avoiding `V_C` (`W1ii`)
  have hLbC : ∀ x L, (∀ l, l < L → OutEdge D c (cls (x + l)) (cls (x + l + 1))) →
      (∀ l, l ≤ L → ¬ f56g_VC D c (cls (x + l))) → f56g_Lb Q x (x + L) K1 := by
    intro x L hw hav
    have hw' : OutWalk D c L (fun l => cls (x + l)) := fun l hl => hw l hl
    have h := W1ii hw' (fun L' p' hcy hcon i hi hr => hav i hi ⟨L', p', hcy, hcon, hr.1, hr.2⟩)
    rw [hcnt] at h
    unfold f56g_Lb
    rw [show x + L - x = L by omega]
    exact h
  -- The windows of the gaps (between consecutive `D`-times)
  set G := 16 * K0 * (C * (16 * K1) * (16 * K1)) with hG
  have hG1 : 1 ≤ G := by
    have : 1 ≤ C * (16 * K1) * (16 * K1) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hC (show 1 ≤ 16 * K1 by omega))
        (show 1 ≤ 16 * K1 by omega)
      simpa using this
    nlinarith
  have hgap : ∀ s s', s ≤ s' → cls s ∈ D → cls s' ∈ D → (∀ m, s < m → m < s' → cls m ∉ D) →
      ∀ x y, s ≤ x → x ≤ y → y ≤ s' → f56g_Bd Q x y G := by
    intro s s' hss hsD hs'D hgapm x y hsx hxy hys
    rcases Nat.eq_or_lt_of_le hss with heq | hlt
    · subst heq
      have : x = y := by omega
      subst this
      unfold f56g_Bd; simp; omega
    have hedge' : ∀ x' l, s < x' + l → x' + l + 1 < s' →
        OutEdge D c (cls (x' + l)) (cls (x' + l + 1)) := fun x' l h1 h2 =>
      hedge _ (hgapm _ h1 (by omega)) (hgapm _ (by omega) h2)
    have hwp : OutWalk D c (s' - s - 2) (fun l => cls (s + 1 + l)) := fun l hl =>
      hedge' (s + 1) l (by omega) (by omega)
    rcases f56g_dich hT hwp with hav | hav
    · have hin : ∀ x' y', s + 1 ≤ x' → x' ≤ y' → y' ≤ s' - 1 → f56g_Bd Q x' y' K0 := by
        intro x' y' h1 h2 h3
        have := hBdE x' (y' - x') (fun l hl => hedge' x' l (by omega) (by omega)) (fun l hl => by
          have h := hav (x' + l - s - 1) (by omega)
          rwa [show s + 1 + (x' + l - s - 1) = x' + l by omega] at h)
        rwa [show x' + (y' - x') = y' by omega] at this
      have := f56g_Bd_ext hQs hK0 hin x y (by omega) hxy (by omega)
      refine f56g_Bd_mono ?_ this
      have : 1 ≤ C * (16 * K1) * (16 * K1) := by
        have := Nat.mul_le_mul (Nat.mul_le_mul hC (show 1 ≤ 16 * K1 by omega))
          (show 1 ≤ 16 * K1 by omega)
        simpa using this
      rw [hG]; nlinarith
    · have hin : ∀ x' y', s + 1 ≤ x' → x' ≤ y' → y' ≤ s' - 1 → f56g_Lb Q x' y' K1 := by
        intro x' y' h1 h2 h3
        have := hLbC x' (y' - x') (fun l hl => hedge' x' l (by omega) (by omega)) (fun l hl => by
          have h := hav (x' + l - s - 1) (by omega)
          rwa [show s + 1 + (x' + l - s - 1) = x' + l by omega] at h)
        rwa [show x' + (y' - x') = y' by omega] at this
      have hl1 := f56g_Lb_ext hQs hK11 hin s x (by omega) hsx (by omega)
      have hl2 := f56g_Lb_ext hQs hK11 hin y s' (by omega) hys (by omega)
      have := f56g_sandwich hQs hsx hxy hys (hDD s s' hss hsD hs'D) hl1 hl2
      refine f56g_Bd_mono ?_ this
      rw [hG]; nlinarith
  by_cases hinf : ∀ n, ∃ m, n ≤ m ∧ cls m ∈ D
  · -- Infinitely many `D`-times: (BD) in every window
    left
    refine ⟨G * C * G, fun i j hij => ?_⟩
    let pv : ℕ → ℕ := fun x => Nat.findGreatest (fun m => cls m ∈ D) x
    have hpvD : ∀ x, cls (pv x) ∈ D := fun x => Nat.findGreatest_spec (P := fun m => cls m ∈ D) (Nat.zero_le x) hD0
    have hpvle : ∀ x, pv x ≤ x := fun x => Nat.findGreatest_le x
    have hpvmax : ∀ x m, pv x < m → m ≤ x → cls m ∉ D := fun x m h1 h2 =>
      Nat.findGreatest_is_greatest (P := fun m => cls m ∈ D) h1 h2
    let nx : ℕ → ℕ := fun x => Nat.find (hinf x)
    have hnx : ∀ x, x ≤ nx x ∧ cls (nx x) ∈ D := fun x => Nat.find_spec (hinf x)
    have hnxmin : ∀ x m, x ≤ m → m < nx x → cls m ∉ D := fun x m h1 h2 h3 =>
      Nat.find_min (hinf x) h2 ⟨h1, h3⟩
    have hgapx : ∀ x, ∀ m, pv x < m → m < nx x → cls m ∉ D := by
      intro x m h1 h2
      by_cases hm : m ≤ x
      · exact hpvmax x m h1 hm
      · exact hnxmin x m (by omega) h2
    have hGx : ∀ x a b, pv x ≤ a → a ≤ b → b ≤ nx x → f56g_Bd Q a b G := fun x a b h1 h2 h3 =>
      hgap (pv x) (nx x) (le_trans (hpvle x) (hnx x).1) (hpvD x) (hnx x).2 (hgapx x) a b h1 h2 h3
    have hGC : 1 ≤ G * C := Nat.one_le_iff_ne_zero.mpr (by positivity)
    by_cases hij' : nx i ≤ j
    · have h1 := hGx i i (nx i) (hpvle i) (hnx i).1 le_rfl
      have hle : nx i ≤ pv j := Nat.le_findGreatest (P := fun m => cls m ∈ D) hij' (hnx i).2
      have h2 := hDD (nx i) (pv j) hle (hnx i).2 (hpvD j)
      have h3 := hGx j (pv j) j le_rfl (hpvle j) (hnx j).1
      have h12 := f56g_Bd_trans hQs (hnx i).1 hle h1 h2
      exact f56g_Bd_trans hQs (le_trans (hnx i).1 hle) (hpvle j) h12 h3
    · have h := hGx i i j (hpvle i) hij (by omega)
      exact f56g_Bd_mono (by nlinarith) h
  · -- Finitely many `D`-times: the outer walk of the tail
    push Not at hinf
    obtain ⟨n, hn⟩ := hinf
    have hw : ∀ l, OutEdge D c (cls (n + l)) (cls (n + l + 1)) := fun l =>
      hedge _ (hn _ (by omega)) (hn _ (by omega))
    rcases f56g_tail hT (fun l => cls (n + l)) hw with ⟨T0, hT0⟩ | ⟨T0, d, hd, hper⟩
    · left
      refine ⟨3 ^ (n + T0) * K0, fun i j hij => ?_⟩
      have htail : ∀ x y, n + T0 ≤ x → x ≤ y → f56g_Bd Q x y K0 := by
        intro x y hx hxy
        have := hBdE x (y - x) (fun l _ => hedge _ (hn _ (by omega)) (hn _ (by omega)))
          (fun l _ => by
            have h := hT0 (x + l - n) (by omega)
            rwa [show n + (x + l - n) = x + l by omega] at h)
        rwa [show x + (y - x) = y by omega] at this
      have hpow : 1 ≤ 3 ^ (n + T0) := Nat.one_le_pow _ _ (by norm_num)
      by_cases hj : j ≤ n + T0
      · have h := f56g_Bd_triv hQs hij
        refine f56g_Bd_mono ?_ h
        calc 3 ^ (j - i) ≤ 3 ^ (n + T0) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ 3 ^ (n + T0) * K0 := Nat.le_mul_of_pos_right _ (by omega)
      · have h1 := f56g_Bd_triv hQs (i := i) (j := max i (n + T0)) (by omega)
        have h1' : f56g_Bd Q i (max i (n + T0)) (3 ^ (n + T0)) :=
          f56g_Bd_mono (Nat.pow_le_pow_right (by norm_num) (by omega)) h1
        have h2 := htail (max i (n + T0)) j (by omega) (by omega)
        exact f56g_Bd_trans hQs (by omega) (by omega) h1' h2
    · right
      refine ⟨n + T0, d, hd, fun m hm => ?_⟩
      have := hper (m - n) (by omega)
      rwa [show n + (m - n + d) = m + d by omega, show n + (m - n) = m by omega] at this

/-! ## The family lemma (a modification of `AutoWFEven.family_even`) -/

/-- `T(x) mod 2^{c-1}` is determined by `x mod 2^c`. -/
lemma f56g_T_mod {c : ℕ} (hc : 1 ≤ c) (x : ℕ) :
    T (x % 2 ^ c) % 2 ^ (c - 1) = T x % 2 ^ (c - 1) := by
  obtain ⟨e, he⟩ := AutoWF.T_iter_add 1 (x % 2 ^ c)
  have h2 : (2 : ℕ) ^ c = 2 ^ 1 * 2 ^ (c - 1) := by rw [← pow_add]; congr 1; omega
  have hx : x = x % 2 ^ c + 2 ^ 1 * (2 ^ (c - 1) * (x / 2 ^ c)) := by
    rw [← mul_assoc, ← h2]; exact (Nat.mod_add_div x (2 ^ c)).symm
  have hT : T x = T (x % 2 ^ c) + 2 ^ (c - 1) * (3 ^ e * (x / 2 ^ c)) := by
    have := he (2 ^ (c - 1) * (x / 2 ^ c))
    simp only [Function.iterate_one] at this
    rw [← hx] at this
    rw [this]; ring
  rw [hT, Nat.add_mul_mod_self_left]

/-- **The family lemma (even bases, the version with `D`-times)**: let `b` be odd, and let the family satisfy `b F t = a + 2^{ht} β₀ w^t`, `F t ≥ 2^{ht}`,
`F t ∈ D`, with the stretches between the `D`-points of the orbit bounded in the form (BD) (`hBD`), and let `D` be a union of classes of one of the types T0–T2.
Then the orbits of the family points enter the class `r` modulo `2^M` (`hEnd` forbids this). -/
theorem f56g_family {D : Set ℕ} {c : ℕ} (hc : 1 ≤ c) (hper : ClassUnion D c) (hT : TypeT012 D c)
    (b : ℕ) (hbodd : b % 2 = 1) (a : ℤ) (β₀ w : ℕ) (hβ : 0 < β₀) (hw3 : 3 ≤ w)
    (hwodd : w % 2 = 1) (h : ℕ) (hh : 1 ≤ h) (F : ℕ → ℕ)
    (hfam : ∀ t, (b : ℤ) * (F t : ℤ) = a + 2 ^ (h * t) * ((β₀ : ℤ) * (w : ℤ) ^ t))
    (hlow : ∀ t, 2 ^ (h * t) ≤ F t) (hFD : ∀ t, F t ∈ D) (C : ℕ) (hC : 1 ≤ C)
    (hBD : ∀ t J i, T^[J] (F t) ∈ D → 2 < T^[J] (F t) → T^[i] (T^[J] (F t)) ∈ D →
      2 < T^[i] (T^[J] (F t)) → T^[i] (T^[J] (F t)) ≤ C * T^[J] (F t))
    (M r : ℕ) (hr : r < 2 ^ M) (hEnd : ∀ t J, T^[J] (F t) % 2 ^ M = r → False) : False := by
  have hbz : (b : ℤ) % 2 = 1 := by omega
  have hbpos : (0 : ℤ) < b := by omega
  -- Lower bound on the orbit
  have horb : ∀ t m, m ≤ h * t → 2 ^ (h * t - m) ≤ T^[m] (F t) := by
    intro t m hm
    have h1 := AutoWF.le_two_pow_T_iter m (F t)
    have h2 := hlow t
    have h3 : 2 ^ (h * t) = 2 ^ m * 2 ^ (h * t - m) := by
      rw [← pow_add]; congr 1; omega
    rw [h3] at h2
    exact Nat.le_of_mul_le_mul_left (le_trans h2 h1) (by positivity)
  -- Agreement of parities
  have hqa : ∀ t m, m ≤ h * t → Drift2.q (F t : ℤ) 1 m = Drift2.q a b m := by
    intro t m hm
    rw [← Drift2.q_mul (b : ℤ) hbz (F t) m, hfam t]
    exact Drift2.q_agree (b : ℤ) hbz a ((β₀ : ℤ) * (w : ℤ) ^ t) (h * t) m hm
  -- The shadow formula
  have hsh : ∀ t m, m ≤ h * t → (b : ℤ) * (T^[m] (F t) : ℤ) =
      Drift2.num a b m + 3 ^ Drift2.q a b m * (2 ^ (h * t - m) * ((β₀ : ℤ) * (w : ℤ) ^ t)) := by
    intro t m hm
    rw [← Drift2.num_mul (b : ℤ) hbz (F t) m, hfam t]
    have e : (2 : ℤ) ^ (h * t) * ((β₀ : ℤ) * (w : ℤ) ^ t) =
        2 ^ m * (2 ^ (h * t - m) * ((β₀ : ℤ) * (w : ℤ) ^ t)) := by
      rw [← mul_assoc ((2 : ℤ) ^ m), ← pow_add, show m + (h * t - m) = h * t by omega]
    rw [e, Drift2.shadow (b : ℤ) hbz]
  have hcop : Nat.Coprime (2 ^ c) b :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  have hmodnum : ∀ t m, m + c ≤ h * t →
      (((b * T^[m] (F t) : ℕ) : ℤ)) ≡ Drift2.num a b m [ZMOD 2 ^ c] := by
    intro t m hm
    rw [Int.modEq_iff_dvd]
    push_cast
    rw [hsh t m (by omega)]
    have e : (2 : ℤ) ^ (h * t - m) = 2 ^ c * 2 ^ (h * t - m - c) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    exact ⟨-(3 ^ Drift2.q a b m * (2 ^ (h * t - m - c) * ((β₀ : ℤ) * (w : ℤ) ^ t))), by ring⟩
  -- The class of the limit orbit at time `m`
  let cls : ℕ → ℕ := fun m => T^[m] (F (m + c)) % 2 ^ c
  have hcls : ∀ t m, m + c ≤ h * t → T^[m] (F t) % 2 ^ c = cls m := by
    intro t m hm
    have h1 := hmodnum t m hm
    have h2 := hmodnum (m + c) m (Nat.le_mul_of_pos_left _ hh)
    have h3 : ((b * T^[m] (F t) : ℕ) : ℤ) ≡ ((b * T^[m] (F (m + c)) : ℕ) : ℤ)
        [ZMOD ((2 ^ c : ℕ) : ℤ)] := by
      push_cast; exact h1.trans h2.symm
    exact Nat.ModEq.cancel_left_of_coprime hcop (Int.natCast_modEq_iff.mp h3)
  have hpar : ∀ m, Drift2.odd a b m ↔ cls m % 2 = 1 := by
    intro m
    have hm : m + c ≤ h * (m + c) := Nat.le_mul_of_pos_left _ hh
    have key := hsh (m + c) m (by omega)
    have hc2 : cls m % 2 = T^[m] (F (m + c)) % 2 :=
      Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
    rw [hc2]
    have e : (2 : ℤ) ^ (h * (m + c) - m) = 2 * 2 ^ (h * (m + c) - m - 1) := by
      rw [← pow_succ']; congr 1; omega
    have key2 : Drift2.num a b m = (b : ℤ) * (T^[m] (F (m + c)) : ℤ) -
        2 * (3 ^ Drift2.q a b m * (2 ^ (h * (m + c) - m - 1) * ((β₀ : ℤ) * (w : ℤ) ^ (m + c)))) := by
      rw [key, e]; ring
    unfold Drift2.odd
    rw [key2]
    generalize (3 : ℤ) ^ Drift2.q a b m *
      (2 ^ (h * (m + c) - m - 1) * ((β₀ : ℤ) * (w : ℤ) ^ (m + c))) = E
    generalize T^[m] (F (m + c)) = Y
    obtain ⟨b', hb'⟩ : ∃ b', b = 2 * b' + 1 := ⟨b / 2, by omega⟩
    rw [hb']
    push_cast
    have e2 : (2 * (b' : ℤ) + 1) * (Y : ℤ) - 2 * E = 2 * ((b' : ℤ) * Y - E) + Y := by ring
    rw [e2]
    generalize (b' : ℤ) * Y - E = X
    omega
  have hQ : ∀ m, Drift2.q a b (m + 1) = Drift2.q a b m + (if cls m % 2 = 1 then 1 else 0) := by
    intro m
    show Drift2.q a b m + (if Drift2.odd a b m then 1 else 0) = _
    by_cases ho : Drift2.odd a b m
    · rw [if_pos ho, if_pos ((hpar m).mp ho)]
    · rw [if_neg ho, if_neg (fun h' => ho ((hpar m).mpr h'))]
  have hedge : ∀ m, cls m ∉ D → cls (m + 1) ∉ D → OutEdge D c (cls m) (cls (m + 1)) := by
    intro m h1 h2
    refine ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), h1, h2, ?_⟩
    have hm : m + 1 + c ≤ h * (m + 1 + c) := Nat.le_mul_of_pos_left _ hh
    rw [← hcls (m + 1 + c) m (by omega), ← hcls (m + 1 + c) (m + 1) (by omega),
      f56g_T_mod hc, Function.iterate_succ_apply',
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.sub_le c 1))]
  have hD0 : cls 0 ∈ D := by
    show T^[0] (F (0 + c)) % 2 ^ c ∈ D
    rw [Function.iterate_zero_apply, Nat.zero_add]
    exact (hper _).mp (hFD c)
  have hDD : ∀ i j, i ≤ j → cls i ∈ D → cls j ∈ D → f56g_Bd (Drift2.q a b) i j C := by
    intro i j hij hi hj
    have ht : j + c + 2 ≤ h * (j + c + 2) := Nat.le_mul_of_pos_left _ hh
    have hzD : T^[i] (F (j + c + 2)) ∈ D := by
      rw [hper, hcls _ i (by omega)]; exact hi
    have hz'D : T^[j] (F (j + c + 2)) ∈ D := by
      rw [hper, hcls _ j (by omega)]; exact hj
    have hz4 : 4 ≤ T^[i] (F (j + c + 2)) := by
      have h1 := horb (j + c + 2) i (by omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (h * (j + c + 2) - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hz'4 : 4 ≤ T^[j] (F (j + c + 2)) := by
      have h1 := horb (j + c + 2) j (by omega)
      have h4 : 2 ^ 2 ≤ 2 ^ (h * (j + c + 2) - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hjj : T^[j - i] (T^[i] (F (j + c + 2))) = T^[j] (F (j + c + 2)) := by
      rw [← Function.iterate_add_apply, show j - i + i = j by omega]
    have hbd := hBD (j + c + 2) i (j - i) hzD (by omega) (by rw [hjj]; exact hz'D)
      (by rw [hjj]; omega)
    have hqz : Drift2.q ((T^[i] (F (j + c + 2)) : ℕ) : ℤ) 1 (j - i) =
        Drift2.q a b j - Drift2.q a b i := by
      have h1 := Drift2.q_add (F (j + c + 2) : ℤ) 1 i (j - i)
      rw [Drift2.num_nat, show i + (j - i) = j by omega, hqa _ j (by omega),
        hqa _ i (by omega)] at h1
      omega
    obtain ⟨z, hz⟩ : ∃ z, T^[i] (F (j + c + 2)) = z := ⟨_, rfl⟩
    rw [hz] at hqz hbd hz4
    have hid := Drift2.identity (z : ℤ) 1 (by norm_num) (j - i)
    rw [Drift2.num_nat, hqz] at hid
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Drift2.q a b j - Drift2.q a b i = Δ := ⟨_, rfl⟩
    rw [hΔ] at hid
    unfold f56g_Bd
    rw [hΔ]
    have hge : 3 ^ Δ * z ≤ 2 ^ (j - i) * T^[j - i] z := by
      have h0 : (0:ℤ) ≤ 1 * (Drift2.S (z:ℤ) 1 (j - i) : ℤ) := by positivity
      have : ((3 ^ Δ * z : ℕ) : ℤ) ≤ ((2 ^ (j - i) * T^[j - i] z : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have h1 : 3 ^ Δ * z ≤ C * 2 ^ (j - i) * z := by
      calc 3 ^ Δ * z ≤ 2 ^ (j - i) * T^[j - i] z := hge
        _ ≤ 2 ^ (j - i) * (C * z) := Nat.mul_le_mul_left _ hbd
        _ = C * 2 ^ (j - i) * z := by ring
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  -- The numerators of the limit orbit are equal at two times
  obtain ⟨s, t', hst, heq⟩ : ∃ s t', s < t' ∧ Drift2.num a b s = Drift2.num a b t' := by
    rcases f56g_drift_or_per hT cls (Drift2.q a b) hQ hedge hD0 C hC hDD with
      ⟨K, hK⟩ | ⟨s, d, hd, hpd⟩
    · by_contra hcon
      exact Drift2.no_bounded_upward_drift a b hbz hbpos K (fun i t hit => hK i t hit)
        (fun s t hst heq => hcon ⟨s, t, hst, heq⟩)
    · refine ⟨s, s + d, by omega, ?_⟩
      have hw : ∀ L, Drift2.num a b s ≡ Drift2.num a b (s + d) [ZMOD 2 ^ L] := fun L =>
        Drift2.window_congr a b hbz L s (s + d) (fun i _ => by
          rw [hpar, hpar, show s + d + i = (s + i) + d by ring, hpd (s + i) (by omega)])
      set δ := Drift2.num a b (s + d) - Drift2.num a b s
      have hdvd : (2 : ℤ) ^ (δ.natAbs) ∣ δ := (hw δ.natAbs).dvd
      have hlt : δ.natAbs < ((2 : ℤ) ^ (δ.natAbs)).natAbs := by
        rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt
      omega
  -- The rest is a copy of `family_even` (the family of updates of the periodic point)
  obtain ⟨d, rfl⟩ : ∃ d, t' = s + d := ⟨t' - s, by omega⟩
  have hd : 1 ≤ d := by omega
  obtain ⟨γ, hγ⟩ : ∃ γ, Drift2.num a b s = γ := ⟨_, rfl⟩
  have hγd : Drift2.num γ b d = γ := by rw [← hγ, ← Drift2.num_add]; exact heq.symm
  obtain ⟨δ, hδ⟩ : ∃ δ, Drift2.q γ b d = δ := ⟨_, rfl⟩
  have hperm : ∀ m, Drift2.num a b (s + d * m) = γ ∧
      Drift2.q a b (s + d * m) = Drift2.q a b s + m * δ := by
    intro m
    induction m with
    | zero => simpa using hγ
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [show s + d * (m + 1) = (s + d * m) + d by ring, Drift2.num_add, ih1, hγd,
        Drift2.q_add, ih2, ih1, hδ]
      exact ⟨rfl, by ring⟩
  have hhs : s + 1 ≤ h * (s + 1) := by nlinarith
  obtain ⟨L0, hL0⟩ : ∃ L0, h * (s + 1) - s = L0 := ⟨_, rfl⟩
  have hL01 : 1 ≤ L0 := by omega
  have hEJ : ∀ r, h * (s + 1 + d * r) = (s + d * (h * r)) + L0 := by
    intro r
    have : h * (s + 1 + d * r) = h * (s + 1) + d * (h * r) := by ring
    omega
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ → ℕ, ∀ r, z r = T^[s + d * (h * r)] (F (s + 1 + d * r)) :=
    ⟨_, fun r => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, 3 ^ (h * δ) * w ^ d = u := ⟨_, rfl⟩
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁, 3 ^ Drift2.q a b s * 2 ^ L0 * β₀ * w ^ (s + 1) = β₁ := ⟨_, rfl⟩
  have hzval : ∀ r, (b : ℤ) * (z r : ℤ) = γ + (β₁ : ℤ) * (u : ℤ) ^ r := by
    intro r
    have h1 := Drift2.num_mul (b : ℤ) hbz (F (s + 1 + d * r)) (s + d * (h * r))
    rw [hfam, hEJ r, pow_add, mul_assoc, Drift2.shadow (b : ℤ) hbz] at h1
    obtain ⟨hp1, hp2⟩ := hperm (h * r)
    rw [hp1, hp2] at h1
    rw [hzdef, ← h1, ← hβ₁, ← hu]
    push_cast
    ring
  have hu3 : 3 ≤ u := by
    rw [← hu]
    have h1 : 1 ≤ 3 ^ (h * δ) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : w ≤ w ^ d := Nat.le_self_pow (by omega) w
    nlinarith
  have huodd : u % 2 = 1 := by
    rw [← hu, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod w, hwodd]; norm_num
  obtain ⟨v1, hv1⟩ : ∃ v1, u ^ 2 = v1 + 1 :=
    ⟨u ^ 2 - 1, by have : 1 ≤ u ^ 2 := Nat.one_le_pow _ _ (by omega); omega⟩
  have hv4 : (v1 + 1) % 4 = 1 := by
    obtain ⟨j, hj⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
    have : (2 * j + 1) ^ 2 = 4 * (j * j + j) + 1 := by ring
    rw [← hv1, hj, this]; omega
  have hv1pos : 8 ≤ v1 := by nlinarith
  have hzeven : ∀ r', b * z (2 * r') = b * z 0 + (β₁ * v1) * AutoWF.gs (v1 + 1) r' := by
    intro r'
    have h1 := hzval (2 * r')
    have h0 := hzval 0
    have hg := AutoWF2e.pow_eq_one_add_gs v1 r'
    have hv1z : ((u : ℤ) ^ 2) = (v1 : ℤ) + 1 := by exact_mod_cast hv1
    have hgz : ((v1 : ℤ) + 1) ^ r' = 1 + (v1 : ℤ) * (AutoWF.gs (v1 + 1) r' : ℤ) := by
      exact_mod_cast hg
    have : ((b * z (2 * r') : ℕ) : ℤ) =
        ((b * z 0 + (β₁ * v1) * AutoWF.gs (v1 + 1) r' : ℕ) : ℤ) := by
      push_cast
      rw [h1, h0, pow_mul, hv1z, hgz]
      ring
    exact_mod_cast this
  have hβ₁pos : 0 < β₁ := by
    rw [← hβ₁]
    have : 0 < w := by omega
    positivity
  have hW0 : β₁ * v1 ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨ρ, W', hW'odd, hWeq⟩ := Nat.exists_eq_two_pow_mul_odd hW0
  have hW'1 : W' % 2 = 1 := Nat.odd_iff.mp hW'odd
  obtain ⟨e', he'⟩ := AutoWF.T_iter_add ρ (z 0)
  have ha : (3 ^ e' * W') % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hW'1]; simp
  -- The covering that puts the starting point of the climb into the class `r mod 2^M`
  obtain ⟨r', -, Q', hQ'⟩ :=
    AutoWF.cover (v1 + 1) hv4 (3 ^ e' * W') (b * (T^[ρ] (z 0) + 2 ^ M - r)) ha M 0
  have hev := hzeven r'
  rw [hWeq] at hev
  obtain ⟨G, hG⟩ : ∃ G, AutoWF.gs (v1 + 1) r' = G := ⟨_, rfl⟩
  rw [hG] at hev hQ'
  obtain ⟨zz, hzz⟩ : ∃ zz, z (2 * r') = zz := ⟨_, rfl⟩
  rw [hzz] at hev
  have hge : z 0 ≤ zz := by
    by_contra hlt
    push Not at hlt
    have : b * zz < b * z 0 := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    omega
  have hcop2 : ∀ n, Nat.Coprime (2 ^ n) b := fun n =>
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  have hsub : b * (zz - z 0) = 2 ^ ρ * (W' * G) := by
    have h1 : b * (zz - z 0) + b * z 0 = b * zz := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hge]
    rw [show 2 ^ ρ * (W' * G) = 2 ^ ρ * W' * G by ring]
    omega
  obtain ⟨mm, hmm⟩ : 2 ^ ρ ∣ zz - z 0 :=
    (hcop2 ρ).dvd_of_dvd_mul_left ⟨W' * G, hsub⟩
  have hzzeq : zz = z 0 + 2 ^ ρ * mm := by omega
  have hbM : b * mm = W' * G := by
    rw [hmm] at hsub
    have : 2 ^ ρ * (b * mm) = 2 ^ ρ * (W' * G) := by rw [← hsub]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hTρ : T^[ρ] zz = T^[ρ] (z 0) + 3 ^ e' * mm := by rw [hzzeq, he']
  have hdvd2 : 2 ^ M ∣ b * (T^[ρ] zz + 2 ^ M - r) := by
    refine ⟨Q', ?_⟩
    rw [← hQ']
    have e1 : T^[ρ] zz + 2 ^ M - r = (T^[ρ] (z 0) + 2 ^ M - r) + 3 ^ e' * mm := by omega
    rw [e1]
    calc b * ((T^[ρ] (z 0) + 2 ^ M - r) + 3 ^ e' * mm)
        = 3 ^ e' * (b * mm) + b * (T^[ρ] (z 0) + 2 ^ M - r) := by ring
      _ = 3 ^ e' * W' * G + b * (T^[ρ] (z 0) + 2 ^ M - r) := by rw [hbM]; ring
  obtain ⟨q0, hq0⟩ := (hcop2 M).dvd_of_dvd_mul_left hdvd2
  have hq01 : q0 ≠ 0 := by
    rintro rfl
    simp at hq0
    omega
  obtain ⟨q1, rfl⟩ : ∃ q1, q0 = q1 + 1 := ⟨q0 - 1, by omega⟩
  rw [Nat.mul_add, Nat.mul_one] at hq0
  have hX : T^[ρ] zz = r + 2 ^ M * q1 := by omega
  apply hEnd (s + 1 + d * (2 * r')) (ρ + (s + d * (h * (2 * r'))))
  rw [Function.iterate_add_apply, ← hzdef, hzz, hX, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

universe u in
/-- The theorem `thm2_stmt`. -/
theorem thm2 : thm2_stmt.{u} := by
  intro τ _ k e k' he hk'3 hk'o hkk R N hN htrans hwf D c hc hper hne hT hH
  classical
  have h2e : (2 : ℕ) ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
  have hk : 2 ≤ k := by
    rw [hkk, h2e]
    have : 1 ≤ 2 ^ (e - 1) := Nat.one_le_two_pow
    nlinarith
  have hev : k % 2 = 0 := by rw [hkk, h2e, Nat.mul_assoc, Nat.mul_mod_right]
  -- Restrict the relation to `D × D`
  set R' : ℕ → ℕ → Prop := fun y x => R y x ∧ y ∈ D ∧ x ∈ D with hR'
  obtain ⟨N', hN'⟩ : ∃ N' : DFA (ℕ × ℕ) (τ × Fin (2 ^ c) × Fin (2 ^ c) × Fin (2 ^ c)),
      RelRecognizedBy k R' N' := ⟨_, AutoWFAccAux.restrict_recognized hN hper⟩
  set Nst := Fintype.card (τ × Fin (2 ^ c) × Fin (2 ^ c) × Fin (2 ^ c)) with hNst
  have hwf' : WellFounded R' := Subrelation.wf (fun h => h.1) hwf
  have hH' : HD D R' := fun z s hz hs hsD h2 => ⟨hH z s hz hs hsD h2, hsD, hz⟩
  have htrans' : ∀ x y z, R' x y → R' y z → R' x z := fun x y z h1 h2 =>
    ⟨htrans x y z h1.1 h2.1, h1.2.1, h2.2.2⟩
  have hRD : ∀ y x, R' y x → y ∈ D ∧ x ∈ D := fun y x h => ⟨h.2.1, h.2.2⟩
  -- A class `d0` contained in `D`, and the class `r` of `lemmaR`
  obtain ⟨n0, hn0⟩ := hne
  have hd0 : n0 % 2 ^ c < 2 ^ c := Nat.mod_lt _ (by positivity)
  have hcls : ∀ n, n % 2 ^ c = n0 % 2 ^ c → n ∈ D := fun n h =>
    (hper n).mpr (h ▸ (hper n0).mp hn0)
  obtain ⟨κ, hκ2, hκ⟩ := TopShort.exists_J (2 ^ (c + 1) * k ^ (Nst + 1))
  obtain ⟨r, hr, hr3, hrP⟩ := lemmaR c (n0 % 2 ^ c) κ hd0
  have hr3' := hr3 hκ2
  have hLQ : ∀ {Q : ℕ}, Q % 2 ^ (2 * c + κ) = r → 1 ≤ Q → {y | R' y Q}.Finite → False :=
    fun hQ hQ1 hfin => lemmaQ hk hN' hRD hH' hκ hcls r hrP hQ hQ1 hfin
  by_cases hG : ∀ x, {y | R' y x}.Finite
  · -- All lower sets finite: `lemmaQ` at the point `r + 2^{2c+κ}` of the class `r`
    have h1 : 1 ≤ r + 2 ^ (2 * c + κ) := by
      have := Nat.one_le_two_pow (n := 2 * c + κ); omega
    exact hLQ (Q := r + 2 ^ (2 * c + κ)) (by simp [Nat.mod_eq_of_lt hr]) h1 (hG _)
  · push Not at hG
    obtain ⟨x0, hx0G, hmin⟩ := hwf'.has_min {x | ¬ {y | R' y x}.Finite} hG
    have hbelow : ∀ y, R' y x0 → {w | R' w y}.Finite := by
      intro y hy
      by_contra h
      exact hmin y h hy
    have hinf : {y | R' y x0}.Infinite := hx0G
    -- A lower element with many digits
    obtain ⟨y, hy, hybig⟩ := hinf.exists_gt (k ^ ((Nat.digits k x0).length + Nst))
    have hylen : (Nat.digits k x0).length + Nst < (Nat.digits k y).length := by
      by_contra h
      push Not at h
      have h1 := Nat.lt_base_pow_length_digits (b := k) (m := y) (by omega)
      have h2 := Nat.pow_le_pow_right (n := k) (by omega) h
      omega
    -- Pumping with the value formula
    obtain ⟨f, β, p, hβ, hp, hf, hrec⟩ := AutoWF.pump_pad_val hk N' ((hN' y x0).mpr hy) hylen
    have hfR : ∀ t, R' (f t) x0 := fun t => (hN' (f t) x0).mp (hf t)
    have hFD : ∀ t, f (t + 1) ∈ D := fun t => (hfR (t + 1)).2.1
    -- The `D`-points (above 2) of the orbits of the family points are below `x0`
    have hBO : ∀ t J, T^[J] (f (t + 1)) ∈ D → 2 < T^[J] (f (t + 1)) →
        R' (T^[J] (f (t + 1))) x0 := by
      intro t J hD h2
      rcases Nat.eq_zero_or_pos J with h0 | hpos
      · subst h0; exact hfR (t + 1)
      · exact htrans' _ _ _ (hH' (f (t + 1)) J (hFD t) hpos hD h2) (hfR (t + 1))
    -- (BD) between `D`-points
    have hBD : ∀ t J i, T^[J] (f (t + 1)) ∈ D → 2 < T^[J] (f (t + 1)) →
        T^[i] (T^[J] (f (t + 1))) ∈ D → 2 < T^[i] (T^[J] (f (t + 1))) →
        T^[i] (T^[J] (f (t + 1))) ≤ (2 * k ^ (Nst + 1)) * T^[J] (f (t + 1)) := by
      intro t J i hzD hz2 hz'D hz'2
      have hfin := hbelow _ (hBO t J hzD hz2)
      obtain ⟨z, hz⟩ : ∃ z, T^[J] (f (t + 1)) = z := ⟨_, rfl⟩
      rw [hz] at hzD hz2 hz'D hz'2 hfin ⊢
      have hkN : 1 ≤ k ^ (Nst + 1) := Nat.one_le_pow _ _ (by omega)
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        simp only [Function.iterate_zero, id_eq]
        nlinarith
      · have hrel := hH' z i hzD hpos hz'D hz'2
        have hlt := lt_of_len_le hk (AutoWF.len_le_of_rel_fin hk hN' hfin hrel)
        rw [← hNst] at hlt
        have hb : k ^ Nst * (k * z + 1) ≤ 2 * k ^ (Nst + 1) * z := by
          have hkz : 1 ≤ k * z := by nlinarith
          have : k ^ (Nst + 1) * z = k ^ Nst * (k * z) := by rw [pow_succ]; ring
          rw [Nat.mul_assoc, this]
          nlinarith
        omega
    -- End of the covering argument: a point of the orbit in the class `r` contradicts `lemmaQ`
    have hEnd : ∀ t J, T^[J] (f (t + 1)) % 2 ^ (2 * c + κ) = r → False := by
      intro t J hJ
      have hPD : T^[J] (f (t + 1)) ∈ D := hcls _ (hrP _ hJ).1
      have hP3 : 3 ≤ T^[J] (f (t + 1)) := le_trans hr3' (hJ ▸ Nat.mod_le _ _)
      exact hLQ hJ (by omega) (hbelow _ (hBO t J hPD (by omega)))
    -- A copy of the first half of `core_even`: `b = k^p - 1`, `h = e p`, `w = k'^p`
    have hkp2 : 2 ≤ k ^ p := by
      calc 2 ≤ k := hk
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ p := Nat.pow_le_pow_right (by omega) hp
    have hkpev : k ^ p % 2 = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
      rw [hj, pow_succ, Nat.mul_mod, hev]; simp
    obtain ⟨b, hb⟩ : ∃ b, k ^ p - 1 = b := ⟨_, rfl⟩
    have hbodd : b % 2 = 1 := by omega
    have hbz : (b : ℤ) = (k : ℤ) ^ p - 1 := by
      rw [← hb]; push_cast [show 1 ≤ k ^ p by omega]; ring
    have hlin : ∀ t, (b : ℤ) * (f t : ℤ) = b * f 0 + β * ((k : ℤ) ^ (p * t) - 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [hrec]
        push_cast
        rw [mul_add, ih, hbz, show p * (t + 1) = p * t + p by ring, pow_add]
        ring
    set h := e * p with hh
    have hh1 : 1 ≤ h := Nat.mul_pos he hp
    set w := k' ^ p with hw
    have hw3 : 3 ≤ w := by
      calc 3 ≤ k' := hk'3
        _ = k' ^ 1 := (pow_one k').symm
        _ ≤ k' ^ p := Nat.pow_le_pow_right (by omega) hp
    have hwodd : w % 2 = 1 := by rw [hw, Nat.pow_mod, hk'o]; simp
    have hkpow : ∀ n, (k : ℤ) ^ (p * n) = 2 ^ (h * n) * (w : ℤ) ^ n := by
      intro n
      rw [hkk, hh, hw]
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
    have hfam : ∀ t, (b : ℤ) * (f (t + 1) : ℤ) =
        ((b : ℤ) * f 0 - β) + 2 ^ (h * t) * (((β * 2 ^ h * w : ℕ) : ℤ) * (w : ℤ) ^ t) := by
      intro t
      rw [hlin, hkpow]
      push_cast
      rw [show h * (t + 1) = h * t + h by ring, pow_add, pow_succ]
      ring
    have hlow : ∀ t, 2 ^ (h * t) ≤ f (t + 1) := by
      intro t
      rw [hrec]
      have h1 : k ^ (p * t) = 2 ^ (h * t) * w ^ t := by
        have := hkpow t
        exact_mod_cast this
      have h2 : 1 ≤ w ^ t := Nat.one_le_pow _ _ (by omega)
      have h3 : 2 ^ (h * t) ≤ k ^ (p * t) := by rw [h1]; exact Nat.le_mul_of_pos_right _ h2
      have h4 : k ^ (p * t) ≤ β * k ^ (p * t) := Nat.le_mul_of_pos_left _ hβ
      omega
    have hC1 : 1 ≤ 2 * k ^ (Nst + 1) := by
      have := Nat.one_le_pow (Nst + 1) k (by omega); omega
    exact f56g_family hc hper hT b hbodd ((b : ℤ) * f 0 - β) (β * 2 ^ h * w) w (by positivity)
      hw3 hwodd h hh1 (fun t => f (t + 1)) hfam hlow hFD (2 * k ^ (Nst + 1)) hC1 hBD
      (2 * c + κ) r hr hEnd

end Collatz.Buchi.R3.F56
