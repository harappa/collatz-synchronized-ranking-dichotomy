import CollatzProof.Buchi.R3.H4.Defs

/-!
# Implementation `U_U2a` of `R3/H4`: the first half of the cylinder lemma (bottom strongly connected components, counting for the contrapositive)

Proves `exists_bottom_acc` without `sorry`.

Route (the first half of the written proof): by the contrapositive. If there is no "reachable strongly connected set closed under
letters" containing an accepting state, then from every state reachable from the start one reaches, within fewer than `card τ`
letters, a "dead state" (a state from which no accepting state can be reached). Among the words of length `L = M j + r`
(`M = card τ`), at most `(k^M - 1)^j k^r` do not fall into a dead state, and from `j (k^M-1)^j ≤ (k^M-1) k^{Mj}` we get
`j · cnt S (k^L) ≤ (k^M - 1) k^L`. Hence upper density 0. Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H4.UU2a`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4.UU2a

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H4

universe u

variable {τ : Type u}

/-! ## Reachability -/

/-- `t` can be reached from `s` by a digit word. -/
def Reach (k : ℕ) (D : DFA ℕ τ) (s t : τ) : Prop := ∃ w, Dig k w ∧ D.evalFrom s w = t

lemma reach_refl (k : ℕ) (D : DFA ℕ τ) (s : τ) : Reach k D s s := ⟨[], Dig.nil k, rfl⟩

lemma reach_trans {k : ℕ} {D : DFA ℕ τ} {s t r : τ} (h1 : Reach k D s t) (h2 : Reach k D t r) :
    Reach k D s r := by
  obtain ⟨w1, hw1, e1⟩ := h1
  obtain ⟨w2, hw2, e2⟩ := h2
  exact ⟨w1 ++ w2, hw1.append hw2, by rw [DFA.evalFrom_of_append, e1, e2]⟩

lemma reach_step {k : ℕ} (D : DFA ℕ τ) (s : τ) {d : ℕ} (hd : d < k) :
    Reach k D s (D.step s d) :=
  ⟨[d], fun x hx => by simp at hx; omega, rfl⟩

/-- Shortening paths by pigeonhole (strong induction on the length `n`). -/
lemma short_path_aux [Fintype τ] {k : ℕ} (D : DFA ℕ τ) (s t : τ) :
    ∀ n (w : List ℕ), w.length = n → Dig k w → D.evalFrom s w = t →
      ∃ w', Dig k w' ∧ w'.length < Fintype.card τ ∧ D.evalFrom s w' = t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw h
    by_cases hlt : w.length < Fintype.card τ
    · exact ⟨w, hw, hlt, h⟩
    · obtain ⟨q, a, b, c, hx, -, hb, ha, -, hc⟩ := D.evalFrom_split (not_lt.mp hlt) h
      subst hx
      have hw' : Dig k (a ++ c) := fun d hd => hw d (by simp at hd ⊢; tauto)
      have he : D.evalFrom s (a ++ c) = t := by rw [DFA.evalFrom_of_append, ha, hc]
      have hbl := List.length_pos_of_ne_nil hb
      have hl : (a ++ c).length < n := by simp at hn ⊢; omega
      exact ih _ hl (a ++ c) rfl hw' he

lemma short_path [Fintype τ] {k : ℕ} {D : DFA ℕ τ} {s t : τ} (h : Reach k D s t) :
    ∃ w', Dig k w' ∧ w'.length < Fintype.card τ ∧ D.evalFrom s w' = t := by
  obtain ⟨w, hw, e⟩ := h
  exact short_path_aux D s t _ w rfl hw e

/-- From every state one can reach a reachable "recurrent" state (one that can be returned to from every state reachable from it). -/
lemma exists_recurrent [Fintype τ] (k : ℕ) (D : DFA ℕ τ) (q : τ) :
    ∃ r, Reach k D q r ∧ ∀ q', Reach k D r q' → Reach k D q' r := by
  classical
  let R : τ → Finset τ := fun s => Finset.univ.filter (fun t => Reach k D s t)
  have hR : ∀ s t, t ∈ R s ↔ Reach k D s t := fun s t => by simp [R]
  obtain ⟨r, hr, hmin⟩ :=
    (R q).exists_min_image (fun s => (R s).card) ⟨q, (hR q q).2 (reach_refl k D q)⟩
  refine ⟨r, (hR q r).1 hr, fun q' hq' => ?_⟩
  have hsub : R q' ⊆ R r := fun t ht => (hR r t).2 (reach_trans hq' ((hR q' t).1 ht))
  have hq'q : q' ∈ R q := (hR q q').2 (reach_trans ((hR q r).1 hr) hq')
  have heq : R q' = R r := Finset.eq_of_subset_of_card_le hsub (hmin q' hq'q)
  have : r ∈ R q' := by rw [heq]; exact (hR r r).2 (reach_refl k D r)
  exact (hR q' r).1 this

/-! ## Dead states and the number of words that do not die -/

/-- A dead state: no state reachable from it is accepting. -/
def Dead (k : ℕ) (D : DFA ℕ τ) (q : τ) : Prop := ∀ t, Reach k D q t → t ∉ D.accept

/-- The set of live states. -/
def Live (k : ℕ) (D : DFA ℕ τ) : Set τ := {q | ¬ Dead k D q}

open Classical in
/-- The number of digit words of length `L` that, read from `q`, end in `P` (written recursively). -/
noncomputable def hc (k : ℕ) (D : DFA ℕ τ) (P : Set τ) : ℕ → τ → ℕ
  | 0, q => if q ∈ P then 1 else 0
  | L + 1, q => ∑ d ∈ Finset.range k, hc k D P L (D.step q d)

lemma hc_succ (k : ℕ) (D : DFA ℕ τ) (P : Set τ) (L : ℕ) (q : τ) :
    hc k D P (L + 1) q = ∑ d ∈ Finset.range k, hc k D P L (D.step q d) := rfl

lemma hc_le_pow (k : ℕ) (D : DFA ℕ τ) (P : Set τ) : ∀ L q, hc k D P L q ≤ k ^ L := by
  intro L
  induction L with
  | zero => intro q; simp only [hc]; split_ifs <;> simp
  | succ L ih =>
    intro q
    rw [hc_succ]
    calc ∑ d ∈ Finset.range k, hc k D P L (D.step q d)
        ≤ ∑ _d ∈ Finset.range k, k ^ L := Finset.sum_le_sum (fun d _ => ih _)
      _ = k ^ (L + 1) := by simp [pow_succ, mul_comm]

lemma hc_mono (k : ℕ) (D : DFA ℕ τ) {P P' : Set τ} (hP : P ⊆ P') :
    ∀ L q, hc k D P L q ≤ hc k D P' L q := by
  intro L
  induction L with
  | zero =>
    intro q; simp only [hc]
    by_cases h : q ∈ P
    · simp [h, hP h]
    · simp [h]
  | succ L ih =>
    intro q; rw [hc_succ, hc_succ]; exact Finset.sum_le_sum (fun d _ => ih _)

lemma dead_step {k : ℕ} {D : DFA ℕ τ} {q : τ} (h : Dead k D q) {d : ℕ} (hd : d < k) :
    Dead k D (D.step q d) := fun t ht => h t (reach_trans (reach_step D q hd) ht)

lemma hc_dead {k : ℕ} {D : DFA ℕ τ} : ∀ L q, Dead k D q → hc k D (Live k D) L q = 0 := by
  intro L
  induction L with
  | zero => intro q hq; simp only [hc]; simp [Live, hq]
  | succ L ih =>
    intro q hq; rw [hc_succ]
    exact Finset.sum_eq_zero (fun d hd => ih _ (dead_step hq (Finset.mem_range.mp hd)))

lemma accept_sub_live (k : ℕ) (D : DFA ℕ τ) : D.accept ⊆ Live k D :=
  fun q hq hd => hd q (reach_refl k D q) hq

/-- If one word falls into a dead state, the words that do not die are fewer than all words. -/
lemma hc_lt {k : ℕ} (hk : 1 ≤ k) {D : DFA ℕ τ} :
    ∀ (u : List ℕ) (q : τ) (L : ℕ), Dig k u → Dead k D (D.evalFrom q u) → u.length ≤ L →
      hc k D (Live k D) L q < k ^ L := by
  intro u
  induction u with
  | nil =>
    intro q L _ hd _
    rw [hc_dead L q hd]; exact Nat.pow_pos (by omega)
  | cons d u ih =>
    intro q L hu hd hl
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at hl; omega⟩
    have hdk : d < k := hu d (by simp)
    have hu' : Dig k u := fun x hx => hu x (by simp [hx])
    rw [hc_succ]
    calc ∑ d' ∈ Finset.range k, hc k D (Live k D) L (D.step q d')
        < ∑ _d' ∈ Finset.range k, k ^ L :=
          Finset.sum_lt_sum (fun d' _ => hc_le_pow k D _ L _)
            ⟨d, Finset.mem_range.mpr hdk, ih _ L hu' (by simpa using hd) (by simp at hl; omega)⟩
      _ = k ^ (L + 1) := by simp [pow_succ, mul_comm]

/-- Splitting: if every state reachable from `q` has at most `C` non-dying words of length `b`, the count for `a + b` is at most `C · (the count for length a)`. -/
lemma hc_split {k : ℕ} {D : DFA ℕ τ} (b C : ℕ) :
    ∀ a q, (∀ t, Reach k D q t → hc k D (Live k D) b t ≤ C) →
      hc k D (Live k D) (a + b) q ≤ C * hc k D (Live k D) a q := by
  intro a
  induction a with
  | zero =>
    intro q hC
    simp only [zero_add, hc]
    by_cases hq : q ∈ Live k D
    · simp only [hq, ite_true, mul_one]; exact hC q (reach_refl k D q)
    · have : Dead k D q := by simpa [Live] using hq
      rw [hc_dead b q this]; exact Nat.zero_le _
  | succ a ih =>
    intro q hC
    rw [show a + 1 + b = (a + b) + 1 by omega, hc_succ, hc_succ, Finset.mul_sum]
    refine Finset.sum_le_sum (fun d hd => ih _ (fun t ht => hC t ?_))
    exact reach_trans (reach_step D q (Finset.mem_range.mp hd)) ht

/-- The core of the counting for the contrapositive: if from every state reachable from the start one can die within fewer than `M` letters, then
there are at most `(k^M - 1)^j k^r` words of length `M j + r` that do not die. -/
lemma hc_geom [Fintype τ] {k : ℕ} (hk : 1 ≤ k) {D : DFA ℕ τ}
    (H : ∀ q, Reach k D D.start q →
      ∃ u, Dig k u ∧ u.length < Fintype.card τ ∧ Dead k D (D.evalFrom q u)) (r : ℕ) :
    ∀ j q, Reach k D D.start q →
      hc k D (Live k D) (Fintype.card τ * j + r) q ≤ (k ^ Fintype.card τ - 1) ^ j * k ^ r := by
  intro j
  induction j with
  | zero => intro q _; simpa using hc_le_pow k D _ r q
  | succ j ih =>
    intro q hq
    have e : Fintype.card τ * (j + 1) + r = Fintype.card τ + (Fintype.card τ * j + r) := by ring
    rw [e]
    have h1 := hc_split (D := D) (Fintype.card τ * j + r) ((k ^ Fintype.card τ - 1) ^ j * k ^ r)
      (Fintype.card τ) q (fun t ht => ih t (reach_trans hq ht))
    obtain ⟨u, hu, hul, hud⟩ := H q hq
    have h2 : hc k D (Live k D) (Fintype.card τ) q ≤ k ^ Fintype.card τ - 1 := by
      have := hc_lt hk u q (Fintype.card τ) hu hud hul.le
      omega
    calc hc k D (Live k D) (Fintype.card τ + (Fintype.card τ * j + r)) q
        ≤ (k ^ Fintype.card τ - 1) ^ j * k ^ r * hc k D (Live k D) (Fintype.card τ) q := h1
      _ ≤ (k ^ Fintype.card τ - 1) ^ j * k ^ r * (k ^ Fintype.card τ - 1) :=
          Nat.mul_le_mul_left _ h2
      _ = (k ^ Fintype.card τ - 1) ^ (j + 1) * k ^ r := by ring

/-- Bernoulli's inequality in natural numbers: `B^j · j ≤ B · (B+1)^j`. -/
lemma bern (B : ℕ) : ∀ j, B ^ j * j ≤ B * (B + 1) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : B ^ j ≤ (B + 1) ^ j := Nat.pow_le_pow_left (by omega) j
    calc B ^ (j + 1) * (j + 1) = B * (B ^ j * j) + B * B ^ j := by ring
      _ ≤ B * (B * (B + 1) ^ j) + B * (B + 1) ^ j :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ hp)
      _ = B * (B + 1) ^ (j + 1) := by ring

/-! ## The bridge between the counting and `cnt` -/

/-- The word of the lower `L` digits of `n` (from the least significant digit, padded with 0). -/
def pd (k : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | L + 1, n => (n % k) :: pd k L (n / k)

lemma pd_dig {k : ℕ} (hk : 1 ≤ k) : ∀ L n, Dig k (pd k L n) := by
  intro L
  induction L with
  | zero => intro n; exact Dig.nil k
  | succ L ih =>
    intro n x hx
    simp only [pd, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by omega)
    · exact ih _ x hx

lemma pd_length (k : ℕ) : ∀ L n, (pd k L n).length = L := by
  intro L
  induction L with
  | zero => intro n; rfl
  | succ L ih => intro n; simp [pd, ih]

lemma ofDigits_pd (k : ℕ) : ∀ L n, Nat.ofDigits k (pd k L n) = n % k ^ L := by
  intro L
  induction L with
  | zero => intro n; simp [pd, Nat.mod_one]
  | succ L ih =>
    intro n
    rw [pd, Nat.ofDigits_cons, ih, pow_succ', Nat.mod_mul]

lemma sum_range_mul (k K : ℕ) (f : ℕ → ℕ) :
    ∑ n ∈ Finset.range (k * K), f n = ∑ m ∈ Finset.range K, ∑ d ∈ Finset.range k, f (d + k * m) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show k * (K + 1) = k * K + k by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl (fun d _ => by rw [add_comm])

open Classical in
lemma hc_eq_sum {k : ℕ} (hk : 1 ≤ k) (D : DFA ℕ τ) (P : Set τ) :
    ∀ L q, hc k D P L q =
      ∑ n ∈ Finset.range (k ^ L), if D.evalFrom q (pd k L n) ∈ P then 1 else 0 := by
  intro L
  induction L with
  | zero =>
    intro q
    simp only [hc, pd, pow_zero, Finset.range_one, Finset.sum_singleton, DFA.evalFrom_nil]
    exact if_congr Iff.rfl rfl rfl
  | succ L ih =>
    intro q
    rw [hc_succ, pow_succ', sum_range_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [ih]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have hd' : d < k := Finset.mem_range.mp hd
    have h1 : (d + k * m) % k = d := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd']
    have h2 : (d + k * m) / k = m := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd', zero_add]
    simp only [pd, h1, h2, DFA.evalFrom_cons]

open Classical in
lemma cnt_eq_sum (S : Set ℕ) (X : ℕ) :
    cnt S X = ∑ n ∈ Finset.range X, if n ∈ S then 1 else 0 := by
  have : S ∩ Set.Iio X = ↑((Finset.range X).filter (fun n => n ∈ S)) := by
    ext n; simp [and_comm]
  rw [cnt, this, Set.ncard_coe_finset, Finset.card_filter]

lemma cnt_mono (S : Set ℕ) {X Y : ℕ} (h : X ≤ Y) : cnt S X ≤ cnt S Y := by
  classical
  rw [cnt_eq_sum, cnt_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

lemma cnt_pow_eq_hc {k : ℕ} (hk : 1 ≤ k) {D : DFA ℕ τ} {S : Set ℕ} (hD : RegRecognized k S D)
    (L : ℕ) : cnt S (k ^ L) = hc k D D.accept L D.start := by
  classical
  rw [cnt_eq_sum, hc_eq_sum hk]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn' : n < k ^ L := Finset.mem_range.mp hn
  have hmem : n ∈ S ↔ D.evalFrom D.start (pd k L n) ∈ D.accept := by
    have := hD (pd k L n) (pd_dig hk L n)
    rw [ofDigits_pd, Nat.mod_eq_of_lt hn'] at this
    rw [← this]; rfl
  simp only [hmem]

/-- Contrapositive: if from every state reachable from the start one can die within fewer than `card τ` letters, then `S` has upper density 0. -/
theorem udzero_of_dead [Fintype τ] {k : ℕ} (hk : 2 ≤ k) {D : DFA ℕ τ} {S : Set ℕ}
    (hD : RegRecognized k S D)
    (H : ∀ q, Reach k D D.start q →
      ∃ u, Dig k u ∧ u.length < Fintype.card τ ∧ Dead k D (D.evalFrom q u)) : UDZero S := by
  intro m hm
  set M := Fintype.card τ with hMdef
  have hM : 1 ≤ M := Fintype.card_pos_iff.mpr ⟨D.start⟩
  set A := k ^ M with hAdef
  have hA : 2 ≤ A := le_trans hk (by simpa using Nat.pow_le_pow_right (by omega : 0 < k) hM)
  set J := m * (A - 1) * k with hJ
  refine ⟨k ^ (M * J), fun X hX => ?_⟩
  have hX0 : X ≠ 0 := by
    have : 0 < k ^ (M * J) := Nat.pow_pos (by omega)
    omega
  set L := Nat.log k X + 1 with hL
  have hXL : X < k ^ L := Nat.lt_pow_succ_log_self (by omega) X
  have hkL : k ^ L ≤ k * X := by
    rw [hL, pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self k hX0)
  have hlog : M * J ≤ Nat.log k X := Nat.le_log_of_pow_le (by omega) hX
  set j := L / M with hj
  set r := L % M with hr
  have hLjr : M * j + r = L := Nat.div_add_mod L M
  have hJj : J ≤ j := by
    rw [hj, Nat.le_div_iff_mul_le (by omega)]; rw [mul_comm]; omega
  have hreach : Reach k D D.start D.start := reach_refl k D D.start
  have hc1 : cnt S X ≤ (A - 1) ^ j * k ^ r := by
    calc cnt S X ≤ cnt S (k ^ L) := cnt_mono S hXL.le
      _ = hc k D D.accept L D.start := cnt_pow_eq_hc (by omega) hD L
      _ ≤ hc k D (Live k D) L D.start := hc_mono k D (accept_sub_live k D) L _
      _ = hc k D (Live k D) (M * j + r) D.start := by rw [hLjr]
      _ ≤ (A - 1) ^ j * k ^ r := hc_geom (by omega) H r j _ hreach
  have hb := bern (A - 1) j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ A)] at hb
  have hc2 : j * cnt S X ≤ (A - 1) * (k * X) := by
    calc j * cnt S X ≤ j * ((A - 1) ^ j * k ^ r) := Nat.mul_le_mul_left _ hc1
      _ = ((A - 1) ^ j * j) * k ^ r := by ring
      _ ≤ ((A - 1) * A ^ j) * k ^ r := Nat.mul_le_mul_right _ hb
      _ = (A - 1) * k ^ L := by rw [← hLjr, hAdef, pow_add, pow_mul]; ring
      _ ≤ (A - 1) * (k * X) := Nat.mul_le_mul_left _ hkL
  have hc3 : ((A - 1) * k) * (m * cnt S X) ≤ ((A - 1) * k) * X := by
    calc ((A - 1) * k) * (m * cnt S X) = J * cnt S X := by rw [hJ]; ring
      _ ≤ j * cnt S X := Nat.mul_le_mul_right _ hJj
      _ ≤ (A - 1) * (k * X) := hc2
      _ = ((A - 1) * k) * X := by ring
  have hpos : 0 < (A - 1) * k := Nat.mul_pos (by omega) (by omega)
  exact Nat.le_of_mul_le_mul_left hc3 hpos

end Collatz.Buchi.R3.H4.UU2a

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

/-- If the upper density is positive, there is a reachable strongly connected set of states closed under letters that contains an accepting state (contrapositive:
if no such set contains an accepting state, there are at most `k^L (1 - k^{-M})^{⌊L/M⌋}` accepted words of length `L`, so the upper density is 0). -/
theorem exists_bottom_acc {τ : Type u} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (D : DFA ℕ τ) (S : Set ℕ)
    (hD : RegRecognized k S D) (hS : ¬ UDZero S) :
    ∃ B : Set τ, (∀ q ∈ B, ∀ d, d < k → D.step q d ∈ B) ∧
      (∀ q ∈ B, ∀ q' ∈ B, ∃ w, Dig k w ∧ w.length < Fintype.card τ ∧ D.evalFrom q w = q') ∧
      (∃ q ∈ B, q ∈ D.accept) ∧
      ∃ v, Dig k v ∧ v.length < Fintype.card τ ∧ D.evalFrom D.start v ∈ B := by
  open UU2a in
  by_contra hno
  apply hS
  refine udzero_of_dead hk hD (fun q hq => ?_)
  obtain ⟨r, hqr, hrec⟩ := exists_recurrent k D q
  by_cases hacc : ∃ t, Reach k D r t ∧ t ∈ D.accept
  · exfalso
    apply hno
    refine ⟨{t | Reach k D r t}, ?_, ?_, ?_, ?_⟩
    · intro t ht d hd; exact reach_trans ht (reach_step D t hd)
    · intro t1 ht1 t2 ht2
      exact short_path (reach_trans (hrec t1 ht1) ht2)
    · obtain ⟨t, ht, hta⟩ := hacc; exact ⟨t, ht, hta⟩
    · obtain ⟨v, hv, hvl, hve⟩ := short_path (reach_trans hq hqr)
      exact ⟨v, hv, hvl, by rw [hve]; exact reach_refl k D r⟩
  · obtain ⟨u, hu, hul, hue⟩ := short_path hqr
    refine ⟨u, hu, hul, ?_⟩
    rw [hue]
    intro t ht hta
    exact hacc ⟨t, ht, hta⟩

end Collatz.Buchi.R3.H4
