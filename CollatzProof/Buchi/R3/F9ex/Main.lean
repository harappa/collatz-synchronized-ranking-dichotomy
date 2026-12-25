import CollatzProof.Buchi.R3.F9ex.Statements

/-!
# Proofs of the examples separating least-significant-digit alignment and leading-digit alignment

The statements are in `Statements.lean`. Source: examples (i′) and (ii′) of the written proof.

* (ii′) (`relII`): transitive, well-founded, recognized with least-significant-digit alignment with 4 states (`dfaII`), and not recognized with leading-digit alignment (pigeonhole,
  splitting the pair $\langle y', k^{2m-1}+y\rangle^{\uparrow}$).
* (i′) (`relI`): transitive, well-founded, recognized with leading-digit alignment with 4 states (`dfaI`), and not recognized with least-significant-digit alignment (pigeonhole,
  splitting the pair $\langle y', k^m y\rangle_k$).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F9ex

open Collatz.Buchi

universe u

/-! ## Lemmas on digits -/

/-- If `k^n ≤ y < k^(n+1)`, the number of digits is `n + 1`. -/
lemma len_eq_of_bounds {k n y : ℕ} (hk : 2 ≤ k) (h1 : k ^ n ≤ y) (h2 : y < k ^ (n + 1)) :
    (Nat.digits k y).length = n + 1 := by
  have a := (Nat.lt_digits_length_iff (by omega : 1 < k) y).mpr h1
  have b := (Nat.digits_length_le_iff (by omega : 1 < k) y).mpr h2
  omega

/-- The members `k^n + i` (`i < k^n`) of the family have `n + 1` digits. -/
lemma len_fam {k n i : ℕ} (hk : 2 ≤ k) (hi : i < k ^ n) :
    (Nat.digits k (k ^ n + i)).length = n + 1 := by
  apply len_eq_of_bounds hk (by omega)
  have : k ^ n + i < 2 * k ^ n := by omega
  calc k ^ n + i < 2 * k ^ n := this
    _ ≤ k * k ^ n := Nat.mul_le_mul_right _ hk
    _ = k ^ (n + 1) := by ring

/-! ## (ii′): the shape of the digit lists -/

/-- A reformulation of (ii′): the digit list of $x$ is the digit list of $y$ followed by a list of digits in $\{0,1\}$ and a leading 1. -/
lemma relII_iff {k : ℕ} (hk : 2 ≤ k) (y x : ℕ) :
    relII k y x ↔ ∃ t : List ℕ, (∀ d ∈ t, d ≤ 1) ∧
      Nat.digits k x = Nat.digits k y ++ (t ++ [1]) := by
  constructor
  · rintro ⟨hlen, hmod, hdig⟩
    set m := (Nat.digits k y).length with hm
    have hy : y < k ^ m := Nat.lt_base_pow_length_digits (by omega)
    have hx : k ^ m ≤ x := (Nat.lt_digits_length_iff (by omega) x).mp hlen
    have hxm : x % k ^ m = y := by
      have h := hmod
      unfold Nat.ModEq at h
      rw [h, Nat.mod_eq_of_lt hy]
    set z := x / k ^ m with hz
    have hzpos : 0 < z := Nat.div_pos hx (by positivity)
    have hxe : x = y + k ^ m * z := by
      conv_lhs => rw [← Nat.mod_add_div x (k ^ m)]
      rw [hxm]
    have hdx : Nat.digits k x = Nat.digits k y ++ Nat.digits k z := by
      rw [hxe, hm, Nat.digits_append_digits (by omega)]
    have hdrop : (Nat.digits k x).drop m = Nat.digits k z := by
      rw [hdx, hm, List.drop_left]
    have hz1 : ∀ d ∈ Nat.digits k z, d ≤ 1 := by
      intro d hd
      rw [← hdrop] at hd
      rcases hdig d hd with h | h <;> omega
    have hne : Nat.digits k z ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hl1 : (Nat.digits k z).getLast hne = 1 := by
      have h0 := Nat.getLast_digit_ne_zero k (m := z) (by omega)
      have h1 := hz1 _ (List.getLast_mem hne)
      omega
    refine ⟨(Nat.digits k z).dropLast, fun d hd => hz1 d (List.mem_of_mem_dropLast hd), ?_⟩
    rw [hdx]
    congr 1
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [hl1]
  · rintro ⟨t, ht, hdx⟩
    have hxv : x = y + k ^ (Nat.digits k y).length * Nat.ofDigits k (t ++ [1]) := by
      conv_lhs => rw [← Nat.ofDigits_digits k x, hdx, Nat.ofDigits_append, Nat.ofDigits_digits]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdx]; simp
    · rw [hxv]
      unfold Nat.ModEq
      simp
    · rw [hdx, List.drop_left]
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · have := ht d h; omega
      · simp at h; omega

lemma relII_len {k y x : ℕ} (h : relII k y x) :
    (Nat.digits k y).length < (Nat.digits k x).length := h.1

theorem relII_trans {k : ℕ} (hk : 2 ≤ k) :
    ∀ x y z, relII k x y → relII k y z → relII k x z := by
  intro x y z hxy hyz
  obtain ⟨s, hs, hy⟩ := (relII_iff hk x y).mp hxy
  obtain ⟨t, ht, hz⟩ := (relII_iff hk y z).mp hyz
  refine (relII_iff hk x z).mpr ⟨s ++ [1] ++ t, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with (h | h) | h
    · exact hs d h
    · omega
    · exact ht d h
  · rw [hz, hy]; simp

theorem relII_wf (k : ℕ) : WellFounded (relII k) :=
  Subrelation.wf (fun h => relII_len h) (measure fun n => (Nat.digits k n).length).wf

/-! ## (ii′): an automaton with 4 states for least-significant-digit alignment -/

/-- States: `D` is "only diagonal letters so far"; `E1` and `E0` are "in the second part (left track 0, right track 0 or 1), with
last letter `(0,1)` and `(0,0)` respectively"; `dead` is the rejecting sink. -/
inductive StII | D | E0 | E1 | dead
  deriving DecidableEq

def stepII : StII → ℕ × ℕ → StII
  | .D, p => if p.1 = p.2 then .D else if p = (0, 1) then .E1 else .dead
  | .E0, p => if p = (0, 0) then .E0 else if p = (0, 1) then .E1 else .dead
  | .E1, p => if p = (0, 0) then .E0 else if p = (0, 1) then .E1 else .dead
  | .dead, _ => .dead

def dfaII0 : DFA (ℕ × ℕ) StII := ⟨stepII, .D, {.E1}⟩

lemma II_dead (w : List (ℕ × ℕ)) : dfaII0.evalFrom .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [DFA.evalFrom_cons, dfaII0, stepII] using ih

/-- Runs from the states of the second part: if a run ends in `E1`, the word is empty (starting from `E1`), or a list of second-part letters followed by `(0,1)`. -/
lemma II_E (w : List (ℕ × ℕ)) :
    ∀ q, (q = .E0 ∨ q = .E1) → dfaII0.evalFrom q w = .E1 →
      (w = [] ∧ q = .E1) ∨ ∃ v, (∀ p ∈ v, p = (0, 0) ∨ p = (0, 1)) ∧ w = v ++ [(0, 1)] := by
  induction w with
  | nil => intro q _ h; left; exact ⟨rfl, h⟩
  | cons a w ih =>
    intro q hq h
    rw [DFA.evalFrom_cons] at h
    have hs : dfaII0.step q a = (if a = (0, 0) then .E0 else if a = (0, 1) then .E1 else .dead) := by
      rcases hq with rfl | rfl <;> rfl
    rw [hs] at h
    by_cases h0 : a = (0, 0)
    · rw [ite_eq_left h0] at h
      rcases ih .E0 (Or.inl rfl) h with ⟨-, h'⟩ | ⟨v, hv, rfl⟩
      · exact absurd h' (by decide)
      · right
        refine ⟨a :: v, ?_, by simp⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · left; exact h0
        · exact hv p hp
    · rw [ite_eq_right h0] at h
      by_cases h1 : a = (0, 1)
      · rw [ite_eq_left h1] at h
        rcases ih .E1 (Or.inr rfl) h with ⟨rfl, -⟩ | ⟨v, hv, rfl⟩
        · right; exact ⟨[], by simp, by simp [h1]⟩
        · right
          refine ⟨a :: v, ?_, by simp⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · right; exact h1
          · exact hv p hp
      · rw [ite_eq_right h1, II_dead] at h
        exact absurd h (by decide)

/-- Runs from the start state: if a run ends in `E1`, the word is a list `u` of diagonal letters, a list `v` of second-part letters, and `(0,1)`, in this order. -/
lemma II_D (w : List (ℕ × ℕ)) (h : dfaII0.evalFrom .D w = .E1) :
    ∃ u v, (∀ p ∈ u, p.1 = p.2) ∧ (∀ p ∈ v, p = (0, 0) ∨ p = (0, 1)) ∧
      w = u ++ (v ++ [(0, 1)]) := by
  induction w with
  | nil => exact absurd h (by decide)
  | cons a w ih =>
    rw [DFA.evalFrom_cons] at h
    change dfaII0.evalFrom (if a.1 = a.2 then .D else if a = (0, 1) then .E1 else .dead) w = .E1
      at h
    by_cases hd : a.1 = a.2
    · rw [ite_eq_left hd] at h
      obtain ⟨u, v, hu, hv, rfl⟩ := ih h
      refine ⟨a :: u, v, ?_, hv, by simp⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hd
      · exact hu p hp
    · rw [ite_eq_right hd] at h
      by_cases h1 : a = (0, 1)
      · rw [ite_eq_left h1] at h
        rcases II_E w .E1 (Or.inr rfl) h with ⟨rfl, -⟩ | ⟨v, hv, rfl⟩
        · exact ⟨[], [], by simp, by simp, by simp [h1]⟩
        · refine ⟨[], a :: v, by simp, ?_, by simp⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · right; exact h1
          · exact hv p hp
      · rw [ite_eq_right h1, II_dead] at h
        exact absurd h (by decide)

lemma II_diag (u : List (ℕ × ℕ)) (hu : ∀ p ∈ u, p.1 = p.2) : dfaII0.evalFrom .D u = .D := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [DFA.evalFrom_cons]
    have ha := hu a List.mem_cons_self
    change dfaII0.evalFrom (if a.1 = a.2 then .D else if a = (0, 1) then .E1 else .dead) u = .D
    rw [ite_eq_left ha]
    exact ih (fun p hp => hu p (List.mem_cons_of_mem _ hp))

lemma II_tail (v : List (ℕ × ℕ)) (hv : ∀ p ∈ v, p = (0, 0) ∨ p = (0, 1)) :
    ∀ q, q ≠ .dead → dfaII0.evalFrom q v ≠ .dead := by
  induction v with
  | nil => intro q hq; exact hq
  | cons a v ih =>
    intro q hq
    rw [DFA.evalFrom_cons]
    apply ih (fun p hp => hv p (List.mem_cons_of_mem _ hp))
    rcases hv a List.mem_cons_self with rfl | rfl <;> cases q <;> simp_all [dfaII0, stepII]

lemma II_step01 (q : StII) (hq : q ≠ .dead) : dfaII0.step q (0, 1) = .E1 := by
  cases q <;> simp_all [dfaII0, stepII]

lemma zip_self_diag (l : List ℕ) : ∀ p ∈ List.zip l l, p.1 = p.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih p hp

/-- (ii′) is recognized by `dfaII0` with least-significant-digit alignment. -/
theorem relII_recognized0 {k : ℕ} (hk : 2 ≤ k) : RelRecognizedBy k (relII k) dfaII0 := by
  intro y x
  rw [DFA.mem_accepts]
  change dfaII0.evalFrom .D (encPair k y x) ∈ ({StII.E1} : Set StII) ↔ _
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨u, v, hu, hv, hw⟩ := II_D _ h
    set L := u.map Prod.fst with hL
    set S := v.map Prod.snd with hS
    have hus : u.map Prod.snd = L := by
      rw [hL]; apply List.map_congr_left; intro p hp; exact (hu p hp).symm
    have hvf : v.map Prod.fst = List.replicate v.length 0 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, ?_⟩
      intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      rcases hv p hp with rfl | rfl <;> rfl
    have hS1 : ∀ d ∈ S, d ≤ 1 := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      rcases hv p hp with rfl | rfl <;> simp
    -- the shape of the tracks
    have hfst := map_fst_encPair k y x
    have hsnd := map_snd_encPair k y x
    rw [hw] at hfst hsnd
    simp only [List.map_append, List.map_cons, List.map_nil, hvf, hus] at hfst hsnd
    -- the right track is not padded (its last letter is 1)
    set n := max (Nat.digits k y).length (Nat.digits k x).length - (Nat.digits k x).length
    have hn : n = 0 := by
      by_contra hn0
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [hn', List.replicate_succ'] at hsnd
      have := congrArg List.getLast? hsnd
      simp at this
    rw [hn] at hsnd
    simp only [List.replicate_zero, List.append_nil] at hsnd
    -- the digits are less than k
    have hdig := encPair_digits_lt hk y x
    rw [hw] at hdig
    have hLk : ∀ d ∈ L, d < k := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      exact (hdig p (List.mem_append_left _ hp)).1
    -- the values
    have hyv : y = Nat.ofDigits k L := by
      have := congrArg (Nat.ofDigits k) hfst
      rw [Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits] at this
      rw [← this, ← List.replicate_succ', Nat.ofDigits_append_replicate_zero]
    have hxv : x = y + k ^ L.length * Nat.ofDigits k (S ++ [1]) := by
      have := congrArg (Nat.ofDigits k) hsnd
      rw [Nat.ofDigits_digits, Nat.ofDigits_append] at this
      rw [← this, hyv]
    have hylt : y < k ^ L.length := by
      rw [hyv]; exact Nat.ofDigits_lt_base_pow_length (by omega) hLk
    have hly : (Nat.digits k y).length ≤ L.length :=
      (Nat.digits_length_le_iff (by omega) y).mpr hylt
    set Z := Nat.ofDigits k (S ++ [1]) with hZ
    have hSk : ∀ d ∈ S ++ [1], d < k := by
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · have := hS1 d h; omega
      · simp at h; omega
    have hdZ : Nat.digits k Z = S ++ [1] := by
      apply Nat.digits_ofDigits k (by omega) _ hSk
      intro _; simp
    have hZpos : 0 < Z := by
      by_contra h0
      have : Nat.digits k Z = [] := by rw [Nat.eq_zero_of_not_pos h0]; simp
      rw [hdZ] at this; simp at this
    set c := L.length - (Nat.digits k y).length
    have hx' : x = y + k ^ (Nat.digits k y).length * (k ^ c * Z) := by
      rw [hxv, ← mul_assoc, ← pow_add]; congr 3; omega
    refine (relII_iff hk y x).mpr ⟨List.replicate c 0 ++ S, ?_, ?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · rw [List.eq_of_mem_replicate h]; omega
      · exact hS1 d h
    · rw [hx', ← Nat.digits_append_digits (by omega), Nat.digits_base_pow_mul (by omega) hZpos,
        hdZ]
      simp
  · intro h
    obtain ⟨t, ht, hdx⟩ := (relII_iff hk y x).mp h
    set dy := Nat.digits k y
    let w : List (ℕ × ℕ) := List.zip dy dy ++ (List.zip (List.replicate t.length 0) t ++ [(0, 1)])
    have hw : w = encPair k y x := by
      apply eq_encPair_of_tracks (i := t.length + 1) (j := 0)
      · simp only [w, List.map_append, List.map_cons, List.map_nil]
        rw [List.map_fst_zip (by simp), List.map_fst_zip (by simp), List.replicate_succ']
      · simp only [w, List.map_append, List.map_cons, List.map_nil, List.replicate_zero,
          List.append_nil, hdx]
        rw [List.map_snd_zip (by simp), List.map_snd_zip (by simp)]
      · right; rfl
    rw [← hw]
    simp only [w, DFA.evalFrom_of_append, II_diag _ (zip_self_diag dy), DFA.evalFrom_singleton]
    apply II_step01
    apply II_tail _ _ _ (by decide)
    intro p hp
    have h1 := List.of_mem_zip hp
    rw [List.mem_replicate] at h1
    obtain ⟨⟨-, hp1⟩, hp2⟩ := h1
    have := ht _ hp2
    obtain ⟨a, b⟩ := p
    simp only at hp1 hp2 this ⊢
    subst hp1
    interval_cases b <;> simp

/-- Numbering of the states. -/
def StII.toFin : StII → Fin 4
  | .D => 0
  | .E0 => 1
  | .E1 => 2
  | .dead => 3

def StII.ofFin (i : Fin 4) : StII :=
  if i = 0 then .D else if i = 1 then .E0 else if i = 2 then .E1 else .dead

def eqvII : StII ≃ Fin 4 where
  toFun := StII.toFin
  invFun := StII.ofFin
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The automaton with 4 states (`Fin 4`). -/
def dfaII : DFA (ℕ × ℕ) (Fin 4) := DFA.reindex eqvII dfaII0

theorem relII_recognized {k : ℕ} (hk : 2 ≤ k) : RelRecognizedBy k (relII k) dfaII := by
  intro y x
  rw [dfaII, DFA.accepts_reindex]
  exact relII_recognized0 hk y x

/-! ## (ii′): not recognized with leading-digit alignment -/

/-- The word of the upper part: the left track holds the digits of `y'`, the right track the upper digits, those of `c`. -/
def uW (k y' c : ℕ) : List (Option ℕ × Option ℕ) :=
  List.zip ((TopShort.digUp k y').map some) ((TopShort.digUp k c).map some)

/-- The word of the lower part: the left track is blank, the right track holds the digits of `y`. -/
def vW (k m y : ℕ) : List (Option ℕ × Option ℕ) :=
  List.zip (List.replicate m none) ((TopShort.digUp k y).map some)

/-- Splitting: if `len y' = len y = len c = m`, then `⟨y', y + k^m c⟩↑ = u_{y'} v_y`. -/
lemma encTop_split {k m y' y c : ℕ} (hk : 2 ≤ k) (h1 : (Nat.digits k y').length = m)
    (h2 : (Nat.digits k y).length = m) (h3 : (Nat.digits k c).length = m) :
    TopShort.encTop k y' (y + k ^ m * c) = uW k y' c ++ vW k m y := by
  have hd : Nat.digits k (y + k ^ m * c) = Nat.digits k y ++ Nat.digits k c := by
    rw [← h2, Nat.digits_append_digits (by omega)]
  have hu : TopShort.digUp k (y + k ^ m * c) = TopShort.digUp k c ++ TopShort.digUp k y := by
    simp only [TopShort.digUp, hd, List.reverse_append]
  unfold TopShort.encTop uW vW
  rw [hu]
  have l1 : (TopShort.digUp k y').length = m := by simp [TopShort.digUp, h1]
  have l2 : (TopShort.digUp k y).length = m := by simp [TopShort.digUp, h2]
  have l3 : (TopShort.digUp k c).length = m := by simp [TopShort.digUp, h3]
  simp only [List.length_append, l1, l2, l3, List.map_append]
  have e1 : max m (m + m) - m = m := by omega
  have e2 : max m (m + m) - (m + m) = 0 := by omega
  rw [e1, e2, List.replicate_zero, List.append_nil, List.zip_append (by simp [l1, l3])]

theorem relII_notTop {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    (A : DFA (Option ℕ × Option ℕ) σ) : ¬ TopShort.RelRecognizedTop k (relII k) A := by
  intro hA
  set n := Fintype.card σ
  set m := n + 1
  set c := k ^ n
  have hc : (Nat.digits k c).length = m := by
    have := len_fam (n := n) (i := 0) hk (by positivity); simpa using this
  have hdc : Nat.digits k c = List.replicate n 0 ++ [1] := by
    have := Nat.digits_base_pow_mul (b := k) (k := n) (m := 1) (by omega) (by omega)
    rw [mul_one] at this; rw [this, Nat.digits_of_lt k 1 (by omega) (by omega)]
  let yf : Fin (k ^ n) → ℕ := fun i => k ^ n + i
  have hyl : ∀ i, (Nat.digits k (yf i)).length = m := fun i => len_fam hk i.isLt
  have hylt : ∀ i, yf i < k ^ m := by
    intro i
    have := hyl i
    rw [← this]; exact Nat.lt_base_pow_length_digits (by omega)
  -- pairs in the relation
  have hrel : ∀ i, relII k (yf i) (yf i + k ^ m * c) := by
    intro i
    refine (relII_iff hk _ _).mpr ⟨List.replicate n 0, ?_, ?_⟩
    · intro d hd; rw [List.eq_of_mem_replicate hd]; omega
    · rw [← hyl i, ← Nat.digits_append_digits (by omega), hdc]
  -- only equal members are in the relation
  have honly : ∀ i j, relII k (yf j) (yf i + k ^ m * c) → yf j = yf i := by
    intro i j h
    have h2 := h.2.1
    rw [hyl j] at h2
    unfold Nat.ModEq at h2
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hylt i), Nat.mod_eq_of_lt (hylt j)] at h2
    exact h2.symm
  let f : Fin (k ^ n) → σ := fun i => A.evalFrom A.start (uW k (yf i) c)
  have hcard : Fintype.card σ < Fintype.card (Fin (k ^ n)) := by
    rw [Fintype.card_fin]; exact Nat.lt_pow_self (by omega)
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hacc := (hA (yf i) (yf i + k ^ m * c)).mpr (hrel i)
  rw [encTop_split hk (hyl i) (hyl i) hc, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hacc
  have hacc' : TopShort.encTop k (yf j) (yf i + k ^ m * c) ∈ A.accepts := by
    rw [encTop_split hk (hyl j) (hyl i) hc, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    change A.evalFrom (f j) _ ∈ A.accept
    rw [← hfij]; exact hacc
  have := honly i j ((hA _ _).mp hacc')
  apply hij
  apply Fin.ext
  simpa [yf] using this.symm

theorem exII {k : ℕ} (hk : 2 ≤ k) :
    (∀ x y z, relII k x y → relII k y z → relII k x z) ∧ WellFounded (relII k) ∧
    (∃ N : DFA (ℕ × ℕ) (Fin 4), RelRecognizedBy k (relII k) N) ∧
    ∀ {σ : Type*} [Fintype σ] (A : DFA (Option ℕ × Option ℕ) σ),
      ¬ TopShort.RelRecognizedTop k (relII k) A :=
  ⟨relII_trans hk, relII_wf k, ⟨dfaII, relII_recognized hk⟩, fun A => relII_notTop hk A⟩

theorem exII_proof : exII_stmt.{u} := fun hk => exII hk

theorem f9LowNotTop : f9LowNotTop_stmt.{u} := fun hk => ⟨relII _, exII hk⟩

/-! ## (i′): transitivity and well-foundedness -/

theorem relI_trans (k : ℕ) : ∀ x y z, relI k x y → relI k y z → relI k x z := by
  rintro x y z ⟨i, hi, hx, rfl⟩ ⟨j, hj, -, rfl⟩
  exact ⟨j + i, by omega, hx, by rw [pow_add, mul_assoc]⟩

lemma relI_lt {k : ℕ} (hk : 2 ≤ k) {y x : ℕ} (h : relI k y x) : y < x := by
  obtain ⟨j, hj, hy, rfl⟩ := h
  have : 2 ≤ k ^ j := by
    calc 2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ j := Nat.pow_le_pow_right (by omega) hj
  nlinarith

theorem relI_wf {k : ℕ} (hk : 2 ≤ k) : WellFounded (relI k) :=
  Subrelation.wf (fun h => relI_lt hk h) (measure fun n : ℕ => n).wf

/-! ## (i′): an automaton with 4 states for leading-digit alignment -/

/-- States: `s0` is the start; `s1` is "after the leading `(d,d)` (`d ≠ 0`), only diagonal letters"; `s2` is "after that,
only `(□,0)` (at least one)"; `dead` is the rejecting sink. The language is $\Delta_{\ne0}\Delta^*(\square,0)^+$. -/
inductive StI | s0 | s1 | s2 | dead
  deriving DecidableEq

def blank0 : Option ℕ × Option ℕ := (none, some 0)

def stepI : StI → Option ℕ × Option ℕ → StI
  | .s0, p => if p.1 = p.2 ∧ p.1 ≠ none ∧ p.1 ≠ some 0 then .s1 else .dead
  | .s1, p => if p.1 = p.2 ∧ p.1 ≠ none then .s1 else if p = blank0 then .s2 else .dead
  | .s2, p => if p = blank0 then .s2 else .dead
  | .dead, _ => .dead

def dfaI0 : DFA (Option ℕ × Option ℕ) StI := ⟨stepI, .s0, {.s2}⟩

lemma I_dead (w : List (Option ℕ × Option ℕ)) : dfaI0.evalFrom .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [DFA.evalFrom_cons, dfaI0, stepI] using ih

lemma I_s2 (w : List (Option ℕ × Option ℕ)) (h : dfaI0.evalFrom .s2 w = .s2) :
    w = List.replicate w.length blank0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons] at h
    change dfaI0.evalFrom (if a = blank0 then .s2 else .dead) w = .s2 at h
    by_cases ha : a = blank0
    · rw [ite_eq_left ha] at h
      rw [List.length_cons, List.replicate_succ, ha, ← ih h]
    · rw [ite_eq_right ha, I_dead] at h
      exact absurd h (by decide)

lemma I_s1 (w : List (Option ℕ × Option ℕ)) (h : dfaI0.evalFrom .s1 w = .s2) :
    ∃ u j, (∀ p ∈ u, p.1 = p.2 ∧ p.1 ≠ none) ∧ w = u ++ blank0 :: List.replicate j blank0 := by
  induction w with
  | nil => exact absurd h (by decide)
  | cons a w ih =>
    rw [DFA.evalFrom_cons] at h
    change dfaI0.evalFrom
      (if a.1 = a.2 ∧ a.1 ≠ none then .s1 else if a = blank0 then .s2 else .dead) w = .s2 at h
    by_cases hd : a.1 = a.2 ∧ a.1 ≠ none
    · rw [ite_eq_left hd] at h
      obtain ⟨u, j, hu, rfl⟩ := ih h
      refine ⟨a :: u, j, ?_, by simp⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hd
      · exact hu p hp
    · rw [ite_eq_right hd] at h
      by_cases hb : a = blank0
      · rw [ite_eq_left hb] at h
        refine ⟨[], w.length, by simp, ?_⟩
        rw [hb, List.nil_append, ← I_s2 w h]
      · rw [ite_eq_right hb, I_dead] at h
        exact absurd h (by decide)

lemma I_s0 (w : List (Option ℕ × Option ℕ)) (h : dfaI0.evalFrom .s0 w = .s2) :
    ∃ a u j, a ≠ 0 ∧ (∀ p ∈ u, p.1 = p.2 ∧ p.1 ≠ none) ∧
      w = (some a, some a) :: (u ++ blank0 :: List.replicate j blank0) := by
  cases w with
  | nil => exact absurd h (by decide)
  | cons p w =>
    rw [DFA.evalFrom_cons] at h
    change dfaI0.evalFrom
      (if p.1 = p.2 ∧ p.1 ≠ none ∧ p.1 ≠ some 0 then .s1 else .dead) w = .s2 at h
    by_cases hp : p.1 = p.2 ∧ p.1 ≠ none ∧ p.1 ≠ some 0
    · rw [ite_eq_left hp] at h
      obtain ⟨u, j, hu, rfl⟩ := I_s1 w h
      obtain ⟨p1, p2⟩ := p
      obtain ⟨h12, hn, h0⟩ := hp
      simp only at h12 hn h0
      subst h12
      obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hn
      exact ⟨a, u, j, fun h => h0 (by rw [h]), hu, rfl⟩
    · rw [ite_eq_right hp, I_dead] at h
      exact absurd h (by decide)

lemma I_diag (u : List (Option ℕ × Option ℕ)) (hu : ∀ p ∈ u, p.1 = p.2 ∧ p.1 ≠ none) :
    dfaI0.evalFrom .s1 u = .s1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [DFA.evalFrom_cons]
    change dfaI0.evalFrom
      (if a.1 = a.2 ∧ a.1 ≠ none then .s1 else if a = blank0 then .s2 else .dead) u = .s1
    rw [ite_eq_left (hu a List.mem_cons_self)]
    exact ih (fun p hp => hu p (List.mem_cons_of_mem _ hp))

lemma I_blank (j : ℕ) : dfaI0.evalFrom .s2 (List.replicate j blank0) = .s2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons]
    change dfaI0.evalFrom (if blank0 = blank0 then .s2 else .dead) _ = .s2
    rw [ite_eq_left rfl, ih]

lemma encTop_snd (k y x : ℕ) :
    (TopShort.encTop k y x).map Prod.snd =
      (TopShort.digUp k x).map some ++
        List.replicate (max (TopShort.digUp k y).length (TopShort.digUp k x).length -
          (TopShort.digUp k x).length) none := by
  unfold TopShort.encTop
  apply List.map_snd_zip
  simp

lemma encTop_fst' (k y x : ℕ) :
    (TopShort.encTop k y x).map Prod.fst =
      (TopShort.digUp k y).map some ++
        List.replicate (max (TopShort.digUp k y).length (TopShort.digUp k x).length -
          (TopShort.digUp k y).length) none := by
  unfold TopShort.encTop
  apply List.map_fst_zip
  simp

/-- Reading from a track: a list of `some` entries followed by blanks is determined by its `some` part and the number of blanks. -/
lemma some_none_inj {L L' : List ℕ} {n n' : ℕ}
    (h : L.map some ++ List.replicate n none = L'.map some ++ List.replicate n' none) :
    L = L' ∧ n = n' := by
  have h1 := congrArg (List.filterMap id) h
  simp only [List.filterMap_append, List.filterMap_map] at h1
  have e : ∀ m, List.filterMap id (List.replicate m (none : Option ℕ)) = [] := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp
  rw [e, e] at h1
  have hc : (id ∘ some : ℕ → Option ℕ) = some := rfl
  rw [hc, List.filterMap_some, List.filterMap_some] at h1
  simp only [List.append_nil] at h1
  subst h1
  have h2 := congrArg List.length h
  simp at h2
  exact ⟨rfl, h2⟩

lemma digits_eq_reverse_digUp (k n : ℕ) : Nat.digits k n = (TopShort.digUp k n).reverse := by
  simp [TopShort.digUp]

/-- (i′) is recognized by `dfaI0` with leading-digit alignment. -/
theorem relI_recognizedTop0 {k : ℕ} (hk : 2 ≤ k) : TopShort.RelRecognizedTop k (relI k) dfaI0 := by
  intro y x
  rw [DFA.mem_accepts]
  change dfaI0.evalFrom .s0 (TopShort.encTop k y x) ∈ ({StI.s2} : Set StI) ↔ _
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨a, u, j, ha, hu, hw⟩ := I_s0 _ h
    set U := u.map (fun p => p.1.getD 0) with hU
    have hu1 : u.map Prod.fst = U.map some := by
      rw [hU, List.map_map]
      apply List.map_congr_left
      intro p hp
      obtain ⟨-, hn⟩ := hu p hp
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hn
      simp [hb]
    have hu2 : u.map Prod.snd = U.map some := by
      rw [← hu1]
      apply List.map_congr_left
      intro p hp; exact (hu p hp).1.symm
    have hfst := encTop_fst' k y x
    have hsnd := encTop_snd k y x
    rw [hw] at hfst hsnd
    simp only [List.map_cons, List.map_append, List.map_replicate, hu1, hu2, blank0] at hfst hsnd
    have ef : some a :: (List.map some U ++ none :: List.replicate j none) =
        (a :: U).map some ++ List.replicate (j + 1) none := by
      simp [List.replicate_succ]
    have es : some a :: (List.map some U ++ some 0 :: List.replicate j (some 0)) =
        (a :: U ++ List.replicate (j + 1) 0).map some ++ List.replicate 0 none := by
      simp [List.replicate_succ, List.map_replicate]
    rw [ef] at hfst
    rw [es] at hsnd
    obtain ⟨hy, -⟩ := some_none_inj hfst
    obtain ⟨hx, -⟩ := some_none_inj hsnd
    have hdy : Nat.digits k y = (a :: U).reverse := by rw [digits_eq_reverse_digUp, ← hy]
    have hdx : Nat.digits k x = List.replicate (j + 1) 0 ++ Nat.digits k y := by
      rw [digits_eq_reverse_digUp, ← hx, hdy, List.reverse_append, List.reverse_replicate]
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, Nat.digits_zero] at hdy
      simp at hdy
    refine ⟨j + 1, by omega, by omega, ?_⟩
    rw [← Nat.ofDigits_digits k x, hdx, Nat.ofDigits_append, Nat.ofDigits_digits]
    simp
  · rintro ⟨j, hj, hy, rfl⟩
    have hy0 : y ≠ 0 := by omega
    have hne : Nat.digits k y ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hy0
    set a := (Nat.digits k y).getLast hne
    have ha : a ≠ 0 := Nat.getLast_digit_ne_zero k hy0
    set D := (Nat.digits k y).dropLast.reverse
    have hup : TopShort.digUp k y = a :: D := by
      simp only [TopShort.digUp, D, a]
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      simp
    have hdx : Nat.digits k (k ^ j * y) = List.replicate j 0 ++ Nat.digits k y :=
      Nat.digits_base_pow_mul (by omega) (by omega)
    have hupx : TopShort.digUp k (k ^ j * y) = a :: D ++ List.replicate j 0 := by
      simp only [TopShort.digUp] at hup ⊢
      rw [hdx, List.reverse_append, hup, List.reverse_replicate]
    let w : List (Option ℕ × Option ℕ) :=
      (some a, some a) :: (D.map (fun d => (some d, some d)) ++ List.replicate j blank0)
    have hw : TopShort.encTop k y (k ^ j * y) = w := by
      have h1 := encTop_fst' k y (k ^ j * y)
      have h2 := encTop_snd k y (k ^ j * y)
      rw [hup, hupx] at h1 h2
      simp only [List.length_cons, List.length_append, List.length_replicate] at h1 h2
      have e1 : max (D.length + 1) (D.length + 1 + j) - (D.length + 1) = j := by omega
      have e2 : max (D.length + 1) (D.length + 1 + j) - (D.length + 1 + j) = 0 := by omega
      rw [e1] at h1
      rw [e2] at h2
      have f1 : (TopShort.encTop k y (k ^ j * y)).map Prod.fst = w.map Prod.fst := by
        rw [h1]; simp [w, blank0, List.map_replicate]
      have f2 : (TopShort.encTop k y (k ^ j * y)).map Prod.snd = w.map Prod.snd := by
        rw [h2]; simp [w, blank0, List.map_replicate]
      rw [← List.zip_unzip (TopShort.encTop k y (k ^ j * y)), ← List.zip_unzip w]
      simp only [List.unzip_fst, List.unzip_snd, f1, f2]
    rw [hw]
    simp only [w, DFA.evalFrom_cons]
    have hs0 : dfaI0.step .s0 (some a, some a) = .s1 := by
      change (if (some a = some a ∧ some a ≠ none ∧ some a ≠ some 0) then StI.s1 else .dead) = .s1
      rw [ite_eq_left ⟨rfl, by simp, by simpa using ha⟩]
    rw [hs0, DFA.evalFrom_of_append, I_diag _ (by
      intro p hp
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hp
      simp)]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.replicate_succ, DFA.evalFrom_cons]
    change dfaI0.evalFrom
      (if blank0.1 = blank0.2 ∧ blank0.1 ≠ none then .s1 else if blank0 = blank0 then .s2 else .dead)
      _ = .s2
    rw [ite_eq_right (by simp [blank0]), ite_eq_left rfl, I_blank]

def StI.toFin : StI → Fin 4
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2
  | .dead => 3

def StI.ofFin (i : Fin 4) : StI :=
  if i = 0 then .s0 else if i = 1 then .s1 else if i = 2 then .s2 else .dead

def eqvI : StI ≃ Fin 4 where
  toFun := StI.toFin
  invFun := StI.ofFin
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The automaton with 4 states (`Fin 4`). -/
def dfaI : DFA (Option ℕ × Option ℕ) (Fin 4) := DFA.reindex eqvI dfaI0

theorem relI_recognizedTop {k : ℕ} (hk : 2 ≤ k) : TopShort.RelRecognizedTop k (relI k) dfaI := by
  intro y x
  rw [dfaI, DFA.accepts_reindex]
  exact relI_recognizedTop0 hk y x

/-! ## (i′): not recognized with least-significant-digit alignment -/

lemma not_dvd_fam {k a : ℕ} (hk : 2 ≤ k) : ¬ k ∣ 1 + k * a := by
  intro h
  rw [add_comm] at h
  have h1 : k ∣ 1 := (Nat.dvd_add_right (Nat.dvd_mul_right k a)).mp h
  have := Nat.le_of_dvd one_pos h1
  omega

theorem relI_notLow {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ) :
    ¬ RelRecognizedBy k (relI k) N := by
  intro hN
  set n := Fintype.card τ
  set m := n + 2
  let yf : Fin (k ^ n) → ℕ := fun i => 1 + k * (k ^ n + i)
  have hdy : ∀ i : Fin (k ^ n), Nat.digits k (yf i) = 1 :: Nat.digits k (k ^ n + i) := by
    intro i
    exact Nat.digits_add k (by omega) 1 _ (by omega) (Or.inl one_ne_zero)
  have hyl : ∀ i, (Nat.digits k (yf i)).length = m := by
    intro i
    rw [hdy i, List.length_cons, len_fam hk i.isLt]
  have hyp : ∀ i, 0 < yf i := fun i => by simp [yf]
  -- splitting the pair words
  have hsplit : ∀ i j : Fin (k ^ n), encPair k (yf j) (k ^ m * yf i) =
      List.zip (Nat.digits k (yf j)) (List.replicate m 0) ++
        List.zip (List.replicate m 0) (Nat.digits k (yf i)) := by
    intro i j
    symm
    apply eq_encPair_of_tracks (i := m) (j := 0)
    · rw [List.map_append, List.map_fst_zip (by simp [hyl j]), List.map_fst_zip (by simp [hyl i])]
    · rw [List.map_append, List.map_snd_zip (by simp [hyl j]), List.map_snd_zip (by simp [hyl i]),
        Nat.digits_base_pow_mul (by omega) (hyp i)]
      simp
    · right; rfl
  have honly : ∀ i j : Fin (k ^ n), relI k (yf j) (k ^ m * yf i) → yf j = yf i := by
    rintro i j ⟨e, he, -, hX⟩
    have hk0 : 0 < k := by omega
    rcases lt_trichotomy e m with hem | rfl | hem
    · exfalso
      have : k ^ m = k ^ e * k ^ (m - e) := by rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc] at hX
      have hX' := Nat.eq_of_mul_eq_mul_left (by positivity) hX
      apply not_dvd_fam (a := k ^ n + j) hk
      change k ∣ yf j
      rw [← hX']
      exact Dvd.dvd.mul_right (dvd_pow_self k (by omega)) _
    · exact (Nat.eq_of_mul_eq_mul_left (by positivity) hX).symm
    · exfalso
      have : k ^ e = k ^ m * k ^ (e - m) := by rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc] at hX
      have hX' := Nat.eq_of_mul_eq_mul_left (by positivity) hX
      apply not_dvd_fam (a := k ^ n + i) hk
      change k ∣ yf i
      rw [hX']
      exact Dvd.dvd.mul_right (dvd_pow_self k (by omega)) _
  let f : Fin (k ^ n) → τ := fun i => N.evalFrom N.start
    (List.zip (Nat.digits k (yf i)) (List.replicate m 0))
  have hcard : Fintype.card τ < Fintype.card (Fin (k ^ n)) := by
    rw [Fintype.card_fin]; exact Nat.lt_pow_self (by omega)
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hacc := (hN (yf i) (k ^ m * yf i)).mpr ⟨m, by omega, hyp i, rfl⟩
  rw [hsplit i i, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hacc
  have hacc' : encPair k (yf j) (k ^ m * yf i) ∈ N.accepts := by
    rw [hsplit i j, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    change N.evalFrom (f j) _ ∈ N.accept
    rw [← hfij]; exact hacc
  have := honly i j ((hN _ _).mp hacc')
  apply hij
  apply Fin.ext
  have h2 : k * (k ^ n + (j : ℕ)) = k * (k ^ n + i) := by simp only [yf] at this; omega
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) h2
  omega

theorem exI {k : ℕ} (hk : 2 ≤ k) :
    (∀ x y z, relI k x y → relI k y z → relI k x z) ∧ WellFounded (relI k) ∧
    (∃ A : DFA (Option ℕ × Option ℕ) (Fin 4), TopShort.RelRecognizedTop k (relI k) A) ∧
    ∀ {τ : Type*} [Fintype τ] (N : DFA (ℕ × ℕ) τ), ¬ RelRecognizedBy k (relI k) N :=
  ⟨relI_trans k, relI_wf hk, ⟨dfaI, relI_recognizedTop hk⟩, fun N => relI_notLow hk N⟩

theorem exI_proof : exI_stmt.{u} := fun hk => exI hk

theorem f9TopNotLow : f9TopNotLow_stmt.{u} := fun hk => ⟨relI _, exI hk⟩

end Collatz.Buchi.R3.F9ex
