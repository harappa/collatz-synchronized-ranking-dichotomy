/-
Module `U_U1a` of H5 (composition of the types $\mu$, and `guard` (the guard lemma)). Proves the lemmas of this module
without `sorry`. Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H5.U1a`.
Written proof: composition of the types $\mu$, short representatives, and Lemma G.

Outline of the proof:
* `typ_append`: cut the pair word by length (`List.zip_append`, `DFA.evalFrom_of_append`).
* Short representatives (`U1a.short_rep`): if the word is longer than `Nat.card (Set (τ × τ))`, two types of prefixes agree, and
  cutting out the part between them does not change the type (pigeonhole). Induction on the length.
* `guard`: take `w` with the least number of elements of $I(w) := \{\mu(wb)\}$. From $I(wv) \subseteq I(w)$ and minimality, equality holds,
  hence there is `b` with $\mu(wvb) = \mu(w)$. $u := w1$, $\zeta := b'1$ (`b'` is a short representative given by `U1a.short_rep`).
-/
import CollatzProof.Buchi.R3.H5.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.H5

open Collatz.Buchi Collatz.Buchi.TopShort

section Auto

variable {τ : Type*}

/-- $\mu(ww') = \mu(w)\circ\mu(w')$ ($w$ first). -/
lemma typ_append (N : DFA (ℕ × ℕ) τ) (k : ℕ) (w w' : List ℕ) :
    typ N k (w ++ w') = {p | ∃ s, (p.1, s) ∈ typ N k w ∧ (s, p.2) ∈ typ N k w'} := by
  ext ⟨p1, p2⟩
  simp only [typ, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, hlen, hdig, hev⟩
    refine ⟨N.evalFrom p1 (List.zip (α.take w.length) w), ⟨α.take w.length, ?_, ?_, rfl⟩,
      ⟨α.drop w.length, ?_, ?_, ?_⟩⟩
    · simp [List.length_take, hlen]
    · exact fun d hd => hdig d (List.mem_of_mem_take hd)
    · simp [List.length_drop, hlen]
    · exact fun d hd => hdig d (List.mem_of_mem_drop hd)
    · rw [← DFA.evalFrom_of_append, ← List.zip_append (by simp [List.length_take, hlen]),
        List.take_append_drop]
      exact hev
  · rintro ⟨s, ⟨α1, h1, hd1, he1⟩, ⟨α2, h2, hd2, he2⟩⟩
    refine ⟨α1 ++ α2, by simp [h1, h2], Dig.append hd1 hd2, ?_⟩
    rw [List.zip_append h1, DFA.evalFrom_of_append, he1, he2]

end Auto

namespace U1a

variable {τ : Type*}

/-- Composition of types (`A` first). -/
def comp (A B : Set (τ × τ)) : Set (τ × τ) := {p | ∃ s, (p.1, s) ∈ A ∧ (s, p.2) ∈ B}

lemma typ_append' (N : DFA (ℕ × ℕ) τ) (k : ℕ) (w w' : List ℕ) :
    typ N k (w ++ w') = comp (typ N k w) (typ N k w') := typ_append N k w w'

/-- Congruence from the right. -/
lemma typ_congr_left (N : DFA (ℕ × ℕ) τ) (k : ℕ) {a a' : List ℕ} (h : typ N k a = typ N k a')
    (c : List ℕ) : typ N k (a ++ c) = typ N k (a' ++ c) := by
  rw [typ_append', typ_append', h]

/-- Congruence from the left. -/
lemma typ_congr_right (N : DFA (ℕ × ℕ) τ) (k : ℕ) {a a' : List ℕ} (h : typ N k a = typ N k a')
    (c : List ℕ) : typ N k (c ++ a) = typ N k (c ++ a') := by
  rw [typ_append', typ_append', h]

/-- Short representatives: every type has a representative of length `≤ Nat.card (Set (τ × τ))` (still a digit word). -/
lemma short_rep [Finite τ] (N : DFA (ℕ × ℕ) τ) (k : ℕ) :
    ∀ b : List ℕ, Dig k b → ∃ b' : List ℕ, Dig k b' ∧ b'.length ≤ Nat.card (Set (τ × τ)) ∧
      typ N k b' = typ N k b := by
  suffices H : ∀ n, ∀ b : List ℕ, b.length = n → Dig k b → ∃ b' : List ℕ, Dig k b' ∧
      b'.length ≤ Nat.card (Set (τ × τ)) ∧ typ N k b' = typ N k b from
    fun b hb => H b.length b rfl hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b hlen hb
  by_cases hsmall : n ≤ Nat.card (Set (τ × τ))
  · exact ⟨b, hb, hlen ▸ hsmall, rfl⟩
  push Not at hsmall
  -- Pigeonhole on the types of prefixes.
  have hcard : Nat.card (Set (τ × τ)) < Nat.card (Fin (n + 1)) := by
    rw [Nat.card_fin]; omega
  have hninj : ¬ Function.Injective (fun i : Fin (n + 1) => typ N k (b.take i)) :=
    fun hinj => absurd (Nat.card_le_card_of_injective _ hinj) (not_le.mpr hcard)
  obtain ⟨i, j, heq, hij⟩ : ∃ i j : Fin (n + 1), typ N k (b.take i) = typ N k (b.take j) ∧ i ≠ j := by
    by_contra hcon
    push Not at hcon
    exact hninj fun i j h => hcon i j h
  -- Order them as `i < j`.
  have key : ∀ i j : Fin (n + 1), i < j → typ N k (b.take i) = typ N k (b.take j) →
      ∃ b' : List ℕ, Dig k b' ∧ b'.length ≤ Nat.card (Set (τ × τ)) ∧ typ N k b' = typ N k b := by
    intro i j hlt he
    have hj : (j : ℕ) ≤ b.length := by omega
    have hilt : (i : ℕ) < j := hlt
    set c := b.take i ++ b.drop j with hc
    have hclen : c.length < n := by
      simp only [hc, List.length_append, List.length_take, List.length_drop]
      omega
    have hcdig : Dig k c := Dig.append (fun d hd => hb d (List.mem_of_mem_take hd))
      (fun d hd => hb d (List.mem_of_mem_drop hd))
    have htc : typ N k c = typ N k b := by
      rw [hc, typ_congr_left N k he, List.take_append_drop]
    obtain ⟨b', hb', hb'len, hb'typ⟩ := ih c.length (hlen ▸ hclen) c rfl hcdig
    exact ⟨b', hb', hb'len, hb'typ.trans htc⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h heq
  · exact key j i h heq.symm

lemma dig_one {k : ℕ} (hk : 2 ≤ k) : Dig k [1] := by
  intro d hd; simp at hd; omega

lemma canon_append_one (w : List ℕ) : Canon (w ++ [1]) := by
  intro d hd
  rw [List.getLast?_concat] at hd
  cases hd; decide

/-- $I(w) := \{\mu(wb) : b \text{ a digit word}\}$. -/
def Iset (N : DFA (ℕ × ℕ) τ) (k : ℕ) (w : List ℕ) : Set (Set (τ × τ)) :=
  {A | ∃ b : List ℕ, Dig k b ∧ typ N k (w ++ b) = A}

lemma Iset_mono (N : DFA (ℕ × ℕ) τ) (k : ℕ) (w v : List ℕ) (hv : Dig k v) :
    Iset N k (w ++ v) ⊆ Iset N k w := by
  rintro A ⟨b, hb, rfl⟩
  exact ⟨v ++ b, Dig.append hv hb, by rw [List.append_assoc]⟩

/-- Core of `guard`: there is a digit word `w` with the least $\lvert I(w)\rvert$, and for every digit word `v`
there is a digit word `b` with $\mu(wvb) = \mu(w)$. -/
lemma exists_absorbing [Finite τ] (N : DFA (ℕ × ℕ) τ) (k : ℕ) :
    ∃ w : List ℕ, Dig k w ∧ ∀ v, Dig k v → ∃ b, Dig k b ∧ typ N k (w ++ v ++ b) = typ N k w := by
  classical
  have hex : ∃ n, ∃ w : List ℕ, Dig k w ∧ (Iset N k w).ncard = n := ⟨_, [], Dig.nil k, rfl⟩
  obtain ⟨w, hw, hwn⟩ := Nat.find_spec hex
  refine ⟨w, hw, fun v hv => ?_⟩
  have hsub := Iset_mono N k w v hv
  have hle : (Iset N k w).ncard ≤ (Iset N k (w ++ v)).ncard := by
    rw [hwn]
    exact Nat.find_min' hex ⟨w ++ v, Dig.append hw hv, rfl⟩
  have heq : Iset N k (w ++ v) = Iset N k w :=
    Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)
  have hmem : typ N k w ∈ Iset N k (w ++ v) := by
    rw [heq]; exact ⟨[], Dig.nil k, by rw [List.append_nil]⟩
  obtain ⟨b, hb, hbt⟩ := hmem
  exact ⟨b, hb, hbt⟩

end U1a

section Auto

variable {τ : Type*}

open U1a in
/-- **`guard`** (the guard lemma). $C_u$ is $\lvert\mathcal M\rvert$ in the written proof (only existence is stated). -/
lemma guard [Fintype τ] (N : DFA (ℕ × ℕ) τ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ u : List ℕ, u ≠ [] ∧ Dig k u ∧ Canon u ∧ ∃ Cu : ℕ, ∀ v, Dig k v →
      ∃ ζ : List ℕ, ζ ≠ [] ∧ Dig k ζ ∧ Canon ζ ∧ ζ.length ≤ Cu ∧
        typ N k (u ++ v ++ ζ) = typ N k u := by
  obtain ⟨w, hw, hab⟩ := exists_absorbing N k
  refine ⟨w ++ [1], by simp, Dig.append hw (dig_one hk), canon_append_one w,
    Nat.card (Set (τ × τ)) + 1, fun v hv => ?_⟩
  obtain ⟨b, hb, hbt⟩ := hab ([1] ++ v) (Dig.append (dig_one hk) hv)
  obtain ⟨b', hb', hb'len, hb'typ⟩ := short_rep N k b hb
  refine ⟨b' ++ [1], by simp, Dig.append hb' (dig_one hk), canon_append_one b', by simpa using hb'len,
    ?_⟩
  -- $\mu(w1vb'1) = \mu(w1vb)\circ\mu(1) = \mu(w)\circ\mu(1) = \mu(w1)$.
  calc typ N k (w ++ [1] ++ v ++ (b' ++ [1]))
      = typ N k ((w ++ ([1] ++ v)) ++ b' ++ [1]) := by simp only [List.append_assoc]
    _ = typ N k ((w ++ ([1] ++ v)) ++ b ++ [1]) := by
        rw [List.append_assoc _ b', List.append_assoc _ b]
        rw [typ_congr_right N k (typ_congr_left N k hb'typ [1]) _]
    _ = typ N k (w ++ [1]) := typ_congr_left N k hbt [1]

end Auto

end Collatz.Buchi.R3.H5
