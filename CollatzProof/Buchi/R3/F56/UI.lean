import CollatzProof.Buchi.R3.F56.Statements

/-!
# `thm0_stmt`: the bound on the first hitting time, recognition of the union relation, and the assembly

Proves the bound on the first hitting time, the recognition of the union relation, and `thm0_stmt`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F56

open Collatz.Buchi

/-- `T x mod 2^(c-1)` is determined by `x mod 2^c` (`c ≥ 1`). -/
private lemma f56i_T_mod {c : ℕ} (hc : 1 ≤ c) (x : ℕ) :
    T (x % 2 ^ c) % 2 ^ (c - 1) = T x % 2 ^ (c - 1) := by
  have h2P : 2 ^ c = 2 * 2 ^ (c - 1) := by
    rw [← pow_succ', show c - 1 + 1 = c by omega]
  rw [h2P]
  generalize 2 ^ (c - 1) = P
  have hx : x = 2 * P * (x / (2 * P)) + x % (2 * P) := (Nat.div_add_mod x (2 * P)).symm
  rw [mul_assoc] at hx
  generalize x % (2 * P) = r at hx ⊢
  generalize x / (2 * P) = q at hx
  subst hx
  have hpar : (2 * (P * q) + r) % 2 = r % 2 := by omega
  unfold T
  rw [hpar]
  split_ifs with h
  · have e : (2 * (P * q) + r) / 2 = r / 2 + P * q := by omega
    rw [e, Nat.add_mul_mod_self_left]
  · have e3 : P * (3 * q) = 3 * (P * q) := by ring
    have e : (3 * (2 * (P * q) + r) + 1) / 2 = (3 * r + 1) / 2 + P * (3 * q) := by
      rw [e3]; omega
    rw [e, Nat.add_mul_mod_self_left]

/-- The second and third components of the state of `dDFA` after reading a pair word are `y mod 2^c` and `x mod 2^c`. -/
private lemma f56i_dDFA_eval (k c : ℕ) (D : Set ℕ) (y x : ℕ) :
    ((AutoWFAccAux.dDFA k c D).eval (encPair k y x)).2.1.val = y % 2 ^ c ∧
      ((AutoWFAccAux.dDFA k c D).eval (encPair k y x)).2.2.val = x % 2 ^ c := by
  unfold DFA.eval
  rw [show (AutoWFAccAux.dDFA k c D).start = AutoWFAccAux.mk3 c 1 0 0 from rfl,
    AutoWFAccAux.dDFA_evalFrom, map_fst_encPair, map_snd_encPair,
    Nat.ofDigits_append_replicate_zero, Nat.ofDigits_append_replicate_zero,
    Nat.ofDigits_digits, Nat.ofDigits_digits]
  refine ⟨?_, ?_⟩
  · show (0 + 1 * y) % 2 ^ c = y % 2 ^ c
    rw [zero_add, one_mul]
  · show (0 + 1 * x) % 2 ^ c = x % 2 ^ c
    rw [zero_add, one_mul]

/-- **Bound on the first hitting time** (type T0): since there is no cycle, an outer segment ends within `2^c` steps (the Terras bijection is not needed:
the sequence of outer points is a walk in the outer graph, and a repeated vertex makes a cycle). -/
theorem hit_bound {D : Set ℕ} {c : ℕ} (hc : 1 ≤ c) (hper : ClassUnion D c) (h0 : TypeT0 D c) :
    ∀ x, ∃ j, j ≤ 2 ^ c ∧ T^[j] x ∈ D := by
  intro x
  by_contra hne
  push Not at hne
  have hpos : 0 < 2 ^ c := by positivity
  have hdvd : 2 ^ (c - 1) ∣ 2 ^ c := pow_dvd_pow 2 (Nat.sub_le c 1)
  -- If the classes agree at two times `i < j ≤ 2^c`, the outer graph has a cycle.
  have key : ∀ i j : ℕ, i < j → j ≤ 2 ^ c → T^[i] x % 2 ^ c = T^[j] x % 2 ^ c → False := by
    intro i j hij hj heq
    apply h0 (j - i) (fun t => T^[i + t] x % 2 ^ c)
    refine ⟨by omega, ?_, ?_⟩
    · show T^[i + (j - i)] x % 2 ^ c = T^[i + 0] x % 2 ^ c
      rw [show i + (j - i) = j by omega, Nat.add_zero]
      exact heq.symm
    · intro t ht
      refine ⟨Nat.mod_lt _ hpos, Nat.mod_lt _ hpos, ?_, ?_, ?_⟩
      · show T^[i + t] x % 2 ^ c ∉ D
        rw [← hper]; exact hne _ (by omega)
      · show T^[i + (t + 1)] x % 2 ^ c ∉ D
        rw [← hper]; exact hne _ (by omega)
      · show T (T^[i + t] x % 2 ^ c) % 2 ^ (c - 1) = T^[i + (t + 1)] x % 2 ^ c % 2 ^ (c - 1)
        rw [f56i_T_mod hc, Nat.mod_mod_of_dvd _ hdvd, show i + (t + 1) = (i + t) + 1 by omega,
          Function.iterate_succ_apply']
  let f : Fin (2 ^ c + 1) → Fin (2 ^ c) := fun i => ⟨T^[i.val] x % 2 ^ c, Nat.mod_lt _ hpos⟩
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hval : T^[a.val] x % 2 ^ c = T^[b.val] x % 2 ^ c := congrArg Fin.val hfab
  rcases Fin.lt_or_lt_of_ne hab with h | h
  · exact key a.val b.val h (Nat.lt_succ_iff.mp b.isLt) hval
  · exact key b.val a.val h (Nat.lt_succ_iff.mp a.isLt) hval.symm

/-- **Recognition of the union relation** (least-significant-digit alignment): `≺_D ∪ (D × D^c)` is recognized by the machine `N × dDFA`
(the same product as in `restrict_recognized`, with only the set of accepting states changed). -/
theorem union_recognized {τ : Type*} {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) {D : Set ℕ} {c : ℕ} (hper : ClassUnion D c) :
    ∃ N' : DFA (ℕ × ℕ) (τ × Fin (2 ^ c) × Fin (2 ^ c) × Fin (2 ^ c)),
      RelRecognizedBy k (fun y x => (R y x ∧ y ∈ D ∧ x ∈ D) ∨ (y ∈ D ∧ x ∉ D)) N' := by
  set M := AutoWFAccAux.interH N (AutoWFAccAux.dDFA k c D) with hM
  refine ⟨⟨M.step, M.start, {s | (s.1 ∈ N.accept ∧ s.2.2.1.val ∈ D ∧ s.2.2.2.val ∈ D) ∨
    (s.2.2.1.val ∈ D ∧ s.2.2.2.val ∉ D)}⟩, ?_⟩
  intro y x
  rw [DFA.mem_accepts]
  have hev : DFA.eval (⟨M.step, M.start, {s | (s.1 ∈ N.accept ∧ s.2.2.1.val ∈ D ∧ s.2.2.2.val ∈ D) ∨
      (s.2.2.1.val ∈ D ∧ s.2.2.2.val ∉ D)}⟩ : DFA (ℕ × ℕ) _) (encPair k y x) =
      (N.eval (encPair k y x), (AutoWFAccAux.dDFA k c D).eval (encPair k y x)) := by
    unfold DFA.eval
    exact AutoWFAccAux.interH_evalFrom N (AutoWFAccAux.dDFA k c D) _ _ _
  rw [hev]
  obtain ⟨hy, hx⟩ := f56i_dDFA_eval k c D y x
  show (N.eval (encPair k y x) ∈ N.accept ∧ _ ∈ D ∧ _ ∈ D) ∨ (_ ∈ D ∧ _ ∉ D) ↔ _
  rw [hy, hx, ← hper y, ← hper x, ← DFA.mem_accepts, hN y x]

/-- Assembles `thm0_stmt` (every base `k ≥ 2`) from `autoWF_window` (`B = 2`, `r = 2^c + 1`). The conclusion is ¬(H$_D$).
For `x ∈ D` the least return time is not needed; it suffices to take one `D`-time within `2^c + 1` steps. -/
theorem thm0_assembly {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded R)
    {D : Set ℕ} {c : ℕ} (hc : 1 ≤ c) (hper : ClassUnion D c) (h0 : TypeT0 D c) :
    ¬ HD D R := by
  intro hH
  obtain ⟨N', hN'⟩ := union_recognized hN hper
  set R'' : ℕ → ℕ → Prop := fun y x => (R y x ∧ y ∈ D ∧ x ∈ D) ∨ (y ∈ D ∧ x ∉ D) with hR''
  have htrans'' : ∀ x y z, R'' x y → R'' y z → R'' x z := by
    rintro x y z (⟨h1, hx, hy⟩ | ⟨hx, hy⟩) (⟨h2, hy2, hz⟩ | ⟨hy', hz⟩)
    · exact Or.inl ⟨htrans x y z h1 h2, hx, hz⟩
    · exact Or.inr ⟨hx, hz⟩
    · exact absurd hy2 hy
    · exact absurd hy' hy
  have hwf'' : WellFounded R'' := by
    have hacc : ∀ x, x ∈ D → Acc R'' x := by
      intro x
      induction (hwf.apply x) with
      | intro x _ ih =>
        intro hx
        refine ⟨_, fun y hy => ?_⟩
        rcases hy with ⟨h, hyD, -⟩ | ⟨-, hxn⟩
        · exact ih y h hyD
        · exact absurd hx hxn
    refine ⟨fun x => ?_⟩
    by_cases hx : x ∈ D
    · exact hacc x hx
    · exact ⟨_, fun y hy => by
        rcases hy with ⟨-, hyD, -⟩ | ⟨hyD, -⟩ <;> exact hacc y hyD⟩
  obtain ⟨x, hx, hnd⟩ := AutoWFWindow.autoWF_window hk hN' htrans'' hwf'' 2 (2 ^ c + 1)
    (Nat.le_add_left 1 _)
  by_cases hxD : x ∈ D
  · obtain ⟨j', hj', hj'D⟩ := hit_bound hc hper h0 (T x)
    have hjD : T^[j' + 1] x ∈ D := by rw [Function.iterate_succ_apply]; exact hj'D
    have h2 : 2 < T^[j' + 1] x := hx (j' + 1) (by omega)
    exact hnd (j' + 1) (by omega) (by omega)
      (Or.inl ⟨hH x (j' + 1) hxD (by omega) hjD h2, hjD, hxD⟩)
  · obtain ⟨j, hj, hjD⟩ := hit_bound hc hper h0 x
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · exact absurd hjD hxD
      · exact h
    exact hnd j hj1 (by omega) (Or.inr ⟨hjD, hxD⟩)

end Collatz.Buchi.R3.F56
