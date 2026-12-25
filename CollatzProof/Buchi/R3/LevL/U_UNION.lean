/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_UNION`.
Proves two lemmas (for a transitive well-founded $\prec$, a set contained in the union of finitely many
sets with $\mathrm{ht} < \omega^j$ has $\mathrm{ht} < \omega^j$ / finite sets have finite height), without `sorry`.
Written proof: the lemma of module `U_UNION`.
Mathlib v4.34.1 has no natural sum, so the coefficientwise sum `nsum` of the Cantor normal forms of numbers below $\omega^j$ is used instead. The rank function
is $\Phi(y) := \sum_i \tau_i(y)$ ($\tau_i(y)$ is the supremum of the ranks of the elements of $T_i$ below $y$, summed coefficientwise).
The rank lemmas use only the declarations of the module `U_RANK`. The auxiliary lemmas are in the namespace `UUNION`.

-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UUNION

theorem pow_pos' (j : ℕ) : 0 < (Ordinal.omega0 ^ j : Ordinal.{0}) := by
  rw [← Ordinal.opow_natCast]; exact Ordinal.opow_pos _ Ordinal.omega0_pos

/-- In place of the natural sum: the coefficientwise sum of the Cantor normal forms of two numbers below $\omega^j$. -/
noncomputable def nsum : ℕ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}
  | 0, _, _ => 0
  | j + 1, a, b => Ordinal.omega0 ^ j * (a / Ordinal.omega0 ^ j + b / Ordinal.omega0 ^ j) +
      nsum j (a % Ordinal.omega0 ^ j) (b % Ordinal.omega0 ^ j)

theorem div_nat {a : Ordinal.{0}} {j : ℕ} (ha : a < Ordinal.omega0 ^ (j + 1)) :
    ∃ m : ℕ, a / Ordinal.omega0 ^ j = m := by
  apply Ordinal.lt_omega0.1
  by_contra h
  push Not at h
  have h1 : Ordinal.omega0 ^ j * Ordinal.omega0 ≤ Ordinal.omega0 ^ j * (a / Ordinal.omega0 ^ j) :=
    mul_le_mul_right h _
  have h2 := Ordinal.mul_div_le a (Ordinal.omega0 ^ j)
  rw [pow_succ] at ha
  exact absurd (h1.trans h2) (not_le.2 ha)

theorem nsum_lt : ∀ (j : ℕ) (a b : Ordinal.{0}), a < Ordinal.omega0 ^ j → b < Ordinal.omega0 ^ j →
    nsum j a b < Ordinal.omega0 ^ j
  | 0, a, b, _, _ => by simp [nsum]
  | j + 1, a, b, ha, hb => by
    obtain ⟨m, hm⟩ := div_nat ha
    obtain ⟨n, hn⟩ := div_nat hb
    have hp := pow_pos' j
    have hr := nsum_lt j (a % Ordinal.omega0 ^ j) (b % Ordinal.omega0 ^ j)
      (Ordinal.mod_lt _ hp.ne') (Ordinal.mod_lt _ hp.ne')
    simp only [nsum, hm, hn]
    calc Ordinal.omega0 ^ j * ((m : Ordinal.{0}) + n) + nsum j (a % Ordinal.omega0 ^ j) (b % Ordinal.omega0 ^ j)
        < Ordinal.omega0 ^ j * ((m : Ordinal.{0}) + n) + Ordinal.omega0 ^ j := (add_lt_add_iff_left _).2 hr
      _ = Ordinal.omega0 ^ j * ((m + n + 1 : ℕ) : Ordinal.{0}) := by push_cast; exact (mul_add_one _ _).symm
      _ < Ordinal.omega0 ^ j * Ordinal.omega0 := mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 _) hp
      _ = Ordinal.omega0 ^ (j + 1) := (pow_succ _ _).symm

theorem nsum_strict : ∀ (j : ℕ) (a b A B : Ordinal.{0}), A < Ordinal.omega0 ^ j → B < Ordinal.omega0 ^ j →
    a ≤ A → b ≤ B → (a < A ∨ b < B) → nsum j a b < nsum j A B
  | 0, a, b, A, B, hA, hB, haA, hbB, h => by
    exfalso
    have hA0 : A = 0 := Order.lt_one_iff.1 (by simpa using hA)
    have hB0 : B = 0 := Order.lt_one_iff.1 (by simpa using hB)
    rcases h with h | h
    · rw [hA0] at h; exact not_lt.2 zero_le h
    · rw [hB0] at h; exact not_lt.2 zero_le h
  | j + 1, a, b, A, B, hA, hB, haA, hbB, h => by
    obtain ⟨m, hm⟩ := div_nat (lt_of_le_of_lt haA hA)
    obtain ⟨n, hn⟩ := div_nat (lt_of_le_of_lt hbB hB)
    obtain ⟨M, hM⟩ := div_nat hA
    obtain ⟨N, hN⟩ := div_nat hB
    have hp := pow_pos' j
    have hmM : m ≤ M := by
      have := Ordinal.div_le_left haA (Ordinal.omega0 ^ j); rw [hm, hM] at this; exact_mod_cast this
    have hnN : n ≤ N := by
      have := Ordinal.div_le_left hbB (Ordinal.omega0 ^ j); rw [hn, hN] at this; exact_mod_cast this
    have key : ∀ x X : Ordinal.{0}, x / Ordinal.omega0 ^ j = X / Ordinal.omega0 ^ j →
        (x ≤ X → x % Ordinal.omega0 ^ j ≤ X % Ordinal.omega0 ^ j) ∧
        (x < X → x % Ordinal.omega0 ^ j < X % Ordinal.omega0 ^ j) := by
      intro x X hxX
      have h1 := Ordinal.div_add_mod x (Ordinal.omega0 ^ j)
      have h2 := Ordinal.div_add_mod X (Ordinal.omega0 ^ j)
      rw [hxX] at h1
      constructor
      · intro hle
        have : Ordinal.omega0 ^ j * (X / Ordinal.omega0 ^ j) + x % Ordinal.omega0 ^ j ≤
            Ordinal.omega0 ^ j * (X / Ordinal.omega0 ^ j) + X % Ordinal.omega0 ^ j := by rw [h1, h2]; exact hle
        exact (add_le_add_iff_left _).1 this
      · intro hlt
        have : Ordinal.omega0 ^ j * (X / Ordinal.omega0 ^ j) + x % Ordinal.omega0 ^ j <
            Ordinal.omega0 ^ j * (X / Ordinal.omega0 ^ j) + X % Ordinal.omega0 ^ j := by rw [h1, h2]; exact hlt
        exact (add_lt_add_iff_left _).1 this
    simp only [nsum, hm, hn, hM, hN]
    rcases lt_or_eq_of_le (show m + n ≤ M + N by omega) with hlt | heq
    · calc Ordinal.omega0 ^ j * ((m : Ordinal.{0}) + n) + nsum j (a % Ordinal.omega0 ^ j) (b % Ordinal.omega0 ^ j)
          < Ordinal.omega0 ^ j * ((m : Ordinal.{0}) + n) + Ordinal.omega0 ^ j :=
            (add_lt_add_iff_left _).2 (nsum_lt j _ _ (Ordinal.mod_lt _ hp.ne') (Ordinal.mod_lt _ hp.ne'))
        _ = Ordinal.omega0 ^ j * ((m + n + 1 : ℕ) : Ordinal.{0}) := by push_cast; exact (mul_add_one _ _).symm
        _ ≤ Ordinal.omega0 ^ j * ((M + N : ℕ) : Ordinal.{0}) := mul_le_mul_right (by exact_mod_cast hlt) _
        _ = Ordinal.omega0 ^ j * ((M : Ordinal.{0}) + N) := by push_cast; rfl
        _ ≤ Ordinal.omega0 ^ j * ((M : Ordinal.{0}) + N) + nsum j (A % Ordinal.omega0 ^ j) (B % Ordinal.omega0 ^ j) :=
            le_self_add
    · have e1 : m = M := by omega
      have e2 : n = N := by omega
      subst e1 e2
      apply (add_lt_add_iff_left _).2
      have ha' := key a A (by rw [hm, hM])
      have hb' := key b B (by rw [hn, hN])
      apply nsum_strict j _ _ _ _ (Ordinal.mod_lt _ hp.ne') (Ordinal.mod_lt _ hp.ne') (ha'.1 haA) (hb'.1 hbB)
      rcases h with h | h
      · exact Or.inl (ha'.2 h)
      · exact Or.inr (hb'.2 h)

theorem nsum_mono (j : ℕ) (a b A B : Ordinal.{0}) (hA : A < Ordinal.omega0 ^ j) (hB : B < Ordinal.omega0 ^ j)
    (haA : a ≤ A) (hbB : b ≤ B) : nsum j a b ≤ nsum j A B := by
  rcases lt_or_eq_of_le haA with h1 | h1
  · exact (nsum_strict j a b A B hA hB haA hbB (Or.inl h1)).le
  · rcases lt_or_eq_of_le hbB with h2 | h2
    · exact (nsum_strict j a b A B hA hB haA hbB (Or.inr h2)).le
    · rw [h1, h2]

noncomputable def nsumL (j : ℕ) : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | x :: l => nsum j x (nsumL j l)

theorem nsumL_lt (j : ℕ) : ∀ l : List Ordinal.{0}, (∀ x ∈ l, x < Ordinal.omega0 ^ j) →
    nsumL j l < Ordinal.omega0 ^ j
  | [], _ => by simp only [nsumL]; exact pow_pos' j
  | x :: l, h => nsum_lt j _ _ (h x (by simp)) (nsumL_lt j l (fun y hy => h y (by simp [hy])))

theorem nsumL_map {ι : Type} (j : ℕ) (v w : ι → Ordinal.{0}) (hw : ∀ i, w i < Ordinal.omega0 ^ j)
    (hvw : ∀ i, v i ≤ w i) : ∀ l : List ι, nsumL j (l.map v) ≤ nsumL j (l.map w) ∧
      ((∃ i ∈ l, v i < w i) → nsumL j (l.map v) < nsumL j (l.map w))
  | [] => ⟨le_rfl, fun ⟨_, h, _⟩ => by simp at h⟩
  | i :: l => by
    obtain ⟨ih1, ih2⟩ := nsumL_map j v w hw hvw l
    have hWl : nsumL j (l.map w) < Ordinal.omega0 ^ j := nsumL_lt j _ (by
      intro x hx; obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; exact hw k)
    simp only [List.map_cons, nsumL]
    refine ⟨nsum_mono j _ _ _ _ (hw i) hWl (hvw i) ih1, ?_⟩
    rintro ⟨k, hk, hlt⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact nsum_strict j _ _ _ _ (hw k) hWl (hvw k) ih1 (Or.inl hlt)
    · exact nsum_strict j _ _ _ _ (hw i) hWl (hvw i) ih1 (Or.inr (ih2 ⟨k, hk, hlt⟩))

end UUNION

open UUNION

theorem htOn_union_lt {Y : Type} (R : Y → Y → Prop) (hwf : WellFounded R) (htr : ∀ a b c, R a b → R b c → R a c)
    (ι : Type) [Finite ι] (T : ι → Set Y) (S : Set Y) (hS : S ⊆ ⋃ i, T i) (j : ℕ) (hj : 1 ≤ j)
    (h : ∀ i, htOn R hwf (T i) < Ordinal.omega0 ^ (j : Ordinal.{0})) :
    htOn R hwf S < Ordinal.omega0 ^ (j : Ordinal.{0}) := by
  classical
  let _ := Fintype.ofFinite ι
  let H : ι → Ordinal.{0} := fun i => htOn R hwf (T i)
  have hH : ∀ i, H i < Ordinal.omega0 ^ j := by
    intro i; have := h i; rwa [Ordinal.opow_natCast] at this
  let τ : ι → S → Ordinal.{0} := fun i y =>
    ⨆ t : {t : T i // t.1 = y.1 ∨ R t.1 y.1}, Order.succ (rkOn R hwf (T i) t.1)
  have hτH : ∀ i y, τ i y ≤ H i := fun i y => Ordinal.iSup_le fun t =>
    Order.succ_le_of_lt (rk_lt_ht (restr R (T i)) (InvImage.wf Subtype.val hwf) t.1)
  have hmono : ∀ a b : S, restr R S a b → ∀ i, τ i a ≤ τ i b := by
    intro a b hab i
    apply Ordinal.iSup_le
    intro t
    have hb : t.1.1 = b.1 ∨ R t.1.1 b.1 := by
      rcases t.2 with h | h
      · right; rw [h]; exact hab
      · right; exact htr _ _ _ h hab
    exact Ordinal.le_iSup (fun t : {t : T i // t.1 = b.1 ∨ R t.1 b.1} => Order.succ (rkOn R hwf (T i) t.1))
      ⟨t.1, hb⟩
  have hstrict : ∀ a b : S, restr R S a b → ∃ l, τ l a < τ l b := by
    intro a b hab
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (hS b.2)
    refine ⟨l, ?_⟩
    have h1 : τ l a ≤ rkOn R hwf (T l) ⟨b.1, hl⟩ := by
      apply Ordinal.iSup_le
      intro t
      apply Order.succ_le_of_lt
      have hrel : R t.1.1 b.1 := by
        rcases t.2 with h | h
        · rw [h]; exact hab
        · exact htr _ _ _ h hab
      exact rk_lt_of_rel (restr R (T l)) (InvImage.wf Subtype.val hwf)
        (show restr R (T l) t.1 ⟨b.1, hl⟩ from hrel)
    have h2 : Order.succ (rkOn R hwf (T l) ⟨b.1, hl⟩) ≤ τ l b :=
      Ordinal.le_iSup (fun t : {t : T l // t.1 = b.1 ∨ R t.1 b.1} => Order.succ (rkOn R hwf (T l) t.1))
        ⟨⟨b.1, hl⟩, Or.inl rfl⟩
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (Order.lt_succ _) h2)
  let L : List ι := (Finset.univ : Finset ι).toList
  have hL : ∀ i, i ∈ L := fun i => Finset.mem_toList.2 (Finset.mem_univ i)
  let ρ : S → Ordinal.{0} := fun y => nsumL j (L.map fun i => τ i y)
  have hρ : ∀ a b, restr R S a b → ρ a < ρ b := by
    intro a b hab
    obtain ⟨l, hl⟩ := hstrict a b hab
    exact (nsumL_map j (fun i => τ i a) (fun i => τ i b) (fun i => lt_of_le_of_lt (hτH i b) (hH i))
      (hmono a b hab) L).2 ⟨l, hL l, hl⟩
  have hρH : ∀ y, ρ y ≤ nsumL j (L.map H) := fun y =>
    (nsumL_map j (fun i => τ i y) H hH (fun i => hτH i y) L).1
  have hHlt : nsumL j (L.map H) < Ordinal.omega0 ^ j := nsumL_lt j _ (by
    intro x hx; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hH i)
  have hrk : ∀ y : S, rkOn R hwf S y ≤ nsumL j (L.map H) := fun y =>
    (rk_le_of_strictMono (restr R S) (InvImage.wf Subtype.val hwf) ρ hρ y).trans (hρH y)
  have hht : htOn R hwf S ≤ Order.succ (nsumL j (L.map H)) :=
    ht_le_of_rk_lt (restr R S) (InvImage.wf Subtype.val hwf) _ (fun y => Order.lt_succ_of_le (hrk y))
  rw [Ordinal.opow_natCast]
  refine lt_of_le_of_lt hht ?_
  have hlim : Order.IsSuccLimit (Ordinal.omega0 ^ j : Ordinal.{0}) := by
    rw [← Ordinal.opow_natCast]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (by exact_mod_cast (show j ≠ 0 by omega))
  exact hlim.succ_lt hHlt

theorem htOn_finite_lt {Y : Type} (R : Y → Y → Prop) (hwf : WellFounded R) (S : Set Y) (hS : S.Finite) :
    htOn R hwf S < Ordinal.omega0 := by
  classical
  have : Finite S := hS.to_subtype
  have hwfS : WellFounded (restr R S) := InvImage.wf Subtype.val hwf
  have htg : WellFounded (Relation.TransGen (restr R S)) := hwfS.transGen
  let ρ : S → Ordinal.{0} := fun y => (({z : S | Relation.TransGen (restr R S) z y}.ncard : ℕ) : Ordinal.{0})
  have hρ : ∀ a b, restr R S a b → ρ a < ρ b := by
    intro a b hab
    have hsub : {z : S | Relation.TransGen (restr R S) z a} ⊂ {z : S | Relation.TransGen (restr R S) z b} := by
      refine ⟨fun z hz => Relation.TransGen.tail hz hab, fun hsup => ?_⟩
      have : Relation.TransGen (restr R S) a a := hsup (Relation.TransGen.single hab)
      exact htg.irrefl.irrefl a this
    have := Set.ncard_lt_ncard hsub (Set.toFinite _)
    exact Nat.cast_lt.2 this
  have hb : ∀ y, rkOn R hwf S y < Order.succ (Nat.card S : Ordinal.{0}) := fun y => by
    have h1 := rk_le_of_strictMono (restr R S) hwfS ρ hρ y
    have h2 : ρ y ≤ (Nat.card S : Ordinal.{0}) := Nat.cast_le.2 (Set.ncard_le_card _)
    exact Order.lt_succ_of_le (h1.trans h2)
  calc htOn R hwf S ≤ Order.succ (Nat.card S : Ordinal.{0}) := ht_le_of_rk_lt (restr R S) hwfS _ hb
    _ < Ordinal.omega0 := Ordinal.isSuccLimit_omega0.succ_lt (Ordinal.natCast_lt_omega0 _)

end Collatz.Buchi.R3.LevL
