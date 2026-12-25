import CollatzProof.Buchi.R3.F7.U2
import CollatzProof.Buchi.R3.F7.U1

/-!
# Module `F7.U3` of `R3/F7`

Proofs of the lemmas of module `F7.U3`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F7

open Collatz.SyncDicho Collatz.Buchi

variable {M : ℕ}

namespace NDMap

variable (G : NDMap M)

/-! ## `F7.U3` (b) ⇒ (c), `F7.U4` neutral cycles -/

/-- `D(w)` of the labels of a walk is at least 1 ((F2)). -/
private lemma u013_one_le_lprodD {L : ℕ} {p : ℕ → Fin M} {q : ℕ → Branch} (hw : G.Walk L p q) :
    1 ≤ lprodD L q := by
  unfold lprodD
  exact Finset.one_le_prod (fun i hi => (G.F2 _ _ (hw i (Finset.mem_range.mp hi)).1).1)

/-- [`F7.U3`] Under `CopF1`, (b) ⇒ (c). -/
lemma condB_to_condC (hcop : G.CopF1) : G.CondB → G.CondC := by
  rintro ⟨C, hC⟩ L p q hcw
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  set A := lprodA L q with hA
  set D := lprodD L q with hD
  have hD1 : 1 ≤ D := G.u013_one_le_lprodD hcw.2.2
  obtain ⟨K, hK⟩ := FMap.exists_pow_gt hD1 hlt (3 * C)
  set p' : ℕ → Fin M := fun i => p (i % L) with hp'
  set q' : ℕ → Branch := fun i => q (i % L) with hq'
  have hwq : G.Walk (K * L) p' q' := G.walk_rep hcw K
  obtain ⟨r, -, hr⟩ := G.cyl hcop (K * L) p' q' hwq
  obtain ⟨hAq, hDq, -⟩ := lprod_rep L q K
  have hMpos : 0 < M := by have := G.two_le; omega
  set Q : ℕ := M * D ^ K with hQ
  have hQpos : 1 ≤ Q := by
    have : 1 ≤ D ^ K := Nat.one_le_pow _ _ hD1
    nlinarith
  rw [hDq] at hr
  set x : ℕ := (r % (Q : ℤ)).toNat + Q with hx
  have hrem0 : 0 ≤ r % (Q : ℤ) := Int.emod_nonneg _ (by omega)
  have hremlt : r % (Q : ℤ) < Q := Int.emod_lt_of_pos _ (by omega)
  have hxcast : (x : ℤ) = r % (Q : ℤ) + Q := by
    rw [hx]; push_cast; rw [Int.toNat_of_nonneg hrem0]
  have hxmod : (x : ℤ) ≡ r [ZMOD (Q : ℤ)] := by
    rw [hxcast]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨r / Q - 1, ?_⟩
    have := Int.emod_add_mul_ediv r (Q : ℤ)
    linarith
  have hx'mod : ((x + Q : ℕ) : ℤ) ≡ r [ZMOD (Q : ℤ)] := by
    refine Int.ModEq.trans ?_ hxmod
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by push_cast; ring⟩
  have hx1 : 1 ≤ x := by omega
  have hxlt : x < 2 * Q := by
    have : (r % (Q : ℤ)).toNat < Q := by omega
    omega
  have hf := hr x hx1 hxmod
  have hf' := hr (x + Q) (by omega) hx'mod
  have hdiff := G.follow_diff hwq hx1 (by omega) hf hf' (K * L) le_rfl
  rw [hAq, hDq] at hdiff
  have hdiff' : ((lorb q' (x + Q) (K * L) : ℕ) : ℤ) - (lorb q' x (K * L) : ℤ) =
      (A ^ K : ℤ) * M := by
    have hDK : ((D ^ K : ℕ) : ℤ) ≠ 0 := by
      have : 1 ≤ D ^ K := Nat.one_le_pow _ _ hD1
      exact_mod_cast (show D ^ K ≠ 0 by omega)
    apply Int.eq_of_mul_eq_mul_left hDK
    rw [hdiff, hQ]; push_cast; ring
  have hge : A ^ K * M ≤ lorb q' (x + Q) (K * L) := by
    have : ((A ^ K * M : ℕ) : ℤ) ≤ ((lorb q' (x + Q) (K * L) : ℕ) : ℤ) := by
      push_cast; have := Int.natCast_nonneg (lorb q' x (K * L)); linarith
    exact_mod_cast this
  have hB := hC (x + Q) (K * L) (lorb q' (x + Q)) (by omega)
    (G.follow_path hwq (by omega) hf').1
  have h1 : A ^ K * M ≤ C * (x + Q) + C := le_trans hge hB
  have h2 : C * (x + Q) + C ≤ 3 * C * Q := by
    have : x + Q + 1 ≤ 3 * Q := by omega
    have := Nat.mul_le_mul_left C this
    nlinarith
  have h3 : A ^ K * M ≤ 3 * C * D ^ K * M := by
    calc A ^ K * M ≤ 3 * C * Q := le_trans h1 h2
      _ = 3 * C * D ^ K * M := by rw [hQ]; ring
  have h4 : A ^ K ≤ 3 * C * D ^ K := Nat.le_of_mul_le_mul_right h3 hMpos
  omega


end NDMap

end Collatz.Buchi.R3.F7
