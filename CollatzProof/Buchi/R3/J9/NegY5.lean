import CollatzProof.Buchi.R3.J9.Drop_trans
import CollatzProof.Buchi.R3.J9.Drop_F5incomp
import CollatzProof.Buchi.R3.J9.Drop_lexwf
import CollatzProof.Buchi.R3.J9.Drop_pow2
import CollatzProof.Buchi.R3.J9.Drop_r6g
import CollatzProof.Buchi.R3.J9.Opt5

/-!
# A supplement to `J9`: dropping `IsPow2Mult` from the "some J" form of corollary `H1.y5_2` fails for `T`

`T` (`J9.gTP`) satisfies `AllSigmaFin` (`J9.gTP_allSigmaFin`) but has, for **no** `J`, a rank proportional class by class modulo `2^J`
(`H1.CondPropAt`). The tool is the orbit of `2^L - 1`, `T^i(2^L - 1) = 3^i 2^(L-i) - 1` (`T_iter_mersenne`): finite fibres make
all coefficients at least 1, and chaining the descent over `L` steps gives `3^L - 1 ≤ A (2^L - 1)` (`A` the largest coefficient), a contradiction for large `L`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.J9.NegY5

open Collatz.Buchi Collatz.Buchi.R3 Collatz.SyncDicho

lemma four_nine (k : ℕ) : 4 ^ k * (k + 1) ≤ 9 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    nlinarith [ih, Nat.one_le_pow k 4 (by norm_num)]

lemma clsJ_val (J n : ℕ) : ((J9.gTP.clsJ J n : Fin (2 ^ J)) : ℕ) = n % 2 ^ J := rfl

/-- With finite fibres, all coefficients are at least 1. -/
lemma coef_pos (J : ℕ) (a : Fin (2 ^ J) → ℕ)
    (hfin : ∀ v, ((fun n => a (J9.gTP.clsJ J n) * n) ⁻¹' {v}).Finite) (c : Fin (2 ^ J)) : 1 ≤ a c := by
  by_contra h
  have h0 : a c = 0 := by omega
  apply Set.infinite_of_injective_forall_mem (f := fun i : ℕ => (c : ℕ) + 2 ^ J * i) _ _ (hfin 0)
  · intro i j hij
    have hp : 0 < 2 ^ J := pow_pos (by norm_num) J
    simp only at hij
    have : 2 ^ J * i = 2 ^ J * j := by omega
    exact Nat.eq_of_mul_eq_mul_left hp this
  · intro i
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have hc : J9.gTP.clsJ J ((c : ℕ) + 2 ^ J * i) = c := by
      apply Fin.ext
      rw [clsJ_val]
      have := c.isLt
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
    rw [hc, h0, zero_mul]

theorem not_exists_condProp : ¬ ∃ J, H1.CondPropAt J9.gTP J := by
  rintro ⟨J, a, hfin, F, hF⟩
  set A : ℕ := Finset.univ.sup a with hA
  have haA : ∀ c, a c ≤ A := fun c => Finset.le_sup (f := a) (Finset.mem_univ c)
  have ha1 : ∀ c, 1 ≤ a c := coef_pos J a hfin
  set M : ℕ := F.sup id with hM
  have hMF : ∀ x, M < x → x ∉ F := by
    intro x hx hxF
    have := Finset.le_sup (f := id) hxF
    simp only [id] at this
    omega
  set k : ℕ := A + M + 2 with hk
  set L : ℕ := 2 * k with hL
  have hpow : 2 ^ L * (k + 1) ≤ 3 ^ L := by
    have := four_nine k
    rw [hL, pow_mul, pow_mul]
    norm_num
    exact this
  have h2L : M + 2 ≤ 2 ^ L := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    have : 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- The values along the orbit
  have horb : ∀ i, i ≤ L → T^[i] (2 ^ L - 1) = 3 ^ i * 2 ^ (L - i) - 1 :=
    fun i hi => T_iter_mersenne L i hi
  have hbig : ∀ i, i ≤ L → 2 ^ L - 1 ≤ T^[i] (2 ^ L - 1) := by
    intro i hi
    rw [horb i hi]
    have : 2 ^ L ≤ 3 ^ i * 2 ^ (L - i) := by
      calc 2 ^ L = 2 ^ i * 2 ^ (L - i) := by rw [← pow_add]; congr 1; omega
        _ ≤ 3 ^ i * 2 ^ (L - i) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) i)
    omega
  let Φ : ℕ → ℕ := fun x => a (J9.gTP.clsJ J x) * x
  have hstep : ∀ i, i < L → Φ (T^[i + 1] (2 ^ L - 1)) < Φ (T^[i] (2 ^ L - 1)) := by
    intro i hi
    have hb := hbig i (by omega)
    have h1 : 1 ≤ T^[i] (2 ^ L - 1) := by omega
    have h2 : T^[i] (2 ^ L - 1) ∉ F := hMF _ (by omega)
    have := hF _ h1 h2
    rw [J9.gTP_step] at this
    simpa [Φ, Function.iterate_succ_apply'] using this
  have hchain : ∀ i, i ≤ L → Φ (T^[i] (2 ^ L - 1)) ≤ Φ (2 ^ L - 1) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      exact le_trans (le_of_lt (hstep i (by omega))) (ih (by omega))
  have hend := hchain L le_rfl
  have hlow : 3 ^ L - 1 ≤ Φ (T^[L] (2 ^ L - 1)) := by
    rw [horb L le_rfl, Nat.sub_self, pow_zero, mul_one]
    show 3 ^ L - 1 ≤ a (J9.gTP.clsJ J (3 ^ L - 1)) * (3 ^ L - 1)
    exact Nat.le_mul_of_pos_left _ (ha1 _)
  have hup : Φ (2 ^ L - 1) ≤ A * (2 ^ L - 1) :=
    Nat.mul_le_mul_right _ (haA _)
  have hA1 : 1 ≤ A := le_trans (ha1 ⟨0, pow_pos (by norm_num) J⟩) (haA _)
  -- The contradiction between 3^L - 1 ≤ A (2^L - 1), 3^L ≥ (k + 1) 2^L and k + 1 > A
  have hkA : A + 1 ≤ k + 1 := by omega
  have : (A + 1) * 2 ^ L ≤ 3 ^ L := le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hkA) hpow
  have h2pos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hAm : A * (2 ^ L - 1) + 2 ^ L ≤ (A + 1) * 2 ^ L := by
    rw [Nat.mul_sub, add_mul, one_mul, mul_one]; omega
  omega

/-- The direction of "3 ⟺ 5" of corollary `H1.y5_2` (`AllSigmaFin ↔ ∃ J, CondPropAt G J`) with `IsPow2Mult` dropped is false. -/
theorem not_y5_2_part_noPow2 :
    ¬ ∀ (K : ℕ) (G : H1.PMap 2 K), G.AllSigmaFin → ∃ J, H1.CondPropAt G J :=
  fun h => not_exists_condProp (h 1 J9.gTP J9.gTP_allSigmaFin)

end Collatz.Buchi.R3.J9.NegY5
