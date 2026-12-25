/-
Implementation module `U_BAND` of theorem `F3.q1band` (step 0 of the written proof and the assembly: theorem `F3.q1band`).
-/
import CollatzProof.Buchi.R3.F3.U_PIG
import CollatzProof.Buchi.R3.F3.U_CMP
import CollatzProof.Buchi.R3.F22a.U_CONV
import CollatzProof.Buchi.AutoWFWindow

set_option autoImplicit false

namespace Collatz.Buchi.R3.F3

open Collatz.Buchi Collatz.Buchi.R3.F22a

universe u

/-- Step 0 in the written proof: the window theorem (`autoWF_window`), moved to relations on the positive integers with blank padding (via `zeroOfBox`). -/
theorem stage0 {σ : Type u} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : AutoOn (encLowB k) R A) (ht : TransPos R) (hw : WFPos R)
    (B r : ℕ) (hr : 1 ≤ r) :
    ∃ x, (∀ i, i ≤ r → B < T^[i] x) ∧ ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x := by
  obtain ⟨τ, _, N, hN⟩ := zeroOfBox hk hA
  obtain ⟨x, hx, hd⟩ := AutoWFWindow.autoWF_window hk hN (trans_posRel ht) hw B r hr
  refine ⟨x, hx, fun d hd1 hd2 hR => hd d hd1 hd2 ⟨?_, ?_, hR⟩⟩
  · exact lt_of_le_of_lt (Nat.zero_le B) (hx d hd2)
  · exact lt_of_le_of_lt (Nat.zero_le B) (by simpa using hx 0 (Nat.zero_le _))

theorem lt_of_ell {k B y : ℕ} (hk : 2 ≤ k) (h : ell k B + 1 ≤ ell k y) : B < y := by
  by_contra hc
  push_neg at hc
  have := Nat.le_digits_len_le k y B hc
  unfold ell at h
  omega

theorem ell_ge_of_lt {k K y : ℕ} (hk : 2 ≤ k) (h : k ^ K < y) : K ≤ ell k y :=
  le_of_lt ((Nat.lt_digits_length_iff (by omega) y).mpr h.le)

/-- **Theorem `F3.q1band`**. -/
theorem q1band : q1band_stmt.{u} := by
  intro σ _ k hk R A hA ht hw B r K hr hK
  obtain ⟨x0, hx0, hd0⟩ := stage0 hk hA ht hw (k ^ K) r hr
  have hK1 : 1 ≤ K := by omega
  obtain ⟨x, hQ, hb⟩ := compress (Q := fun x => ∀ d, 1 ≤ d → d ≤ r → ¬ R (T^[d] x) x)
    (L := Lq (Fintype.card σ) r) hk hK1
    (fun x hm hQ => by
      obtain ⟨x', J, hJ1, hJL, hl, hR⟩ := q1_step hk hA (x := x) (r := r)
        (fun t ht => by have := hm t ht; have : 1 ≤ K := hK1; omega)
      exact ⟨x', J, fun d h1 h2 hR' => hQ d h1 h2 ((hR d h1 h2).mp hR'), hJ1, hJL, hl⟩)
    (fun t ht => ell_ge_of_lt hk (hx0 t ht)) hd0
  exact ⟨x, ⟨hr, fun t ht => lt_of_ell hk (le_trans hK (hb t ht).1), hQ⟩, hb⟩

theorem q1band0 : q1band0_stmt.{u} := q1band0_of_q1band q1band

theorem q1bandRec : q1bandRec_stmt.{u} := q1bandRec_of_q1band0 q1band0

end Collatz.Buchi.R3.F3
