/-
Module `U_TW2A` of `R3/F22a`: the proof (the exclusion is determined by $S_L$ alone).
-/
import CollatzProof.Buchi.R3.F22a.Defs

set_option autoImplicit false

namespace Collatz.Buchi.R3.F22a

open Collatz.Buchi

namespace UTW2A

/-- The low digits of `(y+1)k^m - 1` are `m` copies of `k-1`, and above them are the digits of `y` (the same as `digits_pump` of `U_TW1`). -/
lemma digits_pump {k : ℕ} (hk : 2 ≤ k) (y m : ℕ) :
    Nat.digits k ((y + 1) * k ^ m - 1) = List.replicate m (k - 1) ++ Nat.digits k y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hP : 1 ≤ (y + 1) * k ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1 : (y + 1) * k ^ (m + 1) - 1 = (k - 1) + k * ((y + 1) * k ^ m - 1) := by
      rw [show (y + 1) * k ^ (m + 1) = k * ((y + 1) * k ^ m) by ring]
      set P := (y + 1) * k ^ m
      have e : k * P = k * (P - 1) + k := by
        rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right k hP)]
      omega
    rw [h1, Nat.digits_add k (by omega) _ _ (by omega) (Or.inl (by omega)), ih, List.replicate_succ,
      List.cons_append]

/-- If `k^q ∣ y + 1`, the lowest `q` digits of `y` are `k - 1`. -/
lemma digits_low {k : ℕ} (hk : 2 ≤ k) {y q : ℕ} (hd : k ^ q ∣ y + 1) :
    ∃ rest, Nat.digits k y = List.replicate q (k - 1) ++ rest := by
  obtain ⟨Y, hY⟩ := hd
  have hY1 : 1 ≤ Y := by
    rcases Nat.eq_zero_or_pos Y with h0 | h0
    · rw [h0] at hY; omega
    · exact h0
  have : y = (Y - 1 + 1) * k ^ q - 1 := by rw [Nat.sub_add_cancel hY1, mul_comm]; omega
  exact ⟨_, by rw [this, digits_pump hk]⟩

lemma ofDigits_replicate {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    Nat.ofDigits k (List.replicate q (k - 1)) + 1 = k ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    have : k * Nat.ofDigits k (List.replicate q (k - 1)) + k = k * k ^ q := by rw [← ih]; ring
    rw [mul_comm (k ^ q) k]
    omega

end UTW2A

open UTW2A

/-- **The equivalence in the written proof of `F22a.tw`**: a positive `x` has an exclusion iff "from no state of $S_L$ is acceptance reached by the tail $(\pi, \square)(k-1, \square)^q$"
(the digit list of the tail read from the low end is `replicate q (k-1) ++ π`). `TopShort.acc A s w` reads from the top
the tail `w` listed from the least significant digit. -/
theorem excl_iff {σ : Type*} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop} {A : DFA (Option ℕ × Option ℕ) σ}
    (hA : AutoOn (TopShort.encTop k) R A) {x : ℕ} (hx : 0 < x) (q : ℕ) :
    Excl k q R x ↔ ∀ s ∈ SreachL A k (TopShort.digUp k x), ∀ π : List ℕ, TopShort.Dig k π →
      ¬ TopShort.acc A s (List.replicate q (k - 1) ++ π) := by
  have hdx : (TopShort.digUp k x).length = (Nat.digits k x).length := by simp [TopShort.digUp]
  constructor
  · rintro hex s ⟨ωs, hlen, hdig, hhead, rfl⟩ π hπ hacc
    set ωL := ωs.reverse with hωL
    set w := List.replicate q (k - 1) ++ π with hw
    have hωd : TopShort.Dig k ωL := fun d hd => hdig d (List.mem_reverse.mp hd)
    have hωlen : ωL.length = (Nat.digits k x).length := by simp [hωL, hlen, hdx]
    have hxl : 0 < (Nat.digits k x).length := by
      rw [List.length_pos_iff]; exact Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hne : ωL ≠ [] := by intro h; rw [h] at hωlen; simp at hωlen; omega
    have hωsne : ωs ≠ [] := by intro h; apply hne; rw [hωL, h]; rfl
    have hlast : ωL.getLast hne ≠ 0 := by
      rw [show ωL.getLast hne = ωs.head hωsne by simp [hωL, List.getLast_reverse]]
      exact hhead hωsne
    have hwd : TopShort.Dig k w := by
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · rw [List.eq_of_mem_replicate h]; omega
      · exact hπ d h
    obtain ⟨hdig', henc⟩ := TopShort.enc_top hk hωd hωlen hne hlast hwd
    set y := Nat.ofDigits k (w ++ ωL) with hy
    have hypos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · exfalso; rw [h0] at hdig'; simp at hdig'; exact hne hdig'.2
      · exact h0
    have hRy : R y x := by
      apply (hA y x hypos hx).mp
      rw [henc, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
      rw [TopShort.headW, show ωL.reverse = ωs by simp [hωL]]
      exact hacc
    have hly : ell k x + q ≤ ell k y := by
      unfold ell; rw [hdig']; simp [hw, hωlen]; omega
    have hdvd : k ^ q ∣ y + 1 := by
      rw [hy, hw, List.append_assoc, Nat.ofDigits_append, List.length_replicate]
      have := ofDigits_replicate (k := k) (by omega) q
      refine ⟨1 + Nat.ofDigits k (π ++ ωL), ?_⟩
      rw [mul_add, mul_one, ← this]; ring
    exact hex y hypos hly hdvd hRy
  · intro hS y hy hly hdvd hRy
    have hxne : x ≠ 0 := by omega
    have hle : (Nat.digits k x).length ≤ (Nat.digits k y).length := by unfold ell at hly; omega
    obtain ⟨hwd, hωd, hωlen, ⟨hne, hlast⟩, hyeq⟩ := TopShort.decomp hk hxne hle
    set H := (Nat.digits k y).length - (Nat.digits k x).length with hH
    set w := (Nat.digits k y).take H with hw
    set ωL := (Nat.digits k y).drop H with hωL
    -- the lowest `q` digits
    obtain ⟨rest, hrest⟩ := digits_low hk hdvd
    have hqH : q ≤ H := by unfold ell at hly; omega
    have hwq : w = List.replicate q (k - 1) ++ w.drop q := by
      have : w.take q = List.replicate q (k - 1) := by
        rw [hw, List.take_take, min_eq_left hqH, hrest, List.take_left' (by simp)]
      rw [← this, List.take_append_drop]
    have hπd : TopShort.Dig k (w.drop q) := fun d hd => hwd d (List.mem_of_mem_drop hd)
    have hacc : TopShort.encTop k y x ∈ A.accepts := (hA y x hy hx).mpr hRy
    rw [hyeq, (TopShort.enc_top hk hωd hωlen hne hlast hwd).2, DFA.mem_accepts, DFA.eval,
      DFA.evalFrom_of_append] at hacc
    have hmem : A.evalFrom A.start (TopShort.headW k ωL x) ∈ SreachL A k (TopShort.digUp k x) := by
      refine ⟨ωL.reverse, by simp [hωlen, hdx], fun d hd => hωd d (List.mem_reverse.mp hd), ?_, rfl⟩
      intro h
      rw [List.head_reverse]; exact hlast
    apply hS _ hmem (w.drop q) hπd
    rw [← hwq]
    exact hacc

end Collatz.Buchi.R3.F22a
