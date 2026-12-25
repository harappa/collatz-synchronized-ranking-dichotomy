/-
Implementation of the module `U_MS` of `SRUp` and `SRUp.rho*_eq`.
The shared definitions are in `Defs.lean`.
-/
import CollatzProof.Buchi.R3.SRUp.Defs
import CollatzProof.Buchi.R3.SRUp.U_MQ

set_option autoImplicit false

namespace Collatz.Buchi.R3.SRUp

open Collatz.Buchi Collatz.Buchi.R3.H4 Collatz.Buchi.R3.LexMax Filter Topology

/-! ## U_MS -/

/-- After reading one digit, a profile is determined by the profile alone. -/
theorem prof_eq_shift (m : ℕ) (δ : ℝ) (D i : ℕ) (hi : i + 1 ≤ m) (u1 u2 η : ℕ) (hη : η < 2)
    (h : prof m δ D i u1 = prof m δ D i u2) :
    prof m δ D (i + 1) (u1 + 2 ^ i * η) = prof m δ D (i + 1) (u2 + 2 ^ i * η) := by
  funext u''
  have hlt : η + 2 * (u'' : ℕ) < 2 ^ (m - i) := by
    have h1 := u''.2
    have h2 : 2 ^ (m - i) = 2 * 2 ^ (m - (i + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  have key : ∀ u, u + 2 ^ i * η + 2 ^ (i + 1) * (u'' : ℕ) = u + 2 ^ i * (η + 2 * (u'' : ℕ)) := by
    intro u; ring
  have := congrFun h ⟨η + 2 * (u'' : ℕ), hlt⟩
  simp only [prof] at this ⊢
  rw [key, key]
  exact this

/-- The profile of the last layer ($i + 1 = m$) determines $\alpha$ after reading the last digit. -/
theorem prof_last (m : ℕ) (δ : ℝ) (D i : ℕ) (hi : i + 1 = m) (u1 u2 η : ℕ) (hη : η < 2)
    (h : prof m δ D i u1 = prof m δ D i u2) :
    alphaSR m δ D (u1 + 2 ^ i * η) = alphaSR m δ D (u2 + 2 ^ i * η) := by
  have hlt : η < 2 ^ (m - i) := by
    have : m - i = 1 := by omega
    rw [this]; simpa using hη
  exact congrFun h ⟨η, hlt⟩

/-- If the input ends in stage 1, rejection is correct. -/
theorem srRel_small (m : ℕ) (δ : ℝ) (D a b : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) : ¬ srRel m δ D a b := by
  unfold srRel PhiSR
  rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
  simp

theorem srQuot_step (m : ℕ) (δ : ℝ) (D : ℕ) (hm : 1 ≤ m) (s s' : TwoStageState m (srH m δ D) (SRIdx m δ D))
    (p : ℕ × ℕ) (h : srQuot m δ D s = srQuot m δ D s') :
    srQuot m δ D ((srFull m δ D hm).step s p) = srQuot m δ D ((srFull m δ D hm).step s' p) := by
  rcases s with ⟨i, a, b⟩ | ⟨j, t⟩ <;> rcases s' with ⟨i', a', b'⟩ | ⟨j', t'⟩
  · simp only [srQuot, Sum.inl.injEq] at h
    obtain ⟨hii, hab⟩ := Sigma.mk.inj_iff.1 h
    subst hii
    have hab' := eq_of_heq hab
    simp only [Prod.mk.injEq] at hab'
    obtain ⟨ha0, hb0⟩ := hab'
    have ha : prof m δ D i a = prof m δ D i a' := congrArg Subtype.val ha0
    have hb : prof m δ D i b = prof m δ D i b' := congrArg Subtype.val hb0
    have hη1 : p.1 % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hη2 : p.2 % 2 < 2 := Nat.mod_lt _ (by norm_num)
    simp only [srFull, UB4b.tsDFA]
    by_cases hlt : (i : ℕ) + 1 < m
    · simp only [UB4b.tsStep, hlt, ↓reduceDIte, srQuot]
      have e1 := prof_eq_shift m δ D i (by omega) a a' _ hη1 ha
      have e2 := prof_eq_shift m δ D i (by omega) b b' _ hη2 hb
      simp only [e1, e2]
    · simp only [UB4b.tsStep, hlt, ↓reduceDIte, srQuot]
      have hi1 : (i : ℕ) + 1 = m := by have := i.2; omega
      have hA := prof_last m δ D i hi1 a a' _ hη1 ha
      have hB := prof_last m δ D i hi1 b b' _ hη2 hb
      have m1 : ∀ c : Fin (2 ^ (i : ℕ)), ((c : ℕ) + 2 ^ (i : ℕ) * (p.1 % 2)) % 2 ^ m =
          (c : ℕ) + 2 ^ (i : ℕ) * (p.1 % 2) := fun c => by
        apply Nat.mod_eq_of_lt
        have := UB4b.digit_lt c.2 p.1
        rw [hi1] at this; exact this
      have m2 : ∀ c : Fin (2 ^ (i : ℕ)), ((c : ℕ) + 2 ^ (i : ℕ) * (p.2 % 2)) % 2 ^ m =
          (c : ℕ) + 2 ^ (i : ℕ) * (p.2 % 2) := fun c => by
        apply Nat.mod_eq_of_lt
        have := UB4b.digit_lt c.2 p.2
        rw [hi1] at this; exact this
      have hidx : srIdx m δ D ((a : ℕ) + 2 ^ (i : ℕ) * (p.1 % 2)) ((b : ℕ) + 2 ^ (i : ℕ) * (p.2 % 2)) =
          srIdx m δ D ((a' : ℕ) + 2 ^ (i : ℕ) * (p.1 % 2)) ((b' : ℕ) + 2 ^ (i : ℕ) * (p.2 % 2)) := by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show alphaSR m δ D (((a : ℕ) + 2 ^ (i : ℕ) * (p.1 % 2)) % 2 ^ m) =
            alphaSR m δ D (((a' : ℕ) + 2 ^ (i : ℕ) * (p.1 % 2)) % 2 ^ m)
          rw [m1 a, m1 a']; exact hA
        · show alphaSR m δ D (((b : ℕ) + 2 ^ (i : ℕ) * (p.2 % 2)) % 2 ^ m) =
            alphaSR m δ D (((b' : ℕ) + 2 ^ (i : ℕ) * (p.2 % 2)) % 2 ^ m)
          rw [m2 b, m2 b']; exact hB
      rw [hidx]
  · simp [srQuot] at h
  · simp [srQuot] at h
  · simp only [srQuot, Sum.inr.injEq] at h
    rw [h]

theorem srQuot_acc (m : ℕ) (δ : ℝ) (D : ℕ) (hm : 1 ≤ m) (s s' : TwoStageState m (srH m δ D) (SRIdx m δ D))
    (h : srQuot m δ D s = srQuot m δ D s') :
    (s ∈ (srFull m δ D hm).accept ↔ s' ∈ (srFull m δ D hm).accept) := by
  have small : ∀ (i : Fin m) (a b : Fin (2 ^ (i : ℕ))), ¬ srRel m δ D a b := by
    intro i a b
    have hle : 2 ^ (i : ℕ) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (le_of_lt i.2)
    exact srRel_small m δ D a b (lt_of_lt_of_le a.2 hle) (lt_of_lt_of_le b.2 hle)
  rcases s with ⟨i, a, b⟩ | ⟨j, t⟩ <;> rcases s' with ⟨i', a', b'⟩ | ⟨j', t'⟩
  · simp only [srFull, UB4b.tsDFA, Set.mem_setOf_eq, UB4b.tsAcc]
    exact iff_of_false (small i a b) (small i' a' b')
  · simp [srQuot] at h
  · simp [srQuot] at h
  · simp only [srQuot, Sum.inr.injEq] at h
    rw [h]

theorem sr_val_SRState (m : ℕ) (δ : ℝ) (D : ℕ) (hm : 1 ≤ m) :
    ∃ M : DFA (ℕ × ℕ) (SRState m δ D), ValRecognizedBy (srRel m δ D) M :=
  dfa_congr_val (srFull m δ D hm) (srRel m δ D) (srFull_val m δ D hm) (srQuot m δ D)
    (fun s s' p h => srQuot_step m δ D hm s s' p h) (fun s s' h => srQuot_acc m δ D hm s s' h)

end Collatz.Buchi.R3.SRUp
