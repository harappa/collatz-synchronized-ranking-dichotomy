/-
# The module `U_CORE` of the theorem on rational readers

The proofs of the core lemma, of the number encoding and of the reading direction.

-/
import CollatzProof.Buchi.R3.RatRd.Statements
import CollatzProof.Buchi.R3.RatRd.U_RUN
import CollatzProof.Buchi.R3.RatRd.U_CYC
import CollatzProof.Buchi.R3.RatRd.U_BLK
import CollatzProof.Buchi.R3.RatRd.U_CASEB

set_option autoImplicit false

namespace Collatz.Buchi.R3.RatRd

open Collatz.Buchi (T)

universe u v

-- ===== Core =====

theorem pump2 {σ : Type v} {Q : Type u} [Fintype Q] (D : RatReader σ Q) (P : List σ) (d : σ)
    {α β : ℕ} (hβ : Fintype.card Q * (P.length + α + 1) ≤ β) (h : kRel D P d α β) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ Fintype.card Q ∧ ∀ k : ℕ, kRel D P d α (β + k * ℓ) := by
  obtain ⟨p, f, hp, hf, hrun⟩ := h
  obtain ⟨U₁, U₂, s, hU, h1, h2⟩ := RatReader.Run.cut2 (w₁ := P) hrun
  have hlen : U₂.length ≤ P.length + α := by
    have := congrArg List.length hU
    simp at this
    omega
  have hβ' : Fintype.card Q * (U₂.length + 1) ≤ β :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hβ
  obtain ⟨ℓ, hℓ1, hℓq, hℓ⟩ := RatReader.cycle_gap h2 hβ'
  refine ⟨ℓ, hℓ1, hℓq, fun k => ⟨p, f, hp, hf, ?_⟩⟩
  have := RatReader.Run.append h1 (hℓ k)
  rwa [← hU] at this

theorem coreK_holds : coreK_stmt.{u, v} := by
  intro σ Q _ D P d hT hWF a e hthr he hL hk
  obtain ⟨p, f, hp, hf, hrun⟩ := hk
  set q := Fintype.card Q with hq
  have hq1 : 1 ≤ q := Fintype.card_pos_iff.mpr ⟨p⟩
  have hqa : q ≤ a := by
    rcases hthr with h | ⟨_, h⟩
    · have : q ≤ q ^ 2 := by nlinarith
      omega
    · exact h
  obtain ⟨s, i, j, hij, hPe, hi, hj, hpre, hpost⟩ := RatReader.cutP hrun
  by_cases hcase : a - i < q
  · -- Case A
    have hi1 : 1 ≤ i := by omega
    have hj0 : j = 0 := by rcases hij with h | h <;> omega
    have hthr' : 2 * q ^ 2 ≤ a + 1 := by
      rcases hthr with h | ⟨hP, _⟩
      · exact h
      · exact absurd (hPe hP).1 (by omega)
    subst hj0
    rw [Nat.sub_zero] at hpost
    have hA := RatReader.caseA hpost hcase hthr' hL
    have hg := RatReader.glueP hpre hA
    rw [show i + (a - i) = a by omega, Nat.zero_add] at hg
    exact irrefl_of_posFwdWF hWF (by omega) ⟨p, f, hp, hf, hg⟩
  · -- Case B
    obtain ⟨cu, cv, hcu1, hcuq, hpump⟩ := RatReader.cycle_in hpost (by omega)
    have hS : ∀ k : ℕ, kRel D P d (a + cu * k) (a + e + cv * k) := by
      intro k
      have hg := RatReader.glueP hpre (hpump k)
      rw [show i + (a - i + cu * k) = a + cu * k by omega,
        show j + (a + e - j + cv * k) = a + e + cv * k by omega] at hg
      exact ⟨p, f, hp, hf, hg⟩
    rcases Nat.lt_or_ge cu cv with huv | hvu
    · exact caseB3 (n := P.length) hT hWF (by omega) he hcu1 hcuq huv hL hS
        (fun α β hβ h => pump2 D P d hβ h)
    · exact caseB12 hWF (by omega) he hcu1 hcuq hL hvu hS

-- ===== Num =====

theorem digits_xk {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b) {P : List ℕ}
    (hP : ∀ c ∈ P, c < b) {k : ℕ} (hk : 1 ≤ k) :
    Nat.digits b (xk b P d k) = P ++ List.replicate k d := by
  unfold xk
  apply Nat.digits_ofDigits b (by omega)
  · intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact hP l h
    · rw [List.eq_of_mem_replicate h]; exact hdb
  · intro hne
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hne' : List.replicate (k' + 1) d ≠ [] := by simp
    rw [List.getLast_append_of_ne_nil hne hne', List.getLast_replicate_succ]
    omega

theorem xk_pos {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b) {P : List ℕ}
    (hP : ∀ c ∈ P, c < b) {k : ℕ} (hk : 1 ≤ k) : 0 < xk b P d k := by
  rcases Nat.eq_zero_or_pos (xk b P d k) with h | h
  · have := digits_xk hb hd hdb hP hk
    rw [h, Nat.digits_zero] at this
    have := congrArg List.length this
    simp at this
    omega
  · exact h

namespace UCORE

theorem kRel_iff {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b) {P : List ℕ}
    (hP : ∀ c ∈ P, c < b) {Q : Type u} (D : RatReader ℕ Q) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    kRel D P d k l ↔ ratRel b D (xk b P d k) (xk b P d l) := by
  unfold kRel ratRel
  rw [digits_xk hb hd hdb hP hk, digits_xk hb hd hdb hP hl]

end UCORE

theorem lemma3bGen_holds : lemma3bGen_stmt.{u} := by
  intro b hb d hd hdb P hP Q _ D hT hWF a e hthr he hL hR
  have hq : 1 ≤ Fintype.card Q := by
    obtain ⟨p, -, -, -, -⟩ := hR
    exact Fintype.card_pos_iff.mpr ⟨p⟩
  have ha : 1 ≤ a := by
    rcases hthr with h | ⟨_, h⟩
    · have : 1 ≤ Fintype.card Q ^ 2 := Nat.one_le_pow _ _ hq
      omega
    · omega
  have hT' : PosTrans (kRel D P d) := by
    intro x y z hx hy hz h1 h2
    rw [UCORE.kRel_iff hb hd hdb hP D hx hy] at h1
    rw [UCORE.kRel_iff hb hd hdb hP D hy hz] at h2
    rw [UCORE.kRel_iff hb hd hdb hP D hx hz]
    exact hT _ _ _ (xk_pos hb hd hdb hP hx) (xk_pos hb hd hdb hP hy) (xk_pos hb hd hdb hP hz) h1 h2
  have hWF' : PosFwdWF (kRel D P d) := by
    rintro ⟨z, hz, hzz⟩
    apply hWF
    exact ⟨fun i => xk b P d (z i), fun i => xk_pos hb hd hdb hP (hz i),
      fun i => (UCORE.kRel_iff hb hd hdb hP D (hz i) (hz (i + 1))).mp (hzz i)⟩
  have hk : kRel D P d a (a + e) := (UCORE.kRel_iff hb hd hdb hP D ha (by omega)).mpr hR
  exact coreK_holds ℕ Q D P d hT' hWF' a e hthr he hL hk

theorem lemma3b_holds : lemma3b_stmt.{u} := by
  intro b hb d hd hdb P hP Q _ D _ _ hT hWF a e ha he hL
  exact lemma3bGen_holds b hb d hd hdb P hP Q D hT hWF a e (Or.inl (by omega)) he hL

theorem lemma3bEps_holds : lemma3bEps_stmt.{u} := by
  intro b hb d hd hdb Q _ D _ _ hT hWF a e ha he hL
  exact lemma3bGen_holds b hb d hd hdb [] (by simp) Q D hT hWF a e (Or.inr ⟨rfl, ha⟩) he hL

namespace UCORE

theorem toList_reverse {σ : Type v} (α : Option σ) : α.toList.reverse = α.toList := by
  cases α <;> rfl

theorem run_transpose_mp {σ : Type v} {Q : Type u} {D : RatReader σ Q} {p q : Q} {u w : List σ}
    (h : D.transpose.Run p u w q) : D.Run q u.reverse w.reverse p := by
  induction h with
  | refl p => exact RatReader.Run.refl p
  | @cons p p' q α β u w hst _ ih =>
    have hst' : D.step p' α β p := hst
    have hone : D.Run p' α.toList β.toList p := by
      have := RatReader.Run.cons (u := []) (w := []) hst' (RatReader.Run.refl p)
      simpa using this
    have := RatReader.Run.append ih hone
    rw [List.reverse_append, List.reverse_append, toList_reverse, toList_reverse]
    exact this

theorem transpose_transpose {σ : Type v} {Q : Type u} (D : RatReader σ Q) :
    D.transpose.transpose = D := by
  cases D; rfl

end UCORE

theorem run_transpose {σ : Type v} {Q : Type u} {D : RatReader σ Q} {p q : Q} {u w : List σ} :
    D.transpose.Run p u w q ↔ D.Run q u.reverse w.reverse p := by
  constructor
  · exact UCORE.run_transpose_mp
  · intro h
    have h' : D.transpose.transpose.Run q u.reverse w.reverse p := by
      rw [UCORE.transpose_transpose]; exact h
    have := UCORE.run_transpose_mp h'
    simpa using this

theorem accepts_transpose {σ : Type v} {Q : Type u} {D : RatReader σ Q} {u w : List σ} :
    D.transpose.Accepts u w ↔ D.Accepts u.reverse w.reverse := by
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    exact ⟨q, p, hq, hp, run_transpose.mp h⟩
  · rintro ⟨p, q, hp, hq, h⟩
    refine ⟨q, p, hq, hp, run_transpose.mpr ?_⟩
    simpa using h

theorem lemma3bMSB_holds : lemma3bMSB_stmt.{u} := by
  intro b hb d hd hdb P hP Q _ D hT hWF a e hthr he hL
  have heq : ratRelMSB b D = ratRel b D.transpose := by
    funext x y
    unfold ratRelMSB ratRel
    rw [accepts_transpose]
  rw [heq] at hT hWF ⊢
  exact lemma3bGen_holds b hb d hd hdb P hP Q D.transpose hT hWF a e hthr he hL

-- ===== Dir =====

namespace UDIR

theorem inv : ∀ {p q : Fin 2} {u w : List ℕ}, lenLtReader.Run p u w q →
    (p = 1 → q = 1 ∧ u = []) ∧
    (p = 0 → (q = 0 ∧ u.length = w.length) ∨ (q = 1 ∧ u.length < w.length)) := by
  intro p q u w h
  induction h with
  | refl p => exact ⟨fun h => ⟨h, rfl⟩, fun h => Or.inl ⟨h, rfl⟩⟩
  | @cons p p' q α β u w hst _ ih =>
    obtain ⟨ih1, ih0⟩ := ih
    rcases hst with ⟨hp, hp', hα, hβ⟩ | ⟨hp', hα, hβ⟩
    · subst hp; subst hp'
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp hα
      obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp hβ
      rcases ih0 rfl with ⟨hq, hl⟩ | ⟨hq, hl⟩
      · left; exact ⟨hq, by simp [hl]⟩
      · right; exact ⟨hq, by simp; omega⟩
    · subst hp'; subst hα
      obtain ⟨hq, hu⟩ := ih1 rfl
      subst hu
      obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp hβ
      refine ⟨fun _ => ⟨hq, by simp⟩, fun _ => Or.inr ⟨hq, by simp⟩⟩

theorem run_one (w : List ℕ) : lenLtReader.Run 1 [] w 1 := by
  induction w with
  | nil => exact RatReader.Run.refl 1
  | cons b w ih =>
    have := RatReader.Run.cons (α := none) (β := some b) (p := 1) (p' := 1)
      (Or.inr ⟨rfl, rfl, rfl⟩ : lenLtReader.step 1 none (some b) 1) ih
    simpa using this

theorem run_lt : ∀ (u w : List ℕ), u.length < w.length → lenLtReader.Run 0 u w 1 := by
  intro u
  induction u with
  | nil =>
    intro w hw
    obtain ⟨b, w', rfl⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hw
      | cons b w' => exact ⟨b, w', rfl⟩
    have := RatReader.Run.cons (α := none) (β := some b) (p := 0) (p' := 1)
      (Or.inr ⟨rfl, rfl, rfl⟩ : lenLtReader.step 0 none (some b) 1) (run_one w')
    simpa using this
  | cons a u ih =>
    intro w hw
    obtain ⟨b, w', rfl⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hw
      | cons b w' => exact ⟨b, w', rfl⟩
    have := RatReader.Run.cons (α := some a) (β := some b) (p := 0) (p' := 0)
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩ : lenLtReader.step 0 (some a) (some b) 0)
      (ih w' (by simp at hw; omega))
    simpa using this

end UDIR

theorem lenLt_accepts_iff (u w : List ℕ) : lenLtReader.Accepts u w ↔ u.length < w.length := by
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    have hp' : p = 0 := hp
    have hq' : q = 1 := hq
    subst hp'; subst hq'
    rcases (UDIR.inv h).2 rfl with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 (by decide)
    · exact h2
  · intro h
    exact ⟨0, 1, rfl, rfl, UDIR.run_lt u w h⟩

theorem stdDirCounter_holds : stdDirCounter_stmt := by
  intro b hb
  have hrel : ∀ x y, ratRel b lenLtReader x y ↔ (Nat.digits b x).length < (Nat.digits b y).length :=
    fun x y => lenLt_accepts_iff _ _
  refine ⟨lenLtReader, ⟨0, fun p => Iff.rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro p q h
    rcases h with ⟨_, _, hα, _⟩ | ⟨_, _, hβ⟩ <;> simp at *
  · intro x y z _ _ _ h1 h2
    rw [hrel] at h1 h2 ⊢
    omega
  · rintro ⟨z, -, hz⟩
    have hdec : ∀ i, (Nat.digits b (z i)).length + i ≤ (Nat.digits b (z 0)).length := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have := (hrel _ _).mp (hz i)
        omega
    have := hdec ((Nat.digits b (z 0)).length + 1)
    omega
  · intro d hd hdb P hP a e he
    rw [hrel, digits_xk hb hd hdb hP (by omega : 1 ≤ a + e)]
    have h1 : (Nat.digits b (xk b P d a)).length ≤ P.length + a := by
      rw [Nat.digits_length_le_iff (by omega)]
      have := Nat.ofDigits_lt_base_pow_length (b := b) (l := P ++ List.replicate a d) (by omega)
        (by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hP x h
          · rw [List.eq_of_mem_replicate h]; exact hdb)
      simpa [xk] using this
    simp
    omega

end Collatz.Buchi.R3.RatRd
