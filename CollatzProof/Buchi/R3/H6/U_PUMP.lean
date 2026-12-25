import CollatzProof.Buchi.R3.H6.Defs
import CollatzProof.Buchi.R3.H6.U_ZW
import CollatzProof.Buchi.R3.H6.U_ENC

/-!
# `R3/H6`, implementation `U_PUMP`: pumping

Modeled on `Collatz.Buchi.pump_pad` (`LemmaB.lean`).
The DFA is replaced by the product `prodV M`, and the decoding of the left track uses `zd_zv_of_last` instead of `Nat.digits`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi

/-- The pumped word $PB^tC$. -/
def pw (P B C : List ℕ) (t : ℕ) : List ℕ := P ++ (List.flatten (List.replicate t B) ++ C)

namespace UPUMP

theorem getLast?_eq_of_eq {L L' : List ℕ} {a b : ℕ} (h : L ++ [a] = L' ++ [b]) : a = b := by
  have := congrArg List.getLast? h
  simpa using this

end UPUMP

open UPUMP

/-- Pumping: if $\langle X, Y\rangle$ is accepted and $\mathrm{len}\,Y + 3N < \mathrm{len}\,X$, then there are words $P, B, C$
($B \ne []$, $C$ ends in 1) such that for every $t$, $PB^tC$ is valid and $\langle\mathrm{zv}(PB^tC), Y\rangle$ is accepted. -/
theorem pumpZ {σ : Type*} [Fintype σ] (M : DFA (ℕ × ℕ) σ) {X Y : ℕ}
    (hacc : encPairZ X Y ∈ M.accepts) (hlen : zlen Y + Fintype.card σ * 3 < zlen X) :
    ∃ P B C : List ℕ, B ≠ [] ∧ (∃ C', C = C' ++ [1]) ∧
      ∀ t, Valid (pw P B C t) ∧ encPairZ (zv (pw P B C t)) Y ∈ M.accepts := by
  set M' := prodV M with hM'
  have hacc' : encPairZ X Y ∈ M'.accepts := (encPairZ_mem_prodV M X Y).mpr hacc
  have hcard : Fintype.card (σ × Fin 3) = Fintype.card σ * 3 := card_prodV σ
  set w := encPairZ X Y with hw
  set lamY := zlen Y with hlamY
  set lX := zlen X with hlX
  have hmax : max lX lamY = lX := by omega
  have hfst : w.map Prod.fst = zd X := by
    rw [hw, map_fst_encPairZ]; simp [← hlX, ← hlamY, hmax]
  have hsnd : w.map Prod.snd = zd Y ++ List.replicate (lX - lamY) 0 := by
    rw [hw, map_snd_encPairZ]; simp [← hlX, ← hlamY, hmax]
  have hwlen : w.length = lX := by
    have := congrArg List.length hfst
    rw [List.length_map] at this
    rw [this]; rfl
  -- Splitting
  set u := w.take lamY with hu
  set v := w.drop lamY with hv
  have huv : u ++ v = w := List.take_append_drop _ _
  have hvlen : v.length = lX - lamY := by simp [hv, hwlen]
  obtain ⟨a, b, c, r, hvsplit, hbne, hrne, hpump⟩ :=
    pump_region M' (u := u) (v := v) (by rw [huv]; exact hacc') (by rw [hcard]; omega)
  -- The second components of the elements of v are 0
  have hsndv : ∀ e ∈ v, e.2 = 0 := by
    intro e he
    have h1 : v.map Prod.snd = List.replicate (lX - lamY) 0 := by
      rw [hv, List.map_drop, hsnd, List.drop_left' (by rfl)]
    have : e.2 ∈ v.map Prod.snd := List.mem_map_of_mem he
    rw [h1] at this
    exact List.eq_of_mem_replicate this
  have hsndu : u.map Prod.snd = zd Y := by
    rw [hu, List.map_take, hsnd, List.take_left' (by rfl)]
  -- The last element of r
  obtain ⟨r', e, hre⟩ : ∃ r' e, r = r' ++ [e] := by
    rcases List.eq_nil_or_concat r with h | ⟨r', e, h⟩
    · exact absurd h hrne
    · exact ⟨r', e, by simpa using h⟩
  have hXne : X ≠ 0 := by
    intro h0
    have : lX = 0 := by rw [hlX, h0]; simp [zlen, zd_zero]
    omega
  have he1 : e.1 = 1 := by
    obtain ⟨U, hU⟩ := zd_last hXne
    have hw' : w = (u ++ a ++ b ++ c ++ r') ++ [e] := by
      rw [← huv, hvsplit, hre]; simp
    have : (u ++ a ++ b ++ c ++ r').map Prod.fst ++ [e.1] = U ++ [1] := by
      rw [← hU, ← hfst, hw']; simp
    exact getLast?_eq_of_eq this
  -- The pumped words
  let wt : ℕ → List (ℕ × ℕ) := fun t =>
    u ++ (a ++ List.flatten (List.replicate t b) ++ c ++ r)
  have hmemv : ∀ t, ∀ x ∈ a ++ List.flatten (List.replicate t b) ++ c ++ r, x ∈ v := by
    intro t x hx
    simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hx
    rw [hvsplit]
    rcases hx with ((hx | ⟨l, ⟨-, rfl⟩, hx⟩) | hx) | hx
    · simp [hx]
    · simp [hx]
    · simp [hx]
    · simp [hx]
  refine ⟨(u ++ a).map Prod.fst, b.map Prod.fst, (c ++ r).map Prod.fst, ?_, ?_, ?_⟩
  · intro h; exact hbne (List.map_eq_nil_iff.mp h)
  · exact ⟨(c ++ r').map Prod.fst, by rw [hre]; simp [he1]⟩
  · intro t
    have hpw : pw ((u ++ a).map Prod.fst) (b.map Prod.fst) ((c ++ r).map Prod.fst) t =
        (wt t).map Prod.fst := by
      simp only [pw, wt, List.map_append, List.map_flatten, List.map_replicate,
        List.append_assoc]
    have hacct : wt t ∈ M'.accepts := hpump t
    have hvalid : Valid ((wt t).map Prod.fst) := by
      have := (AutoWFAccAux.interH_accepts M VDFA (wt t)).mp hacct
      exact (vdfa_accepts _).mp this.2
    rw [hpw]
    refine ⟨hvalid, ?_⟩
    have hlast : ∃ U, (wt t).map Prod.fst = U ++ [1] := by
      refine ⟨(u ++ (a ++ List.flatten (List.replicate t b) ++ c ++ r')).map Prod.fst, ?_⟩
      simp only [wt, hre, List.map_append, List.map_cons, List.map_nil, he1, List.append_assoc]
    have hzd := zd_zv_of_last hvalid hlast
    have h1 : (wt t).map Prod.fst =
        zd (zv ((wt t).map Prod.fst)) ++ List.replicate 0 0 := by
      rw [hzd]; simp
    have h2 : (wt t).map Prod.snd =
        zd Y ++ List.replicate ((wt t).length - lamY) 0 := by
      simp only [wt, List.map_append]
      rw [hsndu]
      congr 1
      rw [List.eq_replicate_iff]
      constructor
      · simp [hu, hwlen]; omega
      · intro y hy
        simp only [← List.map_append, List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hsndv x (hmemv t x (by simpa using hx))
    have := eq_encPairZ_of_tracks h1 h2 (Or.inl rfl)
    rw [← encPairZ_mem_prodV M, ← this]
    exact hacct

end Collatz.Buchi.R3.H6
