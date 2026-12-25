import CollatzProof.Buchi.R3.H1h.Main

/-!
# Stronger forms of the H1h bridge and of "independent of the representative"


The original statements `bridge_stmt` and `rep_indep_stmt` are unchanged (to keep the shape of the downstream decomposition); the stronger
forms are placed under new names, and the original forms are derived as their corollaries.

- `bridge_full_stmt`: adds to `bridge_stmt`, as a conjunct, the pointwise activity hypothesis `∀ u s, 1 ≤ u → G.toH.ActPre u s`
  (for a map all of whose classes are active, an orbit starting at a positive point is always active). A small lemma that was needed
  when transferring Lemma 1 and `rep_indep` to the H1 side is now included in the bridge.
- `rep_indep_full_stmt`: adds to (i) of `rep_indep_stmt` (first return time $s = \sigma$) "the sequences of classes (sequences of branches)
  at times $< s$ agree", and to (ii) (halting time $s = H$) "the sequences of classes at times $< s$ agree" and "the classes at time $H$ agree"
  (accompanying claims of the written proof). The proof only uses the components of `UU0.same_upto` that the original proof discarded.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1h

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7 Collatz.Buchi.R3.H1

/-- Strong form of the bridge: `bridge_stmt` together with the pointwise activity hypothesis. -/
def bridge_full_stmt : Prop :=
  bridge_stmt ∧ ∀ (p K : ℕ) (G : PMap p K) (u s : ℕ), 1 ≤ u → G.toH.ActPre u s

theorem bridge_full : bridge_full_stmt :=
  ⟨bridge, fun _ _ G u s hu => UU9.toH_actPre G u s hu⟩

theorem bridge_of_full (h : bridge_full_stmt) : bridge_stmt := h.1

/-- Strong form of "independent of the representative": (i) at the first return time $s$, the sequences of classes at times $< s$ also agree; (ii) at the halting time $s$,
the sequences of classes at times $< s$ and the class at time $s$ also agree. (iii) and (iv) are as in `rep_indep_stmt`. -/
def rep_indep_full_stmt : Prop :=
  ∀ (p K : ℕ) (G : PMapH p K) (u u' : ℕ), 1 ≤ u → 1 ≤ u' → G.full.cls u = G.full.cls u' →
    (∀ s, G.RetAt u s → (∀ i, 1 ≤ i → i < s → 0 ≤ G.full.lev u i) →
      G.RetAt u' s ∧ (∀ i ≤ s, G.full.lam u' i = G.full.lam u i ∧ G.full.lev u' i = G.full.lev u i) ∧
      (∀ l < s, G.full.cls (G.full.step^[l] u') = G.full.cls (G.full.step^[l] u))) ∧
    (∀ s, G.HaltAt u s → (∀ i, 1 ≤ i → i ≤ s → 0 ≤ G.full.lev u i) →
      G.HaltAt u' s ∧ (∀ i ≤ s, G.full.lam u' i = G.full.lam u i ∧ G.full.lev u' i = G.full.lev u i) ∧
      (∀ l < s, G.full.cls (G.full.step^[l] u') = G.full.cls (G.full.step^[l] u)) ∧
      G.full.cls (G.full.step^[s] u') = G.full.cls (G.full.step^[s] u)) ∧
    ((∃ s, G.RetAt u s) ↔ (∃ s, G.RetAt u' s)) ∧
    (∀ t, 1 ≤ t → G.ActPre u t → (∀ l, 1 ≤ l → l ≤ t → 0 ≤ G.full.lev u l) →
      G.full.cls (G.full.step^[t] u) = G.full.cls u →
      G.ActPre u' t ∧ (∀ l, 1 ≤ l → l ≤ t → 0 ≤ G.full.lev u' l) ∧
        G.full.cls (G.full.step^[t] u') = G.full.cls u')

theorem rep_indep_full : rep_indep_full_stmt := by
  intro p K G u u' hu hu' hc
  obtain ⟨hI, hII, hIII, hIV⟩ := PMapH.rep_indep p K G u u' hu hu' hc
  refine ⟨fun s hs hmin => ?_, fun s hs hnn => ?_, hIII, hIV⟩
  · obtain ⟨hR, hag⟩ := hI s hs hmin
    obtain ⟨-, hcl, -, -⟩ := UU0.same_upto G u u' s hu hu' hc hs.2.1 hmin
    exact ⟨hR, hag, hcl⟩
  · obtain ⟨hH, hag⟩ := hII s hs hnn
    obtain ⟨-, hcl, -, h3⟩ := UU0.same_upto G u u' s hu hu' hc hs.1
      (fun i hi1 his => hnn i hi1 his.le)
    have hlevs : 0 ≤ G.full.lev u s := by
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simp [G.full.lev_zero]
      · exact hnn s hs0 le_rfl
    exact ⟨hH, hag, hcl, h3 hlevs⟩

theorem rep_indep_of_full (h : rep_indep_full_stmt) : rep_indep_stmt := by
  intro p K G u u' hu hu' hc
  obtain ⟨hI, hII, hIII, hIV⟩ := h p K G u u' hu hu' hc
  exact ⟨fun s hs hmin => ⟨(hI s hs hmin).1, (hI s hs hmin).2.1⟩,
    fun s hs hnn => ⟨(hII s hs hnn).1, (hII s hs hnn).2.1⟩, hIII, hIV⟩

end Collatz.Buchi.R3.H1h
