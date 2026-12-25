import CollatzProof.Buchi.R3.H6.Defs
import CollatzProof.Buchi.R3.H6.U_ZW

/-!
# `R3/H6`, implementation `U_ENC`: pair words and the validity automaton

The auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H6.UENC`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H6

open Collatz.Buchi

namespace UENC

/-- Validity of a word with a last letter appended (a copy of the lemma of the same name in `U_ZW`; `U_ENC` does not import `U_ZW`). -/
theorem valid_append_single {u : List ℕ} {d : ℕ} :
    Valid (u ++ [d]) ↔ Valid u ∧ d ≤ 1 ∧ ∀ e ∈ u.getLast?, e + d ≤ 1 := by
  unfold Valid
  rw [List.isChain_append]
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    refine ⟨⟨fun x hx => h1 x (List.mem_append_left _ hx), h2⟩, h1 d (by simp), ?_⟩
    intro e he
    exact h4 e he d (by simp)
  · rintro ⟨⟨h1, h2⟩, hd, h3⟩
    refine ⟨?_, h2, List.isChain_singleton d, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h1 x hx
      · simp at hx; omega
    · intro e he y hy
      simp at hy; subst hy; exact h3 e he

open Classical in
/-- The value of folding `vstep` from 0: 2 if the word is not valid, 1 if it is valid and ends in 1, and 0 otherwise. -/
theorem foldl_vstep (l : List ℕ) :
    l.foldl vstep 0 = if Valid l then (if l.getLast? = some 1 then 1 else 0) else 2 := by
  induction l using List.reverseRecOn with
  | nil => simp [Valid]
  | append_singleton l d ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.getLast?_append,
      List.getLast?_singleton]
    simp only [Option.some_or]
    by_cases hv : Valid l
    · simp only [hv, ↓reduceIte]
      by_cases h1 : l.getLast? = some 1
      · simp only [h1, ↓reduceIte]
        by_cases hd : d = 0
        · subst hd
          have : Valid (l ++ [0]) := valid_append_single.mpr
            ⟨hv, by omega, fun e he => by rw [h1] at he; simp at he; omega⟩
          simp only [this, ↓reduceIte]; simp [vstep]
        · have : ¬ Valid (l ++ [d]) := by
            intro h
            have := (valid_append_single.mp h).2.2 1 (by rw [h1]; simp)
            omega
          simp only [this, ↓reduceIte]
          simp [vstep, hd]
      · simp only [h1, ↓reduceIte]
        have hl : ∀ e ∈ l.getLast?, e = 0 := by
          intro e he
          have hmem := List.mem_of_getLast? he
          have := hv.1 e hmem
          have : e ≠ 1 := by rintro rfl; exact h1 (Option.mem_def.mp he)
          omega
        by_cases hd : d ≤ 1
        · have : Valid (l ++ [d]) := valid_append_single.mpr
            ⟨hv, hd, fun e he => by rw [hl e he]; omega⟩
          simp only [this, ↓reduceIte]
          interval_cases d <;> simp [vstep]
        · have : ¬ Valid (l ++ [d]) := fun h => hd (valid_append_single.mp h).2.1
          simp only [this, ↓reduceIte]
          have h0 : d ≠ 0 := by omega
          have h1' : d ≠ 1 := by omega
          simp [vstep, h0, h1']
    · simp only [hv, ↓reduceIte]
      have : ¬ Valid (l ++ [d]) := fun h => hv (valid_append_single.mp h).1
      simp only [this, ↓reduceIte]
      simp [vstep]

end UENC

open UENC

/-- `VDFA` recognizes validity of the left track. -/
theorem vdfa_accepts (w : List (ℕ × ℕ)) : w ∈ VDFA.accepts ↔ Valid (w.map Prod.fst) := by
  classical
  rw [DFA.mem_accepts]
  have he : VDFA.eval w = (w.map Prod.fst).foldl vstep 0 := by
    unfold DFA.eval DFA.evalFrom
    rw [List.foldl_map]
    rfl
  rw [he, foldl_vstep]
  by_cases hv : Valid (w.map Prod.fst)
  · simp only [hv, ↓reduceIte]
    simp only [iff_true]
    split_ifs <;> simp [VDFA]
  · simp only [hv, ↓reduceIte]
    simp only [iff_false]
    simp [VDFA]

/-- The pair word $\langle y, x\rangle$ has length $\max(\mathrm{len}(y), \mathrm{len}(x))$. -/
theorem length_encPairZ (y x : ℕ) : (encPairZ y x).length = max (zlen y) (zlen x) := by
  unfold encPairZ zlen
  rw [List.length_zip, length_padTo, length_padTo]
  omega

/-- The first components of $\langle y, x\rangle$ are $\mathrm{zd}(y)$ padded at the top with 0 up to that length. -/
theorem map_fst_encPairZ (y x : ℕ) :
    (encPairZ y x).map Prod.fst = zd y ++ List.replicate (max (zlen y) (zlen x) - zlen y) 0 := by
  unfold encPairZ
  rw [List.map_fst_zip]
  · rfl
  · simp only [length_padTo]; omega

/-- The second components of $\langle y, x\rangle$ are $\mathrm{zd}(x)$ padded at the top with 0 up to that length. -/
theorem map_snd_encPairZ (y x : ℕ) :
    (encPairZ y x).map Prod.snd = zd x ++ List.replicate (max (zlen y) (zlen x) - zlen x) 0 := by
  unfold encPairZ
  rw [List.map_snd_zip]
  · rfl
  · simp only [length_padTo]; omega

/-- Recover the pair word from its two tracks (the Zeckendorf version of `eq_encPair_of_tracks`). -/
theorem eq_encPairZ_of_tracks {y x : ℕ} {w : List (ℕ × ℕ)} {i j : ℕ}
    (h1 : w.map Prod.fst = zd y ++ List.replicate i 0)
    (h2 : w.map Prod.snd = zd x ++ List.replicate j 0)
    (hij : i = 0 ∨ j = 0) : w = encPairZ y x := by
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  simp only [List.length_map, List.length_append, List.length_replicate] at l1 l2
  have hL : max (zd y).length (zd x).length = w.length := by omega
  unfold encPairZ
  rw [hL]
  have e1 : padTo w.length (zd y) = w.map Prod.fst := by
    rw [h1, padTo]; congr 2; omega
  have e2 : padTo w.length (zd x) = w.map Prod.snd := by
    rw [h2, padTo]; congr 2; omega
  rw [e1, e2, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]

/-- On pair words, the product `prodV N` and `N` accept the same words. -/
theorem encPairZ_mem_prodV {τ : Type*} (N : DFA (ℕ × ℕ) τ) (y x : ℕ) :
    encPairZ y x ∈ (prodV N).accepts ↔ encPairZ y x ∈ N.accepts := by
  rw [prodV, AutoWFAccAux.interH_accepts]
  have : encPairZ y x ∈ VDFA.accepts := by
    rw [vdfa_accepts, map_fst_encPairZ]
    exact valid_append_replicate_zero (zd_valid y) _
  simp [this]

/-- The number of states of the product. -/
theorem card_prodV (τ : Type*) [Fintype τ] : Fintype.card (τ × Fin 3) = Fintype.card τ * 3 := by
  simp

end Collatz.Buchi.R3.H6
