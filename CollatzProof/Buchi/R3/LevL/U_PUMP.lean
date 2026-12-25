/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: implementation of the module `U_PUMP`.
Proves `aligned_pump`. Written proof: steps 3 to 6 of the lemma of module `U_L4`
(the machine and digit part; the map is not involved). The model is the proof of `AutoWF2e.pump_top_val` in the existing `AutoWF2e.lean`.

Route: pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`) on the states after reading the word $W = \langle z, x\rangle_2$ at positions $a_0 + i\pi$
($0 \le i \le N$, $N$ = the number of states). For two positions $a < a + \Delta$ with equal states, the word $W_t = P Q^t R$ repeating the interval $Q$ between
them is accepted (`UPUMP.pump_mid`). The first track is a canonical digit sequence (its last letter is the leading 1 of $z$), and
the second track is the digits of $x$ followed by 0s ($a \ge \mathrm{len}(x)$), so $W_t = \langle z_t, x\rangle_2$ (`eq_encPair_of_tracks`).
The values follow from `Nat.ofDigits_append` and the fact that the first and second parts of a digit sequence give the remainder and the quotient
(`Nat.self_mod_pow_eq_ofDigits_take`, `Nat.self_div_pow_eq_ofDigits_drop`).
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.AutoWF2e

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace UPUMP

/-- For a deterministic machine, if the states at positions `a` and `a + Δ` agree, repeating the interval between them any number of times keeps acceptance. -/
lemma pump_mid {α σ : Type*} (M : DFA α σ) (w : List α) (a Δ : ℕ) (hacc : w ∈ M.accepts)
    (heq : M.evalFrom M.start (w.take a) = M.evalFrom M.start (w.take (a + Δ))) (t : ℕ) :
    w.take a ++ List.flatten (List.replicate t ((w.drop a).take Δ)) ++ w.drop (a + Δ) ∈ M.accepts := by
  set s := M.evalFrom M.start (w.take a) with hs
  have hloop : M.evalFrom s ((w.drop a).take Δ) = s := by
    rw [hs, ← DFA.evalFrom_of_append, ← List.take_add]
    exact heq.symm
  have hw : w = w.take (a + Δ) ++ w.drop (a + Δ) := (List.take_append_drop _ _).symm
  rw [DFA.mem_accepts] at hacc ⊢
  unfold DFA.eval at hacc ⊢
  rw [hw, DFA.evalFrom_of_append, ← heq] at hacc
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, ← hs, evalFrom_flatten_replicate M hloop]
  exact hacc

/-- The value of a repeated digit sequence: $\mathrm{val}(Q^t) = \mathrm{val}(Q)\sum_{l<t}2^{l\lvert Q\rvert}$. -/
lemma ofDigits_flatten_replicate (Q : List ℕ) : ∀ t : ℕ,
    Nat.ofDigits 2 (List.flatten (List.replicate t Q)) =
      Nat.ofDigits 2 Q * ∑ l ∈ Finset.range t, 2 ^ (l * Q.length) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, Nat.ofDigits_append, ih,
      Finset.sum_range_succ]
    have hlen : (List.flatten (List.replicate t Q)).length = t * Q.length := by
      simp [List.length_flatten, List.map_replicate]
    rw [hlen]
    ring

end UPUMP

/-- By pigeonhole on the states at positions $a_0, a_0 + \pi, \ldots, a_0 + N\pi$, pump the interval $[a, a + \Delta)$
($a \ge a_0$, $\pi \mid \Delta$) of the pair word $\langle z, x\rangle_2$. The formula for the value is the left half of the insertion identity in the written proof. -/
theorem aligned_pump {σ : Type} [Fintype σ] (𝒜 : DFA (ℕ × ℕ) σ) (x z a₀ π : ℕ) (hπ : 1 ≤ π)
    (hacc : encPair 2 z x ∈ 𝒜.accepts) (hx : R3.H2.bitLen x ≤ a₀)
    (hz : a₀ + Fintype.card σ * π < R3.H2.bitLen z) :
    ∃ a Δ : ℕ, a₀ ≤ a ∧ 1 ≤ Δ ∧ π ∣ Δ ∧ a + Δ ≤ a₀ + Fintype.card σ * π ∧
      ∃ zt : ℕ → ℕ, zt 1 = z ∧ (∀ t, encPair 2 (zt t) x ∈ 𝒜.accepts) ∧
        ∀ t, zt t = z % 2 ^ a + 2 ^ a * ((z / 2 ^ a) % 2 ^ Δ) * (∑ l ∈ Finset.range t, 2 ^ (l * Δ)) +
          2 ^ (a + t * Δ) * (z / 2 ^ (a + Δ)) := by
  classical
  set N := Fintype.card σ with hN
  set w := encPair 2 z x with hw
  set D := Nat.digits 2 z with hD
  set lz := D.length with hlz
  set lx := (Nat.digits 2 x).length with hlx
  have hbz : R3.H2.bitLen z = lz := rfl
  have hbx : R3.H2.bitLen x = lx := rfl
  rw [hbz] at hz
  rw [hbx] at hx
  have hmax : max lz lx = lz := by omega
  have hfst : w.map Prod.fst = D := by
    rw [hw, map_fst_encPair]; simp [← hD, ← hlz, ← hlx, hmax]
  have hsnd : w.map Prod.snd = Nat.digits 2 x ++ List.replicate (lz - lx) 0 := by
    rw [hw, map_snd_encPair]; simp [← hD, ← hlz, ← hlx, hmax]
  have hwlen : w.length = lz := by
    have := congrArg List.length hfst; simpa using this
  -- Pigeonhole
  let f : Fin (N + 1) → σ := fun i => 𝒜.evalFrom 𝒜.start (w.take (a₀ + i.val * π))
  obtain ⟨i₀, j₀, hij₀, hf₀⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [hN])
  obtain ⟨i, j, hlt, hfeq⟩ : ∃ i j : Fin (N + 1), i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hij₀ with h | h
    · exact ⟨i₀, j₀, h, hf₀⟩
    · exact ⟨j₀, i₀, h, hf₀.symm⟩
  have hij : i.val < j.val := hlt
  have hjN : j.val ≤ N := Nat.lt_succ_iff.mp j.isLt
  set a := a₀ + i.val * π with ha
  set Δ := (j.val - i.val) * π with hΔ
  have haΔ : a + Δ = a₀ + j.val * π := by
    rw [ha, hΔ, add_assoc, ← add_mul, Nat.add_sub_cancel' hij.le]
  have hΔpos : 1 ≤ Δ := by
    rw [hΔ]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hjπ : j.val * π ≤ N * π := Nat.mul_le_mul_right _ hjN
  have hbound : a + Δ ≤ a₀ + N * π := by omega
  have hlt_lz : a + Δ < lz := by omega
  have halx : lx ≤ a := by omega
  have heq : 𝒜.evalFrom 𝒜.start (w.take a) = 𝒜.evalFrom 𝒜.start (w.take (a + Δ)) := by
    rw [haΔ]; exact hfeq
  have hpump := UPUMP.pump_mid 𝒜 w a Δ hacc heq
  -- The pumped word
  let Wt : ℕ → List (ℕ × ℕ) := fun t =>
    w.take a ++ List.flatten (List.replicate t ((w.drop a).take Δ)) ++ w.drop (a + Δ)
  let DL : ℕ → List ℕ := fun t =>
    D.take a ++ List.flatten (List.replicate t ((D.drop a).take Δ)) ++ D.drop (a + Δ)
  have hWfst : ∀ t, (Wt t).map Prod.fst = DL t := by
    intro t
    simp only [Wt, DL, List.map_append, List.map_flatten, List.map_replicate, List.map_take,
      List.map_drop, hfst]
  -- The last letter of the first track
  have hz0 : z ≠ 0 := by
    intro h0; simp [hD, h0] at hlz; omega
  have hRne : D.drop (a + Δ) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this; omega
  obtain ⟨r', e, hre⟩ : ∃ r' e, D.drop (a + Δ) = r' ++ [e] := by
    rcases List.eq_nil_or_concat (D.drop (a + Δ)) with h | ⟨r', e, h⟩
    · exact absurd h hRne
    · exact ⟨r', e, by simpa using h⟩
  have hDlt : ∀ d ∈ D, d < 2 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have he0 : e ≠ 0 := by
    have hDe : D = (D.take (a + Δ) ++ r') ++ [e] := by
      rw [List.append_assoc, ← hre, List.take_append_drop]
    have hl : (Nat.digits 2 z).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hz0) = e := by
      have : Nat.digits 2 z = (D.take (a + Δ) ++ r') ++ [e] := hDe
      simp [this]
    rw [← hl]
    exact Nat.getLast_digit_ne_zero 2 hz0
  have he2 : e < 2 := hDlt e (by rw [← List.take_append_drop (a + Δ) D, hre]; simp)
  have hDLsplit : ∀ t, DL t =
      (D.take a ++ List.flatten (List.replicate t ((D.drop a).take Δ)) ++ r') ++ [e] := by
    intro t; simp only [DL, hre, List.append_assoc]
  have hDLlt : ∀ t, ∀ d ∈ D.take a ++ List.flatten (List.replicate t ((D.drop a).take Δ)) ++ r', d < 2 := by
    intro t d hd
    apply hDlt
    simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hd
    rcases hd with (hd | ⟨l, ⟨-, rfl⟩, hd⟩) | hd
    · exact List.mem_of_mem_take hd
    · exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
    · have : d ∈ D.drop (a + Δ) := by rw [hre]; exact List.mem_append_left _ hd
      exact List.mem_of_mem_drop this
  set zt : ℕ → ℕ := fun t => Nat.ofDigits 2 (DL t) with hzt
  have hdig : ∀ t, Nat.digits 2 (zt t) = DL t := by
    intro t
    simp only [hzt]
    rw [hDLsplit t]
    exact digits_ofDigits_of_last (by norm_num) _ e (hDLlt t) he2 he0
  -- The second track
  have hsnd0 : ∀ p ∈ w.drop a, p.2 = 0 := by
    intro p hp
    have h1 : (w.drop a).map Prod.snd = List.replicate (lz - lx - (a - lx)) 0 := by
      rw [List.map_drop, hsnd, List.drop_append, List.drop_eq_nil_of_le (by omega),
        List.nil_append, List.drop_replicate]
    have : p.2 ∈ (w.drop a).map Prod.snd := List.mem_map_of_mem hp
    rw [h1] at this
    exact List.eq_of_mem_replicate this
  have hsndP : (w.take a).map Prod.snd = Nat.digits 2 x ++ List.replicate (a - lx) 0 := by
    rw [List.map_take, hsnd, List.take_append, List.take_of_length_le (by omega),
      List.take_replicate]
    congr 2; omega
  have hWsnd : ∀ t, ∃ k, (Wt t).map Prod.snd = Nat.digits 2 x ++ List.replicate k 0 := by
    intro t
    set Z := List.replicate (a - lx) 0 ++
      (List.flatten (List.replicate t (((w.drop a).take Δ).map Prod.snd)) ++ (w.drop (a + Δ)).map Prod.snd)
      with hZ
    refine ⟨Z.length, ?_⟩
    have hZr : Z = List.replicate Z.length 0 := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, ?_⟩
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact List.eq_of_mem_replicate hb
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨l, hl, hbl⟩ := List.mem_flatten.mp hb
        rw [List.eq_of_mem_replicate hl] at hbl
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hbl
        exact hsnd0 p (List.mem_of_mem_take hp)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
        apply hsnd0 p
        have : w.drop (a + Δ) = (w.drop a).drop Δ := by rw [List.drop_drop]
        rw [this] at hp
        exact List.mem_of_mem_drop hp
    rw [← hZr]
    simp only [Wt, List.map_append, List.map_flatten, List.map_replicate, hsndP, hZ,
      List.append_assoc]
  have hWenc : ∀ t, Wt t = encPair 2 (zt t) x := by
    intro t
    obtain ⟨k, hk⟩ := hWsnd t
    have h1 : (Wt t).map Prod.fst = Nat.digits 2 (zt t) ++ List.replicate 0 0 := by
      rw [hWfst t, hdig t]; simp
    exact eq_encPair_of_tracks h1 hk (Or.inl rfl)
  -- Values
  have hlenPa : (D.take a).length = a := by simp; omega
  have hlenQ : ((D.drop a).take Δ).length = Δ := by simp; omega
  have hmodA : z % 2 ^ a = Nat.ofDigits 2 (D.take a) := Nat.self_mod_pow_eq_ofDigits_take a z (by norm_num)
  have hdivA : z / 2 ^ a = Nat.ofDigits 2 (D.drop a) := Nat.self_div_pow_eq_ofDigits_drop a z (by norm_num)
  have hdivAD : z / 2 ^ (a + Δ) = Nat.ofDigits 2 (D.drop (a + Δ)) :=
    Nat.self_div_pow_eq_ofDigits_drop (a + Δ) z (by norm_num)
  have hβ : (z / 2 ^ a) % 2 ^ Δ = Nat.ofDigits 2 ((D.drop a).take Δ) := by
    rw [hdivA]
    exact Nat.ofDigits_mod_pow_eq_ofDigits_take Δ (by norm_num) _
      (fun l hl => hDlt l (List.mem_of_mem_drop hl))
  refine ⟨a, Δ, by omega, hΔpos, Dvd.intro_left _ rfl, hbound, zt, ?_, ?_, ?_⟩
  · -- zt 1 = z
    show Nat.ofDigits 2 (DL 1) = z
    have : DL 1 = D := by
      simp only [DL, List.replicate_one, List.flatten_singleton]
      rw [← List.take_add, List.take_append_drop]
    rw [this, hD, Nat.ofDigits_digits]
  · intro t
    rw [← hWenc t]
    exact hpump t
  · intro t
    show Nat.ofDigits 2 (DL t) = _
    simp only [DL]
    rw [List.append_assoc, Nat.ofDigits_append, Nat.ofDigits_append, UPUMP.ofDigits_flatten_replicate,
      hlenPa, hlenQ, hmodA, hβ, hdivAD]
    have hlenF : (List.flatten (List.replicate t ((D.drop a).take Δ))).length = t * Δ := by
      simp [List.length_flatten, List.map_replicate, hlenQ]
    rw [hlenF, pow_add]
    ring

end Collatz.Buchi.R3.LevL
