import CollatzProof.Buchi.R3.F12.F1B1
import CollatzProof.Buchi.R3.F12.F1B2

/-!
# Module `F12.F1C` of `R3/F12` (`F12.f1_stage` and the iteration; assembly)

Proves `F12.f1_stage` and `F12.thm3k`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi Collatz.Buchi.TopShort

/-- `T n ≤ 2n`. -/
private lemma f1ac_T_le (n : ℕ) : T n ≤ 2 * n := by
  unfold T; split_ifs <;> omega

private lemma f1ac_T_iter_le (i : ℕ) : ∀ n, T^[i] n ≤ 2 ^ i * n := by
  induction i with
  | zero => intro n; simp
  | succ i ih =>
    intro n
    rw [Function.iterate_succ_apply']
    calc T (T^[i] n) ≤ 2 * T^[i] n := f1ac_T_le _
      _ ≤ 2 * (2 ^ i * n) := Nat.mul_le_mul_left 2 (ih n)
      _ = 2 ^ (i + 1) * n := by ring

/-- **`F12.f1_stage`** (the one-step lemma; assembled in module `F12.F1C` from `F12.f1_pin3`, `F12.min_rank`, `F12.common_length`, `F12.f1_land`, `F12.f1_ycons` and `F12.good_of_reach`). -/
theorem f1_stage {τ : Type*} [Fintype τ] {k : ℕ} (hk : NotPowTwo k) {B K : ℕ} (hK : 1 ≤ K)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N)
    (helig : ∀ x t, Eligible B K x t → R (T^[t] x) x) {p dstar : ℕ} (hp : 1 ≤ p)
    (hq : Recurrent (dstep N) (fun d => d < k) (topSt N k p)) (hd : Nat.Coprime dstar k) (hdk : dstar < k)
    {F : Finset ℕ} {w : List ℕ} (hF : WellFormed k B p dstar R F w) :
    ∃ x w', Good B x ∧ (∀ a ∈ F, a < x) ∧ (∀ a ∈ F, R x a) ∧ WellFormed k B p dstar R (insert x F) w' := by
  have hk2 : 2 ≤ k := hk.1
  have _ := hdk
  obtain ⟨g, hg⟩ := common_length (dstep N) (fun d => d < k) ⟨0, by omega⟩ hq
  obtain ⟨κ0, hκA, -, hκβ⟩ := min_rank (dstep N) (fun d => d < k) hq
  have hκ : MRProp N k p κ0.reverse := by
    refine ⟨fun d hd => hκA d (List.mem_reverse.mp hd), fun β hβ => ?_⟩
    obtain ⟨τ0, h1, h2⟩ := hκβ β hβ
    exact ⟨τ0, h1, by rw [List.reverse_reverse]; exact h2⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, ¬ 3 ∣ k → Pin3Prop N k p c0 := by
    by_cases h3 : 3 ∣ k
    · exact ⟨0, fun h => absurd h3 h⟩
    · obtain ⟨c0, hc⟩ := f1_pin3 hk2 h3 N hp hq
      exact ⟨c0, fun _ => hc⟩
  obtain ⟨p', R3, lx, j, Yx, Y0, Cx, hp', hlx3, hlx, h3k, hc0R, hR3, hYk, hY3, hland⟩ :=
    f1_land hk hK hN hp hq hd hg hF κ0.reverse hκ.1 c0
  obtain ⟨Cy, hy⟩ := f1_ycons hk hN hp hq hg hF hκ hc0 hp' hlx3 hlx h3k hc0R hYk hY3
  obtain ⟨y, f, hf, hyY, hyS, hynd, hyR, ⟨w'', hw''D, -, -, hyw⟩, hyT⟩ :=
    hy (Cy + Y0 + 3 * (Cx + Cy) + B)
  have hyY0 : Y0 ≤ y := by
    have h1 := f1ac_T_iter_le Cy y
    rw [hyT] at h1
    have h2 : 2 ^ Cy * 2 ^ Y0 ≤ 2 ^ Cy * y := by
      rw [← pow_add]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h1
    have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
    have h4 : Y0 < 2 ^ Y0 := Nat.lt_two_pow_self
    omega
  obtain ⟨x, t, hxt, hKt, htC, hxF, hxy⟩ := hland y hyY0 hyY hyS hynd
  have hgood : ∀ i, i ≤ t → Good B (T^[i] x) := by
    intro i hi
    refine good_of_reach (b := 1) (nb := 0) (f := f) (t := t - i + Cy) (C := Cx + Cy) le_rfl
      (by simp) rfl ?_ (by omega) (by omega) ?_
    · rw [← Function.iterate_add_apply, show t - i + Cy + i = Cy + t by omega,
        Function.iterate_add_apply, hxt, hyT, mul_one]
    · calc B < 2 ^ B := Nat.lt_two_pow_self
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRyx : R y x := by
    have := helig x t ⟨hKt, hgood⟩
    rwa [hxt] at this
  obtain ⟨hwD, hwF, hwh, hw3⟩ := hF
  have hylt : y < (p + 1) * k ^ (w ++ w'').length := by
    have h1 := Nat.ofDigits_lt_base_pow_length (by omega : 1 < k) (hwD.append hw''D)
    rw [hyw]
    unfold wv
    nlinarith
  refine ⟨x, w ++ w'', hgood 0 (Nat.zero_le _), fun a ha => (hxF a ha).1, fun a ha => (hxF a ha).2,
    hwD.append hw''D, ?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_insert] at ha
    rw [← hyw]
    rcases ha with rfl | ha
    · refine ⟨hgood 0 (Nat.zero_le _), ?_, hRyx⟩
      by_contra hcon
      replace hcon := not_lt.mp hcon
      have : (p + 1) * k ^ (w ++ w'').length ≤ a * (p + 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hcon
      omega
    · obtain ⟨hga, halt, -⟩ := hwF a ha
      refine ⟨hga, lt_of_lt_of_le halt (Nat.pow_le_pow_right (by omega) (by simp)), hyR a ha⟩
  · cases w with
    | nil => simp at hwh
    | cons d w => simpa using hwh
  · intro h3 hdiv
    rw [← hyw] at hdiv
    have hc1 := (hc0 h3).1
    have hm1 : y ≡ Yx [MOD 3] :=
      Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega : R3 ≠ 0)) (Nat.ModEq.of_mul_right lx hyY)
    have hm2 : Yx ≡ wv k w p [MOD 3] :=
      Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega : c0 ≠ 0)) (hY3 h3)
    have hm := hm1.trans hm2
    unfold Nat.ModEq at hm
    exact hw3 h3 (Nat.dvd_of_mod_eq_zero (by omega))

universe u in
/-- Assembly of `thm3k` (`F12.F1C`). -/
theorem thm3k : thm3k_stmt.{u} := by
  intro τ _ k hk B K hK R N hN helig
  have hk2 : 2 ≤ k := hk.1
  have hk3 : 3 ≤ k := by
    have h1 := hk.2 1
    rw [pow_one] at h1
    omega
  -- a prefix `p` reaching a recurrent state (append a word below 1)
  obtain ⟨s', ⟨n, v, hvA, -, hv⟩, hrec⟩ :=
    exists_recurrent (dstep N) (fun d => d < k) (topSt N k 1)
  have hvD : Dig k v.reverse := fun d hd => hvA d (List.mem_reverse.mp hd)
  have hp : 1 ≤ wv k v.reverse 1 := by
    unfold wv
    have := Nat.one_le_pow v.reverse.length k (by omega)
    omega
  have hps : topSt N k (wv k v.reverse 1) = s' := by
    rw [(topSt_wv hk2 N hvD le_rfl).1, List.reverse_reverse]
    exact hv
  have hq : Recurrent (dstep N) (fun d => d < k) (topSt N k (wv k v.reverse 1)) := hps ▸ hrec
  set p := wv k v.reverse 1 with hpdef
  -- the first pair `(∅, [1, δ1])`
  obtain ⟨δ1, hδ1, hδ1'⟩ : ∃ δ1, δ1 < 2 ∧ (¬ 3 ∣ k → ¬ 3 ∣ wv k [1, δ1] p) := by
    by_cases h3 : 3 ∣ k
    · exact ⟨0, by norm_num, fun h => absurd h3 h⟩
    · by_cases h0 : 3 ∣ wv k [1, 0] p
      · refine ⟨1, by norm_num, fun _ h1 => h3 ?_⟩
        have : wv k [1, 1] p = wv k [1, 0] p + k := by
          unfold wv; simp [Nat.ofDigits]; ring
        rw [this] at h1
        exact (Nat.dvd_add_right h0).mp h1
      · exact ⟨0, by norm_num, fun _ => h0⟩
  have hW0 : WellFormed k B p 1 R ∅ [1, δ1] := by
    refine ⟨?_, by simp, rfl, hδ1'⟩
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  -- iterating the one-step lemma
  let S := {Fw : Finset ℕ × List ℕ // WellFormed k B p 1 R Fw.1 Fw.2}
  have hstep : ∀ s : S, ∃ x w', Good B x ∧ (∀ a ∈ s.1.1, a < x) ∧ (∀ a ∈ s.1.1, R x a) ∧
      WellFormed k B p 1 R (insert x s.1.1) w' :=
    fun s => f1_stage hk hK hN helig hp hq (Nat.coprime_one_left k) (by omega) s.2
  choose X W' hX using hstep
  let nxt : S → S := fun s => ⟨(insert (X s) s.1.1, W' s), (hX s).2.2.2⟩
  let sq : ℕ → S := fun n => nxt^[n] ⟨(∅, [1, δ1]), hW0⟩
  have hsq : ∀ j, (sq (j + 1)).1.1 = insert (X (sq j)) (sq j).1.1 := by
    intro j
    show (nxt^[j + 1] _).1.1 = _
    rw [Function.iterate_succ_apply']
  have hmem : ∀ j i, i < j → X (sq i) ∈ (sq j).1.1 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rw [hsq j, Finset.mem_insert]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Or.inr (ih i h)
      · exact Or.inl (by rw [h])
  refine ⟨fun n => X (sq n), fun i j hij => (hX (sq j)).2.1 _ (hmem j i hij),
    fun n => (hX (sq n)).1, fun i j hij => (hX (sq j)).2.2.1 _ (hmem j i hij)⟩

end Collatz.Buchi.R3.F12
