import CollatzProof.Buchi.R3.F12.Defs

/-!
# Module `F12.F0A` of `R3/F12` (automata)

Proves five theorems on automata (`rev_accepts`, `pres`, `topSt_wv`, `exists_recurrent`, `common_length`) used by the other modules of `R3/F12`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi Collatz.Buchi.TopShort

/-! ## Auxiliary lemmas (names beginning with `f0a_`) -/

/-- Reading of the reversed machine from an arbitrary state. -/
lemma f0a_rev_evalFrom {τ : Type*} (N : DFA (ℕ × ℕ) τ) (S : Set τ) (w : List (ℕ × ℕ)) :
    (revDFA N).evalFrom S w = {q | N.evalFrom q w.reverse ∈ S} := by
  induction w generalizing S with
  | nil => ext q; simp [DFA.evalFrom_nil]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih]
    ext q
    simp only [Set.mem_setOf_eq, List.reverse_cons, DFA.evalFrom_append_singleton]
    rfl

lemma f0a_dsteps {τ : Type*} (N : DFA (ℕ × ℕ) τ) (S : Set τ) (w : List ℕ) :
    dsteps N S w = {q | N.evalFrom q (w.reverse.map (fun d => (d, 0))) ∈ S} := by
  have : dsteps N S w = (revDFA N).evalFrom S (w.map (fun d => (d, 0))) := by
    induction w generalizing S with
    | nil => rfl
    | cons a w ih =>
      simp only [dsteps, List.foldl_cons, List.map_cons, DFA.evalFrom_cons] at ih ⊢
      exact ih _
  rw [this, f0a_rev_evalFrom, List.map_reverse]

lemma f0a_topSt {τ : Type*} (N : DFA (ℕ × ℕ) τ) (k u : ℕ) :
    topSt N k u = {q | N.evalFrom q ((Nat.digits k u).map (fun d => (d, 0))) ∈ N.accept} := by
  rw [topSt, f0a_dsteps, List.reverse_reverse]
  rfl

lemma f0a_wv_cons (k d : ℕ) (w : List ℕ) (u : ℕ) : wv k (d :: w) u = d + k * wv k w u := by
  simp only [wv, List.length_cons, Nat.ofDigits_cons, pow_succ]
  ring

lemma f0a_digits_wv {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hw : Dig k w) {u : ℕ} (hu : 1 ≤ u) :
    Nat.digits k (wv k w u) = w ++ Nat.digits k u ∧ 1 ≤ wv k w u := by
  induction w with
  | nil => simp [wv, hu]
  | cons d w ih =>
    have hd : d < k := hw d (by simp)
    have hw' : Dig k w := fun x hx => hw x (by simp [hx])
    obtain ⟨h1, h2⟩ := ih hw'
    rw [f0a_wv_cons, Nat.digits_add k (by omega) d _ hd (Or.inr (by omega)), h1]
    refine ⟨rfl, ?_⟩
    nlinarith

lemma f0a_encPair_wv {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hw : Dig k w) {u X : ℕ} (hu : 1 ≤ u)
    (hXw : X < k ^ w.length) :
    encPair k (wv k w u) X =
      List.zip w (padTo w.length (Nat.digits k X)) ++ (Nat.digits k u).map (fun d => (d, 0)) := by
  obtain ⟨h1, -⟩ := f0a_digits_wv hk hw hu
  have hX : (Nat.digits k X).length ≤ w.length := (Nat.digits_length_le_iff (by omega) X).mpr hXw
  have hpl : (padTo w.length (Nat.digits k X)).length = w.length := by
    rw [length_padTo]; omega
  symm
  apply eq_encPair_of_tracks (i := 0) (j := w.length - (Nat.digits k X).length + (Nat.digits k u).length)
  · rw [List.map_append, List.map_fst_zip (by omega), h1]
    simp [Function.comp_def]
  · rw [List.map_append, List.map_snd_zip (by omega), padTo, List.append_assoc]
    rw [List.replicate_add]
    simp [Function.comp_def, List.map_const']
  · left; rfl

section reach

variable {σ α : Type*} (δ : σ → α → σ) (A : α → Prop)

lemma f0a_reachIn_zero (s : σ) : ReachIn δ A s 0 s := ⟨[], by simp, rfl, rfl⟩

lemma f0a_reachIn_trans {s t r : σ} {n m : ℕ} (h1 : ReachIn δ A s n t) (h2 : ReachIn δ A t m r) :
    ReachIn δ A s (n + m) r := by
  obtain ⟨w1, hw1, hl1, he1⟩ := h1
  obtain ⟨w2, hw2, hl2, he2⟩ := h2
  refine ⟨w1 ++ w2, ?_, by simp [hl1, hl2], by rw [List.foldl_append, he1, he2]⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hw1 a ha
  · exact hw2 a ha

lemma f0a_reach_refl (s : σ) : Reach δ A s s := ⟨0, f0a_reachIn_zero δ A s⟩

lemma f0a_reach_trans {s t r : σ} (h1 : Reach δ A s t) (h2 : Reach δ A t r) : Reach δ A s r := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, f0a_reachIn_trans δ A hn hm⟩

lemma f0a_reachIn_mul {s : σ} {n : ℕ} (h : ReachIn δ A s n s) (c : ℕ) : ReachIn δ A s (c * n) s := by
  induction c with
  | zero => simpa using f0a_reachIn_zero δ A s
  | succ c ih =>
    have := f0a_reachIn_trans δ A ih h
    rwa [Nat.succ_mul]

end reach

/-! ## Interface lemmas -/

/-- **`F12.rev_accepts`** (determinization of the reversal). The proof is about 20 lines (induction with `DFA.evalFrom_append_singleton`). -/
theorem rev_accepts {τ : Type*} (N : DFA (ℕ × ℕ) τ) (w : List (ℕ × ℕ)) :
    w ∈ (revDFA N).accepts ↔ w.reverse ∈ N.accepts := by
  rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, f0a_rev_evalFrom]
  rfl

/-- **`F12.pres`**: if $s(u) = s(p)$ and $1 \le X < k^{\lvert\omega\rvert}$, then
$R(X, \omega(p)) \iff R(X, \omega(u))$ (in Lean's orientation, `R (wv k w u) X ↔ R (wv k w p) X`). -/
theorem pres {τ : Type*} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) {w : List ℕ} (hw : Dig k w) {u p X : ℕ} (hu : 1 ≤ u) (hp : 1 ≤ p)
    (hX : 1 ≤ X) (hXw : X < k ^ w.length) (hs : topSt N k u = topSt N k p) :
    R (wv k w u) X ↔ R (wv k w p) X := by
  rw [← hN, ← hN, f0a_encPair_wv hk hw hu hXw, f0a_encPair_wv hk hw hp hXw, DFA.mem_accepts,
    DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
  have e : ∀ v q, N.evalFrom q ((Nat.digits k v).map (fun d => (d, 0))) ∈ N.accept ↔
      q ∈ topSt N k v := by
    intro v q; rw [f0a_topSt]; rfl
  rw [e, e, hs]

/-- **`F12.topSt`**: the state of a number obtained by appending a word below $u$ (`u ≥ 1`), and the reading on the state side of "begins with $p$". -/
theorem topSt_wv {τ : Type*} {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ) {w : List ℕ} (hw : Dig k w)
    {u : ℕ} (hu : 1 ≤ u) :
    topSt N k (wv k w u) = dsteps N (topSt N k u) w.reverse ∧ nd k (wv k w u) = nd k u + w.length := by
  obtain ⟨h1, -⟩ := f0a_digits_wv hk hw hu
  refine ⟨?_, ?_⟩
  · rw [f0a_topSt, f0a_dsteps, f0a_topSt, h1, List.reverse_reverse]
    ext q
    simp only [Set.mem_setOf_eq, List.map_append, DFA.evalFrom_of_append]
  · simp only [nd, h1, List.length_append]; omega

/-- **`F12.exists_recurrent`**: in a finite transition system, a recurrent state is reachable from every state. -/
theorem exists_recurrent {σ α : Type*} [Finite σ] (δ : σ → α → σ) (A : α → Prop) (s : σ) :
    ∃ s', Reach δ A s s' ∧ Recurrent δ A s' := by
  have hfin : ∀ x : σ, {t | Reach δ A x t}.Finite := fun _ => Set.toFinite _
  suffices H : ∀ n, ∀ s : σ, {t | Reach δ A s t}.ncard = n → ∃ s', Reach δ A s s' ∧ Recurrent δ A s' from
    H _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    by_cases hrec : Recurrent δ A s
    · exact ⟨s, f0a_reach_refl δ A s, hrec⟩
    · simp only [Recurrent, not_forall] at hrec
      obtain ⟨s'', h1, h2⟩ := hrec
      have hsub : {t | Reach δ A s'' t} ⊂ {t | Reach δ A s t} := by
        refine ⟨fun t ht => f0a_reach_trans δ A h1 ht, fun hh => h2 ?_⟩
        exact hh (f0a_reach_refl δ A s)
      have hlt := Set.ncard_lt_ncard hsub (hfin s)
      obtain ⟨s', h3, h4⟩ := ih _ (hs ▸ hlt) s'' rfl
      exact ⟨s', f0a_reach_trans δ A h1 h3, h4⟩

/-- **`F12.common_length`**: a recurrent `s0` has a `g` satisfying `LoopGen`
(a generator of the subgroup of `ℤ` generated by the loop lengths). The theory of periods, cyclic classes and Frobenius numbers is not used
(it suffices that the set of loop lengths is an additive submonoid, together with `Int.subgroup_cyclic`). -/
theorem common_length {σ α : Type*} [Finite σ] (δ : σ → α → σ) (A : α → Prop) (hA : ∃ a, A a)
    {s0 : σ} (hrec : Recurrent δ A s0) : ∃ g, LoopGen δ A s0 g := by
  classical
  obtain ⟨a, ha⟩ := hA
  have hstep : ReachIn δ A s0 1 (δ s0 a) := ⟨[a], by simp [ha], rfl, rfl⟩
  obtain ⟨m, hm⟩ := hrec _ ⟨1, hstep⟩
  have hP0 : ReachIn δ A s0 (1 + m) s0 := f0a_reachIn_trans δ A hstep hm
  have hex : ∃ d, 0 < d ∧ ∃ Q, ReachIn δ A s0 Q s0 ∧ ReachIn δ A s0 (Q + d) s0 :=
    ⟨1 + m, by omega, 0, f0a_reachIn_zero δ A s0, by simpa using hP0⟩
  obtain ⟨hgpos, Q1, hQ1, hP1⟩ := Nat.find_spec hex
  have hmin : ∀ d, 0 < d → ∀ Q, ReachIn δ A s0 Q s0 → ReachIn δ A s0 (Q + d) s0 →
      Nat.find hex ≤ d :=
    fun d hd Q hQ hQd => Nat.find_min' hex ⟨hd, Q, hQ, hQd⟩
  generalize Nat.find hex = g at hgpos hP1 hmin
  -- (a) every loop length is a multiple of g
  have hdvd : ∀ n, ReachIn δ A s0 n s0 → g ∣ n := by
    intro P hP
    obtain ⟨q, r, hrg, hPr⟩ : ∃ q r, r < g ∧ P = g * q + r :=
      ⟨P / g, P % g, Nat.mod_lt _ hgpos, (Nat.div_add_mod P g).symm⟩
    by_cases hr0 : r = 0
    · exact ⟨q, by omega⟩
    · have hA1 : ReachIn δ A s0 (q * (Q1 + g)) s0 := f0a_reachIn_mul δ A hP1 q
      have hB1 : ReachIn δ A s0 (P + q * Q1) s0 :=
        f0a_reachIn_trans δ A hP (f0a_reachIn_mul δ A hQ1 q)
      have heq : P + q * Q1 = q * (Q1 + g) + r := by rw [hPr]; ring
      rw [heq] at hB1
      have := hmin r (by omega) _ hA1 hB1
      omega
  -- every sufficiently large multiple of g is a loop length
  obtain ⟨q1, hq1⟩ := hdvd Q1 hQ1
  have hlarge : ∀ c, q1 * q1 ≤ c → ReachIn δ A s0 (c * g) s0 := by
    intro c hc
    rcases Nat.eq_zero_or_pos q1 with h0 | hpos
    · have : ReachIn δ A s0 g s0 := by simpa [hq1, h0] using hP1
      exact f0a_reachIn_mul δ A this c
    · obtain ⟨a', b', hb', hc'⟩ : ∃ a' b', b' < q1 ∧ c = q1 * a' + b' :=
        ⟨c / q1, c % q1, Nat.mod_lt _ hpos, (Nat.div_add_mod c q1).symm⟩
      have hab : b' ≤ a' := by
        by_contra h
        have h := Nat.lt_of_not_le h
        have : q1 * a' + b' < q1 * q1 := by nlinarith
        omega
      have e : c * g = (a' - b') * Q1 + b' * (Q1 + g) := by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
        subst hc'
        rw [hq1, Nat.add_sub_cancel_left]
        ring
      rw [e]
      exact f0a_reachIn_trans δ A (f0a_reachIn_mul δ A hQ1 _) (f0a_reachIn_mul δ A hP1 _)
  -- (b) common length
  refine ⟨g, hgpos, hdvd, ?_⟩
  intro t ht B0
  obtain ⟨mt, hmt⟩ := ht
  have hback : ∀ s' : σ, ∃ r, Reach δ A s0 s' → ReachIn δ A s' r s0 := by
    intro s'
    by_cases h : Reach δ A s0 s'
    · obtain ⟨r, hr⟩ := hrec s' h
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose rr hrr using hback
  have := Fintype.ofFinite σ
  refine ⟨(q1 * q1 + Finset.univ.sup rr + B0) * g + mt, ?_, ?_⟩
  · nlinarith
  · rintro s' ⟨n, hgn, hn⟩
    have hr := hrr s' ⟨n, hn⟩
    have hgr : g ∣ rr s' := (Nat.dvd_add_right hgn).mp (hdvd _ (f0a_reachIn_trans δ A hn hr))
    obtain ⟨j, hj⟩ := hgr
    have hjR : j ≤ Finset.univ.sup rr := by
      have h1 : rr s' ≤ Finset.univ.sup rr := Finset.le_sup (Finset.mem_univ s')
      have h2 : j ≤ g * j := Nat.le_mul_of_pos_left j hgpos
      omega
    have hloop := hlarge (q1 * q1 + Finset.univ.sup rr + B0 - j) (by omega)
    have hfin := f0a_reachIn_trans δ A (f0a_reachIn_trans δ A hr hloop) hmt
    convert hfin using 1
    rw [hj]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show j ≤ q1 * q1 + Finset.univ.sup rr + B0 by omega)
    rw [he, Nat.add_sub_cancel_left]
    ring

end Collatz.Buchi.R3.F12
