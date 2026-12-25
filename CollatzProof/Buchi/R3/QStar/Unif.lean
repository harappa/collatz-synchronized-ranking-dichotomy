import CollatzProof.Buchi.R3.QStar.Common

/-!
# Upper bounds on $q^*(N, r)$: equivalence of the two forms (`unif_iff_stmt`)

"For each `r ≥ 1`, $q^*(N, r) \le q$ independently of $N$" (`qStarLe_stmt`) and "for each `r ≥ 1`, some `q`-state DFA
satisfies (ii) for every `N`" (`qUnif_stmt`) are equivalent.

Outline (the hard direction):
1. A DFA with `q' ≤ q` states can be embedded into `q` states without changing the relation (`padDFA`).
2. The relation `relOf 2 D` is determined by the start, the accepting set and the transitions on letters in `{0,1}²` alone (`code`, `decode`). There are finitely many such tuples.
3. (ii) is monotone in `N` (if it holds for a large `N`, it holds for smaller `N`; `qcond_mono`).
4. The tuples of the DFAs chosen for each `N` take finitely many values, so some tuple occurs for infinitely many `N`. The DFA of that tuple satisfies (ii) for every `N`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.QStar

open Collatz.Buchi

/-! ## (ii) is determined by the relation alone and is monotone in `N` -/

theorem qcond_congr {σ τ : Type*} {F : ℕ → ℕ} {k B N r : ℕ} {D : DFA (ℕ × ℕ) σ} {E : DFA (ℕ × ℕ) τ}
    (h : ∀ y x, relOf k D y x ↔ relOf k E y x) (hD : QCond F k B N r D) : QCond F k B N r E := by
  obtain ⟨h1, h2, h3⟩ := hD
  refine ⟨fun x hx => by rw [← h]; exact h1 x hx, fun x hx y hy z hz a b => ?_, fun n hn => ?_⟩
  · rw [← h] at a b ⊢; exact h2 x hx y hy z hz a b
  · obtain ⟨d, hd1, hd2, hd⟩ := h3 n hn
    exact ⟨d, hd1, hd2, (h _ _).1 hd⟩

theorem pn_mono {F : ℕ → ℕ} {k B N N' : ℕ} (hk : 1 ≤ k) (hN : N ≤ N') :
    PN F k B N ⊆ PN F k B N' := by
  rintro n ⟨h1, h2, h3⟩
  exact ⟨h1, lt_of_lt_of_le h2 (Nat.pow_le_pow_right hk hN), h3⟩

theorem sn_mono {F : ℕ → ℕ} {k B N N' r : ℕ} (hk : 1 ≤ k) (hN : N ≤ N') :
    SN F k B N r ⊆ SN F k B N' r := by
  rintro m (hm | ⟨n, hn, d, hd1, hd2, rfl⟩)
  · exact Or.inl (pn_mono hk hN hm)
  · exact Or.inr ⟨n, pn_mono hk hN hn, d, hd1, hd2, rfl⟩

theorem qcond_mono {σ : Type*} {F : ℕ → ℕ} {k B N N' r : ℕ} {D : DFA (ℕ × ℕ) σ} (hk : 1 ≤ k)
    (hN : N ≤ N') (hD : QCond F k B N' r D) : QCond F k B N r D := by
  obtain ⟨h1, h2, h3⟩ := hD
  exact ⟨fun x hx => h1 x (sn_mono hk hN hx),
    fun x hx y hy z hz => h2 x (sn_mono hk hN hx) y (sn_mono hk hN hy) z (sn_mono hk hN hz),
    fun n hn => h3 n (pn_mono hk hN hn)⟩

/-! ## 1. Embedding the states into `q` -/

/-- Embed a DFA with `q' ≤ q` states into `q` states (the added states go to the initial state and are not accepting). -/
def padDFA {q' q : ℕ} (hq : q' ≤ q) (D : DFA (ℕ × ℕ) (Fin q')) : DFA (ℕ × ℕ) (Fin q) where
  step s a := if h : s.val < q' then Fin.castLE hq (D.step ⟨s.val, h⟩ a) else Fin.castLE hq D.start
  start := Fin.castLE hq D.start
  accept := {s | ∃ h : s.val < q', (⟨s.val, h⟩ : Fin q') ∈ D.accept}

theorem padDFA_evalFrom {q' q : ℕ} (hq : q' ≤ q) (D : DFA (ℕ × ℕ) (Fin q')) :
    ∀ (w : List (ℕ × ℕ)) (s : Fin q'),
      (padDFA hq D).evalFrom (Fin.castLE hq s) w = Fin.castLE hq (D.evalFrom s w) := by
  intro w
  induction w with
  | nil => intro s; simp [DFA.evalFrom_nil]
  | cons a w ih =>
    intro s
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons, ← ih]
    congr 1
    simp [padDFA, s.isLt]

theorem padDFA_rel {q' q : ℕ} (hq : q' ≤ q) (D : DFA (ℕ × ℕ) (Fin q')) (k y x : ℕ) :
    relOf k D y x ↔ relOf k (padDFA hq D) y x := by
  unfold relOf
  rw [DFA.mem_accepts, DFA.mem_accepts]
  change _ ↔ (padDFA hq D).evalFrom (Fin.castLE hq D.start) _ ∈ (padDFA hq D).accept
  rw [padDFA_evalFrom]
  simp only [padDFA, Set.mem_setOf_eq, Fin.coe_castLE, Fin.is_lt, exists_true_left]
  exact Iff.rfl

/-! ## 2. The relation is determined by a finite tuple -/

/-- The tuple of a DFA: start, accepting set, and transitions on letters in `{0,1}²`. -/
abbrev Code (q : ℕ) : Type := Fin q × Set (Fin q) × (Fin q → Fin 2 → Fin 2 → Fin q)

def code {q : ℕ} (D : DFA (ℕ × ℕ) (Fin q)) : Code q :=
  (D.start, D.accept, fun s i j => D.step s (i.val, j.val))

def decode {q : ℕ} (c : Code q) : DFA (ℕ × ℕ) (Fin q) where
  step s a := c.2.2 s ⟨a.1 % 2, Nat.mod_lt _ (by norm_num)⟩ ⟨a.2 % 2, Nat.mod_lt _ (by norm_num)⟩
  start := c.1
  accept := c.2.1

theorem encPair_digits (y x : ℕ) : ∀ p ∈ encPair 2 y x, p.1 < 2 ∧ p.2 < 2 := by
  intro p hp
  unfold encPair at hp
  have h1 := List.of_mem_zip hp
  have hd : ∀ (n L : ℕ) (a : ℕ), a ∈ padTo L (Nat.digits 2 n) → a < 2 := by
    intro n L a ha
    unfold padTo at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact Nat.digits_lt_base (by norm_num) ha
    · rw [List.eq_of_mem_replicate ha]; norm_num
  exact ⟨hd _ _ _ h1.1, hd _ _ _ h1.2⟩

theorem decode_evalFrom {q : ℕ} (D : DFA (ℕ × ℕ) (Fin q)) :
    ∀ (w : List (ℕ × ℕ)), (∀ p ∈ w, p.1 < 2 ∧ p.2 < 2) →
      ∀ s, (decode (code D)).evalFrom s w = D.evalFrom s w := by
  intro w
  induction w with
  | nil => intro _ s; simp [DFA.evalFrom_nil]
  | cons a w ih =>
    intro hw s
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
    have ha := hw a List.mem_cons_self
    have e : (decode (code D)).step s a = D.step s a := by
      simp only [decode, code]
      rw [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt ha.2]
    rw [e]
    exact ih (fun p hp => hw p (List.mem_cons_of_mem a hp)) _

theorem decode_rel {q : ℕ} (D : DFA (ℕ × ℕ) (Fin q)) (y x : ℕ) :
    relOf 2 D y x ↔ relOf 2 (decode (code D)) y x := by
  unfold relOf
  rw [DFA.mem_accepts, DFA.mem_accepts]
  change _ ↔ (decode (code D)).evalFrom D.start _ ∈ D.accept
  rw [decode_evalFrom D _ (encPair_digits y x)]
  exact Iff.rfl

/-! ## 3. Equivalence -/

theorem qUnif_of_qStarLe {F : ℕ → ℕ} {q : ℕ} (h : qStarLe_stmt F q) : qUnif_stmt F q := by
  intro r hr
  -- choose a `q`-state DFA for each `N`
  have hN : ∀ N : ℕ, ∃ D : DFA (ℕ × ℕ) (Fin q), QCond F 2 2 N r D := by
    intro N
    obtain ⟨q', hq', D, hD⟩ := h r hr N
    exact ⟨padDFA hq' D, qcond_congr (padDFA_rel hq' D 2) hD⟩
  choose D hD using hN
  -- there are finitely many tuples
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (fun N => code (D N))
  refine ⟨decode c, fun N => ?_⟩
  obtain ⟨N', hmem, hlt⟩ : ∃ N' ∈ (fun N => code (D N)) ⁻¹' {c}, N < N' :=
    (Set.infinite_coe_iff.1 hc).exists_gt N
  have e : code (D N') = c := hmem
  have h1 : QCond F 2 2 N' r (decode c) := by
    rw [← e]; exact qcond_congr (decode_rel (D N')) (hD N')
  exact qcond_mono (by norm_num) (le_of_lt hlt) h1

theorem unif_iff : unif_iff_stmt :=
  fun _ _ => ⟨qStarLe_of_qUnif, qUnif_of_qStarLe⟩

end Collatz.Buchi.R3.QStar
