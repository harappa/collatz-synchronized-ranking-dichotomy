import CollatzProof.Buchi.R3.CFPump.U_GEN

/-!
# Implementation module `U_DICH`: repetition on a path

* Lifting of `HasSub` (`keep`, `append_left`, `append_right`, `expand_children`, `expand_siblings`, `self`, `mono`, `len_le`).
* `dich` (the pigeonhole core): in a forest `α ⇒ β`, with `V` the set of ancestors on the path,
  either $\lvert\beta\rvert \le \lvert\alpha\rvert\,b^{\#(N_0 \setminus V)}$, or a symbol of `V` appears as the root of a subtree, or there is a repetition on a path.
* `low` (the lowest repetition): either $\lvert\beta\rvert \le \lvert\alpha\rvert\,b^{m}$, or there is a repetition whose leaf string has length at most $b^{m+1}$.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.CFPump

variable {T : Type*} {g : ContextFreeGrammar T}

/-! ## §1 Constants -/

theorem mem_ntSet {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) : r.input ∈ ntSet g := by
  classical
  unfold ntSet
  convert Finset.mem_image_of_mem ContextFreeRule.input hr

theorem out_le_bnd {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) : r.output.length ≤ bnd g :=
  le_max_of_le_right (Finset.le_sup (f := fun r : ContextFreeRule T g.NT => r.output.length) hr)

theorem two_le_bnd : 2 ≤ bnd g := le_max_left _ _

theorem one_le_bnd_pow (k : ℕ) : 1 ≤ bnd g ^ k := Nat.one_le_pow _ _ (by have := @two_le_bnd T g; omega)

/-- One node: `A → r.output ⇒ γ`. -/
theorem Gen.node (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) {s : ℕ} {γ : List (Symbol T g.NT)}
    (h : Gen g s r.output γ) : Gen g (s + 1) [Symbol.nonterminal r.input] γ := by
  simpa using Gen.expand r hr h Gen.nil

/-! ## §2 Lifting `HasSub` -/

namespace HasSub

variable {P Q : g.NT → List (Symbol T g.NT) → ℕ → Prop}

theorem cast {s s' : ℕ} {α β : List (Symbol T g.NT)} (h : HasSub g P s α β) (e : s = s') :
    HasSub g P s' α β := e ▸ h

theorem mono (hPQ : ∀ B y t, P B y t → Q B y t) {s : ℕ} {α β : List (Symbol T g.NT)}
    (h : HasSub g P s α β) : HasSub g Q s α β := by
  obtain ⟨B, s₁, t, β₁, β₂, y, h1, hP, rfl, rfl⟩ := h
  exact ⟨B, s₁, t, β₁, β₂, y, h1, hPQ _ _ _ hP, rfl, rfl⟩

theorem keep (X : Symbol T g.NT) {s : ℕ} {α β : List (Symbol T g.NT)} (h : HasSub g P s α β) :
    HasSub g P s (X :: α) (X :: β) := by
  obtain ⟨B, s₁, t, β₁, β₂, y, h1, hP, rfl, rfl⟩ := h
  exact ⟨B, s₁, t, X :: β₁, β₂, y, by simpa using Gen.keep X h1, hP, by simp, rfl⟩

theorem append_right {s₁ s₂ : ℕ} {α₁ β₁ α₂ β₂ : List (Symbol T g.NT)} (h : HasSub g P s₁ α₁ β₁)
    (h₂ : Gen g s₂ α₂ β₂) : HasSub g P (s₁ + s₂) (α₁ ++ α₂) (β₁ ++ β₂) := by
  obtain ⟨B, a, t, γ₁, γ₂, y, h1, hP, rfl, rfl⟩ := h
  exact ⟨B, a + s₂, t, γ₁, γ₂ ++ β₂, y, by simpa using Gen.append h1 h₂, hP, by simp, by omega⟩

theorem append_left {s₁ s₂ : ℕ} {α₁ β₁ α₂ β₂ : List (Symbol T g.NT)} (h₁ : Gen g s₁ α₁ β₁)
    (h : HasSub g P s₂ α₂ β₂) : HasSub g P (s₁ + s₂) (α₁ ++ α₂) (β₁ ++ β₂) := by
  obtain ⟨B, a, t, γ₁, γ₂, y, h1, hP, rfl, rfl⟩ := h
  exact ⟨B, s₁ + a, t, β₁ ++ γ₁, γ₂, y, by simpa using Gen.append h₁ h1, hP, by simp, by omega⟩

theorem expand_children (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) {s₁ s₂ : ℕ}
    {α γ β : List (Symbol T g.NT)} (h : HasSub g P s₁ r.output γ) (h₂ : Gen g s₂ α β) :
    HasSub g P (s₁ + s₂ + 1) (Symbol.nonterminal r.input :: α) (γ ++ β) := by
  obtain ⟨B, a, t, γ₁, γ₂, y, h1, hP, rfl, rfl⟩ := h
  exact ⟨B, a + s₂ + 1, t, γ₁, γ₂ ++ β, y, by simpa using Gen.expand r hr h1 h₂, hP, by simp, by omega⟩

theorem expand_siblings (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) {s₁ s₂ : ℕ}
    {α γ β : List (Symbol T g.NT)} (h₁ : Gen g s₁ r.output γ) (h : HasSub g P s₂ α β) :
    HasSub g P (s₁ + s₂ + 1) (Symbol.nonterminal r.input :: α) (γ ++ β) := by
  obtain ⟨B, a, t, γ₁, γ₂, y, h1, hP, rfl, rfl⟩ := h
  exact ⟨B, s₁ + a + 1, t, γ ++ γ₁, γ₂, y, by simpa using Gen.expand r hr h₁ h1, hP, by simp, by omega⟩

/-- The node itself is a subtree. -/
theorem self (A : g.NT) {t s₂ : ℕ} {y α β : List (Symbol T g.NT)} (hP : P A y t) (h₂ : Gen g s₂ α β) :
    HasSub g P (t + s₂) (Symbol.nonterminal A :: α) (y ++ β) :=
  ⟨A, s₂, t, [], β, y, by simpa using Gen.keep _ h₂, hP, by simp, by omega⟩

/-- The leaf string of a subtree is no longer than the leaf string of the forest. -/
theorem len_le {s : ℕ} {α β : List (Symbol T g.NT)} (h : HasSub g P s α β) :
    HasSub g (fun B y t => P B y t ∧ y.length ≤ β.length) s α β := by
  obtain ⟨B, a, t, γ₁, γ₂, y, h1, hP, rfl, rfl⟩ := h
  exact ⟨B, a, t, γ₁, γ₂, y, h1, ⟨hP, by simp only [List.length_append]; omega⟩, rfl, rfl⟩

end HasSub

/-! ## §3 The pigeonhole core -/

/-- **`dich`**: a forest `α ⇒ β` (of size `s`) and the set `V` of ancestors on the path. If no root of a subtree lies in `V` and there is no repetition on a path,
then the length of the leaf string is at most $\lvert\alpha\rvert\,b^{\#(N_0 \setminus V)}$. -/
theorem dich [DecidableEq g.NT] {s : ℕ} {α β : List (Symbol T g.NT)} (h : Gen g s α β) :
    ∀ V : Finset g.NT, β.length ≤ α.length * bnd g ^ (ntSet g \ V).card ∨
      HasSub g (PAnc g V) s α β ∨ HasSub g (PRep g) s α β := by
  induction h with
  | nil => intro V; left; simp
  | @keep X s α β h ih =>
    intro V
    rcases ih V with hb | ha | hr
    · left
      have := @one_le_bnd_pow T g (ntSet g \ V).card
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · exact Or.inr (Or.inl (ha.keep X))
    · exact Or.inr (Or.inr (hr.keep X))
  | @expand r hr a₁ a₂ α γ β h₁ h₂ ih₁ ih₂ =>
    intro V
    by_cases hA : r.input ∈ V
    · refine Or.inr (Or.inl ?_)
      exact (HasSub.self r.input ⟨hA, Gen.node r hr h₁⟩ h₂).cast (by omega)
    · have hmem : r.input ∈ ntSet g \ V := Finset.mem_sdiff.mpr ⟨mem_ntSet hr, hA⟩
      rcases ih₁ (insert r.input V) with hb₁ | ⟨B, b₁, t, γ₁, γ₂, y, hc, ⟨hBV, hy⟩, rfl, rfl⟩ | hr₁
      · rcases ih₂ V with hb₂ | ha₂ | hr₂
        · left
          have hcard : (ntSet g \ insert r.input V).card + 1 = (ntSet g \ V).card := by
            rw [Finset.sdiff_insert, Finset.card_erase_of_mem hmem]
            have := Finset.card_pos.mpr ⟨_, hmem⟩
            omega
          have hγ : γ.length ≤ bnd g ^ (ntSet g \ V).card := by
            calc γ.length ≤ r.output.length * bnd g ^ (ntSet g \ insert r.input V).card := hb₁
              _ ≤ bnd g * bnd g ^ (ntSet g \ insert r.input V).card :=
                Nat.mul_le_mul_right _ (out_le_bnd hr)
              _ = bnd g ^ (ntSet g \ V).card := by rw [← hcard, pow_succ, mul_comm]
          simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        · exact Or.inr (Or.inl (HasSub.expand_siblings r hr h₁ ha₂))
        · exact Or.inr (Or.inr (HasSub.expand_siblings r hr h₁ hr₂))
      · rcases Finset.mem_insert.mp hBV with rfl | hBV'
        · -- the ancestor symbol `r.input` appeared in the forest of children: a repetition at this node
          refine Or.inr (Or.inr ?_)
          have hrep : PRep g r.input (γ₁ ++ y ++ γ₂) (b₁ + 1 + t) :=
            ⟨b₁ + 1, t, γ₁, γ₂, y, Gen.node r hr hc, by omega, hy, rfl, rfl⟩
          exact (HasSub.self r.input hrep h₂).cast (by omega)
        · exact Or.inr (Or.inl (HasSub.expand_children r hr
            ⟨B, b₁, t, γ₁, γ₂, y, hc, ⟨hBV', hy⟩, rfl, rfl⟩ h₂))
      · exact Or.inr (Or.inr (HasSub.expand_children r hr hr₁ h₂))

/-! ## §4 The lowest repetition -/

/-- **`low`**: in a forest `α ⇒ β`, either $\lvert\beta\rvert \le \lvert\alpha\rvert\,b^{m}$ ($m = \#N_0$), or there is a repetition whose leaf string has length at most $b^{m+1}$. -/
theorem low {s : ℕ} {α β : List (Symbol T g.NT)} (h : Gen g s α β) :
    β.length ≤ α.length * bnd g ^ (ntSet g).card ∨ HasSub g (PLow g) s α β := by
  classical
  induction h with
  | nil => left; simp
  | @keep X s α β h ih =>
    rcases ih with hb | hl
    · left
      have := @one_le_bnd_pow T g (ntSet g).card
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · exact Or.inr (hl.keep X)
  | @expand r hr a₁ a₂ α γ β h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with hb₁ | hl₁
    · rcases ih₂ with hb₂ | hl₂
      · by_cases hγ : γ.length ≤ bnd g ^ (ntSet g).card
        · left
          simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        · right
          rcases dich (Gen.node r hr h₁) ∅ with hb | ha | hrep
          · exfalso
            simp only [Finset.sdiff_empty, List.length_singleton, one_mul] at hb
            exact hγ hb
          · exfalso
            obtain ⟨B, _, _, _, _, _, _, ⟨hB, _⟩, _, _⟩ := ha
            simp at hB
          · have hγ' : γ.length ≤ bnd g ^ ((ntSet g).card + 1) := by
              calc γ.length ≤ r.output.length * bnd g ^ (ntSet g).card := hb₁
                _ ≤ bnd g * bnd g ^ (ntSet g).card := Nat.mul_le_mul_right _ (out_le_bnd hr)
                _ = bnd g ^ ((ntSet g).card + 1) := by rw [pow_succ, mul_comm]
            have h3 : HasSub g (PLow g) (a₁ + 1) [Symbol.nonterminal r.input] γ :=
              hrep.len_le.mono fun B y t hP => ⟨hP.1, hP.2.trans hγ'⟩
            exact (h3.append_right h₂).cast (by omega)
      · exact Or.inr (HasSub.expand_siblings r hr h₁ hl₂)
    · exact Or.inr (HasSub.expand_children r hr hl₁ h₂)

end Collatz.Buchi.R3.CFPump
