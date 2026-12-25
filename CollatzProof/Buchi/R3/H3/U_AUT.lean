import CollatzProof.Buchi.R3.H3.Defs

/-!
# Module `U_AUT` of `R3/H3`: implementation of the stage label $c'$ and of the lexicographic product of $c'$ and $\prec_2$ (from the written proof)

Source: the proof of corollary `H3.r6bar` in the written proof.

Outline:
* A given machine `N : DFA _ τ` (`τ : Type u`) is moved to `Fin` states by `DFA.reindex (Fintype.equivFin τ)`
  (to put it into `l4_Rec` of `R3/F34/Order.lean`).
* A predicate on the left track is obtained by pulling back a machine for the right track by `DFA.comap Prod.swap` (`encPair_swap`).
* A one-track machine reading words of the form `0^q D 0^p` (`D` the digits of `c`, `k ∤ c`) recognizes $\{k^q c\}$, and
  $Z$ is a finite union over odd $\mu$ with $B_\mu \le X_0$ and $r < e$ ($c = 2^r B_\mu$, $k = 2^e$).
* $x \bmod 3$ is `l4_rec_mod`. The product is a finite union over the $3 \times 3$ values.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H3

open Collatz.Buchi

universe u v

namespace UAUT

open Collatz.Buchi.R3.F34

/-! ## Recognition lemmas -/

/-- A given machine moved to states in `Type`. -/
theorem rec_of_dfa {τ : Type u} [Fintype τ] {k : ℕ} {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ}
    (hN : RelRecognizedBy k R N) : l4_Rec k R :=
  ⟨Fin (Fintype.card τ), inferInstance, DFA.reindex (Fintype.equivFin τ) N, fun y x => by
    rw [DFA.accepts_reindex]; exact hN y x⟩

/-- From a predicate on the right track to a predicate on the left track. -/
theorem rec_swap {k : ℕ} {p : ℕ → Prop} (h : l4_Rec k (fun _ x => p x)) :
    l4_Rec k (fun y _ => p y) := by
  obtain ⟨σ, hσ, N, hN⟩ := h
  refine ⟨σ, hσ, N.comap Prod.swap, fun y x => ?_⟩
  rw [DFA.mem_accepts, DFA.eval_comap, encPair_swap]
  exact hN x y

theorem rec_true (k : ℕ) : l4_Rec k (fun _ _ => True) :=
  l4_rec_congr (fun _ _ => by simp) (l4_rec_not (l4_rec_false k))

/-! ## The machine for words of the form `0^q D 0^p` -/

/-- One step. State `some i`: `i` digits of `D` have been read (`i = 0` means inside the leading run of 0s). `none` is the dead state. -/
def patStep (D : List ℕ) : Option (Fin (D.length + 1)) → ℕ → Option (Fin (D.length + 1))
  | none, _ => none
  | some i, d =>
    if h : i.val < D.length then
      (if d = D[i.val] then some ⟨i.val + 1, by omega⟩
       else if i.val = 0 ∧ d = 0 then some i else none)
    else (if d = 0 then some i else none)

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem patStep_lt (D : List ℕ) (i : Fin (D.length + 1)) (hlt : i.val < D.length) (d : ℕ) :
    patStep D (some i) d = (if d = D[i.val] then some ⟨i.val + 1, by omega⟩
       else if i.val = 0 ∧ d = 0 then some i else none) := by
  simp [patStep, hlt]

theorem patStep_ge (D : List ℕ) (i : Fin (D.length + 1)) (hge : ¬ i.val < D.length) (d : ℕ) :
    patStep D (some i) d = (if d = 0 then some i else none) := by
  simp [patStep, hge]

/-- A run on one track. -/
def patRun (D : List ℕ) (s : Option (Fin (D.length + 1))) (l : List ℕ) :
    Option (Fin (D.length + 1)) :=
  l.foldl (patStep D) s

/-- A machine that reads only the right track (`x`). -/
def patDFA (D : List ℕ) : DFA (ℕ × ℕ) (Option (Fin (D.length + 1))) where
  step s p := patStep D s p.2
  start := some ⟨0, by omega⟩
  accept := {some (Fin.last _)}

theorem patDFA_evalFrom (D : List ℕ) (w : List (ℕ × ℕ)) (s : Option (Fin (D.length + 1))) :
    (patDFA D).evalFrom s w = patRun D s (w.map Prod.snd) := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih =>
    rw [DFA.evalFrom_cons, ih]
    rfl

theorem patRun_cons (D : List ℕ) (s : Option (Fin (D.length + 1))) (d : ℕ) (l : List ℕ) :
    patRun D s (d :: l) = patRun D (patStep D s d) l := rfl

theorem patRun_append (D : List ℕ) (s : Option (Fin (D.length + 1))) (l m : List ℕ) :
    patRun D s (l ++ m) = patRun D (patRun D s l) m := by
  simp [patRun, List.foldl_append]

theorem patRun_none (D : List ℕ) (l : List ℕ) : patRun D none l = none := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [patRun_cons]; exact ih

theorem patRun_last_zeros (D : List ℕ) (p : ℕ) :
    patRun D (some (Fin.last _)) (List.replicate p 0) = some (Fin.last _) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, patRun_cons]
    have : patStep D (some (Fin.last _)) 0 = some (Fin.last _) := by
      simp [patStep]
    rw [this, ih]

theorem patRun_start_zeros (D : List ℕ) (hD : ∀ h : 0 < D.length, D[0] ≠ 0) (q : ℕ)
    (l : List ℕ) :
    patRun D (some ⟨0, by omega⟩) (List.replicate q 0 ++ l) = patRun D (some ⟨0, by omega⟩) l := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ, List.cons_append, patRun_cons]
    have : patStep D (some ⟨0, by omega⟩) 0 = some ⟨0, by omega⟩ := by
      by_cases h : 0 < D.length
      · rw [patStep_lt D _ h, ite_f (fun e => hD h e.symm), ite_t ⟨rfl, rfl⟩]
      · rw [patStep_ge D _ h, ite_t rfl]
    rw [this, ih]

theorem patRun_drop (D : List ℕ) (p : ℕ) :
    ∀ n i (hi : i ≤ D.length), D.length - i = n →
      patRun D (some ⟨i, by omega⟩) (D.drop i ++ List.replicate p 0) = some (Fin.last _) := by
  intro n
  induction n with
  | zero =>
    intro i hi hn
    have hiL : i = D.length := by omega
    subst hiL
    rw [List.drop_length, List.nil_append]
    exact patRun_last_zeros D p
  | succ n ih =>
    intro i hi hn
    have hlt : i < D.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.cons_append, patRun_cons]
    have : patStep D (some ⟨i, by omega⟩) D[i] = some ⟨i + 1, by omega⟩ := by
      simp [patStep, hlt]
    rw [this]
    exact ih (i + 1) (by omega) (by omega)

/-- The shape of accepted words. -/
theorem patRun_shape (D : List ℕ) :
    ∀ (l : List ℕ) (i : Fin (D.length + 1)), patRun D (some i) l = some (Fin.last _) →
      ∃ q p, l = List.replicate q 0 ++ D.drop i.val ++ List.replicate p 0 ∧ (0 < i.val → q = 0) := by
  intro l
  induction l with
  | nil =>
    intro i h
    have hi : i = Fin.last _ := by simpa [patRun] using h
    subst hi
    exact ⟨0, 0, by simp, fun _ => rfl⟩
  | cons d l ih =>
    intro i h
    rw [patRun_cons] at h
    by_cases hlt : i.val < D.length
    · by_cases hd : d = D[i.val]
      · have hs : patStep D (some i) d = some ⟨i.val + 1, by omega⟩ := by
          rw [patStep_lt D i hlt, ite_t hd]
        rw [hs] at h
        obtain ⟨q, p, hl, hq⟩ := ih _ h
        have hq0 : q = 0 := hq (by simp)
        subst hq0
        refine ⟨0, p, ?_, fun _ => rfl⟩
        subst hl
        rw [hd]
        simp only [List.replicate_zero, List.nil_append]
        conv => rhs; rw [List.drop_eq_getElem_cons hlt]
        rfl
      · by_cases hz : i.val = 0 ∧ d = 0
        · have hs : patStep D (some i) d = some i := by
            rw [patStep_lt D i hlt, ite_f hd, ite_t hz]
          rw [hs] at h
          obtain ⟨q, p, hl, -⟩ := ih _ h
          refine ⟨q + 1, p, ?_, fun h0 => absurd hz.1 (by omega)⟩
          rw [hl, hz.2, List.replicate_succ]
          simp
        · have hs : patStep D (some i) d = none := by
            rw [patStep_lt D i hlt, ite_f hd, ite_f hz]
          rw [hs, patRun_none] at h
          exact absurd h (by simp)
    · by_cases hd : d = 0
      · have hs : patStep D (some i) d = some i := by
          rw [patStep_ge D i hlt, ite_t hd]
        rw [hs] at h
        obtain ⟨q, p, hl, -⟩ := ih _ h
        have hdrop : D.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        refine ⟨0, q + p + 1, ?_, fun _ => rfl⟩
        rw [hl, hdrop, hd]
        simp only [List.append_nil, List.nil_append, List.replicate_zero,
          List.replicate_append_replicate, List.replicate_succ]
      · have hs : patStep D (some i) d = none := by
          rw [patStep_ge D i hlt, ite_f hd]
        rw [hs, patRun_none] at h
        exact absurd h (by simp)

/-- $\{k^q c : q \ge 0\}$ ($c \ge 1$, $k \nmid c$) is recognized in base `k` (right track). -/
theorem rec_pat {k : ℕ} (hk : 2 ≤ k) (c : ℕ) (hc : 0 < c) (hck : c % k ≠ 0) :
    l4_Rec k (fun _ x => ∃ q, x = k ^ q * c) := by
  set D := Nat.digits k c with hDdef
  have hD : ∀ h : 0 < D.length, D[0] ≠ 0 := by
    intro h
    have e : Nat.digits k c = (c % k) :: Nat.digits k (c / k) := Nat.digits_def' (by omega) hc
    have : D[0] = c % k := by simp only [hDdef, e, List.getElem_cons_zero]
    rw [this]; exact hck
  refine ⟨_, inferInstance, patDFA D, fun y x => ?_⟩
  rw [DFA.mem_accepts]
  unfold DFA.eval
  rw [patDFA_evalFrom, map_snd_encPair]
  change patRun D (some ⟨0, by omega⟩) _ ∈ ({some (Fin.last _)} : Set _) ↔ _
  rw [Set.mem_singleton_iff]
  set r := max (Nat.digits k y).length (Nat.digits k x).length - (Nat.digits k x).length
  constructor
  · intro h
    obtain ⟨q, p, hl, -⟩ := patRun_shape D _ _ h
    refine ⟨q, ?_⟩
    have := congrArg (Nat.ofDigits k) hl
    rw [Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits, Nat.ofDigits_append_replicate_zero,
      Nat.ofDigits_append, Nat.ofDigits_replicate_zero, List.length_replicate] at this
    simpa [hDdef, Nat.ofDigits_digits] using this
  · rintro ⟨q, rfl⟩
    rw [Nat.digits_base_pow_mul (by omega) hc, ← hDdef, List.append_assoc, patRun_start_zeros D hD]
    simpa using patRun_drop D r D.length 0 (by omega) (by omega)

/-- Constant predicates. -/
theorem rec_const (k : ℕ) (P : Prop) : l4_Rec k (fun _ _ => P) := by
  by_cases h : P
  · exact l4_rec_congr (fun _ _ => by simp [h]) (rec_true k)
  · exact l4_rec_congr (fun _ _ => by simp [h]) (l4_rec_false k)

theorem two_le_pow (e : ℕ) (he : 1 ≤ e) : 2 ≤ 2 ^ e := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he

theorem mersenne_pos (μ : ℕ) (hμ : Odd μ) : 1 ≤ 2 ^ μ - 1 := by
  have hμ1 : 1 ≤ μ := by obtain ⟨t, rfl⟩ := hμ; omega
  have := two_le_pow μ hμ1
  omega

theorem not_dvd_aux (e r μ : ℕ) (hr : r < e) (hμ : Odd μ) : (2 ^ r * (2 ^ μ - 1)) % 2 ^ e ≠ 0 := by
  intro h
  have hdvd : 2 ^ e ∣ 2 ^ r * (2 ^ μ - 1) := Nat.dvd_of_mod_eq_zero h
  rw [show e = r + (e - r) by omega, pow_add] at hdvd
  have h2 : 2 ^ (e - r) ∣ 2 ^ μ - 1 := (Nat.mul_dvd_mul_iff_left (by positivity)).mp hdvd
  have h3 : 2 ∣ 2 ^ μ - 1 := (dvd_pow_self 2 (by omega : e - r ≠ 0)).trans h2
  have hμ1 : 1 ≤ μ := by obtain ⟨t, rfl⟩ := hμ; omega
  have h5 : 2 ^ μ = 2 * 2 ^ (μ - 1) := by rw [← pow_succ']; congr 1; omega
  have h4 : 1 ≤ 2 ^ (μ - 1) := Nat.one_le_two_pow
  rw [h5] at h3
  omega

theorem inZ_iff (e : ℕ) (he : 1 ≤ e) (X0 x : ℕ) : inZ X0 x ↔
    ∃ μ, μ < X0 + 1 ∧ ((Odd μ ∧ 2 ^ μ - 1 ≤ X0) ∧
      ∃ r, r < e ∧ ∃ q, x = (2 ^ e) ^ q * (2 ^ r * (2 ^ μ - 1))) := by
  constructor
  · rintro ⟨μ, j, hμ, hX, rfl⟩
    refine ⟨μ, ?_, ⟨hμ, hX⟩, j % e, Nat.mod_lt _ (by omega), j / e, ?_⟩
    · have := Nat.lt_two_pow_self (n := μ); omega
    · rw [← mul_assoc, ← pow_mul, ← pow_add, Nat.div_add_mod]
  · rintro ⟨μ, -, ⟨hμ, hX⟩, r, -, q, rfl⟩
    exact ⟨μ, e * q + r, hμ, hX, by rw [pow_add, pow_mul, mul_assoc]⟩

/-- $Z$ is recognized in base $2^e$ (right track). -/
theorem rec_Z {e : ℕ} (he : 1 ≤ e) (X0 : ℕ) : l4_Rec (2 ^ e) (fun _ x => inZ X0 x) := by
  have hk := two_le_pow e he
  have h := l4_rec_bigor (k := 2 ^ e) (fun μ _ x => (Odd μ ∧ 2 ^ μ - 1 ≤ X0) ∧
      ∃ r, r < e ∧ ∃ q, x = (2 ^ e) ^ q * (2 ^ r * (2 ^ μ - 1))) (X0 + 1) (fun μ _ => by
    by_cases hc : Odd μ ∧ 2 ^ μ - 1 ≤ X0
    · have hin := l4_rec_bigor (k := 2 ^ e)
        (fun r _ x => ∃ q, x = (2 ^ e) ^ q * (2 ^ r * (2 ^ μ - 1))) e
        (fun r hr => rec_pat hk _ (Nat.mul_pos (by positivity) (mersenne_pos μ hc.1))
          (not_dvd_aux e r μ hr hc.1))
      exact l4_rec_congr (fun y x => by simp only [hc, true_and]) hin
    · exact l4_rec_congr (fun y x => by simp only [hc, false_and]) (l4_rec_false _))
  exact l4_rec_congr (fun y x => (inZ_iff e he X0 x).symm) h

theorem cfun_eq_iff (X0 x c : ℕ) : cfun X0 x = c ↔
    (x % 3 = 0 ∧ c = 2) ∨ (¬ x % 3 = 0 ∧ (inZ X0 x ∧ c = 0)) ∨
      (¬ x % 3 = 0 ∧ (¬ inZ X0 x ∧ c = 1)) := by
  by_cases h3 : x % 3 = 0
  · rw [cfun_of_mod X0 x h3]
    exact ⟨fun h => Or.inl ⟨h3, h.symm⟩,
      fun h => by rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega⟩
  · by_cases hZ : inZ X0 x
    · rw [cfun_of_Z X0 x h3 hZ]
      exact ⟨fun h => Or.inr (Or.inl ⟨h3, hZ, h.symm⟩),
        fun h => by rcases h with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ <;> first | omega | exact absurd hZ h⟩
    · rw [cfun_of_not X0 x h3 hZ]
      exact ⟨fun h => Or.inr (Or.inr ⟨h3, hZ, h.symm⟩),
        fun h => by rcases h with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩ <;> first | omega | exact absurd h hZ⟩

/-- "$c'(x) = c$" is recognized in base $2^e$ (right track). -/
theorem rec_c {e : ℕ} (he : 1 ≤ e) (X0 c : ℕ) : l4_Rec (2 ^ e) (fun _ x => cfun X0 x = c) := by
  have hk := two_le_pow e he
  have hm := l4_rec_mod hk (Q := 3) (by norm_num) 0 (by norm_num)
  have hZ := rec_Z he X0
  refine l4_rec_congr (fun y x => (cfun_eq_iff X0 x c).symm) ?_
  exact l4_rec_or (l4_rec_and hm (rec_const _ _))
    (l4_rec_or (l4_rec_and (l4_rec_not hm) (l4_rec_and hZ (rec_const _ _)))
      (l4_rec_and (l4_rec_not hm) (l4_rec_and (l4_rec_not hZ) (rec_const _ _))))

/-! ## `c'` and `T` -/

theorem inZ_odd_le (X0 x : ℕ) (hZ : inZ X0 x) (hx : x % 2 = 1) : x ≤ X0 := by
  obtain ⟨μ, j, -, hX, rfl⟩ := hZ
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hX
  · exfalso
    have : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, mul_assoc, Nat.mul_mod_right] at hx
    omega

theorem inZ_half (X0 x : ℕ) (hZ : inZ X0 x) (hx : X0 < x) : inZ X0 (x / 2) := by
  obtain ⟨μ, j, hμ, hX, rfl⟩ := hZ
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp at hx; omega
  · refine ⟨μ, j - 1, hμ, hX, ?_⟩
    have : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]

theorem cfun_le_one (X0 x : ℕ) (h3 : x % 3 ≠ 0) : cfun X0 x ≤ 1 := by
  unfold cfun; split_ifs <;> omega

end UAUT

open UAUT

/-- AUT-1: the product $\prec'$ is $2^e$-automatic (least-significant-digit alignment). The state type is `Type` (the given `N` is in `Type u`). -/
theorem rec_lex {τ : Type u} [Fintype τ] {e : ℕ} (he : 1 ≤ e) (X0 : ℕ)
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy (2 ^ e) R N) :
    ∃ (σ : Type) (_ : Fintype σ) (N' : DFA (ℕ × ℕ) σ), RelRecognizedBy (2 ^ e)
      (fun y x => cfun X0 y < cfun X0 x ∨ (cfun X0 y = cfun X0 x ∧ R y x)) N' := by
  have hR : Collatz.Buchi.R3.F34.l4_Rec (2 ^ e) R := rec_of_dfa hN
  have hcell : ∀ a b : ℕ, Collatz.Buchi.R3.F34.l4_Rec (2 ^ e) (fun y x =>
      cfun X0 y = a ∧ (cfun X0 x = b ∧ (a < b ∨ (a = b ∧ R y x)))) := fun a b =>
    Collatz.Buchi.R3.F34.l4_rec_and (rec_swap (rec_c he X0 a))
      (Collatz.Buchi.R3.F34.l4_rec_and (rec_c he X0 b)
        (Collatz.Buchi.R3.F34.l4_rec_or (rec_const _ _)
          (Collatz.Buchi.R3.F34.l4_rec_and (rec_const _ _) hR)))
  have hbig := Collatz.Buchi.R3.F34.l4_rec_bigor (k := 2 ^ e) (fun a y x => ∃ b, b < 3 ∧
      (cfun X0 y = a ∧ (cfun X0 x = b ∧ (a < b ∨ (a = b ∧ R y x))))) 3
    (fun a _ => Collatz.Buchi.R3.F34.l4_rec_bigor (k := 2 ^ e) (fun b y x =>
      cfun X0 y = a ∧ (cfun X0 x = b ∧ (a < b ∨ (a = b ∧ R y x))))  3 (fun b _ => hcell a b))
  refine Collatz.Buchi.R3.F34.l4_rec_congr (fun y x => ?_) hbig
  constructor
  · rintro ⟨a, -, b, -, rfl, rfl, h⟩; exact h
  · intro h
    exact ⟨cfun X0 y, by have := cfun_le_two X0 y; omega, cfun X0 x,
      by have := cfun_le_two X0 x; omega, rfl, rfl, h⟩

/-- AUT-2: `c'` does not increase along `T` (`x > X0`). -/
theorem cfun_T_le (X0 x : ℕ) (hx : X0 < x) : cfun X0 (T x) ≤ cfun X0 x := by
  by_cases h3 : x % 3 = 0
  · rw [cfun_of_mod X0 x h3]; exact cfun_le_two _ _
  · by_cases h2 : x % 2 = 0
    · have hT : T x = x / 2 := by simp [T, h2]
      rw [hT]
      have h3' : x / 2 % 3 ≠ 0 := by omega
      by_cases hZ : inZ X0 x
      · rw [cfun_of_Z X0 x h3 hZ, cfun_of_Z X0 _ h3' (inZ_half X0 x hZ hx)]
      · rw [cfun_of_not X0 x h3 hZ]; exact cfun_le_one _ _ h3'
    · have hT : T x = (3 * x + 1) / 2 := by simp [T, h2]
      rw [hT]
      have h3' : (3 * x + 1) / 2 % 3 ≠ 0 := by omega
      have hZ : ¬ inZ X0 x := fun hZ => by have := inZ_odd_le X0 x hZ (by omega); omega
      rw [cfun_of_not X0 x h3 hZ]; exact cfun_le_one _ _ h3'

end Collatz.Buchi.R3.H3
