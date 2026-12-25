/-
Implementation of the module `U_Trap` (no markers of gaps in the proofs).
The counting lemma and the trapping lemma (a bottom class all of whose outputs are $\gamma$) of the written proof.

Route (auxiliary lemmas in the namespace `…Z01.UTrap`):
* `count_good` (the counting lemma): let $G_s(L)$ be the number of good words from each `s ∈ S`. Splitting into a first block $u$ of length $n := \lvert Q\rvert$ and
  the rest $w$ (`Fin.appendEquiv`), a good run has $u$ good and $w$ good from the state after $u$ (which stays in `S`).
  The block obtained by extending a bad word of `hkill` (of length at most $n$) to $n$ digits is not good, so there are at most $2^n - 1$ good blocks.
  By induction $G_s(hn) \le (2^n-1)^h$, and summing over `S`, $n(2^n-1)^h$. The finer form "$2^n - 2^{n - \lvert w_s\rvert}$" of the written proof is not used.
* `trap_of_mon` (the trapping lemma): by the lemmas of the module `U_Lam`, $\xi_\mu = g^\mu(x_1) \in \Lambda$, with denominator $3^{\mu+v}b_0$.
  `S` is the set of states visited infinitely often by the run of $\xi$. All states from $e_2$ on lie in `S`
  (the maximum of the last visits of the finitely many states). Two points $s, p$ of `S` are connected by a path along the run, which shrinks to length at most $\lvert Q\rvert - 1$ by pigeonhole
  (instead of "a path within the strongly connected component" of the written proof; the shrunk path need not stay in `S`: the bad transition $(p, b)$ is read last, so
  the word is not good anyway). By the lemma on windows (module `U_Win`) and the periodicity of the digits, every word of length $\ell = h\lvert Q\rvert$ occurs after $\max(e, e_2)$,
  and the run read from there is good. If `S` had a bad transition, by the counting lemma there would be at most $\lvert Q\rvert(2^{\lvert Q\rvert}-1)^h < 2^\ell$
  good words, a contradiction. $h := \lvert Q\rvert(2^{\lvert Q\rvert}-1) + 1$ (from the Bernoulli-type inequality $a^h(a+h) \le a(a+1)^h$).
-/
import CollatzProof.Buchi.R3.Z01.Defs
import CollatzProof.Buchi.R3.Z01.U_Lam
import CollatzProof.Buchi.R3.Z01.U_Win

set_option autoImplicit false

namespace Collatz.Buchi.R3.Z01

open Collatz.Buchi

universe u v

namespace UTrap

section Gen
variable {Q : Type u} {Γ : Type v} (M : LTrans Q Γ)

theorem runFrom_append : ∀ (q : Q) (a b : List Bool), M.runFrom q (a ++ b) = M.runFrom (M.runFrom q a) b
  | _, [], _ => rfl
  | q, x :: a, b => runFrom_append (M.step q x) a b

theorem goodRun_append (S : Set Q) (γ : Γ) : ∀ (q : Q) (a b : List Bool),
    GoodRun M S γ q (a ++ b) ↔ GoodRun M S γ q a ∧ GoodRun M S γ (M.runFrom q a) b
  | q, [], b => by simp [GoodRun, LTrans.runFrom]
  | q, x :: a, b => by
    simp only [List.cons_append, GoodRun, LTrans.runFrom]
    rw [goodRun_append S γ (M.step q x) a b]
    tauto

theorem runFrom_mem (S : Set Q) (γ : Γ) : ∀ (q : Q) (a : List Bool), q ∈ S → GoodRun M S γ q a →
    M.runFrom q a ∈ S
  | _, [], hq, _ => hq
  | q, x :: a, _, h => runFrom_mem S γ (M.step q x) a h.1 h.2.2

/-- A path along the run on an infinite input. -/
theorem runFrom_range (s : ℕ → Bool) (i : ℕ) : ∀ L,
    M.runFrom (stState M s i) ((List.range L).map (fun k => s (i + k))) = stState M s (i + L)
  | 0 => rfl
  | L + 1 => by
    rw [List.range_succ, List.map_append, runFrom_append, runFrom_range s i L]
    rfl

/-- Pigeonhole: a path shrinks to length at most $\lvert Q\rvert - 1$. -/
theorem exists_short [Fintype Q] (q p : Q) (w : List Bool) (hw : M.runFrom q w = p) :
    ∃ w', M.runFrom q w' = p ∧ w'.length < Fintype.card Q := by
  induction hL : w.length using Nat.strong_induction_on generalizing w with
  | _ L ih =>
    by_cases hlt : L < Fintype.card Q
    · exact ⟨w, hw, hL ▸ hlt⟩
    · have hcard : Fintype.card Q < Fintype.card (Fin (L + 1)) := by simp; omega
      obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (L + 1) => M.runFrom q (w.take k)) hcard
      have hcut : ∀ i j : ℕ, i < j → j ≤ L → M.runFrom q (w.take i) = M.runFrom q (w.take j) →
          ∃ w', M.runFrom q w' = p ∧ w'.length < Fintype.card Q := by
        intro i j hij hjL he
        have h1 : M.runFrom q (w.take i ++ w.drop j) = p := by
          rw [runFrom_append, he, ← runFrom_append, List.take_append_drop]; exact hw
        have h2 : (w.take i ++ w.drop j).length < L := by
          simp only [List.length_append, List.length_take, List.length_drop]; omega
        exact ih _ h2 _ h1 rfl
      have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hxy' with h | h
      · exact hcut x y h (by omega) hf
      · exact hcut y x h (by omega) hf.symm

/-- If the tail of the run stays in `S` and the output is `γ`, the finite words read from the tail are good. -/
theorem good_of_tail (s : ℕ → Bool) (S : Set Q) (γ : Γ) {e e2 : ℕ}
    (hS : ∀ i, e2 ≤ i → stState M s i ∈ S) (hγ : ∀ i, e ≤ i → stOut M s i = some γ) :
    ∀ L p, e ≤ p → e2 ≤ p → GoodRun M S γ (stState M s p) (List.ofFn (fun i : Fin L => s (p + i)))
  | 0, _, _, _ => by simp [GoodRun]
  | L + 1, p, h1, h2 => by
    rw [List.ofFn_succ]
    have ih := good_of_tail s S γ hS hγ L (p + 1) (by omega) (by omega)
    have e1 : (fun i : Fin L => s (p + ((Fin.succ i : Fin (L + 1)) : ℕ))) =
        (fun i : Fin L => s (p + 1 + i)) := by
      funext i; congr 1; simp only [Fin.val_succ]; omega
    simp only [Fin.val_zero, add_zero]
    rw [e1]
    exact ⟨hS (p + 1) (by omega), hγ p h1, ih⟩

/-- Extend a word of length at most `n` to `n` digits. -/
theorem ofFn_getD (w : List Bool) {n : ℕ} (hw : w.length ≤ n) :
    List.ofFn (fun i : Fin n => w.getD i false) = w ++ List.replicate (n - w.length) false := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    rw [List.getElem_ofFn, List.getElem_append]
    split_ifs with h
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ i)]

/-! ### Counting -/

open Classical in
/-- The number of good words of length `L` from `s`. -/
noncomputable def G (S : Set Q) (γ : Γ) (s : Q) (L : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin L → Bool => GoodRun M S γ s (List.ofFn v))).card

open Classical in
/-- Split at the first block. -/
theorem G_add_le (S : Set Q) (γ : Γ) {s : Q} (hs : s ∈ S) (n m K : ℕ)
    (hK : ∀ t ∈ S, G M S γ t m ≤ K) :
    G M S γ s (n + m) ≤
      (Finset.univ.filter (fun u : Fin n → Bool => GoodRun M S γ s (List.ofFn u))).card * K := by
  unfold G
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul]
  rw [← (Fin.appendEquiv n m).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro u _
  have hsplit : ∀ y : Fin m → Bool, GoodRun M S γ s (List.ofFn ((Fin.appendEquiv n m) (u, y))) ↔
      GoodRun M S γ s (List.ofFn u) ∧ GoodRun M S γ (M.runFrom s (List.ofFn u)) (List.ofFn y) := by
    intro y
    rw [show List.ofFn ((Fin.appendEquiv n m) (u, y)) = List.ofFn u ++ List.ofFn y from
      List.ofFn_fin_append u y, goodRun_append]
  by_cases hu : GoodRun M S γ s (List.ofFn u)
  · have hmem := runFrom_mem M S γ s (List.ofFn u) hs hu
    have h1 := hK _ hmem
    unfold G at h1
    rw [Finset.card_filter] at h1
    rw [ite_eq_left hu, one_mul]
    refine le_trans (Finset.sum_le_sum ?_) h1
    intro y _
    by_cases hP : GoodRun M S γ s (List.ofFn ((Fin.appendEquiv n m) (u, y)))
    · rw [ite_eq_left hP, ite_eq_left ((hsplit y).mp hP).2]
    · rw [ite_eq_right hP]; exact Nat.zero_le _
  · rw [ite_eq_right hu, zero_mul]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro y _
    rw [ite_eq_right (fun hP => hu ((hsplit y).mp hP).1)]

end Gen

section Card
variable {Q : Type u} {Γ : Type v} [Fintype Q] (M : LTrans Q Γ)

open Classical in
/-- There are at most $2^n - 1$ good blocks (there is at least one block obtained by extending a bad word). -/
theorem card_first_le (S : Set Q) (γ : Γ) {s : Q}
    (hk : ∃ w : List Bool, w.length ≤ Fintype.card Q ∧ ¬ GoodRun M S γ s w) :
    (Finset.univ.filter (fun u : Fin (Fintype.card Q) → Bool => GoodRun M S γ s (List.ofFn u))).card ≤
      2 ^ Fintype.card Q - 1 := by
  obtain ⟨w, hw, hbad⟩ := hk
  have hss : Finset.univ.filter (fun u : Fin (Fintype.card Q) → Bool => GoodRun M S γ s (List.ofFn u)) ⊂
      Finset.univ := by
    rw [Finset.filter_ssubset]
    refine ⟨fun i => w.getD i false, Finset.mem_univ _, ?_⟩
    rw [ofFn_getD w hw, goodRun_append]
    exact fun h => hbad h.1
  have := Finset.card_lt_card hss
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  omega

open Classical in
theorem G_le (S : Set Q) (γ : Γ)
    (hkill : ∀ s ∈ S, ∃ w : List Bool, w.length ≤ Fintype.card Q ∧ ¬ GoodRun M S γ s w) :
    ∀ h : ℕ, ∀ s ∈ S, G M S γ s (h * Fintype.card Q) ≤ (2 ^ Fintype.card Q - 1) ^ h
  | 0 => by
    intro s _
    unfold G
    rw [pow_zero]
    refine le_trans (Finset.card_filter_le _ _) ?_
    simp
  | h + 1 => by
    intro s hs
    rw [show (h + 1) * Fintype.card Q = Fintype.card Q + h * Fintype.card Q by ring]
    refine le_trans (G_add_le M S γ hs _ _ _ (G_le S γ hkill h)) ?_
    rw [pow_succ, mul_comm ((2 ^ Fintype.card Q - 1) ^ h)]
    exact Nat.mul_le_mul_right _ (card_first_le M S γ (hkill s hs))

/-- Bernoulli type: $a^h(a+h) \le a(a+1)^h$. -/
theorem bern (a : ℕ) : ∀ h, a ^ h * (a + h) ≤ a * (a + 1) ^ h
  | 0 => by simp
  | h + 1 => by
    have ih := bern a h
    have h1 : a * (a + (h + 1)) ≤ (a + 1) * (a + h) := by nlinarith
    calc a ^ (h + 1) * (a + (h + 1)) = a ^ h * (a * (a + (h + 1))) := by ring
      _ ≤ a ^ h * ((a + 1) * (a + h)) := Nat.mul_le_mul_left _ h1
      _ = (a + 1) * (a ^ h * (a + h)) := by ring
      _ ≤ (a + 1) * (a * (a + 1) ^ h) := Nat.mul_le_mul_left _ ih
      _ = a * (a + 1) ^ (h + 1) := by ring

/-- If $h := n(2^n-1) + 1$, then $n(2^n-1)^h < 2^{hn}$. -/
theorem count_lt {n : ℕ} (hn : 1 ≤ n) :
    n * (2 ^ n - 1) ^ (n * (2 ^ n - 1) + 1) < 2 ^ ((n * (2 ^ n - 1) + 1) * n) := by
  set a := 2 ^ n - 1 with ha
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have ha1 : 1 ≤ a := by omega
  have hpow : 2 ^ ((n * a + 1) * n) = (a + 1) ^ (n * a + 1) := by
    rw [mul_comm, pow_mul, ha, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ n)]
  rw [hpow]
  have hb := bern a (n * a + 1)
  have hapos : 0 < a ^ (n * a + 1) := Nat.pos_of_ne_zero (by positivity)
  have h3 : a * (n * a ^ (n * a + 1)) < a ^ (n * a + 1) * (a + (n * a + 1)) := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h3 hb)

end Card

end UTrap

/-! ## Module `U_Trap` (from the bottom): the counting lemma and the trapping lemma of the written proof -/

section Trap
variable {Q : Type u} {Γ : Type v} [Fintype Q] [DecidableEq Γ]

open UTrap Classical in
/-- The counting lemma of the written proof. Each `s ∈ S` has a word of length at most `|Q|` that is not good. -/
theorem count_good (M : LTrans Q Γ) (S : Set Q) (γ : Γ)
    (hkill : ∀ s ∈ S, ∃ w : List Bool, w.length ≤ Fintype.card Q ∧ ¬ GoodRun M S γ s w) (h : ℕ) :
    Nat.card {v : Fin (h * Fintype.card Q) → Bool // ∃ s ∈ S, GoodRun M S γ s (List.ofFn v)} ≤
      Fintype.card Q * (2 ^ Fintype.card Q - 1) ^ h := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set L := h * Fintype.card Q
  have hsub : Finset.univ.filter (fun v : Fin L → Bool => ∃ s ∈ S, GoodRun M S γ s (List.ofFn v)) ⊆
      (Finset.univ.filter (fun s : Q => s ∈ S)).biUnion
        (fun s => Finset.univ.filter (fun v : Fin L → Bool => GoodRun M S γ s (List.ofFn v))) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨s, hs, hg⟩ := hv
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s, hs, hg⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  have hb : ∀ s ∈ Finset.univ.filter (fun s : Q => s ∈ S), G M S γ s L ≤ (2 ^ Fintype.card Q - 1) ^ h := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact G_le M S γ hkill h s hs
  refine le_trans (Finset.sum_le_sum hb) ?_
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) (by simp))

open UTrap Classical in
/-- The trapping lemma of the written proof. -/
theorem trap_of_mon (M : LTrans Q Γ) {X0 : ℕ} (hM : MonLam M false X0)
    (hU : RunsUnbounded M false) : Trap M false := by
  -- the lemmas `inLam_nonempty` and `inLam_chain`: a point of $\Lambda$, and the chain with powers of 3 accumulated in the denominator
  obtain ⟨x0, hx0, hL0⟩ := inLam_nonempty M hU
  obtain ⟨x1, hx1, _, h3x, hchain⟩ := inLam_chain M hM hx0 hL0
  obtain ⟨v, b0, hb03, hbfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd x1.den_nz 3 (by norm_num)
  have hb0odd : b0 % 2 = 1 := by
    have h := hx1
    unfold OddDen at h
    rw [hbfac] at h
    rcases Nat.mod_two_eq_zero_or_one b0 with h0 | h0
    · rw [Nat.mul_mod, h0, mul_zero] at h; simp at h
    · exact h0
  have hb0pos : 0 < b0 := by omega
  set β := padicValNat 3 (orderOf (2 : ZMod b0)) with hβ
  set E := 3 ^ (β + 1) * b0 with hEdef
  set n := Fintype.card Q with hndef
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  set h := n * (2 ^ n - 1) + 1 with hhdef
  set ℓ := h * n with hℓdef
  have hcount : n * (2 ^ n - 1) ^ h < 2 ^ ℓ := count_lt hn
  set μ := 2 ^ ℓ * (E + 1) + β + 1 with hμdef
  set ξ := gQ^[μ] x1 with hξdef
  have hξden : ξ.den = 3 ^ (μ + v) * b0 := by
    rw [hξdef, (hchain μ).2, hbfac, ← mul_assoc, ← pow_add]
  have hJ : 2 ^ ℓ * (E + 1) < 3 ^ (μ + v) * b0 := by
    have h1 : μ < 3 ^ μ := Nat.lt_pow_self (by norm_num)
    have h2 : 3 ^ μ ≤ 3 ^ (μ + v) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 3 ^ (μ + v) ≤ 3 ^ (μ + v) * b0 := Nat.le_mul_of_pos_right _ hb0pos
    omega
  -- the lemma on windows
  obtain ⟨p0, P, hP, hper, hwin⟩ := window_all hb0odd hb03 (by omega) hξden hJ
  obtain ⟨e, γ, hγ⟩ := (hchain μ).1
  have hperk : ∀ k i, p0 ≤ i → dig ξ (i + k * P) = dig ξ i := by
    intro k
    induction k with
    | zero => intro i _; simp
    | succ k ih =>
      intro i hi
      rw [show i + (k + 1) * P = (i + k * P) + P by ring, hper _ (by nlinarith), ih i hi]
  -- the set of states visited infinitely often
  set st : ℕ → Q := stState M (dig ξ) with hstdef
  set S : Set Q := {q | ∀ N, ∃ i, N ≤ i ∧ st i = q} with hSdef
  have hfin : ∃ e2, ∀ i, e2 ≤ i → st i ∈ S := by
    have hq : ∀ q : Q, ∃ N, ∀ i, N ≤ i → st i = q → q ∈ S := by
      intro q
      by_cases hqS : q ∈ S
      · exact ⟨0, fun _ _ _ => hqS⟩
      · have hqS' : ¬ ∀ N, ∃ i, N ≤ i ∧ st i = q := hqS
        obtain ⟨N, hN⟩ := not_forall.mp hqS'
        exact ⟨N, fun i hi hst => absurd ⟨i, hi, hst⟩ hN⟩
    choose N hN using hq
    exact ⟨Finset.univ.sup N, fun i hi =>
      hN (st i) i (le_trans (Finset.le_sup (Finset.mem_univ _)) hi) rfl⟩
  obtain ⟨e2, he2⟩ := hfin
  refine ⟨S, γ, (List.range e2).map (fun k => dig ξ (0 + k)), ?_, by simp, ?_⟩
  · have := runFrom_range M (dig ξ) 0 e2
    rw [show stState M (dig ξ) 0 = M.start from rfl, zero_add] at this
    rw [this]
    exact he2 e2 le_rfl
  · by_contra hbad
    obtain ⟨p, hp, b, hpb⟩ : ∃ p ∈ S, ∃ b, ¬ (M.step p b ∈ S ∧ M.out p b = some γ) := by
      by_contra hh
      exact hbad (fun s hs b => by_contra (fun hc => hh ⟨s, hs, b, hc⟩))
    -- a bad word for each `s ∈ S`
    have hkill : ∀ s ∈ S, ∃ w : List Bool, w.length ≤ Fintype.card Q ∧ ¬ GoodRun M S γ s w := by
      intro s hs
      obtain ⟨i, hi, hsi⟩ := hs e2
      obtain ⟨j, hj, hpj⟩ := hp i
      have hpath := runFrom_range M (dig ξ) i (j - i)
      rw [show i + (j - i) = j by omega, ← hstdef, hsi, hpj] at hpath
      obtain ⟨w', hw', hlen⟩ := exists_short M s p _ hpath
      refine ⟨w' ++ [b], by simp; omega, ?_⟩
      rw [goodRun_append, hw']
      rintro ⟨_, hg⟩
      exact hpb ⟨hg.1, hg.2.1⟩
    -- every word is good
    have hall : ∀ w : Fin ℓ → Bool, ∃ s ∈ S, GoodRun M S γ s (List.ofFn w) := by
      intro w
      obtain ⟨q, hq0, hq⟩ := hwin (List.ofFn w) (by simp)
      set q' := q + (e + e2) * P with hq'def
      have hq'e : e ≤ q' := by nlinarith
      have hq'e2 : e2 ≤ q' := by nlinarith
      refine ⟨st q', he2 q' hq'e2, ?_⟩
      have hg := good_of_tail M (dig ξ) S γ he2 hγ ℓ q' hq'e hq'e2
      have heq : (fun i : Fin ℓ => dig ξ (q' + i)) = w := by
        funext i
        rw [show q' + (i : ℕ) = (q + i) + (e + e2) * P by ring, hperk _ _ (by omega), hq i i.isLt]
        simp
      rw [heq] at hg
      exact hg
    have hcg := count_good M S γ hkill h
    have hcardall : Nat.card {v : Fin (h * Fintype.card Q) → Bool //
        ∃ s ∈ S, GoodRun M S γ s (List.ofFn v)} = 2 ^ ℓ := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    rw [hcardall] at hcg
    exact (not_le.mpr hcount) hcg

end Trap

end Collatz.Buchi.R3.Z01
