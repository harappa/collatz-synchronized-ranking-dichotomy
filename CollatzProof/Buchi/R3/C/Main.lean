import CollatzProof.Buchi.R3.C.Statements

/-!
# Proofs of eight results of the accompanying paper that had no Lean theorem in an earlier revision

Statements are in `Statements.lean`. Existing lemmas are used (`lemmaB_order`, `id_graphRecognized`, `AutoWF.len_le_of_rel_fin`,
`lt_of_len_le`, `AutoWF2e.iter_small`, `le_pow_rank`, `AutoWFAccAux.syr_isRet`, `AutoWFAccAux.iter_two_pow_mul`,
`AutoWFAccAux.isRet_unique`, `TopShort.prop_top`, `ltDFA`, `lt_relRecognized`, `R3.F34.l4_rec_*`).

-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.C

open Collatz.Buchi Collatz.Buchi.R3.F34

universe u

/-! ## Lemmas `lem:len-fin` and `lem:T-facts` -/

/-- Lemma `lem:len-fin`. -/
theorem lem26 : lem26_stmt.{u} := by
  intro τ _ k hk R N hN x hfin y hyx
  have hlen := AutoWF.len_le_of_rel_fin hk hN hfin hyx
  exact ⟨hlen, lt_of_len_le hk hlen⟩

/-- Lemma `lem:T-facts` (b). -/
theorem lem27b : lem27b_stmt := by
  intro n; unfold T; split_ifs <;> omega

/-- Lemma `lem:T-facts` (c). -/
theorem lem27c : lem27c_stmt := by
  refine ⟨fun z hz i => AutoWF2e.iter_small z hz i, ?_⟩
  intro z i hi m hm
  by_contra hcon
  have hsmall := AutoWF2e.iter_small (T^[m] z) (by omega) (i - m)
  rw [← Function.iterate_add_apply, show i - m + m = i by omega] at hsmall
  omega

/-! ## Lemma `lem:pow-rank` and Corollary `cor:order-special` (a) -/

/-- Lemma `lem:pow-rank`. -/
theorem lem33 : lem33_stmt := by
  intro f Ψ F c hc H1 H2
  have hb := le_pow_rank f F hc H1 H2
  refine ⟨hb, fun v => (Set.finite_Iic (c ^ v * F.sup id)).subset ?_⟩
  intro m hm
  have hv : Ψ m = v := hm
  have := hb m
  rw [hv] at this
  exact this

/-- Corollary `cor:order-special` (a): the theorem `lemmaB_order` applied to the identity map (`id_graphRecognized`). -/
theorem cor38a : cor38a_stmt.{u} := by
  intro τ _ k hk R N hN hirr htrans hfin
  exact lemmaB_order hk (id_graphRecognized hk) hN hirr htrans hfin

/-! ## Lemma `lem:acc-syr` -/

/-- Lemma `lem:acc-syr`. -/
theorem lem63 : lem63_stmt := by
  intro n hn
  obtain ⟨hret, hval⟩ := AutoWFAccAux.syr_isRet n hn
  obtain ⟨a, o, hoodd, hm⟩ := Nat.exists_eq_two_pow_mul_odd (show 3 * n + 1 ≠ 0 by omega)
  have ho1 : o % 2 = 1 := Nat.odd_iff.mp hoodd
  have ha1 : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this, pow_zero, one_mul] at hm
    omega
  have hv : padicValNat 2 (3 * n + 1) = a := by
    rw [hm, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
  have hsyr : AutoWFAcc.syr n = o := by
    unfold AutoWFAcc.syr
    rw [hv, hm, Nat.mul_div_cancel_left _ (by positivity)]
  have hTn : T n = 2 ^ (a - 1) * o := by
    have e : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e, mul_assoc] at hm
    unfold T
    split_ifs <;> omega
  refine ⟨hv ▸ ha1, ?_, hret, ?_, hval⟩
  · intro i hi1 hia
    rw [hv] at hia ⊢
    rw [hsyr]
    have e : T^[i] n = T^[i - 1] (T n) := by
      rw [← Function.iterate_succ_apply]; congr 1; omega
    rw [e, hTn]
    have := AutoWFAccAux.iter_two_pow_mul (i - 1) (a - i) o
    rwa [show i - 1 + (a - i) = a - 1 by omega] at this
  · intro j hj
    exact AutoWFAccAux.isRet_unique hj hret

/-! ## Proposition `prop:top` -/

/-- Proposition `prop:top`: `TopShort.prop_top` (a route different from the written proof; see the header comment of `TopShort.lean`). -/
theorem prop632 : prop632_stmt.{u} := by
  intro σ _ k hk R A hA htrans hwf
  exact TopShort.prop_top hk hA htrans hwf

/-! ## Proposition `prop:sharp-h` -/

/-- Proposition `prop:sharp-h` (b). -/
theorem prop73b : prop73b_stmt := by
  intro n hn
  unfold precH hMap phiH
  split_ifs <;> omega

/-- Proposition `prop:sharp-h` (c): strong induction on `n ≥ 1`. -/
theorem prop73c : prop73c_stmt := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn i
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · -- n = 1: the orbit is 1, 2, 1, 2, …
      have : n = 1 := by omega
      subst this
      have key : ∀ i, hMap^[i] 1 = 1 ∨ hMap^[i] 1 = 2 := by
        intro i
        induction i with
        | zero => simp
        | succ i ihi =>
          rw [Function.iterate_succ_apply']
          rcases ihi with e | e <;> rw [e] <;> simp [hMap]
      rcases key i with e | e <;> omega
    · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- even: h n = n/2
        have hh : hMap n = m := by unfold hMap; split_ifs <;> omega
        cases i with
        | zero => simp
        | succ i =>
          rw [Function.iterate_succ_apply, hh]
          have := ih m (by omega) (by omega) i
          omega
      · -- odd: h n = n+1, h^2 n = (n+1)/2
        have hh1 : hMap n = n + 1 := by unfold hMap; split_ifs <;> omega
        have hh2 : hMap (n + 1) = m + 1 := by unfold hMap; split_ifs <;> omega
        rcases i with _ | _ | i
        · simp
        · simp [hh1]
        · rw [Function.iterate_succ_apply, hh1, Function.iterate_succ_apply, hh2]
          have := ih (m + 1) (by omega) (by omega) i
          omega

/-- Transitivity in Proposition `prop:sharp-h` (a): pullback of `<`. -/
theorem prop73aTrans : prop73aTrans_stmt := by
  intro x y z hxy hyz
  unfold precH at *
  omega

/-- Well-foundedness in Proposition `prop:sharp-h` (a): pullback of `<`. -/
theorem prop73aWF : prop73aWF_stmt :=
  InvImage.wf phiH Nat.lt_wfRel.wf

/-! Automaticity in (a) (every base `k ≥ 2`): built from the closure properties of recognition in `R3.F34`. The only addition is a machine for the residue of the left track. -/

/-- Machine that tracks the value of the left track modulo `Q` (the state is (value so far, power of `k`) modulo `Q`). -/
def modDFAy (k Q s : ℕ) : DFA (ℕ × ℕ) (ZMod Q × ZMod Q) where
  step z p := (z.1 + (p.1 : ZMod Q) * z.2, z.2 * (k : ZMod Q))
  start := (0, 1)
  accept := {z | z.1 = (s : ZMod Q)}

lemma modDFAy_run (k Q s : ℕ) :
    ∀ (w : List (ℕ × ℕ)) (r pw : ZMod Q),
      (modDFAy k Q s).evalFrom (r, pw) w =
        (r + pw * ((Nat.ofDigits k (w.map Prod.fst) : ℕ) : ZMod Q), pw * (k : ZMod Q) ^ w.length) := by
  intro w
  induction w with
  | nil => intro r pw; simp [DFA.evalFrom_nil]
  | cons p w ih =>
    intro r pw
    rw [DFA.evalFrom_cons]
    show (modDFAy k Q s).evalFrom (r + (p.1 : ZMod Q) * pw, pw * (k : ZMod Q)) w = _
    rw [ih]
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons]
    push_cast
    ext <;> ring

/-- The left-track residue condition `y % Q = s` is automatic in base `k`. -/
lemma rec_ymod {k : ℕ} {Q : ℕ} (hQ : 1 ≤ Q) (s : ℕ) (hs : s < Q) :
    l4_Rec k (fun y _ => y % Q = s) := by
  have : NeZero Q := ⟨by omega⟩
  refine ⟨_, inferInstance, modDFAy k Q s, fun y x => ?_⟩
  rw [DFA.mem_accepts]
  unfold DFA.eval
  have hY : Nat.ofDigits k ((encPair k y x).map Prod.fst) = y := by
    rw [map_fst_encPair, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  show (modDFAy k Q s).evalFrom (0, 1) (encPair k y x) ∈ {z : ZMod Q × ZMod Q | z.1 = (s : ZMod Q)} ↔ _
  rw [Set.mem_ofPred_eq, modDFAy_run, hY]
  simp only [zero_add, one_mul]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs]

/-- Automaticity in Proposition `prop:sharp-h` (a) (every base `k ≥ 2`). -/
theorem prop73aAuto : prop73aAuto_stmt := by
  intro k hk
  have hlt : l4_Rec k (fun y x => y < x) := ⟨_, inferInstance, ltDFA, lt_relRecognized hk⟩
  have hye := rec_ymod (k := k) (Q := 2) (by norm_num) 0 (by norm_num)
  have hyo := rec_ymod (k := k) (Q := 2) (by norm_num) 1 (by norm_num)
  have hxe := l4_rec_mod hk (Q := 2) (by norm_num) 0 (by norm_num)
  have hxo := l4_rec_mod hk (Q := 2) (by norm_num) 1 (by norm_num)
  have heq0 := l4_rec_lin hk 1 1 0 0   -- y = x
  have heq1 := l4_rec_lin hk 1 1 0 1   -- y = x + 1
  have heqm := l4_rec_lin hk 1 1 1 0   -- y + 1 = x
  -- case split: same parity gives y < x; y even and x odd gives y < x + 2; y odd and x even gives y + 2 ≤ x
  have H := l4_rec_or (l4_rec_or (l4_rec_and (l4_rec_and hye hxe) hlt)
      (l4_rec_and (l4_rec_and hyo hxo) hlt))
    (l4_rec_or (l4_rec_and (l4_rec_and hye hxo) (l4_rec_or hlt (l4_rec_or heq0 heq1)))
      (l4_rec_and (l4_rec_and hyo hxe) (l4_rec_and hlt (l4_rec_not heqm))))
  refine l4_rec_congr (fun y x => ?_) H
  unfold precH phiH
  split_ifs <;> omega

/-- Proposition `prop:sharp-h` in full. -/
theorem prop73 : prop73_stmt :=
  ⟨prop73aAuto, prop73aTrans, prop73aWF, prop73b, prop73c⟩

end Collatz.Buchi.R3.C
