import CollatzProof.Buchi.R3.F12.F0E
import CollatzProof.Buchi.R3.F12.F1A

/-!
# Module `F12.F1B2` of `R3/F12` (`F12.f1_ycons`)

Proves `F12.f1_ycons`.

Structure of the proof (steps S6–S12; S9–S11 are replaced by `F12.target`):
- S6 ($\omega_{\mathrm{hi}}$): by the Chinese remainder theorem, adjust the value of the low digits `w ++ κ ++ ωhi` to $Y_x$ modulo $\lambda_x$ (and also modulo $3^{R_3}$ when $3 \mid k$) (`f1b2_hi`).
- S7 ($3 \nmid k$): $V^*$ (`f1b2_vstar`) and the word `αP` of `Pin3Prop`. When $3 \mid k$, the word to $\tau_0$ given by `MRProp`.
- S8: the product transition system `Set τ × ZMod M` (`f1b2_stepP`). Recurrence (as in the written proof) is `f1b2_recurrent`. Using `common_length` on the product,
  from each state reachable from $(q, p)$ by a length that is a multiple of $g_D$, go to the target $t^*$ by a word of the common length (`f1b2_core`).
- S9–S12: apply `F12.target` to the family `w ++ ζ ++ α` ($b = 1$, prefix $kp + p'$, modulus $g_D$, class $\lvert p\rvert$).
  The digit-count class comes from $s(V_y) = q$ and (a) of `LoopGen` (`f1b2_finish`).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi Collatz.Buchi.TopShort

/-! ### Values of words -/

lemma f1b2_wv_append (k : ℕ) (a b : List ℕ) (u : ℕ) : wv k (a ++ b) u = wv k a (wv k b u) := by
  unfold wv
  rw [List.length_append, Nat.ofDigits_append, pow_add]
  ring

lemma f1b2_wv_cons (k d : ℕ) (x : List ℕ) (u : ℕ) : wv k (d :: x) u = d + k * wv k x u := by
  unfold wv
  rw [List.length_cons, Nat.ofDigits_cons, pow_succ]
  ring

lemma f1b2_le_wv {k : ℕ} (hk : 1 ≤ k) (x : List ℕ) (u : ℕ) : u ≤ wv k x u := by
  unfold wv
  exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left u (Nat.one_le_pow _ _ hk))

lemma f1b2_wv_modEq (k : ℕ) (x : List ℕ) {a b m : ℕ} (h : a ≡ b [MOD m]) : wv k x a ≡ wv k x b [MOD m] := by
  unfold wv
  exact Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ h)

lemma f1b2_dig_reverse {k : ℕ} {x : List ℕ} (h : Dig k x) : ∀ a ∈ x.reverse, a < k :=
  fun a ha => h a (List.mem_reverse.mp ha)

/-! ### The product transition system (states, and residues of values modulo `M`) -/

/-- One step on the residue side: appending a digit `d` below gives the value $k\vartheta + d$. -/
def f1b2_valStep (k M : ℕ) (x : ZMod M) (d : ℕ) : ZMod M := (k : ZMod M) * x + d

/-- One step of the product transition system (the transitions of $B_{R'}$ in the written proof). -/
def f1b2_stepP {τ : Type*} (N : DFA (ℕ × ℕ) τ) (k M : ℕ) (s : Set τ × ZMod M) (d : ℕ) :
    Set τ × ZMod M :=
  (dstep N s.1 d, f1b2_valStep k M s.2 d)

lemma f1b2_foldl_stepP {τ : Type*} (N : DFA (ℕ × ℕ) τ) (k M : ℕ) (l : List ℕ) (s : Set τ × ZMod M) :
    l.foldl (f1b2_stepP N k M) s = (l.foldl (dstep N) s.1, l.foldl (f1b2_valStep k M) s.2) := by
  induction l generalizing s with
  | nil => rfl
  | cons d l ih => exact ih _

lemma f1b2_foldl_val (k M : ℕ) (X : List ℕ) (u : ℕ) :
    X.reverse.foldl (f1b2_valStep k M) (u : ZMod M) = ((wv k X u : ℕ) : ZMod M) := by
  induction X with
  | nil => simp [wv]
  | cons d X ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, f1b2_valStep]
    rw [f1b2_wv_cons]
    push_cast
    ring

/-- Reading a number `u` with a word `X` appended below, the product state is $(s(X(u)), X(u) \bmod M)$. -/
lemma f1b2_read {τ : Type*} {k : ℕ} (hk : 2 ≤ k) (N : DFA (ℕ × ℕ) τ) (M : ℕ) {X : List ℕ}
    (hX : Dig k X) {u : ℕ} (hu : 1 ≤ u) :
    X.reverse.foldl (f1b2_stepP N k M) (topSt N k u, (u : ZMod M)) =
      (topSt N k (wv k X u), ((wv k X u : ℕ) : ZMod M)) := by
  rw [f1b2_foldl_stepP, f1b2_foldl_val, (topSt_wv hk N hX hu).1]
  rfl

lemma f1b2_reach_trans {σ α : Type*} {δ : σ → α → σ} {A : α → Prop} {a b c : σ}
    (h1 : Reach δ A a b) (h2 : Reach δ A b c) : Reach δ A a c := by
  obtain ⟨_, w1, hw1, -, e1⟩ := h1
  obtain ⟨_, w2, hw2, -, e2⟩ := h2
  refine ⟨(w1 ++ w2).length, w1 ++ w2, ?_, rfl, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    exacts [hw1 x h, hw2 x h]
  · rw [List.foldl_append, e1, e2]

lemma f1b2_val_inj (k M : ℕ) (hkM : Nat.Coprime k M) (l : List ℕ) :
    Function.Injective (fun x : ZMod M => l.foldl (f1b2_valStep k M) x) := by
  induction l with
  | nil => intro a b h; simpa using h
  | cons d l ih =>
    intro a b h
    have h' := ih h
    simp only [f1b2_valStep] at h'
    exact ((ZMod.isUnit_iff_coprime k M).mpr hkM).mul_left_cancel (add_right_cancel h')

/-- The recurrence part of the corresponding lemma of the written proof: if `q` is recurrent and $\gcd(k, M) = 1$, then the product state $(q, x_0)$ is recurrent too. -/
lemma f1b2_recurrent {τ : Type*} {k : ℕ} (N : DFA (ℕ × ℕ) τ) (M : ℕ) [NeZero M]
    (hkM : Nat.Coprime k M) {q : Set τ} (hq : Recurrent (dstep N) (fun d => d < k) q) (x0 : ZMod M) :
    Recurrent (f1b2_stepP N k M) (fun d => d < k) (q, x0) := by
  intro s' hs'
  obtain ⟨_, x, hx, -, ex⟩ := hs'
  rw [f1b2_foldl_stepP] at ex
  have e1 : x.foldl (dstep N) q = s'.1 := by rw [← ex]
  have e2 : x.foldl (f1b2_valStep k M) x0 = s'.2 := by rw [← ex]
  obtain ⟨_, v, hv, -, ev⟩ := hq s'.1 ⟨x.length, x, hx, rfl, e1⟩
  set W := x ++ v with hW
  have hWd : ∀ a ∈ W, a < k := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    exacts [hx a h, hv a h]
  have hWq : W.foldl (dstep N) q = q := by rw [hW, List.foldl_append, e1, ev]
  set ψ : ZMod M → ZMod M := fun ϑ => W.foldl (f1b2_valStep k M) ϑ with hψ
  have hloop : ∀ n ϑ, Reach (f1b2_stepP N k M) (fun d => d < k) (q, ϑ) (q, ψ^[n] ϑ) := by
    intro n
    induction n with
    | zero => intro ϑ; exact ⟨0, [], by simp, rfl, rfl⟩
    | succ n ih =>
      intro ϑ
      refine f1b2_reach_trans ⟨W.length, W, hWd, rfl, ?_⟩ (ih (ψ ϑ))
      rw [f1b2_foldl_stepP]
      simp only [hWq]
      rfl
  have hbij : Function.Bijective ψ := Finite.injective_iff_bijective.mp (f1b2_val_inj k M hkM W)
  set e : Equiv.Perm (ZMod M) := Equiv.ofBijective ψ hbij
  have hm : 0 < orderOf e := orderOf_pos e
  have hid : ψ^[orderOf e] = id := by
    have h1 := congrArg (fun f : Equiv.Perm (ZMod M) => (f : ZMod M → ZMod M)) (pow_orderOf_eq_one e)
    simp only [Equiv.Perm.coe_pow, Equiv.Perm.coe_one] at h1
    exact h1
  have hstep : Reach (f1b2_stepP N k M) (fun d => d < k) s' (q, ψ x0) := by
    refine ⟨v.length, v, hv, rfl, ?_⟩
    rw [f1b2_foldl_stepP, ev, ← e2]
    simp only [hψ, hW, List.foldl_append]
  have hback := hloop (orderOf e - 1) (ψ x0)
  rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm, hid] at hback
  exact f1b2_reach_trans hstep hback

/-! ### S6: pinning the low digits -/

lemma f1b2_hi {k : ℕ} (hk : 2 ≤ k) {m j : ℕ} (hm : m ∣ k ^ j) {X0 Yx M1 : ℕ} (hX0 : X0 < k ^ M1)
    (h : Yx ≡ X0 [MOD Nat.gcd m (k ^ M1)]) : ∃ t, t < k ^ j ∧ X0 + k ^ M1 * t ≡ Yx [MOD m] := by
  have h' : X0 ≡ Yx [MOD Nat.gcd (k ^ M1) m] := by rw [Nat.gcd_comm]; exact h.symm
  obtain ⟨X, hXa, hXb⟩ := Nat.chineseRemainder' h'
  have hXmod : X % k ^ M1 = X0 := by
    have := hXa
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt hX0]
  have hkj : 0 < k ^ j := Nat.pos_of_ne_zero (by positivity)
  refine ⟨(X / k ^ M1) % k ^ j, Nat.mod_lt _ hkj, ?_⟩
  have e1 : X0 + k ^ M1 * ((X / k ^ M1) % k ^ j) ≡ X0 + k ^ M1 * (X / k ^ M1) [MOD k ^ M1 * k ^ j] :=
    Nat.ModEq.add_left _ (Nat.ModEq.mul_left' _ (Nat.mod_modEq _ _))
  have e2 : X0 + k ^ M1 * (X / k ^ M1) = X := by rw [← hXmod]; exact Nat.mod_add_div X (k ^ M1)
  rw [e2] at e1
  exact (e1.of_dvd (Dvd.dvd.mul_left hm _)).trans hXb

lemma f1b2_low_mod {k m L A B : ℕ} (h : m ∣ k ^ L) : k ^ L * A + B ≡ B [MOD m] := by
  have h0 : k ^ L * A ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_right h A)
  simpa using Nat.ModEq.add_right B h0

/-! ### S7: the 3-adic target ($3 \nmid k$) -/

lemma f1b2_vstar {k : ℕ} (hk3 : ¬ 3 ∣ k) (w : List ℕ) {R3 c0 Yx p : ℕ} (hc0 : c0 ≤ R3)
    (h : Yx ≡ wv k w p [MOD 3 ^ c0]) : ∃ V, wv k w V ≡ Yx [MOD 3 ^ R3] ∧ V ≡ p [MOD 3 ^ c0] := by
  have h3 : Nat.Coprime 3 k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hk3
  have hc : Nat.Coprime (k ^ w.length) (3 ^ R3) := Nat.Coprime.pow _ _ h3.symm
  set a : ZMod (3 ^ R3) := ((Yx : ZMod (3 ^ R3)) - ((Nat.ofDigits k w : ℕ) : ZMod (3 ^ R3))) *
    ((k ^ w.length : ℕ) : ZMod (3 ^ R3))⁻¹ with ha
  have hinv := ZMod.coe_mul_inv_eq_one (k ^ w.length) hc
  have h1 : ((wv k w a.val : ℕ) : ZMod (3 ^ R3)) = (Yx : ZMod (3 ^ R3)) := by
    unfold wv
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ha]
    linear_combination ((Yx : ZMod (3 ^ R3)) - ((Nat.ofDigits k w : ℕ) : ZMod (3 ^ R3))) * hinv
  have h1' : wv k w a.val ≡ Yx [MOD 3 ^ R3] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
  refine ⟨a.val, h1', ?_⟩
  have h2 : wv k w a.val ≡ wv k w p [MOD 3 ^ c0] :=
    (h1'.of_dvd (pow_dvd_pow 3 hc0)).trans h
  unfold wv at h2
  have h3' := Nat.ModEq.add_right_cancel' _ h2
  have hg : Nat.gcd (3 ^ c0) (k ^ w.length) = 1 := Nat.Coprime.pow _ _ h3
  exact Nat.ModEq.cancel_left_of_coprime hg h3'

/-! ### S8–S11: the family on the product, and landing -/

/-- Apply `F12.target` to the family `pre ++ α` (`α` is a word of the common length, chosen for each product state of `u`).
The returned `u` begins with $p$ (`u = wv k wu p`, where `wu` has $p'$ at the top), and the number with `α` appended
reaches the target $t^* = (s(\alpha_P(p)), \alpha_P(p) \bmod M)$. -/
lemma f1b2_core {τ : Type*} [Fintype τ] {k : ℕ} (hk : NotPowTwo k) {p : ℕ} (hp : 1 ≤ p)
    {N : DFA (ℕ × ℕ) τ} (hq : Recurrent (dstep N) (fun d => d < k) (topSt N k p))
    (M : ℕ) [NeZero M] (hkM : Nat.Coprime k M) {pre : List ℕ} (hpre : Dig k pre)
    {αP : List ℕ} (hαP : Dig k αP) {p' : ℕ} (hp' : p' < k) :
    ∃ C, ∀ F0, ∃ f u wu α, F0 ≤ f ∧ Dig k wu ∧ 1 ≤ wu.length ∧ u = wv k wu p ∧
      StartsWith k (k * p + p') u ∧ Dig k α ∧
      topSt N k (wv k α u) = topSt N k (wv k αP p) ∧
      ((wv k α u : ℕ) : ZMod M) = ((wv k αP p : ℕ) : ZMod M) ∧
      T^[C] (wv k (pre ++ α) u) = 2 ^ f := by
  have hk2 : 2 ≤ k := hk.1
  set δ := f1b2_stepP N k M with hδ
  set s0 : Set τ × ZMod M := (topSt N k p, (p : ZMod M)) with hs0
  have hrec : Recurrent δ (fun d => d < k) s0 := f1b2_recurrent N M hkM hq _
  obtain ⟨gD, hgD⟩ := common_length δ (fun d => d < k) ⟨0, by omega⟩ hrec
  set tstar : Set τ × ZMod M := (topSt N k (wv k αP p), ((wv k αP p : ℕ) : ZMod M)) with htstar
  have hreach : Reach δ (fun d => d < k) s0 tstar :=
    ⟨αP.reverse.length, αP.reverse, f1b2_dig_reverse hαP, rfl, f1b2_read hk2 N M hαP hp⟩
  obtain ⟨Λ, -, hΛ⟩ := hgD.2.2 tstar hreach 0
  let ι := {s : Set τ × ZMod M // ∃ n, gD ∣ n ∧ ReachIn δ (fun d => d < k) s0 n s}
  have : Nonempty ι := ⟨⟨s0, 0, dvd_zero _, [], by simp, rfl, rfl⟩⟩
  have : Finite ι := Subtype.finite
  have hΛ' : ∀ i : ι, ∃ a : List ℕ, (∀ x ∈ a, x < k) ∧ a.length = Λ ∧ a.foldl δ i.1 = tstar :=
    fun i => hΛ i.1 i.2
  choose a ha using hΛ'
  set ω : ι → List ℕ := fun i => pre ++ (a i).reverse with hω
  have hωd : ∀ i, Dig k (ω i) := fun i =>
    hpre.append (fun x hx => (ha i).1 x (List.mem_reverse.mp hx))
  have hωL : ∀ i, (ω i).length = pre.length + Λ := fun i => by
    simp [hω, (ha i).2.1]
  obtain ⟨C, hC⟩ := target hk ω hωd hωL (p := k * p + p') (g := gD) (ν := nd k p) (b := 1)
    (by nlinarith) hgD.1 le_rfl (by norm_num)
  refine ⟨C, fun F0 => ?_⟩
  obtain ⟨f, u, hf, hst, hnd, hT⟩ := hC F0
  obtain ⟨ω0, hω0, hu0⟩ := hst
  set wu := ω0 ++ [p'] with hwu
  have hwud : Dig k wu := hω0.append (fun x hx => by simp at hx; omega)
  have hu : u = wv k wu p := by
    rw [hu0, hwu, f1b2_wv_append]
    congr 1
    simp [wv]
  have hu1 : 1 ≤ u := hu ▸ le_trans hp (f1b2_le_wv (by omega) wu p)
  have hndu : nd k u = nd k p + wu.length := hu ▸ (topSt_wv hk2 N hwud hp).2
  have hdvd : gD ∣ wu.length := by
    rw [hndu] at hnd
    have h1 : nd k p + wu.length ≡ nd k p + 0 [MOD gD] := by rw [Nat.add_zero]; exact hnd
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ h1)
  have hi0 : ∃ n, gD ∣ n ∧ ReachIn δ (fun d => d < k) s0 n (topSt N k u, (u : ZMod M)) := by
    refine ⟨wu.length, hdvd, wu.reverse, f1b2_dig_reverse hwud, by simp, ?_⟩
    rw [hs0, hδ, f1b2_read hk2 N M hwud hp, hu]
  set i0 : ι := ⟨(topSt N k u, (u : ZMod M)), hi0⟩
  set α := (a i0).reverse with hα
  have hαd : Dig k α := fun x hx => (ha i0).1 x (List.mem_reverse.mp hx)
  have hfold := (ha i0).2.2
  have hai : a i0 = α.reverse := by rw [hα, List.reverse_reverse]
  rw [hai, show i0.1 = (topSt N k u, (u : ZMod M)) from rfl, hδ, f1b2_read hk2 N M hαd hu1,
    htstar, Prod.mk.injEq] at hfold
  refine ⟨f, u, wu, α, hf, hwud, by simp [hwu], hu, ⟨ω0, hω0, hu0⟩, hαd, hfold.1, hfold.2, ?_⟩
  have := hT i0
  simpa [hω] using this

/-! ### S12 and check 4: assembling the conclusion -/

lemma f1b2_finish {τ : Type*} {k : ℕ} (hk2 : 2 ≤ k) {B : ℕ}
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) {p : ℕ} (hp : 1 ≤ p)
    {g : ℕ} (hg : LoopGen (dstep N) (fun d => d < k) (topSt N k p) g)
    {F : Finset ℕ} {w : List ℕ} (hw : Dig k w)
    (hFa : ∀ a ∈ F, Good B a ∧ a < k ^ w.length ∧ R (wv k w p) a)
    {p' R3 lx Yx : ℕ} {ζ : List ℕ} (hζ : Dig k ζ)
    (H : ∃ C, ∀ F0, ∃ f u wu α, F0 ≤ f ∧ Dig k wu ∧ 1 ≤ wu.length ∧ u = wv k wu p ∧
      StartsWith k (k * p + p') u ∧ Dig k α ∧ topSt N k (wv k ζ (wv k α u)) = topSt N k p ∧
      wv k (w ++ ζ ++ α) u ≡ Yx [MOD 3 ^ R3 * lx] ∧ T^[C] (wv k (w ++ ζ ++ α) u) = 2 ^ f) :
    ∃ Cy, ∀ F0, ∃ y f, F0 ≤ f ∧ y ≡ Yx [MOD 3 ^ R3 * lx] ∧ StartsWith k (k * p + p') y ∧
      nd k y % g = (w.length + nd k p) % g ∧ (∀ a ∈ F, R y a) ∧
      (∃ w'', Dig k w'' ∧ w''.length = nd k y - nd k p - w.length ∧ 1 ≤ w''.length ∧
        y = wv k (w ++ w'') p) ∧ T^[Cy] y = 2 ^ f := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun F0 => ?_⟩
  obtain ⟨f, u, wu, α, hf, hwud, hwu1, hu, ⟨ω0, hω0, hu0⟩, hαd, htop, hmod, hT⟩ := hC F0
  set w'' := ζ ++ α ++ wu with hw''
  have hw''d : Dig k w'' := (hζ.append hαd).append hwud
  have hu1 : 1 ≤ u := hu ▸ le_trans hp (f1b2_le_wv (by omega) wu p)
  have hVy : wv k w'' p = wv k ζ (wv k α u) := by
    rw [hw'', f1b2_wv_append, f1b2_wv_append, ← hu]
  have hy : wv k (w ++ ζ ++ α) u = wv k (w ++ w'') p := by
    rw [hu, ← f1b2_wv_append, hw'']
    simp only [List.append_assoc]
  have hy2 : wv k (w ++ w'') p = wv k w (wv k w'' p) := f1b2_wv_append k w w'' p
  have hndy : nd k (wv k (w ++ w'') p) = nd k p + (w.length + w''.length) := by
    rw [(topSt_wv hk2 N (hw.append hw''d) hp).2, List.length_append]
  have hloop : g ∣ w''.length := by
    have h1 := (topSt_wv hk2 N hw''d hp).1
    rw [hVy, htop] at h1
    exact hg.2.1 w''.length ⟨w''.reverse, f1b2_dig_reverse hw''d, by simp, h1.symm⟩
  refine ⟨wv k (w ++ ζ ++ α) u, f, hf, hmod, ?_, ?_, ?_, ?_, hT⟩
  · refine ⟨w ++ ζ ++ α ++ ω0, ((hw.append hζ).append hαd).append hω0, ?_⟩
    rw [hu0, ← f1b2_wv_append]
  · rw [hy, hndy]
    obtain ⟨c, hc⟩ := hloop
    rw [hc, show nd k p + (w.length + g * c) = (w.length + nd k p) + g * c by ring,
      Nat.add_mul_mod_self_left]
  · intro a ha
    obtain ⟨hga, halt, hRa⟩ := hFa a ha
    have hV1 : 1 ≤ wv k w'' p := le_trans hp (f1b2_le_wv (by omega) w'' p)
    have htopV : topSt N k (wv k w'' p) = topSt N k p := by rw [hVy, htop]
    rw [hy, hy2]
    exact (pres hk2 hN hw hV1 hp hga.1.1 halt htopV).mpr hRa
  · refine ⟨w'', hw''d, ?_, ?_, hy⟩
    · rw [hy, hndy]; omega
    · simp [hw'']; omega

/-! ### Main part -/

/-- **`F12.f1_ycons`** (steps S6–S12, module `F12.F1B2`; S9–S11 are replaced by `F12.target`): there is $y$ satisfying the residue returned by `F12.f1_land`,
beginning with $pp'$, preserved with respect to $w$ ($y = w(V_y)$, $s(V_y) = q$; the conclusion writes $y = (w w'')(p)$ and derives $R(a, y)$ from `F12.pres`), and reaching $2^f$ in a bounded number $C_y$ of steps,
for arbitrarily large $f$. -/
theorem f1_ycons {τ : Type*} [Fintype τ] {k : ℕ} (hk : NotPowTwo k) {B : ℕ}
    {R : ℕ → ℕ → Prop} {N : DFA (ℕ × ℕ) τ} (hN : RelRecognizedBy k R N) {p dstar : ℕ} (hp : 1 ≤ p)
    (hq : Recurrent (dstep N) (fun d => d < k) (topSt N k p))
    {g : ℕ} (hg : LoopGen (dstep N) (fun d => d < k) (topSt N k p) g)
    {F : Finset ℕ} {w : List ℕ} (hF : WellFormed k B p dstar R F w) {κ : List ℕ} (hκ : MRProp N k p κ)
    {c0 : ℕ} (hc0 : ¬ 3 ∣ k → Pin3Prop N k p c0)
    {p' R3 lx j Yx : ℕ} (hp' : p' < k) (hlx3 : Nat.Coprime lx 3) (hlx : lx ∣ k ^ j)
    (h3k : 3 ∣ k → 3 ^ R3 ∣ k ^ j) (hc0R : c0 ≤ R3)
    (hYk : Yx ≡ Nat.ofDigits k (w ++ κ) [MOD Nat.gcd (3 ^ R3 * lx) (k ^ (w.length + κ.length))])
    (hY3 : ¬ 3 ∣ k → Yx ≡ wv k w p [MOD 3 ^ c0]) :
    ∃ Cy, ∀ F0, ∃ y f, F0 ≤ f ∧ y ≡ Yx [MOD 3 ^ R3 * lx] ∧ StartsWith k (k * p + p') y ∧
      nd k y % g = (w.length + nd k p) % g ∧ (∀ a ∈ F, R y a) ∧
      (∃ w'', Dig k w'' ∧ w''.length = nd k y - nd k p - w.length ∧ 1 ≤ w''.length ∧
        y = wv k (w ++ w'') p) ∧ T^[Cy] y = 2 ^ f := by
  have hk2 : 2 ≤ k := hk.1
  obtain ⟨hwd, hFa, -, -⟩ := hF
  obtain ⟨hκd, hκ⟩ := hκ
  have hcop : Nat.Coprime (3 ^ R3) lx := Nat.Coprime.pow_left R3 hlx3.symm
  have hX0 : Nat.ofDigits k (w ++ κ) < k ^ (w.length + κ.length) := by
    rw [← List.length_append]
    exact Nat.ofDigits_lt_base_pow_length (by omega) (hwd.append hκd)
  -- the modulus of S6: $3^{R_3}\lambda_x$ if $3 \mid k$, and $\lambda_x$ if $3 \nmid k$.
  obtain ⟨m, hmj, hmY, hm3⟩ : ∃ m, m ∣ k ^ j ∧ Yx ≡ Nat.ofDigits k (w ++ κ) [MOD Nat.gcd m (k ^ (w.length + κ.length))] ∧
      (3 ∣ k → m = 3 ^ R3 * lx) ∧ (¬ 3 ∣ k → m = lx) := by
    by_cases h3 : 3 ∣ k
    · exact ⟨3 ^ R3 * lx, Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (h3k h3) hlx, hYk,
        fun _ => rfl, fun h => absurd h3 h⟩
    · exact ⟨lx, hlx, hYk.of_dvd (Nat.gcd_dvd_gcd_of_dvd_left _ (dvd_mul_left lx _)),
        fun h => absurd h h3, fun _ => rfl⟩
  obtain ⟨t, htj, ht⟩ := f1b2_hi hk2 hmj hX0 hmY
  set ωhi := lw k j t with hωhi
  have hωhid : Dig k ωhi := lw_dig (by omega) j t
  set ζ := κ ++ ωhi with hζ
  have hζd : Dig k ζ := hκd.append hωhid
  have hζval : Nat.ofDigits k (w ++ ζ) = Nat.ofDigits k (w ++ κ) + k ^ (w.length + κ.length) * t := by
    rw [hζ, ← List.append_assoc, Nat.ofDigits_append, hωhi, ofDigits_lw hk2, Nat.mod_eq_of_lt htj,
      List.length_append]
  have hζlen : (w ++ ζ).length = (w.length + κ.length) + j := by
    simp [hζ, hωhi, lw_length, Nat.add_assoc]
  -- a number whose low digits are `w ++ ζ` is $Y_x$ modulo `m`.
  have hlow : ∀ X, wv k (w ++ ζ) X ≡ Yx [MOD m] := by
    intro X
    unfold wv
    refine (f1b2_low_mod ?_).trans (hζval ▸ ht)
    rw [hζlen, pow_add]
    exact Dvd.dvd.mul_left hmj _
  -- second half of S6: $\tau_0$ (`MRProp`).
  obtain ⟨τ0, hτ0, hτ0q⟩ := hκ ωhi.reverse (fun x hx => hωhid x (List.mem_reverse.mp hx))
  have hζq : dsteps N τ0 ζ.reverse = topSt N k p := by
    rw [hζ, List.reverse_append]; exact hτ0q
  have hwζα : ∀ α u, wv k (w ++ ζ ++ α) u = wv k (w ++ ζ) (wv k α u) := fun α u =>
    f1b2_wv_append k (w ++ ζ) α u
  apply f1b2_finish hk2 hN hp hg hwd hFa hζd
  by_cases h3 : 3 ∣ k
  · -- $3 \mid k$: the product modulus is 1. The target is the word to $\tau_0$.
    rw [hm3.1 h3] at hlow
    obtain ⟨_, x, hx, -, ex⟩ := hτ0
    have hxd : Dig k x.reverse := fun a ha => hx a (List.mem_reverse.mp ha)
    have htopP : topSt N k (wv k x.reverse p) = τ0 := by
      rw [(topSt_wv hk2 N hxd hp).1, List.reverse_reverse]; exact ex
    obtain ⟨C, hC⟩ := f1b2_core hk hp hq 1 (Nat.coprime_one_right k) (hwd.append hζd) hxd hp'
    refine ⟨C, fun F0 => ?_⟩
    obtain ⟨f, u, wu, α, hf, hwud, hwu1, hu, hst, hαd, htα, -, hT⟩ := hC F0
    have hu1 : 1 ≤ u := hu ▸ le_trans hp (f1b2_le_wv (by omega) wu p)
    have hα1 : 1 ≤ wv k α u := le_trans hu1 (f1b2_le_wv (by omega) α u)
    refine ⟨f, u, wu, α, hf, hwud, hwu1, hu, hst, hαd, ?_, ?_, hT⟩
    · rw [(topSt_wv hk2 N hζd hα1).1, htα, htopP, hζq]
    · rw [hwζα]; exact hlow _
  · -- $3 \nmid k$: the product modulus is $3^{R_3}$. The target is the word of `Pin3Prop`.
    rw [hm3.2 h3] at hlow
    obtain ⟨V, hVY, hVp⟩ := f1b2_vstar h3 w hc0R (hY3 h3)
    obtain ⟨αP, hαPd, htopP, hαPV⟩ := (hc0 h3).2 R3 V τ0 ζ hζd hτ0 hζq hVp
    have hk3 : Nat.Coprime k (3 ^ R3) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
    obtain ⟨C, hC⟩ := f1b2_core hk hp hq (3 ^ R3) hk3 (hwd.append hζd) hαPd hp'
    refine ⟨C, fun F0 => ?_⟩
    obtain ⟨f, u, wu, α, hf, hwud, hwu1, hu, hst, hαd, htα, hvα, hT⟩ := hC F0
    have hu1 : 1 ≤ u := hu ▸ le_trans hp (f1b2_le_wv (by omega) wu p)
    have hα1 : 1 ≤ wv k α u := le_trans hu1 (f1b2_le_wv (by omega) α u)
    refine ⟨f, u, wu, α, hf, hwud, hwu1, hu, hst, hαd, ?_, ?_, hT⟩
    · rw [(topSt_wv hk2 N hζd hα1).1, htα, htopP, hζq]
    · have hm1 : wv k α u ≡ wv k αP p [MOD 3 ^ R3] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hvα
      have h3part : wv k (w ++ ζ ++ α) u ≡ Yx [MOD 3 ^ R3] := by
        rw [hwζα, f1b2_wv_append]
        refine (f1b2_wv_modEq k w (f1b2_wv_modEq k ζ hm1)).trans ?_
        rw [← f1b2_wv_append k ζ αP p]
        exact (f1b2_wv_modEq k w hαPV).trans hVY
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h3part, by rw [hwζα]; exact hlow _⟩

end Collatz.Buchi.R3.F12
