import CollatzProof.Buchi.R3.TopFin.Statements
import CollatzProof.Buchi.AutoWF2e

/-!
# The pumping lemma for the padded part and the digit bound below a finite lower set (leading-digit alignment)

The statements are `topPump_stmt` and `topLen_stmt` of `R3/TopFin/Statements.lean`. The existing `TopShort.lean` has no lemma with the same content
(the route of `TopShort` does not use the pumping lemma), so they are built here. The pair word of leading-digit alignment is the existing
`TopShort.encTop`, digit words are `TopShort.Dig`, the tail letter is `TopShort.tl`, and the core of the pumping is the existing
`AutoWF2e.pump_region_len` (the lemma on pumping inside a region, with the length `|V₁V₂V₃| = N`).

Correspondence with the symbols of the proof in the second revision of the paper: `H` is the left track of $U$ (of the same length as `Y`),
`Da`, `Db`, `Dc`, `Dr` are the left tracks of $V_1$, $V_2$, $V_3$, $V_4$, $P$ is `H ++ Da`, $B$ is `Db`, and $R$ is `Dc ++ Dr`.
$\mathrm{val}^{\uparrow}_k$ is `valUp`. $W_t = UV_1V_2^{t+1}V_3V_4$ ($t+1$ repetitions).
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.TopFin

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

/-! ## The value read from the leading digit -/

/-- The value $\mathrm{val}^{\uparrow}_k(D)$ of a digit sequence read from the leading digit. -/
def valUp (k : ℕ) (D : List ℕ) : ℕ := Nat.ofDigits k D.reverse

lemma valUp_append (k : ℕ) (D E : List ℕ) :
    valUp k (D ++ E) = k ^ E.length * valUp k D + valUp k E := by
  unfold valUp
  rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse]
  ring

lemma valUp_digUp (k n : ℕ) : valUp k (digUp k n) = n := by
  unfold valUp digUp
  rw [List.reverse_reverse, Nat.ofDigits_digits]

/-- For a digit sequence whose head (leading digit) is not 0, `dig↑(val↑ D) = D`. -/
lemma digUp_valUp {k : ℕ} (hk : 2 ≤ k) {D : List ℕ} (hD : Dig k D) (hhead : D.head? ≠ some 0) :
    digUp k (valUp k D) = D := by
  unfold valUp digUp
  rw [Nat.digits_ofDigits k (by omega)]
  · exact List.reverse_reverse D
  · intro l hl; exact hD l (List.mem_reverse.mp hl)
  · intro h
    rw [List.getLast_reverse]
    intro h0
    apply hhead
    rw [List.head?_eq_some_head (by simpa using h), h0]

lemma len_digUp (k n : ℕ) : (digUp k n).length = (Nat.digits k n).length := by
  simp [digUp]

lemma digUp_dig {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : Dig k (digUp k n) :=
  fun d hd => digits_dig hk n d (List.mem_reverse.mp hd)

lemma digUp_head {k n : ℕ} (hn : n ≠ 0) : (digUp k n).head? ≠ some 0 := by
  intro h
  have hne : digUp k n ≠ [] := by intro h'; rw [h'] at h; simp at h
  rw [List.head?_eq_some_head hne, Option.some.injEq] at h
  unfold digUp at hne h
  rw [List.head_reverse] at h
  exact Nat.getLast_digit_ne_zero k hn h

/-- The value of a nonempty digit sequence whose head is not 0 is at least 1. -/
lemma one_le_valUp {k : ℕ} (hk : 2 ≤ k) {D : List ℕ} (hD : Dig k D) (hhead : D.head? ≠ some 0)
    (hne : D ≠ []) : 1 ≤ valUp k D := by
  rcases Nat.eq_zero_or_pos (valUp k D) with h | h
  · exfalso
    have := digUp_valUp hk hD hhead
    rw [h] at this
    simp [digUp] at this
    exact hne this
  · exact h

lemma Dig.flatten_replicate {k : ℕ} {B : List ℕ} (hB : Dig k B) (n : ℕ) :
    Dig k (List.replicate n B).flatten := by
  intro d hd
  obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hd
  rw [List.eq_of_mem_replicate hl] at hdl
  exact hB d hdl

lemma length_flatten_replicate {α : Type*} (B : List α) (n : ℕ) :
    ((List.replicate n B).flatten).length = n * B.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; ring

/-! ## The shape of the pair words of leading-digit alignment -/

/-- The letters of the upper part (the left track `H` side by side with the right track `dig↑ Y`). -/
def headPart (k : ℕ) (H : List ℕ) (Y : ℕ) : List (Option ℕ × Option ℕ) :=
  (List.zip H (digUp k Y)).map (fun ab => ((some ab.1 : Option ℕ), (some ab.2 : Option ℕ)))

/-- The remark after the definition of leading-digit alignment in the second revision of the paper (the case $i = 0$): if the left track is `H ++ D` (no blanks) and `H` has the same
length as `Y`, then `⟨val↑(H ++ D), Y⟩↑` is the word consisting of the upper part followed by letters `(d, □)` whose right track is blank. -/
lemma encTop_up {k : ℕ} (hk : 2 ≤ k) {H D : List ℕ} {Y : ℕ} (hdig : Dig k (H ++ D))
    (hhead : (H ++ D).head? ≠ some 0) (hH : H.length = (digUp k Y).length) :
    encTop k (valUp k (H ++ D)) Y = headPart k H Y ++ D.map tl := by
  unfold encTop headPart
  rw [digUp_valUp hk hdig hhead]
  simp only [List.length_append, hH]
  have h1 : max ((digUp k Y).length + D.length) (digUp k Y).length -
      ((digUp k Y).length + D.length) = 0 := by omega
  have h2 : max ((digUp k Y).length + D.length) (digUp k Y).length - (digUp k Y).length =
      D.length := by omega
  rw [h1, h2, List.replicate_zero, List.append_nil, List.map_append,
    List.zip_append (by simp [hH])]
  congr 1
  · exact zip_map_some_some H (digUp k Y)
  · rw [zip_map_some_replicate]
    rfl

/-! ## The pumping lemma for the padded part -/

/-- **The pumping lemma for the padded part** (complete). -/
theorem top_pump {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) (A : DFA (Option ℕ × Option ℕ) σ)
    (X Y : ℕ) (hacc : encTop k X Y ∈ A.accepts)
    (hlen : (Nat.digits k Y).length + Fintype.card σ < (Nat.digits k X).length) :
    ∃ (f : ℕ → ℕ) (β p : ℕ), 1 ≤ β ∧ 1 ≤ p ∧ p ≤ Fintype.card σ ∧
      (∀ t, encTop k (f t) Y ∈ A.accepts ∧ f (t + 1) = f t + β * k ^ (p * t)) ∧
      f 0 = X ∧ (∀ t, (Nat.digits k (f t)).length = (Nat.digits k X).length + p * t) ∧
      k ^ ((Nat.digits k X).length - (Nat.digits k Y).length - Fintype.card σ + 1) ∣ β := by
  -- Notation
  set N := Fintype.card σ with hN
  set dX := digUp k X with hdXdef
  set LX := (Nat.digits k X).length with hLX
  set LY := (Nat.digits k Y).length with hLY
  have hdXlen : dX.length = LX := len_digUp k X
  have hLYup : (digUp k Y).length = LY := len_digUp k Y
  have hX0 : X ≠ 0 := by
    intro h
    have : LX = 0 := by rw [hLX, h]; simp
    omega
  have hdX : Dig k dX := digUp_dig hk X
  have hdXhead : dX.head? ≠ some 0 := digUp_head hX0
  -- $U$ (of length `len Y`) and $V$ of the second revision of the paper
  set H := dX.take LY with hHdef
  set D := dX.drop LY with hDdef
  have hHD : H ++ D = dX := List.take_append_drop _ _
  have hHlen : H.length = LY := by rw [hHdef, List.length_take]; omega
  have hDlen : D.length = LX - LY := by rw [hDdef, List.length_drop]; omega
  have hHD_dig : Dig k (H ++ D) := by rw [hHD]; exact hdX
  have hHD_head : (H ++ D).head? ≠ some 0 := by rw [hHD]; exact hdXhead
  have hXval : valUp k (H ++ D) = X := by rw [hHD]; exact valUp_digUp k X
  have hencX : encTop k X Y = headPart k H Y ++ D.map tl := by
    rw [← hXval]; exact encTop_up hk hHD_dig hHD_head (by rw [hHlen, hLYup])
  rw [hencX] at hacc
  have hvlen : Fintype.card σ < (D.map tl).length := by rw [List.length_map, hDlen]; omega
  -- The lemma on pumping inside a region (`pump_region_len`)
  obtain ⟨a, b, c, r, hsplit, hbne, hrne, habc, hpump⟩ := AutoWF2e.pump_region_len A hacc hvlen
  -- Return the decomposition of `V` to the left track
  obtain ⟨l1, Dr, hD1, hl1, hDr⟩ := List.map_eq_append_iff.mp hsplit
  obtain ⟨l2, Dc, hl2, hl2m, hDc⟩ := List.map_eq_append_iff.mp hl1
  obtain ⟨Da, Db, hl3, hDa, hDb⟩ := List.map_eq_append_iff.mp hl2m
  subst hDa hDb hDc hDr
  subst hl3
  subst hl2
  have hDeq : D = Da ++ Db ++ Dc ++ Dr := hD1
  have hDbne : Db ≠ [] := by intro h; apply hbne; rw [h]; rfl
  have hDrne : Dr ≠ [] := by intro h; apply hrne; rw [h]; rfl
  have habcN : Da.length + Db.length + Dc.length = N := by
    have h := habc
    simp only [List.length_append, List.length_map] at h
    omega
  have hDbpos : 1 ≤ Db.length := List.length_pos_iff.mpr hDbne
  have hDrpos : 1 ≤ Dr.length := List.length_pos_iff.mpr hDrne
  have hLXsum : LX = LY + (Da.length + Db.length + Dc.length + Dr.length) := by
    have := congrArg List.length hDeq
    simp only [List.length_append] at this
    omega
  -- Digits and head
  have hdXeq : dX = H ++ (Da ++ Db ++ Dc ++ Dr) := by rw [← hDeq, hHD]
  have hdig_all : Dig k (H ++ (Da ++ Db ++ Dc ++ Dr)) := by rw [← hdXeq]; exact hdX
  have hH_dig : Dig k H := hdig_all.of_append_left
  have hDa_dig : Dig k Da :=
    (hdig_all.of_append_right).of_append_left.of_append_left.of_append_left
  have hDb_dig : Dig k Db :=
    (hdig_all.of_append_right).of_append_left.of_append_left.of_append_right
  have hDc_dig : Dig k Dc := (hdig_all.of_append_right).of_append_left.of_append_right
  have hDr_dig : Dig k Dr := (hdig_all.of_append_right).of_append_right
  -- The common prefix `H ++ Da ++ Db` (nonempty)
  have hPBne : H ++ Da ++ Db ≠ [] := by simp [hDbne]
  have hPBhead : (H ++ Da ++ Db).head? ≠ some 0 := by
    have : dX = (H ++ Da ++ Db) ++ (Dc ++ Dr) := by rw [hdXeq]; simp [List.append_assoc]
    rw [this, List.head?_append_of_ne_nil _ hPBne] at hdXhead
    exact hdXhead
  -- The left track of the pumped word, $D_t = P B^{t+1} R$
  let Dt : ℕ → List ℕ := fun t => Da ++ (List.replicate (t + 1) Db).flatten ++ Dc ++ Dr
  let f : ℕ → ℕ := fun t => valUp k (H ++ Dt t)
  have hDt_dig : ∀ t, Dig k (H ++ Dt t) := fun t =>
    hH_dig.append (((hDa_dig.append (Dig.flatten_replicate hDb_dig _)).append hDc_dig).append hDr_dig)
  have hDt_eq : ∀ t, H ++ Dt t = (H ++ Da ++ Db) ++ ((List.replicate t Db).flatten ++ Dc ++ Dr) := by
    intro t
    simp only [Dt, List.replicate_succ, List.flatten_cons, List.append_assoc]
  have hDt_head : ∀ t, (H ++ Dt t).head? ≠ some 0 := by
    intro t
    rw [hDt_eq t, List.head?_append_of_ne_nil _ hPBne]
    exact hPBhead
  have henc_t : ∀ t, encTop k (f t) Y = headPart k H Y ++ (Dt t).map tl := fun t =>
    encTop_up hk (hDt_dig t) (hDt_head t) (by rw [hHlen, hLYup])
  -- Values
  set p := Db.length with hp
  set π := valUp k (H ++ Da) with hπ
  set ϑ := valUp k Db with hϑ
  set ρ := valUp k (Dc ++ Dr) with hρ
  set c := (Dc ++ Dr).length with hc
  let V : ℕ → ℕ := fun n => valUp k (List.replicate n Db).flatten
  have hV : ∀ n, V (n + 1) = k ^ (n * p) * ϑ + V n := by
    intro n
    show valUp k (List.replicate (n + 1) Db).flatten = _
    rw [List.replicate_succ, List.flatten_cons, valUp_append, length_flatten_replicate]
  have hf_val : ∀ t, f t = k ^ c * (k ^ ((t + 1) * p) * π + V (t + 1)) + ρ := by
    intro t
    show valUp k (H ++ Dt t) = _
    have : H ++ Dt t = ((H ++ Da) ++ (List.replicate (t + 1) Db).flatten) ++ (Dc ++ Dr) := by
      simp only [Dt, List.append_assoc]
    rw [this, valUp_append, valUp_append, length_flatten_replicate]
  have hkp : 1 ≤ k ^ p := Nat.one_le_pow _ _ (by omega)
  obtain ⟨K', hK'⟩ : ∃ K', k ^ p = K' + 1 := ⟨k ^ p - 1, by omega⟩
  have hK'pos : 1 ≤ K' := by
    have : k ≤ k ^ p := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ p := Nat.pow_le_pow_right (by omega) hDbpos
    omega
  -- $\beta = k^{p+c}((k^p-1)\pi+\vartheta)$
  refine ⟨f, k ^ p * k ^ c * (K' * π + ϑ), p, ?_, hDbpos, ?_, ?_, ?_, ?_, ?_⟩
  · -- $\beta \ge 1$
    have hPB1 : 1 ≤ valUp k (H ++ Da ++ Db) :=
      one_le_valUp hk ((hH_dig.append hDa_dig).append hDb_dig) hPBhead hPBne
    rw [valUp_append] at hPB1
    have hK1 : 1 ≤ K' * π + ϑ := by
      rcases Nat.eq_zero_or_pos π with h0 | h0
      · rw [← hπ, h0] at hPB1; simp at hPB1; rw [h0]; simpa using hPB1
      · have : 1 ≤ K' * π := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        omega
    have h1 : 1 ≤ k ^ p * k ^ c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 1 = 1 * 1 := rfl
      _ ≤ k ^ p * k ^ c * (K' * π + ϑ) := Nat.mul_le_mul h1 hK1
  · omega
  · intro t
    refine ⟨?_, ?_⟩
    · -- Acceptance
      rw [henc_t t]
      have h := hpump (t + 1)
      have hmap : (Dt t).map tl =
          List.map tl Da ++ (List.replicate (t + 1) (List.map tl Db)).flatten ++ List.map tl Dc ++
            List.map tl Dr := by
        simp only [Dt, List.map_append, List.map_flatten, List.map_replicate]
      rw [hmap]
      exact h
    · -- The recursion $X_{t+1} = X_t + \beta k^{pt}$
      rw [hf_val (t + 1), hf_val t, hV (t + 1)]
      have e1 : k ^ ((t + 1 + 1) * p) = (k ^ p) ^ (t + 2) := by rw [← pow_mul]; ring_nf
      have e2 : k ^ ((t + 1) * p) = (k ^ p) ^ (t + 1) := by rw [← pow_mul]; ring_nf
      have e3 : k ^ (p * t) = (k ^ p) ^ t := by rw [← pow_mul]
      rw [e1, e2, e3, hK']
      ring
  · -- $X_0 = X$
    show valUp k (H ++ Dt 0) = X
    have : H ++ Dt 0 = H ++ D := by
      simp only [Dt, zero_add, List.replicate_one, List.flatten_cons, List.flatten_nil,
        List.append_nil, hDeq]
    rw [this, hXval]
  · -- $\mathrm{len}(X_t) = \mathrm{len}(X) + pt$
    intro t
    rw [← len_digUp, digUp_valUp hk (hDt_dig t) (hDt_head t)]
    simp only [Dt, List.length_append, length_flatten_replicate]
    rw [hLXsum, hHlen]
    ring
  · -- (c)
    have hexp : LX - LY - N + 1 ≤ p + c := by
      rw [hc, List.length_append]
      omega
    have : k ^ p * k ^ c * (K' * π + ϑ) = k ^ (p + c) * (K' * π + ϑ) := by rw [pow_add]
    rw [this]
    exact Dvd.dvd.mul_right (pow_dvd_pow k hexp) _

theorem topPump : topPump_stmt.{u} := fun hk A X Y hacc hlen => top_pump hk A X Y hacc hlen

/-! ## The digit bound below a finite lower set -/

/-- **The digit bound below a finite lower set** (complete). Uses neither transitivity, nor irreflexivity, nor well-foundedness. -/
theorem top_len {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    {A : DFA (Option ℕ × Option ℕ) σ} (hA : RelRecognizedTop k R A) (x : ℕ)
    (hfin : {y | R y x}.Finite) (y : ℕ) (hyx : R y x) :
    (Nat.digits k y).length ≤ (Nat.digits k x).length + Fintype.card σ ∧
      y < k ^ Fintype.card σ * (k * x + 1) := by
  have hlen : (Nat.digits k y).length ≤ (Nat.digits k x).length + Fintype.card σ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨f, β, p, hβ, -, -, hf, -, -, -⟩ := top_pump hk A y x ((hA y x).mpr hyx) hcon
    have hmono : StrictMono f := strictMono_nat_of_lt_succ fun t => by
      rw [(hf t).2]
      have : 0 < β * k ^ (p * t) := Nat.mul_pos hβ (pow_pos (by omega) _)
      omega
    exact (Set.infinite_of_injective_forall_mem hmono.injective
      (fun t => (hA (f t) x).mp (hf t).1)) hfin
  exact ⟨hlen, lt_of_len_le hk hlen⟩

theorem topLen : topLen_stmt.{u} := by
  intro σ _ k hk R A hA x hfin y hyx
  exact top_len hk hA x hfin y hyx

end Collatz.Buchi.R3.TopFin
