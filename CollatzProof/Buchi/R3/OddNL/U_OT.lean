/-
Implementation of module `U_OT` (types: completions of the guard by type, two words of the same type, $w_S$, pigeonhole; stages 1 to the start of 3 of the proof of `OddNL.oddNL`).
The declarations are proved without gaps. The auxiliary lemmas are in the namespace
`Collatz.Buchi.R3.OddNL.OT`. It uses `U_U1b` of `R3/H5` (`guard`, `typ_append`, `excl_transfer`,
`U1b.typ_congr_left/right`, `U1b.digits_ofDigits_of_canon`, `U1b.canon_append`).


Outline of the proof:
* `exclFamilyTyp`: copy the proof of `H5.exclFamily` (`U_U1b.lean`) and make the completions depend on the type. For a type $T$, if some digit word $w$ has
  $\mu(w) = T$, choose for one such $w$ the completion $\zeta$ of `H5.guard` and set it as $\zeta(T)$.
  If $\mu(v) = T$, then $\mu(\mathsf u v) = \mu(\mathsf u w)$ (congruence from the left), so $\mu(\mathsf u v\zeta) = \mu(\mathsf u w\zeta)
  = \mu(\mathsf u)$.
* `twoWords`: there are $k^{\ell_b} > 2^{q^2}$ words `wd k ℓ_b ω` ($\omega < k^{\ell_b}$) of length $\ell_b := q^2 + 1$, and the types are
  elements of `Set (τ × τ)`, of which there are $2^{q^2}$, so pigeonhole applies. $[\mathrm{wd}(\omega)] = \omega$.
* `typ_wS`: induction on $M$, `typ_append` and $\mu(\alpha_0) = \mu(\alpha_1)$.
* `pigeon_typ`, `pigeon_mod`: sum of the fiber sizes (`Finset.card_eq_sum_card_fiberwise`) and contradiction.
* `ofDigits_wS`: $[w_S] = \sum_{j<M}U^j[\text{block }j]$ (induction on $M$, `Nat.ofDigits_append`).
-/
import CollatzProof.Buchi.R3.OddNL.Defs
import CollatzProof.Buchi.R3.H5.U_U1b

set_option autoImplicit false

namespace Collatz.Buchi.R3.OddNL

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H5

namespace OT

lemma wd_length (k w ω : ℕ) : (wd k w ω).length = w := by simp [wd]

/-- $[\mathrm{pad}_w(\omega)] = \omega \bmod k^w$ (the same as `U5c.ofDigits_wd` of `R3/H5`; U5c is not imported). -/
lemma ofDigits_wd (k w ω : ℕ) : Nat.ofDigits k (wd k w ω) = ω % k ^ w := by
  induction w with
  | zero => simp [wd, Nat.mod_one]
  | succ w ih =>
    have hs : wd k (w + 1) ω = wd k w ω ++ [ω / k ^ w % k] := by simp [wd, List.range_succ]
    rw [hs, Nat.ofDigits_append, ih, wd_length, Nat.mod_pow_succ]
    simp [Nat.ofDigits]

lemma dig_wd {k : ℕ} (hk : 0 < k) (w ω : ℕ) : Dig k (wd k w ω) := by
  intro d hd
  simp only [wd, List.mem_map, List.mem_range] at hd
  obtain ⟨i, -, rfl⟩ := hd
  exact Nat.mod_lt _ hk

lemma wS_zero (α0 α1 : List ℕ) (S : Finset ℕ) : wS α0 α1 0 S = [] := by simp [wS]

lemma wS_succ (α0 α1 : List ℕ) (M : ℕ) (S : Finset ℕ) :
    wS α0 α1 (M + 1) S = wS α0 α1 M S ++ (if M ∈ S then α1 else α0) := by
  simp [wS, List.range_succ, List.flatMap_append]

lemma length_wS (α0 α1 : List ℕ) {lb : ℕ} (h0 : α0.length = lb) (h1 : α1.length = lb) (M : ℕ)
    (S : Finset ℕ) : (wS α0 α1 M S).length = M * lb := by
  induction M with
  | zero => simp [wS_zero]
  | succ M ih =>
    rw [wS_succ, List.length_append, ih]
    split_ifs <;> simp [h0, h1, Nat.succ_mul]

/-- $[w_S] = \sum_{j<M}U^j[\text{block }j]$, $U = k^{\ell_b}$. -/
lemma ofDigits_wS_gen (k : ℕ) {α0 α1 : List ℕ} {lb : ℕ} (h0 : α0.length = lb)
    (h1 : α1.length = lb) (M : ℕ) (S : Finset ℕ) :
    Nat.ofDigits k (wS α0 α1 M S) = ∑ j ∈ Finset.range M,
      (k ^ lb) ^ j * (if j ∈ S then Nat.ofDigits k α1 else Nat.ofDigits k α0) := by
  induction M with
  | zero => simp [wS_zero]
  | succ M ih =>
    rw [wS_succ, Nat.ofDigits_append, ih, length_wS α0 α1 h0 h1 M S, Finset.sum_range_succ,
      ← pow_mul']
    split_ifs <;> rfl

end OT

section Auto

variable {τ : Type*}

open OT U1b in
/-- **The family for (E′), with completions by type** (stages 1 and 2 of the proof of `OddNL.oddNL`). As `H5.exclFamily`, but the completion $\zeta$ is
determined by the type `typ N k v` of the word `v` alone (needed in stage 3 to fix $b = [\zeta f]$ independently of $S$ and $s$). -/
lemma exclFamilyTyp [Fintype τ] {N : DFA (ℕ × ℕ) τ} {k : ℕ} (hk : 2 ≤ k) {R : ℕ → ℕ → Prop}
    (hN : RelRecognizedBy k R N) (hwf : WellFounded R) :
    ∃ (u l f : List ℕ) (Bp : ℕ) (ζ : Set (τ × τ) → List ℕ),
      u ≠ [] ∧ Dig k u ∧ Canon u ∧ Dig k l ∧ Dig k f ∧
      (∀ v, Dig k v → Dig k (ζ (typ N k v)) ∧ ζ (typ N k v) ≠ [] ∧ Canon (ζ (typ N k v) ++ f) ∧
          (ζ (typ N k v) ++ f).length ≤ Bp) ∧
      ∀ v, Dig k v → ∀ (y : ℕ) (α β : List ℕ), Nat.digits k y = α ++ u ++ β →
        (l ++ u ++ v ++ ζ (typ N k v) ++ f).length ≤ α.length →
          ¬ R y (Nat.ofDigits k (l ++ u ++ v ++ ζ (typ N k v) ++ f)) := by
  classical
  obtain ⟨u, hu0, hud, huc, Cu, hG⟩ := guard N hk
  -- if the type `T` has a representative digit word, the completion of that representative works for every word of type `T`.
  have hrep : ∀ T : Set (τ × τ), (∃ w, Dig k w ∧ typ N k w = T) →
      ∃ ζ : List ℕ, ζ ≠ [] ∧ Dig k ζ ∧ Canon ζ ∧ ζ.length ≤ Cu ∧
        ∀ v, typ N k v = T → typ N k (u ++ v ++ ζ) = typ N k u := by
    rintro T ⟨w, hw, rfl⟩
    obtain ⟨ζ, h1, h2, h3, h4, h5⟩ := hG w hw
    refine ⟨ζ, h1, h2, h3, h4, fun v hvT => ?_⟩
    rw [typ_congr_left N k (typ_congr_right N k hvT u) ζ, h5]
  -- completions by type (anything for types without a representative).
  let ζ : Set (τ × τ) → List ℕ := fun T =>
    if h : ∃ w, Dig k w ∧ typ N k w = T then Classical.choose (hrep T h) else [1]
  have hζ : ∀ v, Dig k v → ζ (typ N k v) ≠ [] ∧ Dig k (ζ (typ N k v)) ∧ Canon (ζ (typ N k v)) ∧
      (ζ (typ N k v)).length ≤ Cu ∧ typ N k (u ++ v ++ ζ (typ N k v)) = typ N k u := by
    intro v hv
    have hex : ∃ w, Dig k w ∧ typ N k w = typ N k v := ⟨v, hv, rfl⟩
    have hval : ζ (typ N k v) = Classical.choose (hrep _ hex) := by
      simp only [ζ, hex, ↓reduceDIte]
    obtain ⟨h1, h2, h3, h4, h5⟩ := Classical.choose_spec (hrep _ hex)
    rw [hval]
    exact ⟨h1, h2, h3, h4, h5 v rfl⟩
  -- a minimal element $x^*$ of $\mathcal F_u$.
  have hne : (Fu k u).Nonempty := by
    refine ⟨Nat.ofDigits k u, ?_, ?_⟩
    · by_contra h0
      have h0' : Nat.ofDigits k u = 0 := by omega
      have := digits_ofDigits_of_canon hk hud huc
      rw [h0', Nat.digits_zero] at this
      exact hu0 this.symm
    · rw [digits_ofDigits_of_canon hk hud huc]
  obtain ⟨xs, ⟨_, hxsF⟩, hmin⟩ := hwf.has_min (Fu k u) hne
  obtain ⟨l, f, hlf⟩ := hxsF
  have hld : Dig k l := fun d hd => dig_digits hk xs d (hlf ▸ by simp [hd])
  have hfd : Dig k f := fun d hd => dig_digits hk xs d (hlf ▸ by simp [hd])
  have hfc : Canon f := by
    have := canon_digits k xs
    rw [← hlf] at this
    exact canon_of_suffix this
  refine ⟨u, l, f, Cu + f.length, ζ, hu0, hud, huc, hld, hfd, ?_, ?_⟩
  · intro v hv
    obtain ⟨h1, h2, h3, h4, -⟩ := hζ v hv
    refine ⟨h2, h1, canon_append h3 hfc, ?_⟩
    simp only [List.length_append]; omega
  · intro v hv y α β hy hlen hR
    obtain ⟨h1, h2, h3, -, h5⟩ := hζ v hv
    have hW : Nat.digits k (Nat.ofDigits k (l ++ u ++ v ++ ζ (typ N k v) ++ f)) =
        l ++ u ++ v ++ ζ (typ N k v) ++ f := by
      apply digits_ofDigits_of_canon hk
      · exact Dig.append (Dig.append (Dig.append (Dig.append hld hud) hv) h2) hfd
      · have : l ++ u ++ v ++ ζ (typ N k v) ++ f = (l ++ u ++ v) ++ (ζ (typ N k v) ++ f) := by
          simp only [List.append_assoc]
        rw [this]
        exact canon_append_ne_nil (canon_append h3 hfc) (by simp [h1])
    have htyp : typ N k (Nat.digits k (Nat.ofDigits k (l ++ u ++ v ++ ζ (typ N k v) ++ f)))
        = typ N k (Nat.digits k xs) := by
      rw [hW, ← hlf]
      have : l ++ u ++ v ++ ζ (typ N k v) ++ f = l ++ (u ++ v ++ ζ (typ N k v)) ++ f := by
        simp only [List.append_assoc]
      rw [this, typ_congr_left N k (typ_congr_right N k h5 l) f]
    obtain ⟨y', hy'F, hy'R⟩ := excl_transfer hk hN hu0 huc htyp hy (by rw [hW]; exact hlen) hR
    exact hmin y' hy'F hy'R

open OT in
/-- **Two words of the same type** (stage 2 of the proof of `OddNL.oddNL`): pigeonhole with a length such that $k^{\ell_b} > \lvert\mathcal T\rvert$. The one with the smaller value is $\alpha_0$. -/
lemma twoWords [Fintype τ] (N : DFA (ℕ × ℕ) τ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (lb : ℕ) (α0 α1 : List ℕ), 1 ≤ lb ∧ α0.length = lb ∧ α1.length = lb ∧ Dig k α0 ∧ Dig k α1 ∧
      Nat.ofDigits k α0 < Nat.ofDigits k α1 ∧ typ N k α0 = typ N k α1 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card τ * Fintype.card τ + 1 := ⟨_, rfl⟩
  have hcard : Fintype.card (Set (τ × τ)) < Fintype.card (Fin (k ^ n)) := by
    rw [Fintype.card_set, Fintype.card_prod, Fintype.card_fin]
    calc 2 ^ (Fintype.card τ * Fintype.card τ) < 2 ^ n :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ k ^ n := Nat.pow_le_pow_left hk n
  obtain ⟨a, b, hab, he⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (k ^ n) => typ N k (wd k n i)) hcard
  have hval : ∀ i : Fin (k ^ n), Nat.ofDigits k (wd k n i) = i := fun i => by
    rw [ofDigits_wd, Nat.mod_eq_of_lt i.isLt]
  have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  have hk0 : 0 < k := by omega
  rcases lt_or_gt_of_ne hab' with h | h
  · exact ⟨n, wd k n a, wd k n b, by omega, wd_length _ _ _, wd_length _ _ _, dig_wd hk0 _ _,
      dig_wd hk0 _ _, by rw [hval, hval]; exact h, he⟩
  · exact ⟨n, wd k n b, wd k n a, by omega, wd_length _ _ _, wd_length _ _ _, dig_wd hk0 _ _,
      dig_wd hk0 _ _, by rw [hval, hval]; exact h, he.symm⟩

open OT in
/-- The type of $w_S$ does not depend on $S$. -/
lemma typ_wS (N : DFA (ℕ × ℕ) τ) (k : ℕ) {α0 α1 : List ℕ} (h : typ N k α0 = typ N k α1)
    (M : ℕ) (S : Finset ℕ) : typ N k (wS α0 α1 M S) = typ N k (wS α0 α1 M ∅) := by
  induction M with
  | zero => simp [wS_zero]
  | succ M ih =>
    rw [wS_succ, wS_succ, U1b.typ_congr_left N k ih]
    apply U1b.typ_congr_right
    split_ifs <;> simp_all

open Classical in
/-- Pigeonhole (the type $\tau$ of stage 2): $\lvert A\rvert \ge k^L/\lvert\mathcal T\rvert$, $\lvert\mathcal T\rvert \le 2^{q^2}$. -/
lemma pigeon_typ [Fintype τ] (N : DFA (ℕ × ℕ) τ) (k L : ℕ) :
    ∃ T0 : Set (τ × τ), k ^ L ≤ 2 ^ (Fintype.card τ * Fintype.card τ) *
      ((Finset.range (k ^ L)).filter (fun s => typ N k (wd k L s) = T0)).card := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun s => typ N k (wd k L s))
    (s := Finset.range (k ^ L)) (t := (Finset.univ : Finset (Set (τ × τ))))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_range] at hsum
  have hlt : ∑ T0 : Set (τ × τ), 2 ^ (Fintype.card τ * Fintype.card τ) *
      ((Finset.range (k ^ L)).filter (fun s => typ N k (wd k L s) = T0)).card <
      ∑ _T0 : Set (τ × τ), k ^ L :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun T0 _ => hcon T0)
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_univ, Fintype.card_set,
    Fintype.card_prod, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

end Auto

lemma wS_length (α0 α1 : List ℕ) {lb : ℕ} (h0 : α0.length = lb) (h1 : α1.length = lb) (M : ℕ)
    (S : Finset ℕ) : (wS α0 α1 M S).length = M * lb :=
  OT.length_wS α0 α1 h0 h1 M S

lemma wS_dig {k : ℕ} {α0 α1 : List ℕ} (h0 : Dig k α0) (h1 : Dig k α1) (M : ℕ) (S : Finset ℕ) :
    Dig k (wS α0 α1 M S) := by
  intro d hd
  simp only [wS, List.mem_flatMap, List.mem_range] at hd
  obtain ⟨j, -, hj⟩ := hd
  split_ifs at hj
  · exact h1 d hj
  · exact h0 d hj

open OT in
/-- $[w_S] = [\alpha_0]\sum_{j<M}U^j + \Delta\sigma_S$, $U = k^{\ell_b}$, $\Delta = [\alpha_1] - [\alpha_0] \ge 0$. -/
lemma ofDigits_wS (k : ℕ) {α0 α1 : List ℕ} {lb : ℕ} (h0 : α0.length = lb) (h1 : α1.length = lb)
    (hle : Nat.ofDigits k α0 ≤ Nat.ofDigits k α1) (M : ℕ) {S : Finset ℕ} (hS : S ⊆ Finset.range M) :
    Nat.ofDigits k (wS α0 α1 M S) = Nat.ofDigits k α0 * ∑ j ∈ Finset.range M, (k ^ lb) ^ j +
      (Nat.ofDigits k α1 - Nat.ofDigits k α0) * ∑ j ∈ S, (k ^ lb) ^ j := by
  classical
  have hsum : ∑ j ∈ S, (k ^ lb) ^ j = ∑ j ∈ Finset.range M, if j ∈ S then (k ^ lb) ^ j else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]
  rw [ofDigits_wS_gen k h0 h1 M S, hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

/-- Pigeonhole (the class $s_{\gamma_0}$ of stage 3). -/
lemma pigeon_mod (A : Finset ℕ) (v : ℕ) :
    ∃ c < 2 ^ v, A.card ≤ 2 ^ v * (A.filter (fun s => s % 2 ^ v = c)).card := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hmaps : Set.MapsTo (fun s => s % 2 ^ v) (A : Set ℕ) (Finset.range (2 ^ v) : Set ℕ) :=
    fun s _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)))
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hlt : ∑ c ∈ Finset.range (2 ^ v), 2 ^ v * (A.filter (fun s => s % 2 ^ v = c)).card <
      ∑ _c ∈ Finset.range (2 ^ v), A.card :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by positivity)⟩
      (fun c hc => hcon c (Finset.mem_range.mp hc))
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

end Collatz.Buchi.R3.OddNL
