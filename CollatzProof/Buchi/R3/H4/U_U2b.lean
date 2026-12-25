import CollatzProof.Buchi.R3.H4.Defs
import CollatzProof.Buchi.R3.H4.U_U2a

/-!
# Implementation `U_U2b` of `R3/H4`: the cylinder lemma (cylinders and lower density)

Proves `lemma1_cyl` and `lemma1_density` without `sorry`.
The upstream `exists_bottom_acc` is used from `U_U2a`.

Route (the second half of the written proof): take a set `B` closed under letters and strongly connected that contains an accepting state `qa`,
and a word `v` leading into it. For each state `q` of `B` choose a short word `ψ q` from `q` to `qa`, and set `φ z := ψ (δ(start, v z))`.
Lower density: the `k^L` words `z` of length `L` give distinct values `val(v z φ z) < k^{|v|+L+b}` (the written proof uses the
`(k-1)k^{L-1}` words whose most significant digit is nonzero, but since the value of `z` is the lower `L` digits of the quotient
of `val(v z φ z)` by `k^{|v|}`, the map is injective on all `z`). Auxiliary lemmas are in the namespace `Collatz.Buchi.R3.H4.UU2b`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H4.UU2b

open Collatz.Buchi Collatz.Buchi.TopShort Collatz.Buchi.R3.H4

/-- The word of the lower `L` digits of `n` (from the least significant digit, padded with 0). -/
def pd (k : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | L + 1, n => (n % k) :: pd k L (n / k)

lemma pd_dig {k : ℕ} (hk : 1 ≤ k) : ∀ L n, Dig k (pd k L n) := by
  intro L
  induction L with
  | zero => intro n; exact Dig.nil k
  | succ L ih =>
    intro n x hx
    simp only [pd, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by omega)
    · exact ih _ x hx

lemma pd_length (k : ℕ) : ∀ L n, (pd k L n).length = L := by
  intro L
  induction L with
  | zero => intro n; rfl
  | succ L ih => intro n; simp [pd, ih]

lemma ofDigits_pd (k : ℕ) : ∀ L n, Nat.ofDigits k (pd k L n) = n % k ^ L := by
  intro L
  induction L with
  | zero => intro n; simp [pd, Nat.mod_one]
  | succ L ih =>
    intro n
    rw [pd, Nat.ofDigits_cons, ih, pow_succ', Nat.mod_mul]

lemma cnt_eq_card (S : Set ℕ) (X : ℕ) [DecidablePred (· ∈ S)] :
    cnt S X = ((Finset.range X).filter (fun n => n ∈ S)).card := by
  have : S ∩ Set.Iio X = ↑((Finset.range X).filter (fun n => n ∈ S)) := by
    ext n; simp [and_comm]
  rw [cnt, this, Set.ncard_coe_finset]

lemma cnt_mono (S : Set ℕ) {X Y : ℕ} (h : X ≤ Y) : cnt S X ≤ cnt S Y := by
  classical
  rw [cnt_eq_card, cnt_eq_card]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr h))

/-- Counting from a cylinder: if `v ++ z ++ φ z` always lies in `S` and `|φ z| ≤ b`, then `LDGe S 1 (k^(|v|+b+1))`. -/
theorem ldge_of_cyl {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ} (v : List ℕ) (φ : List ℕ → List ℕ) (b : ℕ)
    (hv : Dig k v)
    (h : ∀ z, Dig k z → Dig k (φ z) ∧ (φ z).length ≤ b ∧ Nat.ofDigits k (v ++ z ++ φ z) ∈ S) :
    LDGe S 1 (k ^ (v.length + b + 1)) := by
  classical
  refine ⟨k ^ (v.length + b), fun X hX => ?_⟩
  have hX0 : X ≠ 0 := by
    have : 0 < k ^ (v.length + b) := Nat.pow_pos (by omega)
    omega
  set l := Nat.log k X with hl
  have hXl : X < k ^ (l + 1) := Nat.lt_pow_succ_log_self (by omega) X
  have hlX : k ^ l ≤ X := Nat.pow_log_le_self k hX0
  have hvb : v.length + b ≤ l := Nat.le_log_of_pow_le (by omega) hX
  set L := l - (v.length + b) with hL
  have hlL : l = v.length + L + b := by omega
  let f : ℕ → ℕ := fun n => Nat.ofDigits k (v ++ pd k L n ++ φ (pd k L n))
  have hf : ∀ n, n < k ^ L →
      f n = Nat.ofDigits k v + k ^ v.length * (n + k ^ L * Nat.ofDigits k (φ (pd k L n))) := by
    intro n hn
    simp only [f, Nat.ofDigits_append, List.length_append, pd_length, ofDigits_pd,
      Nat.mod_eq_of_lt hn, pow_add]
    ring
  have hfS : ∀ n, n < k ^ L → f n ∈ S := fun n _ => (h _ (pd_dig (by omega) L n)).2.2
  have hflt : ∀ n, n < k ^ L → f n < k ^ l := by
    intro n _
    obtain ⟨h1, h2, -⟩ := h _ (pd_dig (by omega) L n)
    have hd : Dig k (v ++ pd k L n ++ φ (pd k L n)) := (hv.append (pd_dig (by omega) L n)).append h1
    have := Nat.ofDigits_lt_base_pow_length (b := k) (by omega) hd
    refine lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) ?_)
    simp only [List.length_append, pd_length]
    omega
  have hinj : Set.InjOn f ↑(Finset.range (k ^ L)) := by
    intro n1 hn1 n2 hn2 he
    have hn1' : n1 < k ^ L := Finset.mem_range.mp hn1
    have hn2' : n2 < k ^ L := Finset.mem_range.mp hn2
    rw [hf n1 hn1', hf n2 hn2'] at he
    have he2 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) (Nat.add_left_cancel he)
    have := congrArg (· % k ^ L) he2
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn1', Nat.mod_eq_of_lt hn2'] at this
    exact this
  have hsub : (Finset.range (k ^ L)).image f ⊆ (Finset.range (k ^ l)).filter (fun n => n ∈ S) := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    have hn' := Finset.mem_range.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hflt n hn'), hfS n hn'⟩
  have hcnt : k ^ L ≤ cnt S X := by
    calc k ^ L = ((Finset.range (k ^ L)).image f).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ ((Finset.range (k ^ l)).filter (fun n => n ∈ S)).card := Finset.card_le_card hsub
      _ = cnt S (k ^ l) := (cnt_eq_card S _).symm
      _ ≤ cnt S X := cnt_mono S hlX
  have e : k ^ (l + 1) = k ^ (v.length + b + 1) * k ^ L := by
    rw [← pow_add]; congr 1; omega
  calc 1 * X ≤ k ^ (l + 1) := by omega
    _ = k ^ (v.length + b + 1) * k ^ L := e
    _ ≤ k ^ (v.length + b + 1) * cnt S X := Nat.mul_le_mul_left _ hcnt

end Collatz.Buchi.R3.H4.UU2b

namespace Collatz.Buchi.R3.H4

open Collatz.Buchi Collatz.Buchi.TopShort

universe u

/-- Main theorem (the cylinder form of the cylinder lemma). -/
theorem lemma1_cyl : lemma1_cyl_stmt.{u} := by
  intro τ _ k hk D S hD hS
  classical
  obtain ⟨B, hBc, hBs, ⟨qa, hqaB, hqa⟩, v, hv, hvl, hvB⟩ := exists_bottom_acc hk D S hD hS
  have hBw : ∀ z q, q ∈ B → Dig k z → D.evalFrom q z ∈ B := by
    intro z
    induction z with
    | nil => intro q hq _; simpa using hq
    | cons d z ih =>
      intro q hq hz
      rw [DFA.evalFrom_cons]
      exact ih _ (hBc q hq d (hz d (by simp))) (fun x hx => hz x (by simp [hx]))
  let ψ : τ → List ℕ := fun q => if h : q ∈ B then Classical.choose (hBs q h qa hqaB) else []
  have hψ : ∀ q ∈ B, Dig k (ψ q) ∧ (ψ q).length < Fintype.card τ ∧ D.evalFrom q (ψ q) = qa := by
    intro q hq
    simp only [ψ, hq, ↓reduceDIte]
    exact Classical.choose_spec (hBs q hq qa hqaB)
  have hcard : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨D.start⟩
  refine ⟨v, fun z => ψ (D.evalFrom D.start (v ++ z)), Fintype.card τ - 1, hv, hvl, by omega,
    fun z hz => ?_⟩
  have hq : D.evalFrom D.start (v ++ z) ∈ B := by
    rw [DFA.evalFrom_of_append]; exact hBw z _ hvB hz
  obtain ⟨h1, h2, h3⟩ := hψ _ hq
  refine ⟨h1, by show (ψ (D.evalFrom D.start (v ++ z))).length ≤ Fintype.card τ - 1; omega, ?_⟩
  have hw : Dig k (v ++ z ++ ψ (D.evalFrom D.start (v ++ z))) := (hv.append hz).append h1
  refine (hD _ hw).1 ?_
  show D.evalFrom D.start (v ++ z ++ ψ (D.evalFrom D.start (v ++ z))) ∈ D.accept
  rw [DFA.evalFrom_of_append, h3]
  exact hqa

/-- Main theorem (the lower-density form of the cylinder lemma: `LDGe S (k-1) (k^(2·card τ+2))`).
Internal route: `lemma1_cyl` and counting from a cylinder, `LDGe S 1 (k^(|v|+b+1))`. -/
theorem lemma1_density : lemma1_density_stmt.{u} := by
  intro τ _ k hk D S hD hS
  obtain ⟨v, φ, b, hv, hvl, hb, h⟩ := lemma1_cyl.{u} hk D S hD hS
  obtain ⟨X0, hX0⟩ := UU2b.ldge_of_cyl hk v φ b hv h
  refine ⟨X0, fun X hX => ?_⟩
  have h1 := hX0 X hX
  have hpow : k ^ (v.length + b + 1 + 1) ≤ k ^ (2 * Fintype.card τ + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc (k - 1) * X ≤ k * X := Nat.mul_le_mul_right _ (by omega)
    _ ≤ k * (k ^ (v.length + b + 1) * cnt S X) := Nat.mul_le_mul_left _ (by simpa using h1)
    _ = k ^ (v.length + b + 1 + 1) * cnt S X := by rw [pow_succ]; ring
    _ ≤ k ^ (2 * Fintype.card τ + 2) * cnt S X := Nat.mul_le_mul_right _ hpow

end Collatz.Buchi.R3.H4
