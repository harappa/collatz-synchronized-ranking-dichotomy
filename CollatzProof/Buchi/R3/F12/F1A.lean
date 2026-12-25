import CollatzProof.Buchi.R3.F12.F0A

/-!
# Module `F12.F1A` of `R3/F12` (`F12.f1_pin3`)

Proves `F12.f1_pin3`.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.F12

open Collatz.Buchi Collatz.Buchi.TopShort

/-! ### Auxiliary lemmas (`F12.F1A`) -/

private lemma f1ac_reach_foldl {σ α : Type*} {δ : σ → α → σ} {A : α → Prop} {q τ : σ}
    (h : Reach δ A q τ) (w : List α) (hw : ∀ a ∈ w, A a) : Reach δ A q (w.foldl δ τ) := by
  obtain ⟨n, u, hu, -, rfl⟩ := h
  refine ⟨(u ++ w).length, u ++ w, fun a ha => ?_, rfl, by rw [List.foldl_append]⟩
  rcases List.mem_append.mp ha with h | h
  · exact hu a h
  · exact hw a h

/-- The word `w` concatenated `j` times (from the least significant digit). -/
private def f1ac_rep (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => w ++ f1ac_rep w j

private lemma f1ac_rep_dig {k : ℕ} {w : List ℕ} (hw : Dig k w) : ∀ j, Dig k (f1ac_rep w j)
  | 0 => Dig.nil k
  | j + 1 => hw.append (f1ac_rep_dig hw j)

/-- The written proof's $(\alpha\omega)(u) = \omega(\alpha(u))$ (`x ++ y` for Lean's lists from the least significant digit). -/
lemma f1ac_wv_append (k : ℕ) (x y : List ℕ) (u : ℕ) : wv k (x ++ y) u = wv k x (wv k y u) := by
  unfold wv
  rw [Nat.ofDigits_append, List.length_append, pow_add]
  ring

private lemma f1ac_wv_rep (k : ℕ) (w : List ℕ) (u : ℕ) :
    ∀ j, wv k (f1ac_rep w j) u = (wv k w)^[j] u
  | 0 => by simp [f1ac_rep, wv]
  | j + 1 => by rw [f1ac_rep, f1ac_wv_append, f1ac_wv_rep k w u j, Function.iterate_succ_apply']

lemma f1ac_dsteps_append {τ : Type*} (N : DFA (ℕ × ℕ) τ) (S : Set τ) (x y : List ℕ) :
    dsteps N S (x ++ y).reverse = dsteps N (dsteps N S y.reverse) x.reverse := by
  unfold dsteps
  rw [List.reverse_append, List.foldl_append]

private lemma f1ac_dsteps_rep {τ : Type*} (N : DFA (ℕ × ℕ) τ) {S : Set τ} {w : List ℕ}
    (hw : dsteps N S w.reverse = S) : ∀ j, dsteps N S (f1ac_rep w j).reverse = S
  | 0 => by simp [f1ac_rep, dsteps]
  | j + 1 => by rw [f1ac_rep, f1ac_dsteps_append, f1ac_dsteps_rep N hw j, hw]

private lemma f1ac_gs_succ (θ j : ℕ) : AutoWF.gs θ (j + 1) = 1 + θ * AutoWF.gs θ j := by
  have h := AutoWF.gs_add θ 1 j
  rw [Nat.add_comm 1 j] at h
  rw [h]
  simp [AutoWF.gs]

private lemma f1ac_gs_mul (t : ℕ) : ∀ j, t * AutoWF.gs (t + 1) j + 1 = (t + 1) ^ j
  | 0 => by simp [AutoWF.gs]
  | j + 1 => by
    rw [AutoWF.gs, pow_succ, ← f1ac_gs_mul t j]
    ring

/-- LTE: if $\theta = t + 1 \equiv 1 \pmod 3$, then $v_3(\mathrm{gs}\,\theta\,m) = v_3(m)$. -/
private lemma f1ac_v3_gs {t : ℕ} (ht : 3 ∣ t) (ht0 : t ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    padicValNat 3 (AutoWF.gs (t + 1) m) = padicValNat 3 m := by
  have h1 := padicValNat.pow_sub_pow (p := 3) (x := t + 1) (y := 1) (by decide) (by omega)
    (by simpa using ht) (by omega) hm
  rw [one_pow, Nat.add_sub_cancel] at h1
  have hgs0 : AutoWF.gs (t + 1) m ≠ 0 := by
    have := AutoWF.le_gs (t + 1) (by omega) m
    omega
  have h2 : (t + 1) ^ m - 1 = t * AutoWF.gs (t + 1) m := by
    have := f1ac_gs_mul t m
    omega
  rw [h2, padicValNat.mul ht0 hgs0] at h1
  omega

/-- Covering: if $3 \nmid u$, then $j \mapsto u\,\mathrm{gs}\,\theta\,j \bmod 3^N$ is surjective (injective on $j < 3^N$). -/
private lemma f1ac_cover {t : ℕ} (ht : 3 ∣ t) (ht0 : t ≠ 0) {u : ℕ} (hu : ¬ 3 ∣ u) (N r : ℕ)
    (hr : r < 3 ^ N) : ∃ j, (u * AutoWF.gs (t + 1) j) % 3 ^ N = r := by
  classical
  have hcopu : ∀ i, Nat.Coprime (3 ^ N) (u * (t + 1) ^ i) := by
    intro i
    refine Nat.Coprime.pow_left N ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr ?_)
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · exact hu h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
  let F : ℕ → ℕ := fun j => (u * AutoWF.gs (t + 1) j) % 3 ^ N
  have key : ∀ i j, i < j → j < 3 ^ N → F i = F j → False := by
    intro i j hlt hj hij
    have hg := AutoWF.gs_add (t + 1) i (j - i)
    rw [Nat.add_sub_cancel' hlt.le] at hg
    have hmod : u * AutoWF.gs (t + 1) i + u * (t + 1) ^ i * AutoWF.gs (t + 1) (j - i) ≡
        u * AutoWF.gs (t + 1) i + 0 [MOD 3 ^ N] := by
      have he : u * AutoWF.gs (t + 1) j =
          u * AutoWF.gs (t + 1) i + u * (t + 1) ^ i * AutoWF.gs (t + 1) (j - i) := by
        rw [hg]; ring
      rw [← he, add_zero]
      exact hij.symm
    have h0 := Nat.ModEq.add_left_cancel' _ hmod
    have hdvd : 3 ^ N ∣ u * (t + 1) ^ i * AutoWF.gs (t + 1) (j - i) :=
      (Nat.modEq_zero_iff_dvd).mp h0
    have hdvd2 : 3 ^ N ∣ AutoWF.gs (t + 1) (j - i) := by
      have := (hcopu i).dvd_of_dvd_mul_left (by rwa [mul_comm] at hdvd)
      exact this
    have hji : j - i ≠ 0 := by omega
    have hgs0 : AutoWF.gs (t + 1) (j - i) ≠ 0 := by
      have := AutoWF.le_gs (t + 1) (by omega) (j - i)
      omega
    rw [padicValNat_dvd_iff_le hgs0, f1ac_v3_gs ht ht0 hji, ← padicValNat_dvd_iff_le hji] at hdvd2
    have := Nat.le_of_dvd (by omega) hdvd2
    omega
  have hinj : Set.InjOn F (Finset.range (3 ^ N) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key i j h hj hij
    · exact key j i h hi hij.symm
  have himg : (Finset.range (3 ^ N)).image F = Finset.range (3 ^ N) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    · rw [Finset.card_image_of_injOn hinj]
  have hmem : r ∈ (Finset.range (3 ^ N)).image F := by
    rw [himg]; exact Finset.mem_range.mpr hr
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
  exact ⟨j, hj⟩

/-- The integer version (`f1ac_H`): $\varphi(x) = \theta x + b$, $\theta \equiv 1 \pmod 3$, $D_2 = \varphi(p) - p \ne 0$.
If $V \equiv p \pmod{3^{v_3(D_2)}}$, then for every $R'$ there is $j$ with $\varphi^j(p) \equiv V \pmod{3^{R'}}$. -/
private lemma f1ac_H {θ b p D2 : ℕ} (hθ3 : θ % 3 = 1) (hθ1 : 1 < θ) (hD : p + D2 = θ * p + b)
    (hD0 : D2 ≠ 0) (R' V : ℕ) (hV : V ≡ p [MOD 3 ^ padicValNat 3 D2]) :
    ∃ j, (fun x => θ * x + b)^[j] p ≡ V [MOD 3 ^ R'] := by
  obtain ⟨t, rfl⟩ : ∃ t, θ = t + 1 := ⟨θ - 1, by omega⟩
  have ht : 3 ∣ t := by omega
  have ht0 : t ≠ 0 := by omega
  have hit : ∀ j, (fun x => (t + 1) * x + b)^[j] p = p + D2 * AutoWF.gs (t + 1) j := by
    intro j
    induction j with
    | zero => simp [AutoWF.gs]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, f1ac_gs_succ]
      show (t + 1) * (p + D2 * AutoWF.gs (t + 1) j) + b = _
      calc (t + 1) * (p + D2 * AutoWF.gs (t + 1) j) + b
          = ((t + 1) * p + b) + D2 * ((t + 1) * AutoWF.gs (t + 1) j) := by ring
        _ = p + D2 + D2 * ((t + 1) * AutoWF.gs (t + 1) j) := by rw [hD]
        _ = _ := by ring
  set μ := padicValNat 3 D2 with hμ
  obtain ⟨u, hu⟩ : 3 ^ μ ∣ D2 := pow_padicValNat_dvd
  have hu3 : ¬ 3 ∣ u := by
    rintro ⟨u', rfl⟩
    exact pow_succ_padicValNat_not_dvd (p := 3) hD0 ⟨u', by rw [pow_succ]; exact hu.trans (by ring)⟩
  set V' := V + 3 ^ (R' + μ) * p with hV'
  have hV'p : V' ≡ p [MOD 3 ^ μ] := by
    have h0 : 3 ^ (R' + μ) * p ≡ 0 [MOD 3 ^ μ] :=
      Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) p)
    have := Nat.ModEq.add_left V h0
    rw [add_zero] at this
    exact this.trans hV
  have hV'V : V' ≡ V [MOD 3 ^ R'] := by
    have h0 : 3 ^ (R' + μ) * p ≡ 0 [MOD 3 ^ R'] :=
      Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) p)
    have := Nat.ModEq.add_left V h0
    rwa [add_zero] at this
  have hpV' : p ≤ V' := by
    have : p ≤ 3 ^ (R' + μ) * p := Nat.le_mul_of_pos_left p (by positivity)
    omega
  obtain ⟨w, hw⟩ : 3 ^ μ ∣ V' - p := (Nat.modEq_iff_dvd' hpV').mp hV'p.symm
  obtain ⟨j, hj⟩ := f1ac_cover ht ht0 hu3 R' (w % 3 ^ R') (Nat.mod_lt _ (by positivity))
  refine ⟨j, ?_⟩
  rw [hit j]
  have h1 : u * AutoWF.gs (t + 1) j ≡ w [MOD 3 ^ R'] := by
    unfold Nat.ModEq; rw [hj]
  have h2 : 3 ^ μ * (u * AutoWF.gs (t + 1) j) ≡ 3 ^ μ * w [MOD 3 ^ μ * 3 ^ R'] :=
    Nat.ModEq.mul_left' _ h1
  have h3 : D2 * AutoWF.gs (t + 1) j ≡ V' - p [MOD 3 ^ R'] := by
    have := Nat.ModEq.of_mul_left (3 ^ μ) h2
    rw [hw, hu, mul_assoc]
    exact this
  have h4 := Nat.ModEq.add_left p h3
  rw [Nat.add_sub_cancel' hpV'] at h4
  exact h4.trans hV'V

/-- Period (pigeonhole): if $\gcd(K, 3) = 1$, then the iteration of $x \mapsto Kx + c$ returns modulo $3^{R'}$ from every $x_0$. -/
private lemma f1ac_period {K c : ℕ} (hK : Nat.Coprime K 3) (R' x0 : ℕ) :
    ∃ m, 1 ≤ m ∧ (fun x => K * x + c)^[m] x0 ≡ x0 [MOD 3 ^ R'] := by
  set h : ℕ → ℕ := fun x => K * x + c with hh
  have hcop : Nat.Coprime (3 ^ R') K := Nat.Coprime.pow_left R' hK.symm
  have hcan1 : ∀ x y, h x ≡ h y [MOD 3 ^ R'] → x ≡ y [MOD 3 ^ R'] := by
    intro x y hxy
    exact Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' c hxy)
  have hcan : ∀ i x y, h^[i] x ≡ h^[i] y [MOD 3 ^ R'] → x ≡ y [MOD 3 ^ R'] := by
    intro i
    induction i with
    | zero => intro x y hxy; simpa using hxy
    | succ i ih =>
      intro x y hxy
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hxy
      exact hcan1 _ _ (ih _ _ hxy)
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨h^[i] x0 % 3 ^ R', Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ R')))
  have hij' : h^[i] x0 ≡ h^[j] x0 [MOD 3 ^ R'] := congrArg Fin.val hij
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨j - i, by omega, ?_⟩
    have : h^[j] x0 = h^[i] (h^[j - i] x0) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
    rw [this] at hij'
    exact hcan i _ _ hij'.symm
  · refine ⟨i - j, by omega, ?_⟩
    have : h^[i] x0 = h^[j] (h^[i - j] x0) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
    rw [this] at hij'
    exact hcan j _ _ hij'

/-- **`F12.min_rank`** ((MR) and (MR′)): on the component of a recurrent `q` (the set of states reachable from `q`),
there is a word `κ` (a word of minimal rank) whose image contains `q` and does not change whatever `β` is put in front. -/
theorem min_rank {σ α : Type*} [Finite σ] (δ : σ → α → σ) (A : α → Prop) {q : σ}
    (hq : Recurrent δ A q) :
    ∃ κ : List α, (∀ a ∈ κ, A a) ∧ (∃ τ, Reach δ A q τ ∧ κ.foldl δ τ = q) ∧
      ∀ β : List α, (∀ a ∈ β, A a) → ∃ τ, Reach δ A q τ ∧ (β ++ κ).foldl δ τ = q := by
  classical
  let C : Set σ := {τ | Reach δ A q τ}
  let Im : List α → Set σ := fun κ => (fun τ => κ.foldl δ τ) '' C
  have hex : ∃ m, ∃ κ : List α, (∀ a ∈ κ, A a) ∧ (Im κ).ncard = m :=
    ⟨_, [], by simp, rfl⟩
  obtain ⟨κ0, hκ0A, hκ0m⟩ := Nat.find_spec hex
  have hmin : ∀ κ : List α, (∀ a ∈ κ, A a) → Nat.find hex ≤ (Im κ).ncard :=
    fun κ hκ => Nat.find_min' hex ⟨κ, hκ, rfl⟩
  have hqq : Reach δ A q q := ⟨0, [], by simp, rfl, rfl⟩
  obtain ⟨n, v, hvA, -, hv⟩ := hq _ (f1ac_reach_foldl hqq κ0 hκ0A)
  have hstable : ∀ β : List α, (∀ a ∈ β, A a) → Im (β ++ κ0) = Im κ0 := by
    intro β hβ
    have hsub : Im (β ++ κ0) ⊆ Im κ0 := by
      rintro _ ⟨τ, hτ, rfl⟩
      exact ⟨β.foldl δ τ, f1ac_reach_foldl hτ β hβ, by simp [List.foldl_append]⟩
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
    rw [hκ0m]
    refine hmin _ fun a ha => ?_
    rcases List.mem_append.mp ha with h | h
    · exact hβ a h
    · exact hκ0A a h
  have key : ∀ β : List α, (∀ a ∈ β, A a) →
      ∃ τ, Reach δ A q τ ∧ (β ++ (κ0 ++ v)).foldl δ τ = q := by
    intro β hβ
    have hmem : κ0.foldl δ q ∈ Im (β ++ κ0) := by
      rw [hstable β hβ]
      exact ⟨q, hqq, rfl⟩
    obtain ⟨τ, hτ, he⟩ := hmem
    refine ⟨τ, hτ, ?_⟩
    rw [← List.append_assoc, List.foldl_append]
    simp only at he
    rw [he, hv]
  refine ⟨κ0 ++ v, fun a ha => ?_, ?_, key⟩
  · rcases List.mem_append.mp ha with h | h
    · exact hκ0A a h
    · exact hvA a h
  · simpa using key [] (by simp)

/-- **`F12.f1_pin3`** ($3 \nmid k$): if $q = s(p)$ is recurrent, there is $c_0$ satisfying `Pin3Prop`. -/
theorem f1_pin3 {τ : Type*} [Fintype τ] {k : ℕ} (hk : 2 ≤ k) (hk3 : ¬ 3 ∣ k) (N : DFA (ℕ × ℕ) τ)
    {p : ℕ} (hp : 1 ≤ p) (hq : Recurrent (dstep N) (fun d => d < k) (topSt N k p)) :
    ∃ c0, Pin3Prop N k p c0 := by
  set q := topSt N k p with hqdef
  -- a nonempty loop `lam` at $q$ (a list from the least significant digit)
  have h0 : Reach (dstep N) (fun d => d < k) q (dstep N q 0) :=
    ⟨1, [0], by simp; omega, rfl, rfl⟩
  obtain ⟨n, v, hvA, -, hv⟩ := hq _ h0
  set lam := (0 :: v).reverse with hlam
  have hlamD : Dig k lam := by
    intro d hd
    rw [hlam, List.mem_reverse, List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · exact hvA d hd
  have hlamS : dsteps N q lam.reverse = q := by
    rw [hlam, List.reverse_reverse]
    exact hv
  have hlamL : 1 ≤ lam.length := by simp [hlam]
  set L2 := lam ++ lam with hL2
  have hL2D : Dig k L2 := hlamD.append hlamD
  have hL2S : dsteps N q L2.reverse = q := by rw [hL2, f1ac_dsteps_append, hlamS, hlamS]
  set θ := k ^ L2.length with hθ
  set b := Nat.ofDigits k L2 with hb
  have hk3' : ¬ 3 ∣ k ^ lam.length := fun h => hk3 (Nat.prime_three.dvd_of_dvd_pow h)
  have hθ3 : θ % 3 = 1 := by
    have he : θ = (k ^ lam.length) ^ 2 := by
      rw [hθ, hL2, List.length_append, ← pow_mul]; ring_nf
    rw [he, Nat.pow_mod]
    have : k ^ lam.length % 3 = 1 ∨ k ^ lam.length % 3 = 2 := by omega
    rcases this with h | h <;> rw [h]
  have hθ1 : 1 < θ := Nat.one_lt_pow (by rw [hL2, List.length_append]; omega) (by omega)
  set D2 := θ * p + b - p with hD2
  have hpθ : 2 * p ≤ θ * p := Nat.mul_le_mul_right p hθ1
  have hD : p + D2 = θ * p + b := by
    generalize θ * p = A at hpθ hD2 ⊢
    omega
  have hD0 : D2 ≠ 0 := by
    generalize θ * p = A at hpθ hD2 ⊢
    omega
  have hkc : Nat.Coprime k 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hk3)
  refine ⟨padicValNat 3 D2 + 1, by omega, ?_⟩
  intro R' V τ0 ζ hζ hτ0 hζq hV
  obtain ⟨j, hj⟩ := f1ac_H hθ3 hθ1 hD hD0 R' V
    (Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) hV)
  have hx0 : wv k (f1ac_rep L2 j) p = (fun x => θ * x + b)^[j] p := f1ac_wv_rep k L2 p j
  obtain ⟨m0, atd, haA, -, ha⟩ := hτ0
  set a := atd.reverse with ha'
  have haD : Dig k a := fun d hd => haA d (List.mem_reverse.mp hd)
  have haS : dsteps N q a.reverse = τ0 := by
    rw [ha', List.reverse_reverse]
    exact ha
  set u := ζ ++ a with hu
  have huS : dsteps N q u.reverse = q := by rw [hu, f1ac_dsteps_append, haS, hζq]
  obtain ⟨m, hm1, hm⟩ := f1ac_period (K := k ^ u.length) (c := Nat.ofDigits k u)
    (Nat.Coprime.pow_left _ hkc) R' (wv k (f1ac_rep L2 j) p)
  have hαD : Dig k (a ++ (f1ac_rep u (m - 1) ++ f1ac_rep L2 j)) :=
    haD.append ((f1ac_rep_dig (hζ.append haD) _).append (f1ac_rep_dig hL2D _))
  refine ⟨a ++ (f1ac_rep u (m - 1) ++ f1ac_rep L2 j), hαD, ?_, ?_⟩
  · rw [(topSt_wv hk N hαD hp).1, f1ac_dsteps_append, f1ac_dsteps_append,
      f1ac_dsteps_rep N hL2S, f1ac_dsteps_rep N huS, haS]
  · have he : ζ ++ (a ++ (f1ac_rep u (m - 1) ++ f1ac_rep L2 j)) = f1ac_rep u m ++ f1ac_rep L2 j := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp [f1ac_rep, hu]
    rw [he, f1ac_wv_append, f1ac_wv_rep]
    rw [hx0] at hm ⊢
    exact hm.trans hj

end Collatz.Buchi.R3.F12
