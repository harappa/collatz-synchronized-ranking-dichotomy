/-
Proposition `LevL.lev_stmt`, theorem `LevL.thmL_stmt`, proposition `LevL.band_stmt`, corollary `LevL.min_stmt`, proposition `LevL.t280_stmt`: the module `U_LEVNAT`, the proof of the number-encoding form of proposition `LevL.lev_stmt`
(`levNat_stmt`). Written proof: the encoding of numbers in the setup of proposition `LevL.lev_stmt` and the end of the proof of (b).

The base $k \ge 2$ is arbitrary (both bases that are not powers of 2 and bases $2^e$). Proposition `LevL.lev_stmt` (`lev_holds`) is applied to the following structure:
alphabet `Fin k`, the convolution is the letter-by-letter padding with 0, `encF` (the words of `convL encF` are `encPair k`, `ULEVNAT.convL_dF`),
$D$ = the words not ending in 0 (the 2-state machine `Dk`, whose initial state is accepting), and $a \prec' b :\iff
\mathrm{ofDigits}(a) \prec \mathrm{ofDigits}(b)$. Under $\mathbb N \simeq D$ (`ULEVNAT.natEquiv`, $x \mapsto$ its digit word) the ranks
agree (`rk_iso`); (b) gives $\omega^{2N^2+1}$ with $\lvert S_{\mathcal D}\rvert = 2$; for (c), the DFA over `Fin k` is extended to a DFA over `ℕ` that goes to
a sink state on letters $\ge k$.
-/
import CollatzProof.Buchi.R3.LevL.Defs
import CollatzProof.Buchi.R3.LevL.U_RANK
import CollatzProof.Buchi.R3.LevL.U_LEVC

set_option autoImplicit false

namespace Collatz.Buchi.R3.LevL

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.Q5ORD

namespace ULEVNAT

/-! ### The convolution padding with 0 and `encPair` -/

/-- The letter-by-letter map padding with 0: $(a, b) \mapsto (a, b)$, absence is 0. -/
def encF (k : ℕ) (p : Option (Fin k) × Option (Fin k)) : ℕ × ℕ :=
  ((p.1.map Fin.val).getD 0, (p.2.map Fin.val).getD 0)

/-- The first track of `zipPad`. -/
theorem zipPad_fst {X : Type} (g : X → ℕ) (a b : List X) :
    (zipPad a b).map (fun p => (p.1.map g).getD 0) =
      a.map g ++ List.replicate (max a.length b.length - a.length) 0 := by
  induction a, b using zipPad.induct with
  | case1 => simp [zipPad.eq_1]
  | case2 x as ih => simp [zipPad.eq_2, ih]
  | case3 y bs ih => simp [zipPad.eq_3, ih, List.replicate_succ]
  | case4 x as y bs ih =>
    rw [zipPad.eq_4, List.map_cons, ih]
    simp only [Option.map_some, Option.getD_some, List.map_cons, List.length_cons, List.cons_append]
    congr 3
    omega

/-- The second track of `zipPad`. -/
theorem zipPad_snd {X : Type} (g : X → ℕ) (a b : List X) :
    (zipPad a b).map (fun p => (p.2.map g).getD 0) =
      b.map g ++ List.replicate (max a.length b.length - b.length) 0 := by
  induction a, b using zipPad.induct with
  | case1 => simp [zipPad.eq_1]
  | case2 x as ih => simp [zipPad.eq_2, ih, List.replicate_succ]
  | case3 y bs ih => simp [zipPad.eq_3, ih]
  | case4 x as y bs ih =>
    rw [zipPad.eq_4, List.map_cons, ih]
    simp only [Option.map_some, Option.getD_some, List.map_cons, List.length_cons, List.cons_append]
    congr 3
    omega

/-- A number as a letter of `Fin k` ($k > 0$). -/
def finOf (k : ℕ) (hk : 0 < k) (a : ℕ) : Fin k := ⟨a % k, Nat.mod_lt a hk⟩

/-- The word of base-$k$ digits (from the low end) as a word over `Fin k`. -/
def dF (k : ℕ) (hk : 0 < k) (x : ℕ) : List (Fin k) := (Nat.digits k x).map (finOf k hk)

/-- The value of a word (from the low end). -/
def ofD (k : ℕ) (u : List (Fin k)) : ℕ := Nat.ofDigits k (u.map Fin.val)

theorem map_val_dF (k : ℕ) (hk : 2 ≤ k) (x : ℕ) :
    (dF k (by omega) x).map Fin.val = Nat.digits k x := by
  rw [dF, List.map_map]
  conv_rhs => rw [← List.map_id (Nat.digits k x)]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply, finOf, id_eq]
  exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by omega) ha)

/-- The words of `convL encF` are `encPair k`. -/
theorem convL_dF (k : ℕ) (hk : 2 ≤ k) (y x : ℕ) :
    convL (encF k) (dF k (by omega) y) (dF k (by omega) x) = encPair k y x := by
  have hy := map_val_dF k hk y
  have hx := map_val_dF k hk x
  have hly : (dF k (by omega) y).length = (Nat.digits k y).length := by rw [← hy, List.length_map]
  have hlx : (dF k (by omega) x).length = (Nat.digits k x).length := by rw [← hx, List.length_map]
  refine eq_encPair_of_tracks (i := max (Nat.digits k y).length (Nat.digits k x).length - (Nat.digits k y).length)
    (j := max (Nat.digits k y).length (Nat.digits k x).length - (Nat.digits k x).length) ?_ ?_ (by omega)
  · rw [convL, List.map_map]
    have h := zipPad_fst Fin.val (dF k (by omega) y) (dF k (by omega) x)
    rw [hy, hly, hlx] at h
    exact h
  · rw [convL, List.map_map]
    have h := zipPad_snd Fin.val (dF k (by omega) y) (dF k (by omega) x)
    rw [hx, hly, hlx] at h
    exact h

/-! ### The machine of the domain (words not ending in 0, 2 states) -/

/-- Not ending in 0 (including the empty word). -/
def Canon (l : List ℕ) : Prop := ∀ h : l ≠ [], l.getLast h ≠ 0

/-- The machine of the domain: the state is "the last letter read is not 0 (or none was read)". The initial state is accepting. -/
def Dk (k : ℕ) : DFA (Fin k) Bool where
  step := fun _ a => decide (a.val ≠ 0)
  start := true
  accept := {true}

theorem Dk_mem (k : ℕ) (u : List (Fin k)) : u ∈ (Dk k).accepts ↔ Canon (u.map Fin.val) := by
  rw [DFA.mem_accepts]
  rcases List.eq_nil_or_concat' u with rfl | ⟨L, b, rfl⟩
  · simp [Dk, Canon, DFA.eval_nil]
  · rw [DFA.eval_append_singleton]
    simp [Dk, Canon]

theorem dF_mem (k : ℕ) (hk : 2 ≤ k) (x : ℕ) : dF k (by omega) x ∈ (Dk k).accepts := by
  rw [Dk_mem, map_val_dF k hk]
  intro h
  exact Nat.getLast_digit_ne_zero k (Nat.digits_ne_nil_iff_ne_zero.1 h)

theorem ofD_dF (k : ℕ) (hk : 2 ≤ k) (x : ℕ) : ofD k (dF k (by omega) x) = x := by
  rw [ofD, map_val_dF k hk, Nat.ofDigits_digits]

theorem dF_ofD (k : ℕ) (hk : 2 ≤ k) (u : List (Fin k)) (hu : u ∈ (Dk k).accepts) :
    dF k (by omega) (ofD k u) = u := by
  rw [Dk_mem] at hu
  apply List.map_injective_iff.2 Fin.val_injective
  rw [map_val_dF k hk, ofD]
  refine Nat.digits_ofDigits k (by omega) _ ?_ hu
  intro l hl
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
  exact a.isLt

/-- $\mathbb N \simeq D$. -/
def natEquiv (k : ℕ) (hk : 2 ≤ k) : ℕ ≃ {u // u ∈ (Dk k).accepts} where
  toFun x := ⟨dF k (by omega) x, dF_mem k hk x⟩
  invFun u := ofD k u.1
  left_inv x := ofD_dF k hk x
  right_inv u := Subtype.ext (dF_ofD k hk u.1 u.2)

/-! ### Extending a DFA over `Fin k` to `ℕ` -/

/-- Goes to the sink state `none` on letters $\ge k$. -/
def liftDFA (k : ℕ) {τ : Type} (𝒢₀ : DFA (Fin k) τ) : DFA ℕ (Option τ) where
  step := fun o a => o.bind fun q => if h : a < k then some (𝒢₀.step q ⟨a, h⟩) else none
  start := some 𝒢₀.start
  accept := {o | ∃ q ∈ 𝒢₀.accept, o = some q}

theorem liftDFA_evalFrom (k : ℕ) {τ : Type} (𝒢₀ : DFA (Fin k) τ) (L : List (Fin k)) (q : τ) :
    (liftDFA k 𝒢₀).evalFrom (some q) (L.map Fin.val) = some (𝒢₀.evalFrom q L) := by
  induction L generalizing q with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, DFA.evalFrom_cons, DFA.evalFrom_cons]
    have hstep : (liftDFA k 𝒢₀).step (some q) a.val = some (𝒢₀.step q a) := by
      simp [liftDFA, a.isLt]
    rw [hstep, ih]

theorem liftDFA_mem (k : ℕ) {τ : Type} (𝒢₀ : DFA (Fin k) τ) (L : List (Fin k)) :
    L.map Fin.val ∈ (liftDFA k 𝒢₀).accepts ↔ L ∈ 𝒢₀.accepts := by
  rw [DFA.mem_accepts, DFA.mem_accepts]
  show (liftDFA k 𝒢₀).evalFrom (some 𝒢₀.start) (L.map Fin.val) ∈ (liftDFA k 𝒢₀).accept ↔
    𝒢₀.evalFrom 𝒢₀.start L ∈ 𝒢₀.accept
  rw [liftDFA_evalFrom]
  constructor
  · rintro ⟨q, hq, h⟩
    rw [Option.some_inj] at h
    rw [h]
    exact hq
  · intro h
    exact ⟨_, h, rfl⟩

/-! ### The relation -/

/-- The relation on words, $a \prec' b :\iff \mathrm{ofDigits}(a) \prec \mathrm{ofDigits}(b)$. -/
def relD (k : ℕ) (R : ℕ → ℕ → Prop) (a b : List (Fin k)) : Prop := R (ofD k a) (ofD k b)

end ULEVNAT

open ULEVNAT

/-- The number-encoding form of proposition `LevL.lev_stmt` (any base $k \ge 2$). -/
theorem levNat_holds : levNat_stmt := by
  intro k hk σ _ 𝒜 R hRec htr hirr hwf
  have hA : AutoStruct (encF k) (Dk k) 𝒜 (relD k R) := by
    refine ⟨fun a b ha hb => ?_, fun a b c _ _ _ h1 h2 => htr _ _ _ h1 h2, fun a _ => hirr _⟩
    have hconv : convL (encF k) a b = encPair k (ofD k a) (ofD k b) := by
      rw [← convL_dF k hk, dF_ofD k hk a ha, dF_ofD k hk b hb]
    rw [hconv]
    exact hRec _ _
  have hwf' : WellFounded (RD (Dk k).accepts (relD k R)) :=
    InvImage.wf (fun u : {u // u ∈ (Dk k).accepts} => ofD k u.1) hwf
  have hrk : ∀ x, rk (RD (Dk k).accepts (relD k R)) hwf' (natEquiv k hk x) = rk R hwf x := fun x =>
    rk_iso R (RD (Dk k).accepts (relD k R)) hwf hwf' (natEquiv k hk)
      (fun a b => by
        show R a b ↔ R (ofD k (dF k (by omega) a)) (ofD k (dF k (by omega) b))
        rw [ofD_dF k hk, ofD_dF k hk]) x
  obtain ⟨-, hb, hc⟩ := lev_holds (Fin k) (ℕ × ℕ) Bool σ (encF k) (Dk k) 𝒜 (relD k R) hA hwf'
  refine ⟨fun x => ?_, fun β => ?_⟩
  · have h := hb (natEquiv k hk x)
    rw [hrk, Fintype.card_bool] at h
    exact h
  · obtain ⟨τ₀, hτ₀, 𝒢₀, h𝒢₀⟩ := hc β
    refine ⟨Option τ₀, inferInstance, liftDFA k 𝒢₀, fun x => ?_⟩
    rw [← map_val_dF k hk x, liftDFA_mem, h𝒢₀]
    constructor
    · rintro ⟨hu, hle⟩
      rw [← hrk x]
      exact hle
    · intro hle
      rw [← hrk x] at hle
      exact ⟨dF_mem k hk x, hle⟩

end Collatz.Buchi.R3.LevL
