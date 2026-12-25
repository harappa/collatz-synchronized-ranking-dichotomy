import CollatzProof.Buchi.R3.H1.U_U0

/-!
# `R3/H1`, module `U_U7`

The graph for a finer modulus (the $\Gamma_{p^J}$ of the written proof, and the converse direction at the end of its chain).
Upstream: `U_U0.lean` (`step_spec`), `Defs.lean` (the refinement `refine`), and `ca_gen` of `R3/F7`.

Outline of proof:
* `realEdge_iff` (→): the image of a positive point $x = s + p^Jk$ of the class $s$ is $\theta + A(p^J/d)k$, hence $\theta$ modulo $p^J/d$.
* `realEdge_iff` (←): write $\theta - t = Qk$ ($Q = p^J/d$), and take $x = s + p^Jm$ with $m \ge d$ such that $Am \equiv -k \pmod d$
  ($\gcd(A, d) = 1$ from (G1); Bézout). The image is $t + Q(k + Am) \equiv t \pmod{p^J}$ ($p^J = dQ$).
* `fine_to_condA''`: the labels of closed walks of the refinement are restricted to the branches of the refinement (single-valued), and the edges are realized
  edges (`realEdge_iff`). There are neither expanding nor neutral cycles, so `ca_gen` gives (a″) for the refinement, and `refine_condA''` brings it back.
-/

set_option autoImplicit false

namespace Collatz.Buchi.R3.H1

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace PMap

variable {p K : ℕ} (G : PMap p K)

namespace UU7

/-- If $J \ge K$, the class $\bmod p^K$ of the residue modulo $p^J$ is the original class. -/
lemma cls_modJ (J : ℕ) (hJ : K ≤ J) (n : ℕ) : G.cls (n % p ^ J) = G.cls n := by
  apply Fin.ext
  show n % p ^ J % p ^ K = n % p ^ K
  exact Nat.mod_mod_of_dvd n (pow_dvd_pow p hJ)

/-- $d \mid Ax + b$ for every $x$ (the branch is the branch of the class of $x$). -/
lemma dvd_any (x : ℕ) :
    ((G.br (G.cls x)).d : ℤ) ∣ ((G.br (G.cls x)).A : ℤ) * (x : ℤ) + (G.br (G.cls x)).b := by
  have h3 := G.F3 (G.cls x)
  have hd : ((G.br (G.cls x)).d : ℤ) ∣ ((p ^ K : ℕ) : ℤ) := by exact_mod_cast (G.F2 (G.cls x)).2
  have hcls : ((G.cls x : Fin (p ^ K)) : ℕ) = x % p ^ K := rfl
  rw [hcls] at h3
  have hdec : (x : ℤ) = ((x % p ^ K : ℕ) : ℤ) + ((p ^ K : ℕ) : ℤ) * ((x / p ^ K : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div x (p ^ K)).symm
  rw [hdec]
  have e : ((G.br (G.cls x)).A : ℤ) * (((x % p ^ K : ℕ) : ℤ) + ((p ^ K : ℕ) : ℤ) * ((x / p ^ K : ℕ) : ℤ)) +
      (G.br (G.cls x)).b = (((G.br (G.cls x)).A : ℤ) * ((x % p ^ K : ℕ) : ℤ) + (G.br (G.cls x)).b) +
      ((p ^ K : ℕ) : ℤ) * (((G.br (G.cls x)).A : ℤ) * ((x / p ^ K : ℕ) : ℤ)) := by ring
  rw [e]
  exact dvd_add h3 (dvd_mul_of_dvd_left hd _)

end UU7

open UU7 in
lemma refine_det (J : ℕ) (hJ : K ≤ J) : (G.refine J hJ).Det := by
  intro s
  show ({G.fineBr J s} : Finset Branch).card ≤ 1
  simp

open UU7 in
/-- Realized edges are the edges of the rule of the refinement (uses (G1); false without (G1)). -/
lemma realEdge_iff (J : ℕ) (hJ : K ≤ J) (s t : Fin (p ^ J)) :
    G.RealEdge J s t ↔ (G.refine J hJ).Edge s (G.fineBr J s) t := by
  -- Notation
  set β := G.br (G.cls (s : ℕ)) with hβ
  have hfb : G.fineBr J s = β := rfl
  have hd1 : 1 ≤ β.d := (G.F2 _).1
  have hdK : β.d ∣ p ^ K := (G.F2 _).2
  have hdJ : β.d ∣ p ^ J := hdK.trans (pow_dvd_pow p hJ)
  have hPJ : 0 < p ^ J := pow_pos G.prime.pos J
  set Q : ℕ := p ^ J / β.d with hQ
  have hPQ : p ^ J = β.d * Q := (Nat.mul_div_cancel' hdJ).symm
  have hPQz : ((p ^ J : ℕ) : ℤ) = (β.d : ℤ) * (Q : ℤ) := by exact_mod_cast hPQ
  have hdz : (0 : ℤ) < (β.d : ℤ) := by exact_mod_cast hd1
  -- θ
  have hdvs : (β.d : ℤ) ∣ (β.A : ℤ) * ((s : ℕ) : ℤ) + β.b := UU7.dvd_any G (s : ℕ)
  set θ : ℤ := ((β.A : ℤ) * ((s : ℕ) : ℤ) + β.b) / (β.d : ℤ) with hθ
  have hθd : (β.d : ℤ) * θ = (β.A : ℤ) * ((s : ℕ) : ℤ) + β.b := Int.mul_ediv_cancel' hdvs
  -- The image of a point x = s + p^J m of the class s
  have himg : ∀ m : ℕ, G.cls ((s : ℕ) + p ^ J * m) = G.cls (s : ℕ) ∧
      ((G.step ((s : ℕ) + p ^ J * m) : ℕ) : ℤ) = θ + (β.A : ℤ) * (Q : ℤ) * (m : ℤ) ∨
      (s : ℕ) + p ^ J * m = 0 := by
    intro m
    rcases Nat.eq_zero_or_pos ((s : ℕ) + p ^ J * m) with h0 | hpos
    · exact Or.inr h0
    left
    have hc : G.cls ((s : ℕ) + p ^ J * m) = G.cls (s : ℕ) := by
      rw [← UU7.cls_modJ G J hJ ((s : ℕ) + p ^ J * m), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
    refine ⟨hc, ?_⟩
    obtain ⟨hsp, _⟩ := G.step_spec ((s : ℕ) + p ^ J * m) hpos
    rw [hc] at hsp
    rw [← hβ] at hsp
    have : (β.d : ℤ) * ((G.step ((s : ℕ) + p ^ J * m) : ℕ) : ℤ) =
        (β.d : ℤ) * (θ + (β.A : ℤ) * (Q : ℤ) * (m : ℤ)) := by
      have hPQz2 : (p : ℤ) ^ J = (β.d : ℤ) * (Q : ℤ) := by exact_mod_cast hPQ
      rw [hsp, mul_add, hθd]
      push_cast
      rw [hPQz2]
      ring
    exact mul_left_cancel₀ hdz.ne' this
  constructor
  · -- (→)
    rintro ⟨x, hx1, hxs, hxt⟩
    refine ⟨Finset.mem_singleton_self _, Finset.singleton_nonempty _, ?_⟩
    rw [hfb]
    have hxs' : x % p ^ J = (s : ℕ) := congrArg Fin.val hxs
    have hxt' : G.step x % p ^ J = (t : ℕ) := congrArg Fin.val hxt
    have hxdec : x = (s : ℕ) + p ^ J * (x / p ^ J) := by
      have := Nat.mod_add_div x (p ^ J); rw [hxs'] at this; exact this.symm
    rcases himg (x / p ^ J) with ⟨_, him⟩ | h0
    · rw [← hxdec] at him
      -- t ≡ step x [ZMOD Q], step x ≡ θ [ZMOD Q]
      have h1 : ((t : ℕ) : ℤ) ≡ ((G.step x : ℕ) : ℤ) [ZMOD (Q : ℤ)] := by
        have : ((t : ℕ) : ℤ) ≡ ((G.step x : ℕ) : ℤ) [ZMOD ((p ^ J : ℕ) : ℤ)] := by
          rw [← hxt']
          exact_mod_cast (Nat.mod_modEq (G.step x) (p ^ J))
        exact this.of_dvd ⟨(β.d : ℤ), by rw [hPQz]; ring⟩
      have h2 : ((G.step x : ℕ) : ℤ) ≡ θ [ZMOD (Q : ℤ)] := by
        rw [him]
        apply Int.ModEq.symm
        apply Int.modEq_iff_dvd.mpr
        exact ⟨(β.A : ℤ) * ((x / p ^ J : ℕ) : ℤ), by ring⟩
      exact h1.trans h2
    · omega
  · -- (←)
    rintro ⟨_, _, hmod⟩
    rw [hfb] at hmod
    have hdvd : (Q : ℤ) ∣ θ - ((t : ℕ) : ℤ) := Int.modEq_iff_dvd.mp hmod
    obtain ⟨k, hk⟩ := hdvd
    -- Bézout
    have hcop : Nat.Coprime β.A β.d := (G.G1 _).2
    have hbez : (1 : ℤ) = (β.A : ℤ) * Int.gcdA β.A β.d + (β.d : ℤ) * Int.gcdB β.A β.d := by
      have := Int.gcd_eq_gcd_ab (β.A : ℤ) (β.d : ℤ)
      rw [Int.gcd_natCast_natCast, hcop] at this
      exact_mod_cast this
    set a' := Int.gcdA β.A β.d
    set b' := Int.gcdB β.A β.d
    set mz : ℤ := (-k * a') % (β.d : ℤ) + (β.d : ℤ) with hmz
    have hmz0 : 0 ≤ (-k * a') % (β.d : ℤ) := Int.emod_nonneg _ hdz.ne'
    set m : ℕ := mz.toNat with hm
    have hmm : (m : ℤ) = mz := Int.toNat_of_nonneg (by omega)
    have hm1 : 1 ≤ m := by omega
    set x := (s : ℕ) + p ^ J * m with hx
    have hx1 : 1 ≤ x := by
      have : 1 ≤ p ^ J * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hPJ.ne' (by omega))
      omega
    refine ⟨x, hx1, ?_, ?_⟩
    · apply Fin.ext
      show ((s : ℕ) + p ^ J * m) % p ^ J = (s : ℕ)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
    · rcases himg m with ⟨_, him⟩ | h0
      · apply Fin.ext
        show G.step x % p ^ J = (t : ℕ)
        -- d ∣ k + A m
        have hdkm : (β.d : ℤ) ∣ k + (β.A : ℤ) * (m : ℤ) := by
          rw [hmm, hmz, Int.emod_def]
          refine ⟨k * b' - (β.A : ℤ) * ((-k * a') / (β.d : ℤ)) + (β.A : ℤ), ?_⟩
          linear_combination k * hbez
        obtain ⟨j, hj⟩ := hdkm
        have hst : ((G.step x : ℕ) : ℤ) = ((t : ℕ) : ℤ) + ((p ^ J : ℕ) : ℤ) * j := by
          rw [him, hPQz]
          linear_combination hk + (Q : ℤ) * hj
        have ht0 : ((t : ℕ) : ℤ) < ((p ^ J : ℕ) : ℤ) := by exact_mod_cast t.isLt
        have hj0 : 0 ≤ j := by
          by_contra hneg
          push Not at hneg
          have : ((p ^ J : ℕ) : ℤ) * j ≤ -((p ^ J : ℕ) : ℤ) := by nlinarith
          have : (0 : ℤ) ≤ ((G.step x : ℕ) : ℤ) := by positivity
          omega
        have hjn : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0
        have hstn : G.step x = (t : ℕ) + p ^ J * j.toNat := by
          have : ((G.step x : ℕ) : ℤ) = (((t : ℕ) + p ^ J * j.toNat : ℕ) : ℤ) := by
            push_cast; rw [hjn, hst]; push_cast; ring
          exact_mod_cast this
        rw [hstn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
      · omega

open UU7 in
lemma refine_condA'' (J : ℕ) (hJ : K ≤ J) : (G.refine J hJ).CondA'' → G.CondA''At J := by
  rintro ⟨a, c, hfib, F, hF⟩
  refine ⟨a, c, fun v => hfib v, F, ?_⟩
  intro n hn hnF
  have hnext : (G.refine J hJ).Next n (G.step n) := by
    refine ⟨⟨hn, Finset.singleton_nonempty _⟩, G.fineBr J ((G.refine J hJ).cls n),
      Finset.mem_singleton_self _, ?_⟩
    show brApp (G.br (G.cls n)) n = brApp (G.br (G.cls (n % p ^ J))) n
    rw [UU7.cls_modJ G J hJ n]
  exact hF n (G.step n) hnF hnext

open UU7 in
/-- "For some $J \ge K$, there are neither expanding nor neutral cycles" ⇒ (a″) (`ca_gen` applied to the refinement). -/
lemma fine_to_condA'' (J : ℕ) (hJ : K ≤ J) : G.FineContracting J → G.CondA''At J := by
  intro hfc
  have hcw : ∀ L (pp : ℕ → Fin (p ^ J)) (q : ℕ → Branch), (G.refine J hJ).ClosedWalk L pp q →
      lprodA L q < lprodD L q := by
    rintro L pp q ⟨hL, hcl, hw⟩
    have hq : ∀ i < L, q i = G.fineBr J (pp i) := fun i hi =>
      Finset.mem_singleton.mp (hw i hi).1
    have hfw : G.FineClosedWalk J L pp := by
      refine ⟨hL, hcl, fun i hi => ?_⟩
      have he := hw i hi
      rw [hq i hi] at he
      exact (G.realEdge_iff J hJ _ _).mpr he
    have hA : lprodA L q = G.finePA J L pp :=
      Finset.prod_congr rfl (fun i hi => by rw [hq i (Finset.mem_range.mp hi)])
    have hD : lprodD L q = G.finePD J L pp :=
      Finset.prod_congr rfl (fun i hi => by rw [hq i (Finset.mem_range.mp hi)])
    rw [hA, hD]
    exact hfc L pp hfw
  have hNE : (G.refine J hJ).NoExpanding := fun L pp q h => (hcw L pp q h).le
  have hNN : (G.refine J hJ).NoNeutral := fun L pp q h => (hcw L pp q h).ne
  exact G.refine_condA'' J hJ (ca_gen _ _ (G.refine_det J hJ) hNE hNN).1

end PMap

end Collatz.Buchi.R3.H1
