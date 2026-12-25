/-
Module `U_U3` of R5A: the lift and the bridge to (FG).
No gaps are left in the proofs. Written proof: 6⇒3, 3⇒2⇒1, 1⇒4 of `r5A_stmt`,
and `r5B_4_stmt` (for 6⇒3, F7's `NDMap.u11_ca` (the content of `ca_gen`, which does not assume $\gcd(A, M) = 1$) is applied to the lift
`liftND`). Auxiliary lemmas are placed in the namespace `Collatz.Buchi.R3.R5A.U3`.
-/
import CollatzProof.Buchi.R3.R5A.Statements
import CollatzProof.Buchi.R3.F7.Main
import CollatzProof.Buchi.R3.R5A.U_U0
import CollatzProof.Buchi.R3.R5A.U_U1
import CollatzProof.Buchi.R3.R5A.U_U2

set_option autoImplicit false

namespace Collatz.Buchi.R3.R5A

open Collatz.SyncDicho Collatz.Buchi Collatz.Buchi.R3.F7

namespace U3

variable {p K M' : ℕ} (G : P2Map p K M')

include G in
/-- The modulus $M = p^KM'$ is at least 2. -/
lemma two_le_M : 2 ≤ p ^ K * M' := by
  have h1 : 1 ≤ p ^ K := Nat.one_le_pow _ _ G.prime.pos
  have h2 := G.two_le_M'
  nlinarith

/-- If $M \mid N$, the class $\bmod M$ of $x \bmod N$ is the class $\bmod M$ of $x$. -/
lemma cls_mod (N : ℕ) (hMN : p ^ K * M' ∣ N) (x : ℕ) : G.cls (x % N) = G.cls x := by
  apply Fin.ext
  show x % N % (p ^ K * M') = x % (p ^ K * M')
  exact Nat.mod_mod_of_dvd x hMN

/-- Transfer (F3) of the branch of the class $s \bmod M$ to an $s$ that is not a representative of the class: $d \mid As + b$. -/
lemma F3_any (s : ℕ) :
    ((G.br (G.cls s)).d : ℤ) ∣ ((G.br (G.cls s)).A : ℤ) * (s : ℤ) + (G.br (G.cls s)).b := by
  have h3 : ((G.br (G.cls s)).d : ℤ) ∣
      ((G.br (G.cls s)).A : ℤ) * ((s % (p ^ K * M') : ℕ) : ℤ) + (G.br (G.cls s)).b := G.F3 _
  have hd : ((G.br (G.cls s)).d : ℤ) ∣ ((p ^ K * M' : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (G.F2 _).2
  have hx' : (s : ℤ) = ((s % (p ^ K * M') : ℕ) : ℤ) + ((p ^ K * M' : ℕ) : ℤ) * ((s / (p ^ K * M') : ℕ) : ℤ) := by
    have := Nat.mod_add_div s (p ^ K * M')
    exact_mod_cast this.symm
  generalize ((s % (p ^ K * M') : ℕ) : ℤ) = r at h3 hx'
  generalize ((p ^ K * M' : ℕ) : ℤ) = m at hd hx'
  generalize ((s / (p ^ K * M') : ℕ) : ℤ) = q at hx'
  rw [hx']
  have e : ((G.br (G.cls s)).A : ℤ) * (r + m * q) + (G.br (G.cls s)).b =
      (((G.br (G.cls s)).A : ℤ) * r + (G.br (G.cls s)).b) + m * (((G.br (G.cls s)).A : ℤ) * q) := by
    ring
  rw [e]
  exact dvd_add h3 (Dvd.dvd.mul_right hd _)

end U3

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

/-! ## `U_U3` The lift and the bridge to (FG) -/

/-- Lift to the modulus $N$ (a positive multiple of $M$): the branch of the class $r \bmod N$ is the branch of the class $r \bmod M$ (exactly one). -/
noncomputable def liftND (N : ℕ) (hN : 0 < N ∧ p ^ K * M' ∣ N) : NDMap N where
  br r := {G.br (G.cls r)}
  two_le := le_trans (U3.two_le_M G) (Nat.le_of_dvd hN.1 hN.2)
  F1 := by
    intro s β hβ
    rw [Finset.mem_singleton] at hβ
    subst hβ
    exact (G.G1 _).1
  F2 := by
    intro s β hβ
    rw [Finset.mem_singleton] at hβ
    subst hβ
    exact ⟨(G.F2 _).1, dvd_trans (G.F2 _).2 hN.2⟩
  F3 := by
    intro s β hβ
    rw [Finset.mem_singleton] at hβ
    subst hβ
    exact U3.F3_any G (s : ℕ)
  F4 := by
    intro s β hβ x hx hxs
    rw [Finset.mem_singleton] at hβ
    subst hβ
    apply G.F4 _ x hx
    show x % (p ^ K * M') = (s : ℕ) % (p ^ K * M')
    rw [← hxs]
    exact (Nat.mod_mod_of_dvd x hN.2).symm

end P2Map

namespace U3

variable {p K M' : ℕ} (G : P2Map p K M')

lemma liftND_mem_iff (N : ℕ) (hN : 0 < N ∧ p ^ K * M' ∣ N) (s : Fin N) (β : Branch) :
    β ∈ (G.liftND N hN).br s ↔ β = G.br (G.cls s) := Finset.mem_singleton

lemma liftND_mem (N : ℕ) (hN : 0 < N ∧ p ^ K * M' ∣ N) (s : Fin N) :
    G.br (G.cls s) ∈ (G.liftND N hN).br s := Finset.mem_singleton_self _

lemma liftND_activeClass (N : ℕ) (hN : 0 < N ∧ p ^ K * M' ∣ N) (s : Fin N) :
    (G.liftND N hN).ActiveClass s := ⟨_, liftND_mem G N hN s⟩

/-- The branch of the class $x \bmod N$ of the lift is the branch of the class $\bmod M$ of $x$. -/
lemma liftND_br_cls (N : ℕ) (hN : 0 < N ∧ p ^ K * M' ∣ N) (x : ℕ) :
    G.br (G.cls (((G.liftND N hN).cls x : Fin N) : ℕ)) = G.br (G.cls x) := by
  rw [show (((G.liftND N hN).cls x : Fin N) : ℕ) = x % N from rfl, cls_mod G N hN.2]

end U3

namespace P2Map

variable {p K M' : ℕ} (G : P2Map p K M')

lemma liftND_det (N : ℕ) (hN : 0 < N ∧ p ^ K * M' ∣ N) : (G.liftND N hN).Det := by
  intro s
  show ({G.br (G.cls s)} : Finset Branch).card ≤ 1
  rw [Finset.card_singleton]

lemma liftND_next (N : ℕ) (hN : 0 < N ∧ p ^ K * M' ∣ N) (x y : ℕ) :
    (G.liftND N hN).Next x y ↔ 1 ≤ x ∧ y = G.step x := by
  constructor
  · rintro ⟨⟨hx, -⟩, β, hβ, rfl⟩
    refine ⟨hx, ?_⟩
    rw [(U3.liftND_mem_iff G N hN _ β).mp hβ, U3.liftND_br_cls G N hN x]
    rfl
  · rintro ⟨hx, rfl⟩
    refine ⟨⟨hx, U3.liftND_activeClass G N hN _⟩, _, U3.liftND_mem G N hN _, ?_⟩
    rw [U3.liftND_br_cls G N hN x]
    rfl

/-- Realized edges and congruence edges coincide. -/
lemma fineEdge_iff (N : ℕ) (hN : 0 < N ∧ p ^ K * M' ∣ N) (s t : Fin N) :
    G.FineEdge N s t ↔ (G.liftND N hN).Edge s (G.br (G.cls s)) t := by
  constructor
  · rintro ⟨x, hx, hxs, hxt⟩
    have hcx : (G.liftND N hN).cls x = s := Fin.ext hxs
    have hct : (G.liftND N hN).cls (G.step x) = t := Fin.ext hxt
    have hbr : G.br (G.cls (s : ℕ)) = G.br (G.cls x) := by
      rw [← hcx]; exact U3.liftND_br_cls G N hN x
    have hmem : G.br (G.cls (s : ℕ)) ∈ (G.liftND N hN).br ((G.liftND N hN).cls x) := by
      rw [hcx]; exact U3.liftND_mem G N hN s
    have hE := (G.liftND N hN).edge_of_next (x := x) (β := G.br (G.cls (s : ℕ)))
      ⟨hx, U3.liftND_activeClass G N hN _⟩ hmem (U3.liftND_activeClass G N hN _)
    have hstep : brApp (G.br (G.cls (s : ℕ))) x = G.step x := by rw [hbr]; rfl
    rw [hstep, hcx, hct] at hE
    exact hE
  · rintro ⟨-, -, hcong⟩
    -- notation
    have hsN : (s : ℕ) < N := s.isLt
    have htN : (t : ℕ) < N := t.isLt
    set β := G.br (G.cls (s : ℕ)) with hβ
    have hd1 : 1 ≤ β.d := (G.F2 _).1
    have hdN : β.d ∣ N := dvd_trans (G.F2 _).2 hN.2
    have hcop : Nat.Coprime β.A β.d := (G.G1 _).2
    obtain ⟨θ, hθ⟩ := U3.F3_any G (s : ℕ)
    rw [← hβ] at hθ
    have hd0 : (β.d : ℤ) ≠ 0 := by exact_mod_cast (show β.d ≠ 0 by omega)
    rw [hθ, Int.mul_ediv_cancel_left _ hd0] at hcong
    obtain ⟨n, hn⟩ := hdN
    have hnd : N / β.d = n := by rw [hn]; exact Nat.mul_div_cancel_left n (by omega)
    rw [hnd] at hcong
    obtain ⟨m, hm⟩ := hcong.dvd
    -- $\theta - t = n m$. A $k \ge 1$ with $A k \equiv -m \pmod d$, by Bezout.
    have hbez := Nat.gcd_eq_gcd_ab β.A β.d
    rw [hcop.gcd_eq_one] at hbez
    set u := Nat.gcdA β.A β.d
    set v := Nat.gcdB β.A β.d
    set k0 : ℤ := -m * u with hk0
    have hdpos : (0 : ℤ) < β.d := by exact_mod_cast (show 0 < β.d by omega)
    have hk0n : 0 ≤ k0 % (β.d : ℤ) := Int.emod_nonneg _ hd0
    set kz : ℤ := k0 % (β.d : ℤ) + β.d with hkz
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = kz := ⟨kz.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hk1 : 1 ≤ k := by
      have : (1 : ℤ) ≤ k := by rw [hk]; omega
      exact_mod_cast this
    have hdiv : (β.d : ℤ) ∣ m + β.A * k := by
      refine ⟨m * v - β.A * (k0 / β.d) + β.A, ?_⟩
      rw [hk, hkz]
      have e1 : k0 % (β.d : ℤ) = k0 - β.d * (k0 / β.d) := Int.emod_def _ _
      rw [e1, hk0]
      linear_combination m * hbez
    -- the point $x = s + kN$
    set x : ℕ := (s : ℕ) + k * N with hx
    have hx1 : 1 ≤ x := by
      have : 1 ≤ k * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      omega
    have hxs : x % N = (s : ℕ) := by
      rw [hx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsN]
    have hclsx : G.cls x = G.cls (s : ℕ) := by
      rw [← U3.cls_mod G N hN.2 x, hxs]
    obtain ⟨hspec, -⟩ := G.step_spec x hx1
    rw [hclsx, ← hβ] at hspec
    -- $d\,g(x) = A(s + kN) + b = d\theta + A k d n$
    have hN' : (N : ℤ) = β.d * n := by exact_mod_cast hn
    have hy : (G.step x : ℤ) = θ + β.A * k * n := by
      apply Int.eq_of_mul_eq_mul_left hd0
      rw [hspec, hx]
      push_cast
      rw [hN']
      linear_combination hθ
    obtain ⟨c, hc⟩ := hdiv
    have hmod : Nat.ModEq N (t : ℕ) (G.step x) := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨c, ?_⟩
      rw [hy, hN']
      linear_combination hm + (n : ℤ) * hc
    refine ⟨x, hx1, hxs, ?_⟩
    have := hmod.symm
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt htN]

lemma FG_iff (N : ℕ) (hN : 0 < N ∧ p ^ K * M' ∣ N) :
    G.FG N ↔ (G.liftND N hN).NoExpanding ∧ (G.liftND N hN).NoNeutral := by
  constructor
  · rintro ⟨-, -, hFG⟩
    have key : ∀ L pp qq, (G.liftND N hN).ClosedWalk L pp qq → lprodA L qq < lprodD L qq := by
      rintro L pp qq ⟨hL, hcl, hw⟩
      have hq : ∀ i < L, qq i = G.br (G.cls (pp i : ℕ)) := fun i hi =>
        (U3.liftND_mem_iff G N hN _ _).mp (hw i hi).1
      have hfe : ∀ i < L, G.FineEdge N (pp i : ℕ) (pp (i + 1) : ℕ) := by
        intro i hi
        rw [G.fineEdge_iff N hN]
        have := hw i hi
        rw [hq i hi] at this
        exact this
      have hlt := hFG L (fun i => (pp i : ℕ)) hL (by simp only [hcl]) hfe
      have hA : G.fA L (fun i => (pp i : ℕ)) = lprodA L qq :=
        Finset.prod_congr rfl (fun i hi => by rw [hq i (Finset.mem_range.mp hi)])
      have hD : G.fD L (fun i => (pp i : ℕ)) = lprodD L qq :=
        Finset.prod_congr rfl (fun i hi => by rw [hq i (Finset.mem_range.mp hi)])
      rwa [hA, hD] at hlt
    exact ⟨fun L pp qq h => (key L pp qq h).le, fun L pp qq h => (key L pp qq h).ne⟩
  · rintro ⟨hE, hNe⟩
    refine ⟨hN.1, hN.2, ?_⟩
    intro L q hL hq0 hfe
    let pp : ℕ → Fin N := fun i => ⟨q i % N, Nat.mod_lt _ hN.1⟩
    let qq : ℕ → Branch := fun i => G.br (G.cls (q i))
    have hqq : ∀ i, qq i = G.br (G.cls (pp i : ℕ)) := by
      intro i
      show G.br (G.cls (q i)) = G.br (G.cls (q i % N))
      rw [U3.cls_mod G N hN.2]
    have hw : (G.liftND N hN).ClosedWalk L pp qq := by
      refine ⟨hL, Fin.ext (by show q L % N = q 0 % N; rw [hq0]), ?_⟩
      intro i hi
      rw [hqq i]
      rw [← G.fineEdge_iff N hN]
      obtain ⟨x, hx, hxs, hxt⟩ := hfe i hi
      refine ⟨x, hx, ?_, ?_⟩
      · show x % N = q i % N
        rw [← hxs, Nat.mod_mod]
      · show G.step x % N = q (i + 1) % N
        rw [← hxt, Nat.mod_mod]
    exact lt_of_le_of_ne (hE L pp qq hw) (hNe L pp qq hw)

lemma condA''Mod_of_FG (N : ℕ) (h : G.FG N) : G.CondA''Mod N := by
  have hN : 0 < N ∧ p ^ K * M' ∣ N := ⟨h.1, h.2.1⟩
  obtain ⟨hE, hNe⟩ := (G.FG_iff N hN).mp h
  obtain ⟨a, c, hfib, F, hdesc⟩ := ((G.liftND N hN).u11_ca hE hNe).1
  have heq : affMod N (fun r => if hr : r < N then a ⟨r, hr⟩ else 0)
      (fun r => if hr : r < N then c ⟨r, hr⟩ else 0) = (G.liftND N hN).classAffine a c := by
    funext n
    show (if hr : n % N < N then a ⟨n % N, hr⟩ else 0) * n +
        (if hr : n % N < N then c ⟨n % N, hr⟩ else 0) =
      a ((G.liftND N hN).cls n) * n + c ((G.liftND N hN).cls n)
    rw [dite_eq_left (Nat.mod_lt n hN.1), dite_eq_left (Nat.mod_lt n hN.1)]
    rfl
  refine ⟨hN.1, hN.2, fun r => if hr : r < N then a ⟨r, hr⟩ else 0,
    fun r => if hr : r < N then c ⟨r, hr⟩ else 0, ?_, F, ?_⟩
  · rw [heq]; exact hfib
  · intro n hn hnF
    rw [heq]
    exact hdesc n (G.step n) hnF ((G.liftND_next N hN n _).mpr ⟨hn, rfl⟩)

lemma condA'_of_condA''Mod (N : ℕ) (h : G.CondA''Mod N) : G.CondA' := by
  obtain ⟨hN0, -, a, c, hfib, F, hdesc⟩ := h
  intro k hk
  exact ⟨affMod N a c, classAffine_recognizable hN0 hk (fun s : Fin N => a s) (fun s : Fin N => c s),
    hfib, F, hdesc⟩

lemma condA_of_condA' (h : G.CondA') : G.CondA := ⟨2, le_rfl, h 2 le_rfl⟩

lemma condB_of_condA (h : G.CondA) : G.CondB := by
  obtain ⟨k, hk, Φ, hrec, hfib, F, hdesc⟩ := h
  obtain ⟨C, hC⟩ := ab_gen_exists {n | 1 ≤ n} G.step k Φ F hk hrec hfib
    (fun n hn hnF => hdesc n hn hnF)
  exact ⟨C, fun n j hn => hC n j hn (fun i _ => G.iterate_pos n hn i)⟩

lemma condR_of_condA''Mod (N : ℕ) (h : G.CondA''Mod N) : G.CondR := by
  obtain ⟨-, -, a, c, -, F, hdesc⟩ := h
  exact ⟨affMod N a c, F, hdesc⟩

lemma condA''Mod_of_dvd (N N' : ℕ) (h : G.CondA''Mod N) (hNN : N ∣ N') (hN' : 0 < N') :
    G.CondA''Mod N' := by
  obtain ⟨-, hMN, a, c, hfib, F, hdesc⟩ := h
  have heq : affMod N' (fun r => a (r % N)) (fun r => c (r % N)) = affMod N a c := by
    funext n
    simp only [affMod, Nat.mod_mod_of_dvd n hNN]
  refine ⟨hN', dvd_trans hMN hNN, fun r => a (r % N), fun r => c (r % N), ?_, F, ?_⟩
  · rw [heq]; exact hfib
  · rw [heq]; exact hdesc

end P2Map

end Collatz.Buchi.R3.R5A
