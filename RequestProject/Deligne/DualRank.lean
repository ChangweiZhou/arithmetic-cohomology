import RequestProject.Deligne.TwoChartDuality

/-!
# The dual of a module of constant rank `r` has rank `r` (D4b-2a)

Over any commutative ring `R`, for `P` finite projective:
* `rankAtStalk_exteriorPower`: pointwise, `rank_p(⋀ᵏ P) = C(rank_p P, k)`;
* `hasRank_one_of_invertible`: an invertible module has constant rank `1`;
* **`hasRank_dual`**: if `P` has constant rank `r`, so does `P^∨`. The proof uses
  `⋀ʳ(P^∨) ≅ (⋀ʳ P)^∨`, which is invertible, and `⋀ʳ⁺¹(P^∨) ≅ (⋀ʳ⁺¹ P)^∨ = 0`
  (`dualDetEquiv`); then `C(s, r) = 1` and `C(s, r+1) = 0` force `s = r`;
* `serreDet'`: `serreDet` without the rank hypotheses on the dual model.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

attribute [local instance] free_of_flat_of_isLocalRing

variable {R : Type*} [CommRing R]

lemma rankAtStalk_exteriorPower (P : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] (k : ℕ) (p : PrimeSpectrum R) :
    rankAtStalk (R := R) (⋀[R]^k P) p = (rankAtStalk (R := R) P p).choose k := by
  set S := Localization.AtPrime p.asIdeal
  rw [rankAtStalk_eq_finrank_tensorProduct,
    LinearEquiv.finrank_eq (extBCEquiv (R := R) S k (M := P)), exteriorPower.finrank_eq,
    ← rankAtStalk_eq_finrank_tensorProduct]

/-- An invertible module has constant rank one. -/
theorem hasRank_one_of_invertible (L : Type*) [AddCommGroup L] [Module R L]
    [Module.Invertible R L] : HasRank (R := R) L 1 := by
  intro p
  rw [rankAtStalk_eq_finrank_tensorProduct]
  exact Module.Invertible.finrank_eq_one _ _

/-- **The dual of a module of constant rank `r` has constant rank `r`.** -/
theorem hasRank_dual (P : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] {r : ℕ} (hP : HasRank (R := R) P r) :
    HasRank (R := R) (Module.Dual R P) r := by
  intro p
  haveI := invertible_of_hasRank_one (hasRank_det P hP)
  -- `⋀ʳ(P^∨)` has rank one
  have h1 : rankAtStalk (R := R) (⋀[R]^r (Module.Dual R P)) p = 1 := by
    rw [rankAtStalk_eq_of_equiv (dualDetEquiv (R := R) (M := P) r)]
    exact hasRank_one_of_invertible _ p
  -- `⋀ʳ⁺¹(P^∨) = 0`
  have h2 : rankAtStalk (R := R) (⋀[R]^(r + 1) (Module.Dual R P)) p = 0 := by
    haveI := subsingleton_exteriorPower_of_lt P hP (show r < r + 1 by omega)
    rw [rankAtStalk_eq_of_equiv (dualDetEquiv (R := R) (M := P) (r + 1))]
    haveI : Subsingleton (Module.Dual R (⋀[R]^(r + 1) P)) := by
      constructor; intro f g; refine LinearMap.ext fun x => ?_; rw [Subsingleton.elim x 0, map_zero, map_zero]
    exact congrFun rankAtStalk_eq_zero_of_subsingleton p
  rw [rankAtStalk_exteriorPower] at h1 h2
  set s := rankAtStalk (R := R) (Module.Dual R P) p
  have hs : s ≤ r := by
    by_contra h
    have := Nat.choose_pos (show r + 1 ≤ s by omega)
    omega
  rcases Nat.lt_or_ge s r with h | h
  · rw [Nat.choose_eq_zero_of_lt h] at h1; exact absurd h1 (by decide)
  · omega

/-! ### Serre duality on determinant lines without rank hypotheses on the dual model -/

universe u

variable {R' : Type u} [CommRing R'] {M0 M1 M01 N0 N1 N01 : Type u} [AddCommGroup M0] [Module R' M0]
  [AddCommGroup M1] [Module R' M1] [AddCommGroup M01] [Module R' M01] [AddCommGroup N0]
  [Module R' N0] [AddCommGroup N1] [Module R' N1] [AddCommGroup N01] [Module R' N01]
  {r1 : M1 →ₗ[R'] M01} {s0 : N0 →ₗ[R'] N01} {s1 : N1 →ₗ[R'] N01} {β : M01 →ₗ[R'] N01 →ₗ[R'] R'}
  {P0 P1 : Type u} [AddCommGroup P0] [Module R' P0] [AddCommGroup P1] [Module R' P1]
  [Module.Finite R' P0] [Module.Projective R' P0] [Module.Finite R' P1] [Module.Projective R' P1]
  {dP : P0 →ₗ[R'] P1} {u0 : P0 →ₗ[R'] M0 × M1} {u1 : P1 →ₗ[R'] M01}
  {Q0 Q1 : Type u} [AddCommGroup Q0] [Module R' Q0] [AddCommGroup Q1] [Module R' Q1]
  [Module.Finite R' Q0] [Module.Projective R' Q0] [Module.Finite R' Q1] [Module.Projective R' Q1]
  {dQ : Q0 →ₗ[R'] Q1} {v0 : Q0 →ₗ[R'] N0 × N1} {v1 : Q1 →ₗ[R'] N01}

/-- **Serre duality on determinant lines** (`serreDet` with the dual ranks derived). -/
def serreDet' [Nontrivial R'] (hS : IsSerreDuality r1 s0 s1 β dP u0 u1)
    (hv : IsQIso dQ (cech2 s0 s1) v0 v1) {q0 q1 p0 p1 : ℕ}
    (hQ0 : HasRank (R := R') Q0 q0) (hQ1 : HasRank (R := R') Q1 q1)
    (hP0 : HasRank (R := R') P0 p0) (hP1 : HasRank (R := R') P1 p1) :
    detCx (R := R') Q0 Q1 q0 q1 ≃ₗ[R'] detCx (R := R') P0 P1 p0 p1 :=
  serreDet r1 s0 s1 β dP u0 u1 hS hv hQ0 hQ1 (hasRank_dual P1 hP1) (hasRank_dual P0 hP0)

end ArithCoh.Deligne
