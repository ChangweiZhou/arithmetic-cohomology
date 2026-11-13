import RequestProject.Deligne.MumfordTheta
import RequestProject.Deligne.P1Var2
import Mathlib.RingTheory.PiTensorProduct

/-!
# Genus 0: `λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩` on `ℙ¹_R` (worker C, MT2)

`ℙ¹_R` as the degree-one cover of itself (`P1Cover.self`, connected nontrivial `R`). Its
chart-trivial line bundles `L_u` carry D4d-1's window models.

* `selfL_cech`: the Čech complex of `L_u`, `u = xⁿ`, is main's `cechP n` (`R[x] × R[y] → R[x^±]`,
  `toLaurent_eq_r0P`, `T_mul_invert_eq_resInf`).
* `selfLam`: **`λ(L_{xⁿ}) ≃ λ(𝒪(n))` of the Laurent model** (`modelIso` with `laurentP n`).
* `detCxStd`, `p1DetStd`: the Laurent-model lines for `n = 0, −1, −2` are `R` by the standard
  bases: `H⁰(𝒪) = R·1`; `𝒪(−1)` acyclic; `H¹(𝒪(−2)) = R·[x⁻¹]`.
* `selfPrθ`: `⟨θ, θ⟩ ≃ R` for the theta characteristic `θ = 𝒪(−1) = L_{x⁻¹}` (`sθ`).
* **`p1Mumford`**: `RR.MumfordIso R λ(𝒪) ⟨ω, ω⟩` with `ω = θ² = L_{x⁻²}`, through
  `thetaGamma : ⟨ω, ω⟩ ≃ ⟨θ, θ⟩^{⊗4}` (canonical biadditivity, MT1).
* `p1ThetaMumford`: `thetaMumfordP1` for `ℙ¹_R` with `μ = p1Mumford`; (7.5.1) for `θ` is the only
  hypothesis.

**Instance only** (`ℙ¹_R`). The isomorphism is built from the standard trivializations, which use
the coordinate `x`. That it agrees with Mumford's canonical isomorphism (canonical up to sign) is
**not** proved: that needs compatibility with base change and with `PGL₂`, i.e. rigidity.
-/

noncomputable section
open TensorProduct Module Polynomial LaurentPolynomial ArithCoh.P1Cech ArithCoh.P1
universe u

namespace ArithCoh.Deligne.P1Cover

variable {R : Type u} [CommRing R]

lemma toLaurent_eq_r0P (a : R[X]) : ((toLaurent a : R[T;T⁻¹]) : ℤ →₀ R) = r0P R a := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]
  | monomial k c =>
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, polyE_monomial, res0_single,
      ← C_mul_X_pow_eq_monomial, map_mul, toLaurent_C, map_pow, toLaurent_X, T_pow, mul_one,
      ← single_eq_C_mul_T]

lemma T_mul_invert_eq_resInf (n : ℤ) (c : R[X]) :
    ((T n * invert (toLaurent c) : R[T;T⁻¹]) : ℤ →₀ R) = resInf R R n (polyE R c) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, map_add, map_add, ← hp, ← hq]
  | monomial k c =>
    rw [polyE_monomial, resInf_single, ← C_mul_X_pow_eq_monomial, map_mul, toLaurent_C, map_pow,
      toLaurent_X, T_pow, mul_one, map_mul, invert_C, invert_T, ← mul_assoc, mul_comm (T n),
      mul_assoc, ← T_add, ← single_eq_C_mul_T, sub_eq_add_neg]

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

/-- Coordinates of the Čech complex of `L_u` on `ℙ¹_R`: `R[x] × R[y] ≃ R[x] × (ℕ →₀ R)`. -/
abbrev selfE0 : (R[X] × R[X]) ≃ₗ[R] (R[X] × (ℕ →₀ R)) :=
  (LinearEquiv.refl R R[X]).prodCongr (polyE R)

/-- `R[x^±] = ℤ →₀ R`. -/
abbrev selfE1 : R[T;T⁻¹] ≃ₗ[R] (ℤ →₀ R) := LinearEquiv.refl R (ℤ →₀ R)

/-- A transition unit of `ℙ¹_R` as a Laurent polynomial. -/
abbrev uL (u : (self : P1Cover R).A01ˣ) : R[T;T⁻¹] := u.val

lemma selfL_cech (u : (self : P1Cover R).A01ˣ) (n : ℤ) (hu : uL u = T n) :
    (selfE1 (R := R)).toLinearMap ∘ₗ cech2 ((self : P1Cover R).L u).r0 ((self : P1Cover R).L u).r1 =
      cechP R n ∘ₗ (selfE0 (R := R)).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  show ((uL u * invert (toLaurent x.2) - toLaurent x.1 : R[T;T⁻¹]) : ℤ →₀ R) =
    resInf R R n (polyE R x.2) - r0P R x.1
  rw [← toLaurent_eq_r0P, ← T_mul_invert_eq_resInf, hu]

/-- **`λ(L_u)` on `ℙ¹_R` is the Laurent-model `λ(𝒪(n))`** for `u = xⁿ` (`modelIso` between the
window model of `L_u` and main's Laurent model `laurentP n`). -/
def selfLam (u : (self : P1Cover R).A01ˣ) (n : ℤ) (hu : uL u = T n) :
    ((self : P1Cover R).L u).lam ≃ₗ[R] p1Det R n :=
  haveI := ((self : P1Cover R).L u).fP0
  haveI := ((self : P1Cover R).L u).pP0
  modelIso ((self : P1Cover R).L u).model
    ((laurentP n).comp (isQIso_of_iso (selfE0 (R := R)).symm (selfE1 (R := R)).symm (by
      refine LinearMap.ext fun x => ?_
      have := LinearMap.congr_fun (selfL_cech u n hu) ((selfE0 (R := R)).symm x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this ⊢
      exact this.symm)))
    ((self : P1Cover R).L u).hP0 (hasRank_of_basis (Pi.basisFun R _))
    (hasRank_of_basis (Pi.basisFun R _)) (hasRank_of_basis (Pi.basisFun R _))

variable (R) in
/-- `det [R^a → R^b] ≃ R` for ranks `(a, b) = (1, 0)`, `(0, 0)`, `(0, 1)`, by the standard
bases (`⋀⁰ = R`, `⋀¹ R¹ = R`). -/
def detCxStd {a b : ℕ} (h : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) :
    detCx (R := R) (Fin a → R) (Fin b → R) a b ≃ₗ[R] R :=
  if h10 : a = 1 ∧ b = 0 then by
    obtain ⟨rfl, rfl⟩ := h10
    exact (LinearEquiv.arrowCongr (exteriorPower.zeroEquiv R _)
      ((exteriorPower.oneEquiv R _).trans (LinearEquiv.funUnique (Fin 1) R R))).trans
      (LinearMap.ringLmapEquivSelf R R R)
  else if h00 : a = 0 ∧ b = 0 then by
    obtain ⟨rfl, rfl⟩ := h00
    exact (LinearEquiv.arrowCongr (exteriorPower.zeroEquiv R _) (exteriorPower.zeroEquiv R _)).trans
      (LinearMap.ringLmapEquivSelf R R R)
  else by
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by tauto
    exact (LinearEquiv.arrowCongr
      ((exteriorPower.oneEquiv R _).trans (LinearEquiv.funUnique (Fin 1) R R))
      (exteriorPower.zeroEquiv R _)).trans (LinearMap.ringLmapEquivSelf R R R)

variable (R) in
/-- `λ(𝒪(n)) ≃ R` on the Laurent model for `n ∈ {0, −1, −2}`: `H⁰ = R·1` for `n = 0`, acyclic for
`n = −1`, `H¹ = R·[x⁻¹]` for `n = −2`. -/
def p1DetStd (n : ℤ) (hn : n = 0 ∨ n = -1 ∨ n = -2) : p1Det R n ≃ₗ[R] R :=
  detCxStd R (by rcases hn with rfl | rfl | rfl <;> decide)

/-- `λ(L_u) ≃ R` on `ℙ¹_R` for `u = xⁿ`, `n ∈ {0, −1, −2}`. -/
def selfLamStd (u : (self : P1Cover R).A01ˣ) (n : ℤ) (hu : uL u = T n)
    (hn : n = 0 ∨ n = -1 ∨ n = -2) : ((self : P1Cover R).L u).lam ≃ₗ[R] R :=
  (selfLam u n hu).trans (p1DetStd R n hn)

variable (R) in
/-- `θ = 𝒪(−1) = L_{x⁻¹}`, the theta characteristic of `ℙ¹_R`. -/
abbrev sθ : (self : P1Cover R).A01ˣ := (self : P1Cover R).xU⁻¹

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma uL_one : uL (1 : (self : P1Cover R).A01ˣ) = T 0 := by
  rw [T_zero]; rfl

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma uL_sθ : uL (sθ R) = T (-1) := by
  show invert (toLaurent (X : R[X])) = T (-1)
  rw [toLaurent_X, invert_T]

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma uL_sθ_sq : uL (sθ R * sθ R) = T (-2) := by
  show uL (sθ R) * uL (sθ R) = T (-2)
  rw [uL_sθ, ← T_add]; norm_num

/-- `⟨θ, θ⟩ ≃ R` on `ℙ¹_R`: `Hom(λθ ⊗ λθ, λ(θ²) ⊗ λ𝒪)` with all four lines standard. -/
def selfPrθ : (self : P1Cover R).pr (sθ R) (sθ R) ≃ₗ[R] R :=
  (LinearEquiv.arrowCongr
    ((TensorProduct.congr (selfLamStd _ (-1) uL_sθ (by norm_num))
      (selfLamStd _ (-1) uL_sθ (by norm_num))).trans (TensorProduct.lid R R))
    ((TensorProduct.congr (selfLamStd _ (-2) uL_sθ_sq (by norm_num))
      (selfLamStd _ 0 uL_one (by norm_num))).trans (TensorProduct.lid R R))).trans
    (LinearMap.ringLmapEquivSelf R R R)

/-- **Genus 0: an isomorphism `λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩` on `ℙ¹_R`** (`ω = L_{x⁻²} = θ²`),
from the standard trivializations of `λ(𝒪)`, `λ(𝒪(−1))`, `λ(𝒪(−2))` and `thetaGamma`. -/
def p1Mumford :
    RR.MumfordIso R ((self : P1Cover R).L 1).lam
      ((self : P1Cover R).pr (sθ R * sθ R) (sθ R * sθ R)) :=
  (RR.powCongr 12 (selfLamStd 1 0 uL_one (by norm_num))).trans <|
    (PiTensorProduct.constantBaseRingEquiv (Fin 12) R).toLinearEquiv.trans <|
      (((self : P1Cover R).thetaGamma (s := sθ R) rfl).trans <|
        (RR.powCongr 4 selfPrθ).trans
          (PiTensorProduct.constantBaseRingEquiv (Fin 4) R).toLinearEquiv).symm

/-- **Theta form on `ℙ¹_R`** with `θ = 𝒪(−1)` and `μ = p1Mumford`: only (7.5.1) for `θ`
remains a hypothesis. -/
def p1ThetaMumford
    (νS : (((self : P1Cover R).L 1).lam →ₗ[R] ((self : P1Cover R).L (sθ R)).lam) ⊗[R]
        (((self : P1Cover R).L 1).lam →ₗ[R] ((self : P1Cover R).L (sθ R)).lam) ≃ₗ[R]
      (self : P1Cover R).pr (sθ R) (sθ R * (sθ R * sθ R)⁻¹)) :
    ⨂[R]^4 ((((self : P1Cover R).L (sθ R)).lam ⊗[R] ((self : P1Cover R).L (sθ R)).lam) ⊗[R]
      ((self : P1Cover R).L 1).lam) ≃ₗ[R] R :=
  (self : P1Cover R).thetaMumfordP1 rfl νS p1Mumford

end ArithCoh.Deligne.P1Cover
