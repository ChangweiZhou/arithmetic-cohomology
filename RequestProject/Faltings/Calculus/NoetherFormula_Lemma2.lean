module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import RequestProject.Faltings.Calculus.NoetherFormula_Defs

/-!
# §6 Noether's formula — the archimedean side

Determining `δ_v` at the infinite places. The paper's computation:

- On the Siegel upper half-plane, the theta metric is
  `‖1‖²_{O(Θ)}(Z) = det(Y)·exp(−π·ᵗyY⁻¹y)·|θ(Z,z)|²`
  and `‖dz_1∧…∧dz_g‖ = det(Y)` for the canonical scalar product.
- The resulting isometry `s*O(2Θ) ≅ …` multiplies hermitian norms by
  `exp(δ(X)/8)` (a constant on each connected component of `P`); after
  pullback, the comparison of `λ(Rp_* ω_X)` with `λ(Rp_* Θ')` multiplies
  norms by `exp(δ(X)/4)`.
- Final paragraph: the infinite-place invariant in Theorem 6 differs from
  the §3 δ-function value `δ(X_v)` only by a *fixed* constant.

We work with log-norms (additive), so the `exp(δ/8)`, `exp(δ/4)` factors
become the additive relations below. The analytic isometry itself is a
NAMED hypothesis; everything deducible from it is proved.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

open ArithCoh.Archimedean.Wentworth

/-- The theta-function metric data at one infinite place (§6, p. 413):
    `detY = det(Im Z) > 0`, the quadratic term `π·ᵗyY⁻¹y`, and the metric
    relation `log ‖1‖²_Θ = log detY − thetaQuad + 2·log|θ|`. -/
public structure ThetaNormData where
  detY : ℝ
  detY_pos : 0 < detY
  thetaQuad : ℝ
  logThetaAbs : ℝ
  logNormThetaSq : ℝ
  logNormThetaSq_eq : logNormThetaSq
    = Real.log detY - thetaQuad + 2 * logThetaAbs
  /-- The paper: `‖dz_1 ∧ … ∧ dz_g‖ = det(Y)`. -/
  logNormDzWedge : ℝ
  logNormDzWedge_eq : logNormDzWedge = Real.log detY

/-- NAMED ANALYTIC HYPOTHESIS (§6, p. 414): the log-norm augmentation in
    the theta isometry. The `s*O(2Θ)` isometry multiplies norms by
    `exp(δ(X)/8)`; the pulled-back comparison of `λ(Rp_* ω_X)` multiplies
    norms by `exp(δ(X)/4)`. -/
public structure ThetaComparisonFactor (δX : ℝ) where
  logAugment8 : ℝ
  logAugment8_eq : logAugment8 = δX / 8
  logAugment4 : ℝ
  logAugment4_eq : logAugment4 = δX / 4

/-- The paper's final paragraph of §6, formalized: the archimedean defect
    at each infinite place is `ε_v·(δ(X_v) + c)` for the fixed constant. -/
public theorem archimedean_delta_eq (P : NoetherPlaces)
    (A : ArchimedeanDefect P) (v : Fin P.nInf) :
    A.defectInf v = P.epsInf v * (P.deltaInf v + A.c) :=
  A.defect_eq v

/-- Via the bridge to the repo's Faltings delta invariant: the archimedean
    defect is `ε_v·(δ_F + c)`. -/
public theorem archimedean_delta_faltings (P : NoetherPlaces)
    (A : ArchimedeanDefect P) (B : BosonizationData)
    (hB : ∀ v : Fin P.nInf, deltaFnBridge B (P.deltaInf v))
    (v : Fin P.nInf) :
    A.defectInf v = P.epsInf v * (B.faltingsDelta + A.c) := by
  have h1 : P.deltaInf v = B.faltingsDelta := hB v
  rw [A.defect_eq v, h1]

/-- The total archimedean contribution, in closed form. -/
public theorem archimedean_total_faltings (P : NoetherPlaces)
    (A : ArchimedeanDefect P) (B : BosonizationData)
    (hB : ∀ v : Fin P.nInf, deltaFnBridge B (P.deltaInf v)) :
    ∑ v : Fin P.nInf, A.defectInf v
      = ∑ v : Fin P.nInf, P.epsInf v * (B.faltingsDelta + A.c) := by
  apply Finset.sum_congr rfl
  intro v _
  exact archimedean_delta_faltings P A B hB v

end ArithCoh.Faltings.Calculus.Formal
