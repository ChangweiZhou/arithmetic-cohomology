import FaltingsLambdaNormalization

/-! # The canonical metric `ν0` on `λ(O)`: Faltings' (residue-Serre) normalisation

**Decision (user, THETA_PACKAGE_PLAN.md follow-up 43).** Faltings' metric on
`λ(O) = H⁰(X_σ, O) ⊗ H¹(X_σ, O)^{-1}` is: `‖1‖ = 1` on `H⁰(O)`, and on `H¹(O)` the metric dual,
through the algebraic (residue) Serre duality `H¹(O) ≅ H⁰(Ω¹)^∨`, to `‖ω‖² = (i/2)∫ ω ∧ ω̄`
(Faltings 1984, p. 394 and p. 401).

The project's `faltingsLambdaNu0` (rr/FaltingsLambdaNormalization.lean) puts on `H¹(O)` the
Dolbeault-L² metric of `[η̄]`. By the residue/Dolbeault compatibility computed in
rr/FaltingsTheorem7bFinal.lean (`faltingsT7b_lambdaNu0_refScalar_mul_dzCoord`: for an L²-unit
class `c`, `|e1(c)(ω)| = (1/2π)·|∫ c_Dol ∧ ω| = ‖ω‖/π`), the Serre-dual norm on `H¹(O)` is
`(1/π)·` the Dolbeault-L² norm, **vector by vector** (the comparison is `1/π` times an isometry,
a local computation independent of the genus). Hence a Serre-orthonormal basis of `H¹(O)` is
`π·` a Dolbeault-orthonormal one, and on `λ(O) = Λ^{h⁰} H⁰ ⊗ (Λ^{h¹} H¹)^∨`

  `ν0_Faltings = π^{h¹(X_σ, O)} · faltingsLambdaNu0`,  `h¹(X_σ, O) = g` (under GAGA).

At genus one (`h¹ = 1`) this is the `faltingsLambdaNu0Serre = π · faltingsLambdaNu0` of
rr/FaltingsTheorem7bFinal.lean (THETA_PACKAGE_PLAN follow-up 43 states the defect at `g = 1`:
"off by `π`"); in genus `g` the defect on the determinant line is `π^g`.

**The canonical `ν0` of the development is `faltingsLambdaNu0Canonical := π^{h¹} · faltingsLambdaNu0`.**
At the canonical unit metric `H = complexFibreCanonicalUnitMetric` and `h¹ = 1` it is
`faltingsLambdaNu0Serre` (bridge `faltingsLambdaNu0Canonical_eq_serre` in
rr/FaltingsNoetherTheorem6Serre.lean), for which the Hodge normalisation `FaltingsT7bHodgeDz` is
proved (`faltingsT7b_hodgeDz_serre`).

This file is deliberately low-level (imports only rr/FaltingsLambdaNormalization.lean): the
definition, `_smul` and `_pos` (the two properties `actualRRGreenHaarChi` needs), and the
rescaling identity. Existing statements using `faltingsLambdaNu0` are unchanged; the Theorem 6
chain at this metric is `…_serre` in rr/FaltingsNoetherTheorem6Serre.lean, and the effect of the
change on `χ` is `actualRRGreenHaarChi_const_mul_nu0` (rr/FaltingsLambdaNu0Shift.lean): scaling
`ν0` by `c_w > 0` at every place lowers `χ(D)` by `Σ_w ε_w log c_w`; here
`c_w = π^g`, so `χ` drops by `[K:ℚ]·g·log π` and Theorem 6's constant by `12·g·log π`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Real

namespace ArithCoh.Faltings.Lambda

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance faltingsLambdaNu0CanonicalTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The correction factor `π^{h¹(X_σ, O)}` (`h¹` of the algebraic cohomology of the fibre). -/
def faltingsLambdaNu0SerreFactor : ℝ :=
  π ^ finrank ℂ (FaltingsLambdaUnitH C σ 1)

theorem faltingsLambdaNu0SerreFactor_pos : 0 < faltingsLambdaNu0SerreFactor C σ :=
  pow_pos Real.pi_pos _

theorem faltingsLambdaNu0SerreFactor_log :
    Real.log (faltingsLambdaNu0SerreFactor C σ) =
      (finrank ℂ (FaltingsLambdaUnitH C σ 1) : ℝ) * Real.log π := by
  unfold faltingsLambdaNu0SerreFactor
  rw [Real.log_pow]

/-- **The canonical metric on `λ(RΓ(X_σ, O))` (Faltings' normalisation)**:
`π^{h¹} · faltingsLambdaNu0`. On `H⁰(O)` it gives `‖1‖ = 1`-coordinates; on `H¹(O)` it is the
metric dual, through the residue Serre duality, to `‖ω‖² = (i/2)∫ ω ∧ ω̄` (module doc). -/
def faltingsLambdaNu0Canonical (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ :=
  fun x => faltingsLambdaNu0SerreFactor C σ * faltingsLambdaNu0 C σ hSmooth P A H hGI x

/-- The canonical metric is `π^{h¹}` times the Dolbeault-L² normalisation `faltingsLambdaNu0`. -/
theorem faltingsLambdaNu0Canonical_apply (hGI : GeometricallyIrreducible (genericFibreMap C))
    (x : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) :
    faltingsLambdaNu0Canonical C σ hSmooth P A H hGI x =
      π ^ finrank ℂ (FaltingsLambdaUnitH C σ 1) * faltingsLambdaNu0 C σ hSmooth P A H hGI x := rfl

/-- At `h¹(X_σ, O) = 1` (genus one) the factor is `π`. -/
theorem faltingsLambdaNu0Canonical_apply_of_h1_eq_one
    (hGI : GeometricallyIrreducible (genericFibreMap C))
    (h1 : finrank ℂ (FaltingsLambdaUnitH C σ 1) = 1)
    (x : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) :
    faltingsLambdaNu0Canonical C σ hSmooth P A H hGI x =
      π * faltingsLambdaNu0 C σ hSmooth P A H hGI x := by
  rw [faltingsLambdaNu0Canonical_apply, h1, pow_one]

theorem faltingsLambdaNu0Canonical_smul (hGI : GeometricallyIrreducible (genericFibreMap C))
    (c : ℂ) (x : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) :
    faltingsLambdaNu0Canonical C σ hSmooth P A H hGI (c • x) =
      ‖c‖ * faltingsLambdaNu0Canonical C σ hSmooth P A H hGI x := by
  unfold faltingsLambdaNu0Canonical
  rw [faltingsLambdaNu0_smul]
  ring

theorem faltingsLambdaNu0Canonical_pos (hGI : GeometricallyIrreducible (genericFibreMap C))
    (x : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) (hx : x ≠ 0) :
    0 < faltingsLambdaNu0Canonical C σ hSmooth P A H hGI x :=
  mul_pos (faltingsLambdaNu0SerreFactor_pos C σ) (faltingsLambdaNu0_pos C σ hSmooth P A H hGI x hx)

end ArithCoh.Faltings.Lambda

#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0Canonical
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0Canonical_apply_of_h1_eq_one
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0SerreFactor_log
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0Canonical_smul
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0Canonical_pos
