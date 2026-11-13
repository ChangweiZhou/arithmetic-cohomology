module

public import RequestProject.Archimedean.ComplexFibreIntegratedH0Metric
public import RequestProject.RelativeCanonical.ArithmeticAdjunctionLine

/-!
Faltings (1984), §3, pp. 392–393: evaluation of holomorphic differentials.

This uses the actual dualizing line omegaAdj of the LCI arithmetic curve
and the original degree-zero analytic cohomology/Hermitian comparison.
There is no abstract Green, measure, scalar-product, or section data field.

The diagonal is the FINITE local Bergman density attached to the
already constructed integrated H0 metric. It becomes Faltings's
canonical measure only after the intrinsic differential/wedge pairing
is identified with that metric, removing its auxiliary A,H choices.
No measure-mass or normalization theorem is claimed here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))

local notation "X" => C.toProjectiveFlatRelativeCurve
local notation "ω" => omegaAdj C

variable (P : ComplexFibreFiniteFramePartition X σ hSmooth ω)
  (A : ComplexFibreSmoothAreaDensity X σ hSmooth ω)
  (H : ComplexFibreSmoothLineCoefficientMetric X σ hSmooth ω)

local notation "H0" => ComplexFibreIntegratedH0 X σ hSmooth ω P A H
local notation "S" =>
  complexFibreIntegratedH0EquivSmoothKernel X σ hSmooth ω P A H

/-- Evaluation of an ACTUAL Dolbeault-H0 canonical differential in an
original analytic line-frame chart. An ordinary complex-linear map,
constructed from the published smooth-kernel equivalence and actual
coefficient evaluation. -/
noncomputable def complexFibreOmegaH0Eval
    (i : ComplexFibreLineFrameChartIndex X σ ω) (z : ℂ) :
    H0 →ₗ[ℂ] ℂ where
  toFun u := complexFibreOriginalLineCoefficient X σ hSmooth ω (S u).val i z
  map_add' := by
    intro u v
    change complexFibreOriginalLineCoefficient X σ hSmooth ω (S (u + v)).val i z =
      complexFibreOriginalLineCoefficient X σ hSmooth ω (S u).val i z +
      complexFibreOriginalLineCoefficient X σ hSmooth ω (S v).val i z
    simpa only [map_add] using
      (complexFibreOriginalLineCoefficient_add X σ hSmooth ω (S u) (S v) i z)
  map_smul' := by
    intro c u
    change complexFibreOriginalLineCoefficient X σ hSmooth ω (S (c • u)).val i z =
      c • complexFibreOriginalLineCoefficient X σ hSmooth ω (S u).val i z
    simpa only [map_smul, RingHom.id_apply] using
      (complexFibreOriginalLineCoefficient_smul X σ hSmooth ω
        c (S u) i z)

/-- The local Bergman density of the ACTUAL canonical H0, for a
finite orthonormal basis. No arbitrary family of hypothetical sections is
substituted for the original H0. -/
noncomputable def complexFibreOmegaH0DiagonalDensity
    (g : ℕ) (b : OrthonormalBasis (Fin g) ℂ H0)
    (i : ComplexFibreLineFrameChartIndex X σ ω) (z : ℂ) : ℝ :=
  (∑ j : Fin g, Complex.normSq (complexFibreOmegaH0Eval C σ hSmooth P A H i z (b j))) /
    (g : ℝ)

/-- Local nonnegativity, required before the chart density can be used
to construct a measure. -/
theorem complexFibreOmegaH0DiagonalDensity_nonneg
    (g : ℕ) (b : OrthonormalBasis (Fin g) ℂ H0)
    (i : ComplexFibreLineFrameChartIndex X σ ω) (z : ℂ) :
    0 ≤ complexFibreOmegaH0DiagonalDensity C σ hSmooth P A H g b i z := by
  unfold complexFibreOmegaH0DiagonalDensity
  exact div_nonneg
    (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
    (Nat.cast_nonneg _)

end ArithCoh.Archimedean
