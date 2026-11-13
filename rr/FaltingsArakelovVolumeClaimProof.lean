import FaltingsArakelovVolumeClaimProof02

/-! # MJR: summary (T2-b closed)

For every smooth area density `A` and frame partition `P` on a preconnected `X_σ`:
1. `arakelovScalarC0Estimate_of_connected` — `ArakelovScalarC0Estimate` (route S);
2. `arakelovGreenJointRegularity` — `ArakelovGreenJointRegularity`;
3. `arakelovSmoothingClaim` — `ArakelovSmoothingClaim` for `arakelovSmoothingKernels`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ArithCoh.Curves ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovMJRPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- **MJR**: the uniform `C⁰` estimate, joint regularity of the Green function, and the
Claim of p. 400 for the constructed smoothing kernels. -/
theorem arakelovMJR :
    ArakelovScalarC0Estimate C σ hSmooth P A ∧
      ArakelovGreenJointRegularity C σ hSmooth P A hConnected ∧
      ArakelovSmoothingClaim C σ hSmooth P A hConnected (arakelovSmoothingKernels C σ hSmooth P A) :=
  ⟨arakelovScalarC0Estimate_of_connected C σ hSmooth P A hConnected,
    arakelovGreenJointRegularity C σ hSmooth P A hConnected,
    arakelovSmoothingClaim C σ hSmooth P A hConnected⟩

end Surface
end ArithCoh.Faltings.RiemannRochConstruction
