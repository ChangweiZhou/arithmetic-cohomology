import RequestProject.DRR.Divisor.InsertionGeometricCore
import RequestProject.DRR.Divisor.NormLineProjectiveGeometricCore
import RequestProject.DRR.Divisor.TwistTensorCore
import RequestProject.RelativeCanonical.TensorLocalFramesCore
import RequestProject.ProjectiveFiniteness.ArithmeticCurve

/-! Exact original geometric support declarations for CurveInsertionSequence.
No Picard-class identity or acyclic insertion determinant is imported. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.DRR.Divisor

section Curve
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- Line bundles on a projective flat curve have finite cohomology. -/
theorem curve_HR_finite (L : C.X.Modules) (hL : LocallyRankOne L) (q : ℕ) :
    Module.Finite (𝓞 K) (HR (baseHom C.f) L q) :=
  ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite C L
    (ArithCoh.SerreLambda.localFrames_of_locallyRankOne L hL) q


variable (E : RelEffCartierDivisor C.f)

/-- `H⁰(D, N|_D)` is finite for a line bundle `N`. -/
theorem curve_restrict_H0_finite (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Finite (𝓞 K) (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  haveI := curve_HR_finite C N hN 0
  haveI := curve_HR_finite C _ (locallyRankOne_twistDown E.ι N E.cartier hN) 1
  exact finite_restrict_H0 E N hN


variable (N : C.X.Modules) (hN : LocallyRankOne N)

include hN in
/-- Finite-flat support proves quotient projectivity without an acyclicity
assumption or supplied finite/projective-module data. -/
theorem curveAcyclicQuotient_projective : Module.Projective (𝓞 K)
    (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  haveI := curve_restrict_H0_finite C E N hN
  exact H0_projective E _ (pullback_locallyRankOne E.ι N hN)

end Curve

end ArithCoh.DRR.Divisor
