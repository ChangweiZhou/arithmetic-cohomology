import RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
import RequestProject.PNCohomology.LESFiniteness
import RequestProject.DRR.Divisor.TwistLocalFramesCore
import RequestProject.ProjectiveFiniteness.ArithmeticCurve
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.DRR.Divisor.NormLineProjectiveGeometricCore

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! Actual original middle-row application. CHECKED COMPONENT SOURCE.
The finite/projective instances below are derived from the original q/δ exact
row, arithmetic curve finiteness, and finite-flat divisor H0 projectivity.
The checked diagnostic's literal maps, bases and split are reused unchanged;
no finite/projective or volume hypothesis is supplied by the caller.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped nonZeroDivisors TensorProduct Matrix BigOperators
-- Syntax-only access to the exact checked private constants. The numeric
-- private-name component cannot be spelled as an ordinary namespace identifier.
local macro "originalMiddleDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

include hN in
private theorem actualMiddleSequence_exact :
    ((originalMiddleDiagnostic% originalInsertionAbelianSequence) C E N).ShortExact := by
  haveI := closedImmersion_unit_epi E.ι N hN
  exact ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _

private theorem actualMiddleInclusion_comm (r : 𝓞 K) :
    baseAct (baseHom C.f) (twistDown E.ι N) r ≫
        ((originalMiddleDiagnostic% originalInsertionAbelianSequence) C E N).f =
      ((originalMiddleDiagnostic% originalInsertionAbelianSequence) C E N).f ≫ baseAct (baseHom C.f) N r :=
  ArithCoh.TwistGeneration.module_baseAct_naturality (baseHom C.f) (kernel.ι _) r

private def actualMiddleConnecting :
    HR (baseHom C.f) (restrictQuot E.ι N) 0 →ₗ[𝓞 K]
      HR (baseHom C.f) (twistDown E.ι N) 1 :=
  extConnR (actualMiddleSequence_exact C E N hN)
    (baseAction (baseHom C.f) (twistDown E.ι N)) (baseAction (baseHom C.f) N)
    (baseAction (baseHom C.f) (restrictQuot E.ι N))
    (actualMiddleInclusion_comm C E N) ((originalMiddleDiagnostic% originalInsertionRestriction_comm) C E N) 0 ⊤

private theorem actualMiddle_restriction_connecting_exact :
    Function.Exact ((originalMiddleDiagnostic% originalInsertionRestriction) C E N 0)
      (actualMiddleConnecting C E N hN) :=
  LinearMap.exact_iff.mpr
    (range_H'mapR_g_eq_ker_extConnR (actualMiddleSequence_exact C E N hN)
      _ _ _ (actualMiddleInclusion_comm C E N)
      ((originalMiddleDiagnostic% originalInsertionRestriction_comm) C E N) 0 ⊤).symm

include hN in
private theorem actualMiddleQ_finite : Module.Finite (𝓞 K) ((originalMiddleDiagnostic% originalMiddleQ) C E N) := by
  letI := ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite C N
    (ArithCoh.SerreLambda.localFrames_of_locallyRankOne N hN) 0
  letI := ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite C (twistDown E.ι N)
    (ArithCoh.SerreLambda.localFrames_of_locallyRankOne (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN)) 1
  letI : IsNoetherian (𝓞 K) ((originalMiddleDiagnostic% originalMiddleQ) C E N) :=
    isNoetherian_of_range_eq_ker ((originalMiddleDiagnostic% originalInsertionRestriction) C E N 0)
      (actualMiddleConnecting C E N hN)
      (LinearMap.exact_iff.mp (actualMiddle_restriction_connecting_exact C E N hN)).symm
  infer_instance

include hN in
private theorem actualMiddleQ_projective :
    Module.Projective (𝓞 K) ((originalMiddleDiagnostic% originalMiddleQ) C E N) := by
  letI := actualMiddleQ_finite C E N hN
  let e := ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv
    E.ι ((Scheme.Modules.pullback E.ι).obj N) 0 C.f
  letI : Module.Finite (𝓞 K)
      (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) :=
    Module.Finite.equiv e
  letI := H0_projective E ((Scheme.Modules.pullback E.ι).obj N)
    (pullback_locallyRankOne E.ι N hN)
  exact Module.Projective.of_equiv e.symm

/-- The original quotient lattice is exactly the mixed image of its retained
integral split, with both geometric instances derived rather than assumed. -/
private theorem originalMiddle_actual_mixed_lattice_image :
    letI := actualMiddleQ_finite C E N hN
    letI := actualMiddleQ_projective C E N hN
    Set.range ((originalMiddleDiagnostic% originalMiddleMixedQ) C E N hN) =
      (originalMiddleDiagnostic% originalMiddleMixedSplit) C E N hN ''
        (Set.range ((originalMiddleDiagnostic% originalMiddleMixedJ) C E N hN) ×ˢ
          Set.range ((originalMiddleDiagnostic% originalMiddleMixedK) C E N hN)) := by
  letI := actualMiddleQ_finite C E N hN
  letI := actualMiddleQ_projective C E N hN
  exact (originalMiddleDiagnostic% originalMiddle_mixed_lattice_image) C E N hN

/-- The Jacobian belongs to that exact same splitting matrix, with no supplied
coordinate-volume identity or finite/projective hypothesis. -/
private theorem originalMiddle_actual_matrix_jacobian :
    letI := actualMiddleQ_finite C E N hN
    letI := actualMiddleQ_projective C E N hN
    |LinearMap.det (originalHRMixedCoordinateMap C (restrictQuot E.ι N) 0
      ((originalMiddleDiagnostic% originalMiddleMatrix) C E N hN))| =
        ∏ w : InfinitePlace K, (w ((originalMiddleDiagnostic% originalMiddleMatrix) C E N hN).det) ^ w.mult := by
  letI := actualMiddleQ_finite C E N hN
  letI := actualMiddleQ_projective C E N hN
  exact (originalMiddleDiagnostic% originalMiddle_matrix_jacobian) C E N hN

#print axioms actualMiddleQ_finite
#print axioms actualMiddleQ_projective
#print axioms originalMiddle_actual_mixed_lattice_image
#print axioms originalMiddle_actual_matrix_jacobian

end ArithCoh.Faltings.RiemannRochConstruction
