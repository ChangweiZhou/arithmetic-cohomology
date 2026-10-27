import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoBasis
import RequestProject.Archimedean.ComplexFibreCartierGreenWeight
import RequestProject.Archimedean.ComplexFibreOriginalGreenDualMetric
import RequestProject.Faltings.Calculus.Theorem1OriginalGreenResidueCovariance

/-!
# The ACTUAL repeated-point jet determinant cancels Green's pole denominator

The original normalized fixed-pole Green function supplies the genuine
positive smooth Cartier metric coefficient
   H_t(p) = exp(-Re regularPart(p)) / |t'(p)|.
The original first-jet evaluation of the actual affine structure
sheaf supplies the determinant coordinate
   det(J_p(1),J_p(t)) = t'(p).

This source COMPOSES those two independently constructed objects to
prove the exact original-geometric normalization
   H_t(p) |det(J_p(1),J_p(t))|
     = exp(-Re regularPart(p))
     = exp(originalGreenCanonicalResidueLog(p)).

In particular the diagonal residue factor is independent of the
original Cartier generator t: no arbitrary scalar diagonal
normalization is added. The genuine first-jet quotient is the
coincident-point length-two quotient m_p^2, whose 1+1 filtration was
constructed earlier.

This supplies a concrete analytic/norm input to the original
two-insertion filtration determinant. It does NOT identify that local
determinant with DRR.Divisor.arithmeticInsertion, prove theta descent,
or assemble arithmetic RR.

No Lean compilation, new branch or workflow was run.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance originalGreenJetResiduePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable
  (FP : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (p : ComplexRationalPoint C σ)
  (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (hzero : (0 : ℂ) ∈ (complexFibrePrincipalChart
    C σ hSmooth p W i a hW r).target)

local instance originalGreenJetResidueAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- For ANY true original regular point-ideal equation, its genuine
first-jet determinant cancels exactly the regularized Green
coefficient's derivative denominator. Nonzero derivative comes from
the original geometric kernel ideal, not from a free Jacobian input. -/
theorem originalGreenCartierFirstJetResidue_exact
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r 0).toRingHom =
        Ideal.span {t}) :
    complexFibreCartierGreenNormCoefficient
      C σ hSmooth FP A hConnected p W i a hW r t 0 *
      ‖complexFibrePrincipalOriginalFirstJetDet
        C σ hSmooth p W i a hW r 0 hzero
        (1 : ComplexFibreOpenSectionRing C σ W) t‖ =
      Real.exp
        (-((complexFibreLogRegularPart
          C σ hSmooth FP A hConnected p).val p).re) := by
  obtain ⟨hdet, hdetNZ⟩ :=
    complexFibrePrincipalOriginalFirstJetDet_cartier_basis
      C σ hSmooth p W i a hW r 0 hzero t hker
  have hnorm :
      ‖deriv (fun z => complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z t) 0‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (by simpa only [] using
      (complexFibrePrincipalChart_deriv_ne_zero_of_point_ideal
        C σ hSmooth p W i a hW r 0 hzero t hker))
  have hcoef := complexFibreCartierGreenNormCoefficient_pole
    C σ hSmooth FP A hConnected p W i a hW r t
  rw [complexFibreCartierGreen_chartPole_eq_zero
      C σ hSmooth p] at hcoef
  rw [hdet, hcoef]
  exact div_mul_cancel₀ _ hnorm

/-- Original-curve specialization: neither a Cartier equation, a chart,
nor a point-fibre basis is supplied. The original smooth geometric
pole datum produces the affine equation, its simple derivative, and
the true first jet; the normalized global Green construction produces H. -/
theorem originalGreenFirstJetResidue_fromCurve :
    let d := complexFibreOriginalPoleDatum C σ hSmooth p
    let W := (complexFibre C σ).basicOpen d.a
    let i := (complexFibre C σ).basicOpen_le d.a
    complexFibreOriginalGreenPointCoefficient
      C σ hSmooth FP A hConnected p 0 *
      ‖complexFibrePrincipalOriginalFirstJetDet
        C σ hSmooth p W i d.a rfl d.r 0 d.zero_mem
        (1 : ComplexFibreOpenSectionRing C σ W) d.equation‖ =
      Real.exp (originalGreenCanonicalResidueLog
        C σ hSmooth FP A hConnected p) := by
  let d := complexFibreOriginalPoleDatum C σ hSmooth p
  let W := (complexFibre C σ).basicOpen d.a
  let i := (complexFibre C σ).basicOpen_le d.a
  have hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i d.a rfl d.r 0).toRingHom =
          Ideal.span {d.equation} :=
    (complexFibrePrincipalCartier_kernel_zero
      C σ hSmooth p W i d.a rfl d.r d.zero_mem).trans d.ideal_eq
  have h := originalGreenCartierFirstJetResidue_exact
    C σ hSmooth FP A hConnected p W i d.a rfl d.r
    d.zero_mem d.equation hker
  simpa only [complexFibreOriginalGreenPointCoefficient,
    complexFibreCartierGreenNormCoefficient,
    originalGreenCanonicalResidueLog] using h

end ArithCoh.Faltings.Calculus
