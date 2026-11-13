module

public import RequestProject.Archimedean.ComplexFibreChosenChart
public import RequestProject.Archimedean.AffinePointTensorTopology
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Analysis.Analytic.Constructions

/-!
# The actual coordinate difference in the affine diagonal ideal

On the fixed constructed affine chart, tensor sections are evaluated using
both original scheme points. Their evaluations are jointly analytic. The
literal section s ⊗ 1 − 1 ⊗ s belongs to the multiplication kernel and has
coordinate evaluation z − a. These are the inputs for normalizing an actual
diagonal Cartier generator on one common product neighborhood.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set
open ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p

abbrev SectionRing := Γ(complexFibre C σ, (d).affineOpen)

local instance sectionAlgebra : Algebra ℂ (SectionRing C σ hSmooth p) :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen

/-- Evaluation through the original section pullback of the actual chart point. -/
def evaluation (z : ℂ) : SectionRing C σ hSmooth p →ₐ[ℂ] ℂ :=
  (AffineSchemePoint.toAffineComplexPoint (complexFibreMap C σ)
    (d).isAffineOpen ((d).chart.symm z)).toAlgHom

theorem evaluation_apply (z : ℂ) (s : SectionRing C σ hSmooth p) :
    evaluation C σ hSmooth p z s =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) ((d).chart.symm z) s :=
  AffineSchemePoint.toAffineComplexPoint_apply (complexFibreMap C σ) (d).isAffineOpen
    ((d).chart.symm z) s

/-- The product evaluation uses the single geometric scalar origin on both factors. -/
def evaluationTensor (w : ℂ × ℂ) :
    (SectionRing C σ hSmooth p ⊗[ℂ] SectionRing C σ hSmooth p) →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (evaluation C σ hSmooth p w.1)
    (evaluation C σ hSmooth p w.2) (fun _ _ => Commute.all _ _)

theorem evaluationTensor_tmul (w : ℂ × ℂ)
    (s t : SectionRing C σ hSmooth p) :
    evaluationTensor C σ hSmooth p w (s ⊗ₜ[ℂ] t) =
      evaluation C σ hSmooth p w.1 s * evaluation C σ hSmooth p w.2 t := rfl

/-- Agreement with the already constructed genuine pair of algebra points. -/
theorem evaluationTensor_eq_tensorPair (w : ℂ × ℂ) :
    evaluationTensor C σ hSmooth p w =
      (AffineComplexPoint.tensorPair
        (AffineSchemePoint.toAffineComplexPoint (complexFibreMap C σ)
          (d).isAffineOpen ((d).chart.symm w.1),
         AffineSchemePoint.toAffineComplexPoint (complexFibreMap C σ)
          (d).isAffineOpen ((d).chart.symm w.2))).toAlgHom := by
  apply AlgHom.toLinearMap_injective
  apply TensorProduct.ext'
  intro s t
  rfl

/-- All affine product sections are jointly analytic in the actual chart coordinates. -/
theorem evaluationTensor_analyticOnNhd
    (t : SectionRing C σ hSmooth p ⊗[ℂ] SectionRing C σ hSmooth p) :
    AnalyticOnNhd ℂ (fun w : ℂ × ℂ => evaluationTensor C σ hSmooth p w t)
      ((d).chart.target ×ˢ (d).chart.target) := by
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ × ℂ => (0 : ℂ)) _)
  | tmul s t =>
      intro w hw
      simp only [evaluationTensor_tmul, evaluation_apply]
      exact (((d).analytic_inverse_evaluation s w.1 hw.1).comp analyticAt_fst).mul
        (((d).analytic_inverse_evaluation t w.2 hw.2).comp analyticAt_snd)
  | add s t hs ht =>
      simpa only [map_add] using hs.add ht

/-- The literal coordinate difference section in the affine product ring. -/
def diagonalEquation : SectionRing C σ hSmooth p ⊗[ℂ] SectionRing C σ hSmooth p :=
  (d).coordinate ⊗ₜ[ℂ] (1 : SectionRing C σ hSmooth p) -
    (1 : SectionRing C σ hSmooth p) ⊗ₜ[ℂ] (d).coordinate

/-- Membership in the original algebraic diagonal multiplication kernel. -/
theorem diagonalEquation_mem_kernel :
    diagonalEquation C σ hSmooth p ∈
      RingHom.ker (Algebra.TensorProduct.lmul' ℂ
        (S := SectionRing C σ hSmooth p)).toRingHom := by
  simp [RingHom.mem_ker, diagonalEquation, Algebra.TensorProduct.lmul'_apply_tmul]

/-- Actual evaluation of the original diagonal section is the coordinate difference. -/
theorem evaluationTensor_diagonalEquation {z a : ℂ}
    (hz : z ∈ (d).chart.target) (ha : a ∈ (d).chart.target) :
    evaluationTensor C σ hSmooth p (z, a) (diagonalEquation C σ hSmooth p) = z - a := by
  have hz' := (d).regularCoordinate ((d).chart.symm z)
  have ha' := (d).regularCoordinate ((d).chart.symm a)
  rw [(d).chart.right_inv hz] at hz'
  rw [(d).chart.right_inv ha] at ha'
  simp only [diagonalEquation, map_sub, evaluationTensor_tmul, map_one,
    mul_one, one_mul, evaluation_apply]
  rw [sub_eq_iff_eq_add.mp hz'.symm, sub_eq_iff_eq_add.mp ha'.symm]
  ring

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
