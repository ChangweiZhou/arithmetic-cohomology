module

public import RequestProject.Archimedean.ComplexFibreIntegratedRealSingleTrace
public import RequestProject.Archimedean.ComplexFibreScalarCircleMass
public import RequestProject.Archimedean.ComplexFibreSmoothRealCircleTraceCore

set_option autoImplicit false

/-!
# Original geometric circle trace is independent of the compact chart cutoff

The Cartesian real disk field is constructed with a cutoff whose outer
radius is only an auxiliary device for making a global smooth plane
extension. Its literal values on ANY smaller circle are the original
smooth scalar values. Hence the genuine probability-Haar boundary trace
does not depend on which enclosing disk cutoff was selected.

This consistency is needed to identify the now-constructed completed
individual traces T_a,T_b with the completed difference D_{a,b}.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothCircleCutoffIndepTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- An actual smooth scalar evaluated at the inner geometric circle
is independent of whether its Cartesian extension was built with the
inner closed disk or any larger closed disk. The result is an equality
IN THE GENUINE CIRCLE L² SPACE, not just equality of symbolic traces. -/
theorem complexFibreSmoothScalarRealCircleTraceAt_cutoff_eq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j a hAj f =
      complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj a
        (complexFibreSmoothScalarRealPart C σ hSmooth f) := by
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  have hr : ∀ p, (r.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth f
  change roundDiskTrace
      (complexFibreScalarRealDiskField C σ hSmooth r j a hAj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth r j a hAj) a =
    roundDiskTrace
      (complexFibreScalarRealDiskField C σ hSmooth r j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth r j b hBj) a
  apply roundDiskTrace_congr_circle_values
  intro θ
  have h₁ := complexFibreScalarRealDiskField_circle_value
    C σ hSmooth r hr j a a le_rfl hAj θ
  have h₂ := complexFibreScalarRealDiskField_circle_value
    C σ hSmooth r hr j b a hab hBj θ
  exact h₁.trans h₂.symm

end ArithCoh.Archimedean
end
