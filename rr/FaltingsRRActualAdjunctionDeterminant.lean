import RequestProject.DRR.Divisor.CurveInsertionMaps
import RequestProject.DRR.HorizontalIteration.TensorCancellation
import RequestProject.SerreLambda.ArithmeticSerreCanonical
import FaltingsRRCanonicalDualInsertionRow

/-! SOURCE ONLY, NOT COMPILED. The integral determinant composite needed by
horizontal adjunction. All four arrows are existing original-map producers.
This does NOT assert an archimedean metric identity or a finite-support
perfect-pairing theorem. In particular no trace scalar is chosen here.

The stabilized form is sufficient for degrees: after computing its complex
scalar, the degree of lambda(I) cancels on both sides. It avoids choosing a
basis of the generally nonfree rank-one integral lattice lambda(I). -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open scoped TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))

abbrev originalAdjunctionUnitSheaf := SheafOfModules.unit C.X.ringCatSheaf
abbrev originalAdjunctionIdealSheaf := immersionIdealSheaf E.ι
abbrev originalAdjunctionDualUnitSheaf :=
  arithmeticSerreTarget C (originalAdjunctionUnitSheaf C) hO
abbrev originalAdjunctionDualIdealSheaf :=
  arithmeticSerreTarget C (originalAdjunctionIdealSheaf C E) E.cartier

abbrev originalAdjunctionScalarQuotientDet :=
  (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (originalAdjunctionUnitSheaf C) (hN := hO)).lattice
abbrev originalAdjunctionDualQuotientDet :=
  (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (originalAdjunctionDualIdealSheaf C E)
    (hN := arithmeticSerreTarget_locallyRankOne C _ E.cartier)).lattice
abbrev originalAdjunctionIdealLambda :=
  arithmeticLambdaLine C (originalAdjunctionIdealSheaf C E) E.cartier
abbrev originalAdjunctionUnitLambda :=
  arithmeticLambdaLine C (originalAdjunctionUnitSheaf C) hO
abbrev originalAdjunctionDualUnitLambda :=
  arithmeticLambdaLine C (originalAdjunctionDualUnitSheaf C hO)
    (arithmeticSerreTarget_locallyRankOne C _ hO)
abbrev originalAdjunctionDualIdealLambda :=
  arithmeticLambdaLine C (originalAdjunctionDualIdealSheaf C E)
    (arithmeticSerreTarget_locallyRankOne C _ E.cartier)

/-- The tensor-unit normalization of the ACTUAL scalar insertion kernel.
Its inverse sends an ideal element to its tensor with the literal unit. -/
def originalAdjunctionScalarKernelIso :
    twistDown E.ι (originalAdjunctionUnitSheaf C) ≅
      originalAdjunctionIdealSheaf C E :=
  (twistDownIdealTensorIso E.ι (originalAdjunctionUnitSheaf C) hO).symm ≪≫
    sheafTensorRightUnitIso (originalAdjunctionIdealSheaf C E)

/-- The dual kernel isomorphism is the proven original Serre kernel factor,
not a line isomorphism selected to make determinants agree. -/
def originalAdjunctionDualKernelIso :
    originalAdjunctionDualUnitSheaf C hO ≅
      twistDown E.ι (originalAdjunctionDualIdealSheaf C E) := by
  letI := arithmeticSerreTargetIdealKernelMap_isIso C E.ι E.cartier
  exact asIso (arithmeticSerreTargetIdealKernelMap C E.ι E.cartier)

/-- Original scalar insertion on lambda(I), with only its genuine
kernel-coordinate transport. Full integral H1 and torsion are retained. -/
def originalAdjunctionScalarInsertion :
    (originalAdjunctionIdealLambda C E ⊗[𝓞 K]
      originalAdjunctionScalarQuotientDet C E hO) ≃ₗ[𝓞 K]
        originalAdjunctionUnitLambda C hO :=
  (TensorProduct.congr
    (arithmeticLambdaIsoMap C E.cartier
      (locallyRankOne_twistDown E.ι (originalAdjunctionUnitSheaf C) E.cartier hO)
      (originalAdjunctionScalarKernelIso C E hO).symm)
    (LinearEquiv.refl (𝓞 K) _)).trans
  (arithmeticInsertion C E (originalAdjunctionUnitSheaf C) hO)

/-- Original dual insertion omega -> omega(E) -> W, with only the
proven original kernel factor transported on determinant lines. -/
def originalAdjunctionDualInsertion :
    (originalAdjunctionDualUnitLambda C hO ⊗[𝓞 K]
      originalAdjunctionDualQuotientDet C E) ≃ₗ[𝓞 K]
        originalAdjunctionDualIdealLambda C E :=
  (TensorProduct.congr
    (arithmeticLambdaIsoMap C
      (arithmeticSerreTarget_locallyRankOne C _ hO)
      (locallyRankOne_twistDown E.ι (originalAdjunctionDualIdealSheaf C E)
        E.cartier (arithmeticSerreTarget_locallyRankOne C _ E.cartier))
      (originalAdjunctionDualKernelIso C E hO))
    (LinearEquiv.refl (𝓞 K) _)).trans
  (arithmeticInsertion C E (originalAdjunctionDualIdealSheaf C E)
    (arithmeticSerreTarget_locallyRankOne C _ E.cartier))

/-- The concrete INTEGRAL horizontal adjunction composite. This is the
underlying original insertion/Serre map, before any Picard-class equality,
metric calculation, or attempted stronger W -> B-dual equivalence.

(lambda(I) tensor det(B)) tensor det(W)
 -> lambda(O) tensor det(W)
 -> lambda(SO) tensor det(W)
 -> lambda(SI)
 -> lambda(I). -/
def originalAdjunctionIntegralStabilized :
    ((originalAdjunctionIdealLambda C E ⊗[𝓞 K]
      originalAdjunctionScalarQuotientDet C E hO) ⊗[𝓞 K]
        originalAdjunctionDualQuotientDet C E) ≃ₗ[𝓞 K]
          originalAdjunctionIdealLambda C E :=
  (TensorProduct.congr (originalAdjunctionScalarInsertion C E hO)
      (LinearEquiv.refl (𝓞 K) _)).trans
  ((TensorProduct.congr (SERRE_lambda C (originalAdjunctionUnitSheaf C) hO)
      (LinearEquiv.refl (𝓞 K) _)).trans
  ((originalAdjunctionDualInsertion C E hO).trans
    (SERRE_lambda C (originalAdjunctionIdealSheaf C E) E.cartier).symm))

/-- The scalar readback keeps the literal four original arrows visible.
There is no free comparison map or scalar in this equation. -/
theorem originalAdjunctionIntegralStabilized_tmul
    (x : originalAdjunctionIdealLambda C E)
    (b : ↥((originalAdjunctionScalarQuotientDet C E hO : (Submodule (𝓞 K) K)ˣ) :
      Submodule (𝓞 K) K))
    (w : ↥((originalAdjunctionDualQuotientDet C E : (Submodule (𝓞 K) K)ˣ) :
      Submodule (𝓞 K) K)) :
    originalAdjunctionIntegralStabilized C E hO
      ((x ⊗ₜ[𝓞 K] b) ⊗ₜ[𝓞 K] w) =
    (SERRE_lambda C (originalAdjunctionIdealSheaf C E) E.cartier).symm
      (originalAdjunctionDualInsertion C E hO
        (SERRE_lambda C (originalAdjunctionUnitSheaf C) hO
          (originalAdjunctionScalarInsertion C E hO (x ⊗ₜ[𝓞 K] b))
          ⊗ₜ[𝓞 K] w)) := by
  simp only [originalAdjunctionIntegralStabilized, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]

end ArithCoh.Faltings.RiemannRochConstruction
