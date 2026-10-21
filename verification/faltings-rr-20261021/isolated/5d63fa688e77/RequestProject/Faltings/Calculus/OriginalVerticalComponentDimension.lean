module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentGeometry
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.KrullDimension


/-! Actual dimension and Noetherianity of the original component. The original
fibre dimension and already constructed proper residue-field morphism supply
both conclusions; neither is a new hypothesis on the component. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField TopologicalSpace
open ArithCoh.Curves
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- The literal component is a closed subscheme of the original one-dimensional fibre. -/
theorem originalVerticalComponent_topologicalKrullDim_le_one
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    topologicalKrullDim (originalVerticalComponentScheme C x v hx) ≤ 1 := by
  let i := originalVerticalComponentToFibre C x v hx
  letI : IsClosedImmersion i := by
    dsimp [i, originalVerticalComponentToFibre]
    infer_instance
  exact (_root_.IsInducing.topologicalKrullDim_le i.isClosedEmbedding.isInducing).trans
    (C.relDimOne (originalFiniteBasePrime v)).le

/-- Properness over the true residue field gives actual local Noetherianity. -/
theorem originalVerticalComponent_isLocallyNoetherian
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    IsLocallyNoetherian (originalVerticalComponentScheme C x v hx) := by
  letI := originalVerticalComponentToResidueField_isProper C x v hx
  exact LocallyOfFiniteType.isLocallyNoetherian
    (originalVerticalComponentToResidueField C x v hx)

end ArithCoh.Faltings.Calculus
