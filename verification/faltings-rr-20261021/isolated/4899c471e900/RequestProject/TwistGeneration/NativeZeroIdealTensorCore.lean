module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.TwistGeneration.InverseLineNativeIdealIsoCore
public import RequestProject.RelativeCanonical.TensorLocalFramesCore
public import RequestProject.RelativeCanonical.ChartTensorCore


/-! Tensor cancellation for the actual native zero ideal, normalized by the
original section. The tensor of the literal ideal inclusion agrees with the
unit-to-line section map after the constructed cancellation isomorphism. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}} (L : X.Modules)

variable (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘)

/-- Cancellation uses the actual frame representation and the existing chart
multiplication isomorphism with the inverse cocycle. -/
def lineInverseTensorIso :
    sheafTensor L (chartModule 𝔘.U (cocycleInv (lineFrameCocycle 𝔘.U A))) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  sheafTensorIso (lineFrameIso 𝔘.U A 𝔘.covers).symm (Iso.refl _) ≪≫
    chartTensorIso (g'' := lineFrameCocycle 𝔘.U (fun j => unitFrame (𝔘.U j)))
      (fun j k => by rw [unitFrameCocycle_transition, cocycle_mul_inv_transition]) 𝔘.covers ≪≫
    lineFrameIso 𝔘.U (fun j => unitFrame (𝔘.U j)) 𝔘.covers

variable [X.IsSeparated] [IsIntegral X] (s : Γ(L, ⊤))
  (hL : LocallyRankOne L) (hs : s ≠ 0)

include hL hs in
/-- The native ideal is genuinely locally rank one through the proved normalized isomorphism. -/
theorem nativeZeroIdeal_locallyRankOne :
    LocallyRankOne (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) :=
  locallyRankOne_of_iso (inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).symm
    (chartModule_locallyRankOne _ 𝔘.covers)

/-- Actual tensor cancellation with the literal zero-immersion ideal sheaf. -/
def lineNativeZeroIdealTensorIso :
    sheafTensor L (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  sheafTensorIso (Iso.refl L) (inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).symm ≪≫
    lineInverseTensorIso L 𝔘 A

end ArithCoh.TwistGeneration
