import RequestProject.Archimedean.OriginalClosedImmersionAffineExtension
import RequestProject.Archimedean.ClosedImmersionIdealQuasicoherent
import RequestProject.Archimedean.ExtensionAffineConormal

/-! The actual pulled-back ideal on an original closed-immersion affine chart
is the cotangent module of the original structural ring surjection. The ideal
and the quotient algebra are determined by the geometric map itself. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
variable {k : Type} [CommRing k] {X Y : Scheme}
  (gY : Y ⟶ Spec (CommRingCat.of k))
  (gX : X ⟶ Spec (CommRingCat.of k)) (i : X ⟶ Y)
  (hi : i ≫ gY = gX) [IsClosedImmersion i]

def originalClosedConormalAffineCotangentIso (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    (immersionConormalSheaf i).restrict (hU.preimage i).fromSpec ≅
      tilde (ModuleCat.of Γ(X, i ⁻¹ᵁ U)
        (originalClosedImmersionAffineExtension gY gX i hi U hU).Cotangent) := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  let P := originalClosedImmersionAffineExtension gY gX i hi U hU
  exact originalClosedConormalAffineTensorIso i U hU ≪≫
    (tilde.functor Γ(X, i ⁻¹ᵁ U)).mapIso (extensionScalarsCotangentIso P)

end ArithCoh.Archimedean
