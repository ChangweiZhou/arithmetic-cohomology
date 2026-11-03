import RequestProject.Archimedean.OriginalClosedConormalAffineCotangent
import RequestProject.Archimedean.OriginalClosedAffineCotangentSpace
import RequestProject.Archimedean.OriginalConormalDifferential

/-! The original global conormal differential, expressed as an actual module
map on its original affine chart. Both carriers and the map are constructed
from the geometric closed immersion. Identification with the algebraic
cotangent-complex formula is the subsequent normalization step. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
variable {k : Type} [CommRing k] {X Y : Scheme}
  (gY : Y ⟶ Spec (CommRingCat.of k))
  (gX : X ⟶ Spec (CommRingCat.of k)) (i : X ⟶ Y)
  (hi : i ≫ gY = gX) [IsClosedImmersion i]

def originalAffineConormalDifferentialModule (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    ModuleCat.of Γ(X, i ⁻¹ᵁ U)
        (originalClosedImmersionAffineExtension gY gX i hi U hU).Cotangent ⟶
      ModuleCat.of Γ(X, i ⁻¹ᵁ U)
        (originalClosedImmersionAffineExtension gY gX i hi U hU).CotangentSpace := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  exact (tilde.functor Γ(X, i ⁻¹ᵁ U)).preimage
    ((originalClosedConormalAffineCotangentIso gY gX i hi U hU).inv ≫
      (Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
        (originalConormalDifferential gY i) ≫
      (originalClosedAffineCotangentSpaceIso gY gX i hi U hU).hom)

theorem originalAffineConormalDifferentialModule_map (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    (tilde.functor Γ(X, i ⁻¹ᵁ U)).map
        (originalAffineConormalDifferentialModule gY gX i hi U hU) =
      (originalClosedConormalAffineCotangentIso gY gX i hi U hU).inv ≫
        (Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
          (originalConormalDifferential gY i) ≫
        (originalClosedAffineCotangentSpaceIso gY gX i hi U hU).hom := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  exact (tilde.functor Γ(X, i ⁻¹ᵁ U)).map_preimage _

end ArithCoh.Archimedean
