import RequestProject.Archimedean.OriginalAffineChartCoordinateUnit
import RequestProject.Archimedean.OriginalClosedConormalAffineCotangent
import RequestProject.Archimedean.OriginalClosedAffineCotangentSpace

/-! The original conormal and ambient differential carriers use exactly the
canonical affine pullback comparison whose unit formula is normalized. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

variable {X Y : Scheme} (i : X ⟶ Y) [IsClosedImmersion i]
  (U : Y.Opens) (hU : IsAffineOpen U)

theorem originalClosedConormalAffineTensorIso_eq_chart :
    originalClosedConormalAffineTensorIso i U hU =
      (by
        haveI := originalClosedImmersionIdeal_isQuasicoherent i
        exact originalAffineChartPullbackIso i U hU (immersionIdealSheaf i)
          (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))
          (originalIdealAffineTildeIso i U hU)) := by
  rfl

variable {k : Type} [CommRing k]
  (gY : Y ⟶ Spec (CommRingCat.of k))
  (gX : X ⟶ Spec (CommRingCat.of k)) (hi : i ≫ gY = gX)

theorem originalClosedAffineCotangentSpaceIso_eq_chart :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    let P := originalClosedImmersionAffineExtension gY gX i hi U hU
    originalClosedAffineCotangentSpaceIso gY gX i hi U hU =
      originalAffineChartPullbackIso i U hU gY.kaehler
        (ModuleCat.of Γ(Y, U) (KaehlerDifferential k Γ(Y, U)))
        (affineOpenKaehlerTildeIso gY hU.fromSpec
          (originalAffineChart_over gY U hU)).symm ≪≫
      (tilde.functor Γ(X, i ⁻¹ᵁ U)).mapIso
        (algebraExtendScalarsTensorIso (R := P.Ring) (A := Γ(X, i ⁻¹ᵁ U))
          (ModuleCat.of P.Ring (KaehlerDifferential k P.Ring))) := by
  dsimp only [originalClosedAffineCotangentSpaceIso,
    originalAffineChartPullbackIso, originalLocalPullbackSquareIso]
  simp only [Iso.trans_assoc]

end ArithCoh.Archimedean
