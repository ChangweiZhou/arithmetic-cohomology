module

public import RequestProject.SerreLambda.ExtGlobalConormalChartUnitCore
public import RequestProject.SerreLambda.ExtGlobalConormalClassTransport

/-! The explicit original global-chart generator identity, checked against
the imported closed proof-producing application. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [hi : IsClosedImmersion i]
  [hI : (immersionIdealSheaf i).IsQuasicoherent]

/-- The original global chart takes the original global class section of x
to the actual source-ring pullback unit of the literal class of x in I/I². -/
theorem conormalAffineSpecIso_generator (U : Y.Opens) (hU : IsAffineOpen U)
    (x : RingHom.ker (i.app U).hom) :
    (conormalAffineSpecIso i U hU).hom.app ⊤
      ((affineSpecSectionsIso (immersionConormalSheaf i) (i ⁻¹ᵁ U)
        (hU.preimage i)).inv (immersionConormalClassSection i U x)) =
    (((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).unit.app
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent))).app ⊤)
      ((tilde.isoTop (R := CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom))
        (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent)).hom
        ((RingHom.ker (i.app U).hom).toCotangent x)) := by
  exact affineChartGenerator_transport (X := X) (Y := Y)
    i U (hU.preimage i) (immersionConormalSheaf i)
    ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent)))
    (conormalAffineSpecIso i U hU)
    (immersionConormalClassSection i U x)
    ((((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).unit.app
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent))).app ⊤)
      ((tilde.isoTop (R := CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom))
        (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent)).hom
        ((RingHom.ker (i.app U).hom).toCotangent x)))
    (@conormalAffineSpecIso_generator_proof X Y i hi hI U hU x)
    (immersionConormalClassSection_eq_unit i U x)

end ArithCoh.SerreLambda
