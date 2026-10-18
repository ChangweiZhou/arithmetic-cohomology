import RequestProject.Archimedean.OriginalAffineChartUnitSection
import RequestProject.Archimedean.AffineTildePullbackSectionUnit
import RequestProject.Archimedean.AlgebraExtendScalarsUnit
import RequestProject.Archimedean.OriginalAffineGeneratorCoordinates
import RequestProject.Archimedean.OriginalAffineCoordinateCarrierComparison

/-! The original affine conormal and ambient cotangent carriers send the
canonical original pullback sections to the literal algebraic generators. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct ChangeOfRings
open ArithCoh.RelativeCanonical AnthropicKaehlerPullback
namespace ArithCoh.Archimedean
attribute [local instance] originalClosedImmersionIdeal_isQuasicoherent
variable {k : Type} [CommRing k] {X Y : Scheme}
  (gY : Y ⟶ Spec (CommRingCat.of k))
  (gX : X ⟶ Spec (CommRingCat.of k)) (i : X ⟶ Y)
  (hi : i ≫ gY = gX) [IsClosedImmersion i]
  (U : Y.Opens) (hU : IsAffineOpen U)

theorem originalClosedConormalAffineCotangentIso_unit_section
    (a : RingHom.ker (i.app U).hom) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    let P := originalClosedImmersionAffineExtension gY gX i hi U hU
    (originalClosedConormalAffineCotangentIso gY gX i hi U hU).hom.app ⊤
      (originalAffinePullbackUnitSection i U hU (immersionIdealSheaf i)
        ((originalIdealSectionsIso i U).inv a)) =
      (tilde.isoTop (ModuleCat.of Γ(X, i ⁻¹ᵁ U) P.Cotangent)).hom
        (Algebra.Extension.Cotangent.mk a) := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  let P := originalClosedImmersionAffineExtension gY gX i hi U hU
  let N := ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)
  have hc := originalAffineChartPullbackIso_unit_section i U hU
    (immersionIdealSheaf i) N (originalIdealAffineTildeIso i U hU)
    ((originalIdealSectionsIso i U).inv a)
  have hmap : (homOfLE (show hU.fromSpec ''ᵁ ⊤ ≤ U by simp)) =
      eqToHom (show hU.fromSpec ''ᵁ ⊤ = U by simp) := Subsingleton.elim _ _
  rw [hmap, originalIdealAffineTildeIso_kernel_coordinate,
    affineTildePullbackIso_unit_section] at hc
  have hn := (ConcreteCategory.congr_hom
    (tilde.toTildeΓNatIso.hom.naturality (extensionScalarsCotangentIso P).hom)
      ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[Γ(Y, U),(i.app U).hom] a)).symm
  have ht : (extensionScalarsCotangentIso P).hom
      ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[Γ(Y, U),(i.app U).hom] a) =
      Algebra.Extension.Cotangent.mk a := by
    change P.cotangentEquiv ((algebraExtendScalarsTensorIso
      (A := Γ(X, i ⁻¹ᵁ U)) (ModuleCat.of P.Ring P.ker)).hom
      ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring,algebraMap P.Ring Γ(X, i ⁻¹ᵁ U)] a)) = _
    rw [algebraExtendScalarsTensorIso_unit, P.contangentEquiv_tmul, one_smul]
  dsimp only [originalClosedConormalAffineCotangentIso, Iso.trans_hom,
    Iso.app_hom, Functor.mapIso_hom, Scheme.Modules.Hom.comp_app]
  rw [originalClosedConormalAffineTensorIso_eq_chart]
  simp only [ConcreteCategory.comp_apply]
  dsimp only [N] at hc
  exact (congrArg (fun x => ((tilde.functor Γ(X, i ⁻¹ᵁ U)).map
    (extensionScalarsCotangentIso P).hom).app ⊤ x) hc).trans
      (hn.trans (congrArg (tilde.isoTop
        (ModuleCat.of Γ(X, i ⁻¹ᵁ U) P.Cotangent)).hom ht))


end ArithCoh.Archimedean
