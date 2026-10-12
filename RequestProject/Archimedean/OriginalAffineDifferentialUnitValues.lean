import RequestProject.Archimedean.OriginalAffineChartUnitSection
import RequestProject.Archimedean.AffineTildePullbackSectionUnit
import RequestProject.Archimedean.AlgebraExtendScalarsSectionUnit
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

theorem originalClosedAffineCotangentSpaceIso_differential_unit_section
    (a : Γ(Y, U)) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    let P := originalClosedImmersionAffineExtension gY gX i hi U hU
    (originalClosedAffineCotangentSpaceIso gY gX i hi U hU).hom.app ⊤
      (originalAffinePullbackUnitSection i U hU gY.kaehler
        (gY.kaehlerToSections U (KaehlerDifferential.D k Γ(Y, U) a))) =
      (tilde.isoTop (R := Γ(X, i ⁻¹ᵁ U)) (ModuleCat.of Γ(X, i ⁻¹ᵁ U) P.CotangentSpace)).hom
        ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring a) := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  let P := originalClosedImmersionAffineExtension gY gX i hi U hU
  let N := ModuleCat.of Γ(Y, U) (KaehlerDifferential k Γ(Y, U))
  have hc := originalAffineChartPullbackIso_unit_section i U hU gY.kaehler N
    (affineOpenKaehlerTildeIso gY hU.fromSpec (originalAffineChart_over gY U hU)).symm
    (gY.kaehlerToSections U (KaehlerDifferential.D k Γ(Y, U) a))
  have hmap : (homOfLE (show hU.fromSpec ''ᵁ ⊤ ≤ U by simp)) =
      eqToHom (show hU.fromSpec ''ᵁ ⊤ = U by simp) := Subsingleton.elim _ _
  have hcoord := originalAffineKaehlerTildeIso_original_differential_coordinate
    (U := U) (hU := hU) (gY := gY) a
  rw [hmap, Iso.symm_hom, hcoord,
    affineTildePullbackIso_unit_section] at hc
  let e := algebraExtendScalarsTensorIso (R := P.Ring) (A := Γ(X, i ⁻¹ᵁ U))
    (ModuleCat.of P.Ring (KaehlerDifferential k P.Ring))
  have ht : e.hom
      ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring,algebraMap P.Ring Γ(X, i ⁻¹ᵁ U)]
        KaehlerDifferential.D k P.Ring a) =
      ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring a) :=
    algebraExtendScalarsTensorIso_unit (R := P.Ring) (A := Γ(X, i ⁻¹ᵁ U))
      (ModuleCat.of P.Ring (KaehlerDifferential k P.Ring))
      (KaehlerDifferential.D k P.Ring a)
  rw [originalClosedAffineCotangentSpaceIso_eq_chart]
  dsimp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app]
  simp only [ConcreteCategory.comp_apply]
  dsimp only [N] at hc
  rw [hc]
  rw (config := { transparency := .default })
    [affineTilde_map_unit_section (B := Γ(X, i ⁻¹ᵁ U)) e.hom]
  exact congrArg (tilde.isoTop (R := Γ(X, i ⁻¹ᵁ U))
    (ModuleCat.of Γ(X, i ⁻¹ᵁ U) P.CotangentSpace)).hom ht

end ArithCoh.Archimedean
