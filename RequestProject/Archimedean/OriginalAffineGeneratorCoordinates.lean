import RequestProject.Archimedean.OriginalIdealAffineCoordinateValues
import RequestProject.Archimedean.OriginalAffineRingCoordinateValues
import RequestProject.Archimedean.OriginalAffineKaehlerCoordinateValues
import RequestProject.Archimedean.OriginalAffineChartOverBase
import RequestProject.Archimedean.ClosedImmersionIdealQuasicoherent
import RequestProject.Reuse.AnthropicKaehlerPullback

/-! Original kernel elements and their literal structural differentials have
exact canonical affine coordinates. All open transports and ideal
quasicoherence are derived from the original geometric closed immersion. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical AnthropicKaehlerPullback
namespace ArithCoh.Archimedean
universe u
attribute [local instance] originalClosedImmersionIdeal_isQuasicoherent
variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (U : Y.Opens) (hU : IsAffineOpen U)

theorem originalIdealAffineTildeIso_kernel_coordinate
    (a : RingHom.ker (i.app U).hom) :
    (originalIdealAffineTildeIso i U hU).hom.app ⊤
      ((immersionIdealSheaf i).presheaf.map
        (eqToHom (show hU.fromSpec ''ᵁ ⊤ = U by simp)).op
        ((originalIdealSectionsIso i U).inv a)) =
      (tilde.isoTop (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))).hom a := by
  let I := immersionIdealSheaf i
  have he : U = hU.fromSpec ''ᵁ ⊤ := by simp
  have hc (s : Γ(I, U)) : I.presheaf.map (eqToHom he).op
      (I.presheaf.map (eqToHom he.symm).op s) = s :=
    ConcreteCategory.congr_hom (I.presheaf.mapIso (eqToIso he).op).inv_hom_id s
  rw [originalIdealAffineTildeIso_section_value, hc]
  exact congrArg
    (fun x => (tilde.isoTop
      (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))).hom x)
    (ConcreteCategory.congr_hom (originalIdealSectionsIso i U).inv_hom_id a)

variable {k : Type u} [CommRing k] (gY : Y ⟶ Spec (CommRingCat.of k))

theorem originalAffineKaehlerTildeIso_original_differential_coordinate
    (a : Γ(Y, U)) :
    letI := gY.sectionsAlgebra U
    (affineOpenKaehlerTildeIso gY hU.fromSpec
      (originalAffineChart_over gY U hU)).inv.app ⊤
      (gY.kaehler.presheaf.map
        (eqToHom (show hU.fromSpec ''ᵁ ⊤ = U by simp)).op
        (gY.kaehlerToSections U (KaehlerDifferential.D k Γ(Y, U) a))) =
      (tilde.isoTop (ModuleCat.of Γ(Y, U) (KaehlerDifferential k Γ(Y, U)))).hom
        (KaehlerDifferential.D k Γ(Y, U) a) := by
  letI := gY.sectionsAlgebra U
  let V := hU.fromSpec ''ᵁ ⊤
  letI := gY.sectionsAlgebra V
  have he : U = V := by simp [V]
  let r := Y.presheaf.map (eqToHom he.symm).op a
  have hd : gY.kaehler.presheaf.map (eqToHom he.symm).op
      (gY.kaehlerToSections U (OmegaPull.dK gY U a)) =
      gY.kaehlerToSections V (OmegaPull.dK gY V r) :=
    (OmegaPull.map_unit1 gY (eqToHom he.symm).op (OmegaPull.dK gY U a)).trans
      (congrArg (gY.kaehlerToSections V)
        (OmegaPull.kp_map_dK gY (eqToHom he.symm).op a))
  change gY.kaehler.presheaf.map (eqToHom he.symm).op
      (gY.kaehlerToSections U (KaehlerDifferential.D k Γ(Y, U) a)) =
      gY.kaehlerToSections V (KaehlerDifferential.D k Γ(Y, V) r) at hd
  have hv : affineOpenSectionsAlgEquiv gY hU.fromSpec
      (originalAffineChart_over gY U hU) r = a := by
    change affineOpenSectionsRingEquiv hU.fromSpec r = a
    rw [originalAffineSectionsRingEquiv_value]
    exact ConcreteCategory.congr_hom (Y.presheaf.mapIso (eqToIso he).op).inv_hom_id a
  rw [hd, affineOpenKaehlerTildeIso_inv_D, hv]

end ArithCoh.Archimedean
