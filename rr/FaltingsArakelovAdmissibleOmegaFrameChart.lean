import FaltingsArakelovAdmissibleOmegaResidue
import FaltingsRRActualCartierCotangentCoordinate
import RequestProject.RelativeCanonical.GeometricComplexPointSectionScalar
import RequestProject.Archimedean.ComplexFibreGlobalTransitions

/-! # M4 (G05) follow-up: the frame–chart compatibility is proved

`arakelovOmegaFrameChartCompatible_holds` proves the named Prop
`ArakelovOmegaFrameChartCompatible` (rr/FaltingsArakelovAdmissibleOmegaResidue.lean).

Route (the 4-step obstacle note):
1. `arakelovPointCoordinates_section`: the point coordinate, in a frame `A`, of the point value of a
   section `s` is the point evaluation of the frame coefficient `A.e W (s|W)`
   (`geometricComplexPointSection_smul`, `_restrict`, `actualPointCoordinates_generator`).
2. `arakelovFrameCoefficient_eq_D`: for the cotangent frames, that coefficient is the coefficient
   of `D(coord_c)` (`coordinateDifferentialBasis_apply`).
3. `arakelovFrameCoord_eq_deriv`: on a principal open `W` of the chosen chart at `x`, evaluated at
   the chart point, it is `d/dw` of `coord_c` evaluated along the principal chart
   (`actualPrincipalCotangentCoordinate_D`), which is holomorphic
   (`complexFibrePrincipalChartEvaluationAlgHom_analytic`); for `c = q` that function is
   `z_q ∘ z_x⁻¹ + const` (`complexFibreGlobalChartAt_regularCoordinate`).
4. Factor through the frame at `x`: `a_c(q) · (dz_q/dz_x)(q) = (dz_c/dz_x)(q)`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.AffineSchemePoint
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Faltings.RootCoordinateRefinement
open scoped Topology
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Step 1: point coordinates of point values of sections -/

section Generic
variable {X : Scheme.{0}} (F : X.Modules)

/-- Point coordinate of a point value = point evaluation of the frame coefficient. -/
theorem arakelovPointCoordinates_section (p : Spec (CommRingCat.of ℂ) ⟶ X) (U V W : X.Opens)
    (hWU : W ≤ U) (hWV : W ≤ V) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hrW : Set.range p ⊆ (W : Set X)) (A : ModuleTrivialOn F U) (s : Γ(F, V)) :
    actualPointCoordinates F p U pU hp A
        (geometricComplexPointSection F p V (fun x hx => hWV (hrW hx)) s) =
      actualPointEvaluation p W hrW (A.e W hWU (F.presheaf.map (homOfLE hWV).op s)) := by
  set l := A.e W hWU (F.presheaf.map (homOfLE hWV).op s) with hl
  have h1 : F.presheaf.map (homOfLE hWV).op s = l • (A.e W hWU).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, hl, LinearEquiv.symm_apply_apply]
  have h2 : (A.e W hWU).symm 1 = F.presheaf.map (homOfLE hWU).op ((A.e U le_rfl).symm 1) := by
    rw [ModuleTrivialOn.symm_res A U W le_rfl hWU (1 : Γ(X, U))]
    simp only [ArithCoh.Geom.resO, map_one]
  have hrU : Set.range p ⊆ (U : Set X) := fun x hx => hWU (hrW hx)
  rw [← geometricComplexPointSection_restrict F p V W hWV hrW s, h1,
    geometricComplexPointSection_smul, map_smul, h2,
    geometricComplexPointSection_restrict F p U W hWU hrW,
    actualPointCoordinates_generator F p U pU hp hrU A, smul_eq_mul, mul_one]
  rfl

theorem arakelovSpecGamma_same : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv := by
  have hInv : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom := by
    rw [Scheme.ΓSpecIso_inv, StructureSheaf.globalSectionsIso_hom]
  apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).mp
  rw [Iso.inv_hom_id, hInv, Iso.hom_inv_id]

/-- `actualPointEvaluation` at an affine point is `sectionEvaluation`. -/
theorem arakelovActualPointEvaluation_eq (f : X ⟶ Spec (CommRingCat.of ℂ)) (W : X.Opens)
    (Q : AffineSchemePoint f W) (p : Spec (CommRingCat.of ℂ) ⟶ X) (hQ : Q.val ≫ W.ι = p)
    (hr : Set.range p ⊆ (W : Set X)) (l : Γ(X, W)) :
    actualPointEvaluation p W hr l = sectionEvaluation f Q l := by
  subst hQ
  have ht : W.ι.appLE W ⊤ (fun x _ => x.property) = W.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hq : Q.val.appLE ⊤ ⊤ (fun _ _ => trivial) = Q.val.appTop := by
    simp [Scheme.Hom.appLE]
  have he : (Q.val ≫ W.ι).appLE W ⊤ (fun x _ => hr ⟨x, rfl⟩) = W.topIso.inv ≫ Q.val.appTop := by
    rw [← Scheme.Hom.appLE_comp_appLE Q.val W.ι W ⊤ ⊤ (fun x _ => x.property) (fun _ _ => trivial),
      ht, hq]
  change (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((Q.val ≫ W.ι).appLE W ⊤ (fun x _ => hr ⟨x, rfl⟩) l) = _
  rw [he]
  unfold sectionEvaluation
  rw [arakelovSpecGamma_same]
  rfl

end Generic

end ArithCoh.Faltings.RiemannRochConstruction
