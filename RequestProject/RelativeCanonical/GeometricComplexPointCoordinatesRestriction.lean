import RequestProject.RelativeCanonical.GeometricComplexPointSectionCoordinates

/-!
# Whole-open coordinates on the original geometric point fibre


The intended consumer takes `F` to be the actual global diagonal-minus-fixed
family module and `p` to be its actual pair point. Coordinates remain defined
on each whole frame open. Only their comparison is restricted to a common
open, so no point of either frame domain is discarded.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules

namespace ArithCoh.RelativeCanonical

/-- Restricting an original generating section does not change its scalar
coordinate on the same genuine point fibre. Both point lifts are the actual
factorizations of `p`; no separate lift-coherence premise is required. -/
theorem geometricComplexPointFibreCoordinates_restrict {X : Scheme.{0}}
    (F : X.Modules) (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (U W : X.Opens) (hWU : W ≤ U)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hpU : pU ≫ U.ι = p)
    (pW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme) (hpW : pW ≫ W.ι = p)
    (hp : Set.range p ⊆ (W : Set X))
    (ξ : Γ(F, U)) (hξ : IsFrameOn ξ U) :
    geometricComplexPointFibreCoordinates F p U pU hpU
        (sectionFrameRestrictionUnitIso F U ξ hξ) =
      geometricComplexPointFibreCoordinates F p W pW hpW
        (sectionFrameRestrictionUnitIso F W
          (F.presheaf.map (homOfLE hWU).op ξ)
          ((hξ.map (homOfLE hWU)).mono hWU)) := by
  let ξW := F.presheaf.map (homOfLE hWU).op ξ
  let hξW : IsFrameOn ξW W := (hξ.map (homOfLE hWU)).mono hWU
  let cU := geometricComplexPointFibreCoordinates F p U pU hpU
    (sectionFrameRestrictionUnitIso F U ξ hξ)
  let cW := geometricComplexPointFibreCoordinates F p W pW hpW
    (sectionFrameRestrictionUnitIso F W ξW hξW)
  let v₀ := geometricComplexPointSection F p U (fun x hx => hWU (hp hx)) ξ
  have hU : cU v₀ = 1 :=
    geometricComplexPointFibreCoordinates_section F p U pU hpU
      (fun x hx => hWU (hp hx)) ξ hξ
  have hW : cW v₀ = 1 := by
    dsimp only [v₀]
    rw [← geometricComplexPointSection_restrict F p U W hWU hp ξ]
    exact geometricComplexPointFibreCoordinates_section F p W pW hpW hp ξW hξW
  apply LinearEquiv.ext
  intro v
  change cU v = cW v
  have hv : v = cU v • v₀ := by
    apply cU.injective
    rw [cU.map_smul, hU, smul_eq_mul, mul_one]
  calc
    cU v = cW (cU v • v₀) := by
      rw [cW.map_smul, hW, smul_eq_mul, mul_one]
    _ = cW v := congrArg cW hv.symm

end ArithCoh.RelativeCanonical
