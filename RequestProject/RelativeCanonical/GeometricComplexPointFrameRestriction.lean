import RequestProject.RelativeCanonical.GeometricComplexPointSectionCoordinates

/-! Original section frames give identical point-fibre coordinates after
restriction to any smaller open containing the point. The comparison follows
from the genuine adjunction-unit section and its proved restriction law. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical

/-- The actual geometric point-fibre coordinates commute with restriction of
the original generating section. All smaller-open frame hypotheses are derived. -/
theorem geometricComplexPointFibreCoordinates_restrict {X : Scheme.{0}}
    (F : X.Modules) (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (U W : X.Opens) (hWU : W ≤ U)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hpU : pU ≫ U.ι = p)
    (pW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme) (hpW : pW ≫ W.ι = p)
    (hp : Set.range p ⊆ (W : Set X))
    (s : Γ(F, U)) (hs : Scheme.Modules.IsFrameOn s U)
    (v : GeometricComplexPointFibre F p) :
    geometricComplexPointFibreCoordinates F p U pU hpU
      (sectionFrameRestrictionUnitIso F U s hs) v =
    geometricComplexPointFibreCoordinates F p W pW hpW
      (sectionFrameRestrictionUnitIso F W
        (F.presheaf.map (homOfLE hWU).op s)
        ((hs.map (homOfLE hWU)).mono hWU)) v := by
  let sW := F.presheaf.map (homOfLE hWU).op s
  let hsW : Scheme.Modules.IsFrameOn sW W := (hs.map (homOfLE hWU)).mono hWU
  let cU := geometricComplexPointFibreCoordinates F p U pU hpU
    (sectionFrameRestrictionUnitIso F U s hs)
  let cW := geometricComplexPointFibreCoordinates F p W pW hpW
    (sectionFrameRestrictionUnitIso F W sW hsW)
  let e := geometricComplexPointSection F p W hp sW
  have hW : cW e = 1 :=
    geometricComplexPointFibreCoordinates_section F p W pW hpW hp sW hsW
  have hU : cU e = 1 := by
    have h := geometricComplexPointFibreCoordinates_section F p U pU hpU
      (fun x hx => hWU (hp hx)) s hs
    rw [← geometricComplexPointSection_restrict F p U W hWU hp s] at h
    exact h
  have hv : v = cW v • e := by
    apply cW.injective
    rw [map_smul, hW, smul_eq_mul, mul_one]
  change cU v = cW v
  calc
    cU v = cU (cW v • e) := congrArg cU hv
    _ = cW v := by rw [map_smul, hU, smul_eq_mul, mul_one]

end ArithCoh.RelativeCanonical
