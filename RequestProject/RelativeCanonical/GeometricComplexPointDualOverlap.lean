import RequestProject.RelativeCanonical.GeometricComplexPointDualRestriction

/-! The original point-dual comparison is independent of the original open
neighbourhood as well as its frame. The common open and the factorization of
the original point are constructed here. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
namespace ArithCoh.RelativeCanonical

/-- Two original local frames give the same evaluation-preserving comparison
on the actual point fibres, through their constructed common open. -/
theorem geometricComplexPointDualComparisonOfFrame_overlap {X : Scheme.{0}}
    (F : X.Modules) (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (U V : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hpU : pU ≫ U.ι = p)
    (pV : Spec (CommRingCat.of ℂ) ⟶ V.toScheme) (hpV : pV ≫ V.ι = p)
    (hpU' : Set.range p ⊆ (U : Set X)) (hpV' : Set.range p ⊆ (V : Set X))
    (ξU : Γ(F, U)) (hξU : IsFrameOn ξU U)
    (ξV : Γ(F, V)) (hξV : IsFrameOn ξV V) :
    geometricComplexPointDualComparisonOfFrame F p U pU hpU ξU hξU =
      geometricComplexPointDualComparisonOfFrame F p V pV hpV ξV hξV := by
  let W := U ⊓ V
  have hpW : Set.range p ⊆ (W : Set X) := fun x hx => ⟨hpU' hx, hpV' hx⟩
  let pW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme :=
    IsOpenImmersion.lift W.ι p (by simpa using hpW)
  have hfac : pW ≫ W.ι = p := IsOpenImmersion.lift_fac _ _ _
  calc
    _ = geometricComplexPointDualComparisonOfFrame F p W pW hfac
        (F.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op ξU)
        ((hξU.map (homOfLE inf_le_left)).mono inf_le_left) :=
      geometricComplexPointDualComparisonOfFrame_restrict F p U W inf_le_left
        pU hpU pW hfac hpW ξU hξU
    _ = geometricComplexPointDualComparisonOfFrame F p W pW hfac
        (F.presheaf.map (homOfLE (show W ≤ V from inf_le_right)).op ξV)
        ((hξV.map (homOfLE inf_le_right)).mono inf_le_right) :=
      geometricComplexPointDualComparisonOfFrame_independent F p W pW hfac hpW
        _ _ pW hfac _ _
    _ = _ := (geometricComplexPointDualComparisonOfFrame_restrict F p V W inf_le_right
      pV hpV pW hfac hpW ξV hξV).symm

end ArithCoh.RelativeCanonical
