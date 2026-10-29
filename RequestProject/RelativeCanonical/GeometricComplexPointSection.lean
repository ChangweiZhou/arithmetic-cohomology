import RequestProject.RelativeCanonical.GeometricComplexPointFibre

/-! The image of an original local section in the genuine point pullback.
The map uses the actual pullback adjunction unit. Its restriction law is the
naturality of that same unit, not a supplied local-coordinate compatibility.
Source preparation only until checked.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)

/-- Restricting the adjunction unit to the whole point scheme evaluates a
local section in the original pullback module, including sections that map
to zero under an inclusion into the structure sheaf. -/
def geometricComplexPointSection (U : X.Opens)
    (hp : Set.range p ⊆ (U : Set X)) (s : Γ(F, U)) :
    GeometricComplexPointFibre F p :=
  ((Scheme.Modules.pullback p).obj F).presheaf.map
    (homOfLE (show ⊤ ≤ p ⁻¹ᵁ U from fun x _ => hp ⟨x, rfl⟩)).op
    (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U s)

/-- The element of the genuine point fibre is unchanged by restricting its
original section to a smaller open containing the point. -/
theorem geometricComplexPointSection_restrict (U W : X.Opens) (hWU : W ≤ U)
    (hpW : Set.range p ⊆ (W : Set X)) (s : Γ(F, U)) :
    geometricComplexPointSection F p W hpW
      (F.presheaf.map (homOfLE hWU).op s) =
    geometricComplexPointSection F p U (fun x hx => hWU (hpW hx)) s := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  have hη := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf η).naturality (homOfLE hWU).op) s
  dsimp only [geometricComplexPointSection]
  rw [show η.app W (F.presheaf.map (homOfLE hWU).op s) = _ from hη]
  change ((Scheme.Modules.pullback p).obj F).presheaf.map _
    (((Scheme.Modules.pullback p).obj F).presheaf.map _ (η.app U s)) = _
  exact (ConcreteCategory.congr_hom
    (((Scheme.Modules.pullback p).obj F).presheaf.map_comp _ _) (η.app U s)).symm

end ArithCoh.RelativeCanonical
