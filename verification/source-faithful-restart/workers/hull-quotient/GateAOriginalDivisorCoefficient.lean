import GateAOriginalDivisorSection
/-!
# Gate A2: chart coefficients of the constructed divisor section

The O-linear morphism `GateAOriginalDivisorSection.divisorSection` (from the unit
module to the ACTUAL glued line `quadraticLine`) has, in the ORIGINAL local
trivialisation `sourceLine.trivial` on the node `i`, exactly the literal original
local divisor equation `nodeCoefficient i` as its coefficient.

This verifies that the constructed section is the original vertical (tau-side)
divisor section on the SAME chain and line; no fibre, generator or coefficient is
assumed. SCOPE: not the cusp section `s1` of EtTh's `L_N`, not `R_N`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateAOriginalDivisorCoefficient
open NumberField Iut.LocalConstruct ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits
  GateAThetaLine GateAOriginalDivisorSection
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The morphism evaluated at `1` is the directly constructed section on every open. -/
theorem divisorSection_app_one (W : Opens (Y D w htwo hw)) :
    (divisorSection D w htwo hw).val.app (op W) (1 : Sections D w htwo hw W) =
      divisorSectionOn D w htwo hw W :=
  congrArg (fun s => s.val (op W)) (divisorSection_unitHomEquiv D w htwo hw)

/-- The original chart trivialisation of `quadraticLine` on node `i`, applied to
the constructed section, is the literal original divisor equation. -/
theorem sectionsEquiv_divisorSectionOn (i : ℤ) :
    quadraticLine_sectionsEquiv D w htwo hw i (nodeOpen D w htwo hw i) le_rfl
        (divisorSectionOn D w htwo hw (nodeOpen D w htwo hw i)) =
      nodeCoefficient D w htwo hw i := by
  change restrict D w htwo hw _ (restrict D w htwo hw inf_le_right
    (nodeCoefficient D w htwo hw i)) = _
  rw [restrict_restrict]
  exact restrict_self D w htwo hw _

/-- **Coefficient identity**: in the original local trivialisation on node `i`,
the coefficient of the constructed divisor section is the literal original local
divisor equation `ActualQuadraticThetaDivisor.localEquation i` (as a section). -/
theorem divisorSection_coefficient (i : ℤ) :
    sectionCoefficient (sourceLine D w htwo hw) (divisorSection D w htwo hw) ⟨i⟩ =
      nodeCoefficient D w htwo hw i := by
  change quadraticLine_sectionsEquiv D w htwo hw i (nodeOpen D w htwo hw i) le_rfl
      ((divisorSection D w htwo hw).val.app (op (nodeOpen D w htwo hw i))
        (1 : Sections D w htwo hw (nodeOpen D w htwo hw i))) = _
  rw [divisorSection_app_one]
  exact sectionsEquiv_divisorSectionOn D w htwo hw i

end Iut.SourceFaithful.GateAOriginalDivisorCoefficient
#print axioms Iut.SourceFaithful.GateAOriginalDivisorCoefficient.divisorSection_app_one
#print axioms Iut.SourceFaithful.GateAOriginalDivisorCoefficient.sectionsEquiv_divisorSectionOn
#print axioms Iut.SourceFaithful.GateAOriginalDivisorCoefficient.divisorSection_coefficient
