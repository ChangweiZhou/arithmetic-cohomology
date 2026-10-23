import GateAThetaLine
import GateAFormalChartSections
import GateANonadjacentNodes
import GateAOriginalDivisorCompatibility
/-!
# Gate A2: the global section of the actual quadratic-divisor line

The original local divisor equations on the integer nodes of the actual
inversion-glued formal chain are assembled, by Oka's `modTwistMk`, into a
global section of the actual glued line `quadraticLine`. The required adjacent
compatibility `original_adjacent_compatibility` is PROVED from the checked
sheaf-level computation `GateAOriginalDivisorCompatibility.divisor_intersection_compat`
(no premise). Self, reverse and nonadjacent cases use the original diagonal,
inverse and empty intersections.

SCOPE: this constructs the vertical divisor section (the tau side), NOT the
cusp section s1 used to construct R_N; it introduces no axiom, sorry,
replacement chart, hEval, or existence container.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateAOriginalDivisorSection
open NumberField Iut.LocalConstruct ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits
  GateAThetaLine
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- Literal original local divisor equation as a section on its original node. -/
def nodeCoefficient (i : ℤ) : Sections D w htwo hw (nodeOpen D w htwo hw i) :=
  nodeSection D w htwo hw ⟨i⟩
    (ActualQuadraticThetaDivisor.localEquation D w htwo hw i)

/-- Its restriction to the actual intersection with W. -/
def localCoefficient (W : Opens (Y D w htwo hw)) (i : ℤ) :
    Sections D w htwo hw (W ⊓ nodeOpen D w htwo hw i) :=
  restrict D w htwo hw inf_le_right (nodeCoefficient D w htwo hw i)

/-- Actual restriction composition, before any coordinate identification. -/
theorem localCoefficient_res (W W' : Opens (Y D w htwo hw))
    (h : W' ≤ W) (i : ℤ) :
    restrict D w htwo hw (inf_le_inf h le_rfl)
      (localCoefficient D w htwo hw W i) =
    localCoefficient D w htwo hw W' i := by
  exact restrict_restrict D w htwo hw _ _ _

/-- The original transition between adjacent nodes is the original
`intersectionTransition` (the restricted quadratic `T²` section). -/
theorem transition_adjacent (i : ℤ) :
    transition D w htwo hw i (i+1) =
      intersectionTransition D w htwo hw (i := (⟨i⟩ : ULift.{u} ℤ))
        (j := (⟨i+1⟩ : ULift.{u} ℤ)) (by change i + 1 - i = 1; omega) := by
  have h1 : i ≠ i+1 := by omega
  have h2 : i < i+1 := by omega
  rw [transition, if_neg h1, if_pos h2, positiveTransition, dif_pos (by omega)]
  exact IsUnit.unit_spec _

/-- **Adjacent compatibility of the original divisor coefficients**, proved on the
actual source from the checked sheaf-level computation (no premise). -/
theorem original_adjacent_compatibility (i j : ℤ) (hf : j - i = 1) :
    restrict D w htwo hw inf_le_left (nodeCoefficient D w htwo hw i) =
      transition D w htwo hw i j *
        restrict D w htwo hw inf_le_right (nodeCoefficient D w htwo hw j) := by
  obtain rfl : j = i + 1 := by omega
  rw [transition_adjacent]
  exact GateAOriginalDivisorCompatibility.divisor_intersection_compat D w htwo hw
    (i := (⟨i⟩ : ULift.{u} ℤ)) (j := (⟨i+1⟩ : ULift.{u} ℤ)) (by change i + 1 - i = 1; omega)

/-- Restriction to the same actual open is the identity. -/
theorem restrict_self {U : Opens (Y D w htwo hw)}
    (x : Sections D w htwo hw U) : restrict D w htwo hw (le_refl U) x = x := by
  change ((Y D w htwo hw).presheaf.map (𝟙 (op U))).hom x = x
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- All-pair compatibility is reduced to the SINGLE original adjacent
compatibility theorem. The unresolved reference is deliberately not a premise. -/
theorem original_node_compatibility (i j : ℤ) :
    restrict D w htwo hw inf_le_left (nodeCoefficient D w htwo hw i) =
      transition D w htwo hw i j *
        restrict D w htwo hw inf_le_right (nodeCoefficient D w htwo hw j) := by
  by_cases hij : i=j
  · subst j
    rw [transition, if_pos rfl, one_mul]
  by_cases hf : j-i=1
  · exact original_adjacent_compatibility D w htwo hw i j hf
  by_cases hb : i-j=1
  · have hji := original_adjacent_compatibility D w htwo hw j i hb
    have hp := congrArg (restrict D w htwo hw
      (show nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j ≤
        nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw i by order)) hji
    simp only [map_mul, restrict_restrict] at hp
    have ht := transition_reverse D w htwo hw i j
      (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j) le_rfl
    rw [restrict_self] at ht
    calc
      _ = 1 * restrict D w htwo hw inf_le_left
          (nodeCoefficient D w htwo hw i) := (one_mul _).symm
      _ = _ := by rw [← ht, mul_assoc, ← hp]
  · have hempty := GateANonadjacentNodes.nodeOpen_far D w htwo hw i j hij hf
      (show j-i ≠ -1 by omega)
    have hs : Subsingleton (Sections D w htwo hw
        (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j)) :=
      CommRingCat.subsingleton_of_isTerminal
        ((Y D w htwo hw).sheaf.isTerminalOfEqEmpty hempty)
    exact hs.elim _ _

/-- Restrict the proved original overlap identity to W. -/
theorem localCoefficient_compatible (W : Opens (Y D w htwo hw)) (i j : ℤ) :
    restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ W ⊓ nodeOpen D w htwo hw i by order)
      (localCoefficient D w htwo hw W i) =
    restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j by order) (transition D w htwo hw i j) *
    restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ W ⊓ nodeOpen D w htwo hw j by order)
      (localCoefficient D w htwo hw W j) := by
  have h := congrArg
    (restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j by order))
    (original_node_compatibility D w htwo hw i j)
  simpa only [map_mul, localCoefficient, restrict_restrict] using h

/-- The section family is assembled in the ACTUAL glued line. -/
def divisorSectionOn (W : Opens (Y D w htwo hw)) :
    (quadraticLine D w htwo hw).val.obj (op W) :=
  LocallyRingedSpace.modTwistMk
    (N := SheafOfModules.unit (Y D w htwo hw).ringSheaf)
    (c := divisorCocycle D w htwo hw)
    (localCoefficient D w htwo hw W)
    (fun i j => localCoefficient_compatible D w htwo hw W i j)

/-- Direct global divisor section; no existential section witness is assumed. -/
def globalDivisorSection :
    (quadraticLine D w htwo hw).val.obj (op (⊤ : Opens (Y D w htwo hw))) :=
  divisorSectionOn D w htwo hw ⊤

/-- The assembled section retains every literal original coefficient. -/
theorem divisorSectionOn_component (W : Opens (Y D w htwo hw)) (i : ℤ) :
    LocallyRingedSpace.modTwistComp (divisorSectionOn D w htwo hw W) i =
      localCoefficient D w htwo hw W i := rfl

/-- The same constructed section on smaller opens, with no choice of germs. -/
theorem divisorSectionOn_naturality (W W' : Opens (Y D w htwo hw))
    (h : W' ≤ W) :
    LocallyRingedSpace.modRes (divisorSectionOn D w htwo hw W) W' h =
      divisorSectionOn D w htwo hw W' := by
  apply LocallyRingedSpace.modTwist_ext
  intro i
  exact localCoefficient_res D w htwo hw W W' h i

/-- The compatible sections on all opens, in the actual sheaf of modules. -/
def divisorSectionFamily : (quadraticLine D w htwo hw).sections :=
  PresheafOfModules.sectionsMk
    (fun W => divisorSectionOn D w htwo hw W.unop)
    (fun {W W'} h => divisorSectionOn_naturality D w htwo hw
      W.unop W'.unop (leOfHom h.unop))

/-- The associated O-linear morphism, using the exact standard unit-section
bijection rather than any assumed global generator or chosen fibre. -/
def divisorSection :
    SheafOfModules.unit (Y D w htwo hw).ringSheaf ⟶
      quadraticLine D w htwo hw :=
  (quadraticLine D w htwo hw).unitHomEquiv.symm
    (divisorSectionFamily D w htwo hw)

/-- Evaluation on 1 recovers the constructed original divisor section. -/
theorem divisorSection_unitHomEquiv :
    (quadraticLine D w htwo hw).unitHomEquiv (divisorSection D w htwo hw) =
      divisorSectionFamily D w htwo hw :=
  Equiv.apply_symm_apply _ _

end Iut.SourceFaithful.GateAOriginalDivisorSection
#print axioms Iut.SourceFaithful.GateAOriginalDivisorSection.original_adjacent_compatibility
#print axioms Iut.SourceFaithful.GateAOriginalDivisorSection.original_node_compatibility
#print axioms Iut.SourceFaithful.GateAOriginalDivisorSection.globalDivisorSection
#print axioms Iut.SourceFaithful.GateAOriginalDivisorSection.divisorSection_unitHomEquiv
