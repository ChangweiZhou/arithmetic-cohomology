import ActualOriginalTateChain
import ActualQuadraticThetaDivisor
import FormalSchemes.Sections
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules

/-!
# Actual formal domains for the earlier EtTh line and root construction

The space and its rings below are the SAME original inversion-glued
rootChain, with its integer-labelled open formal-node charts. A line is
an actual sheaf of modules, locally isomorphic to O on those opens; it is
not a family of scalar torsors. Its tensor power is the associated sheaf of the genuine tensor
presheaf of that module. The canonical line is to be constructed using
its actual overlap cocycle; no existence container for a desired eta,
hEval or Kummer evaluation occurs here. The section and root-algebra
gluing and both original H actions remain separate obligations. Compile only in the corrected inversion-chain context.
-/

noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u
namespace Iut.SourceFaithful.LocalSourceBindingFormalThetaDomain

open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain

section Tensor
variable {C : Type*} [Category C] (R : Cᵒᵖ ⥤ CommRingCat.{u})
  (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))

/-- Tensor powers of the actual module presheaf, including the degree-zero O. -/
def tensorPower (n : ℕ) : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) :=
  Nat.rec (PresheafOfModules.unit _)
    (fun _ P => PresheafOfModules.Monoidal.tensorObj M P) n


end Tensor

variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The literal original formal root chain, not a finite-level algebraic ring. -/
abbrev sourceSpace := (rootChain D w htwo hw).toLocallyRingedSpace

abbrev sourceRings := (sourceSpace D w htwo hw).ringSheaf

abbrev SourceModules := SheafOfModules.{u} (sourceRings D w htwo hw)

/-- The actual image open of the integer-labelled original formal node. -/
def chartOpen (i : ULift.{u} ℤ) : Opens (sourceSpace D w htwo hw) :=
  (PresheafedSpace.IsOpenImmersion.opensFunctor
    (rootChart D w htwo hw i).toHom).obj ⊤

/-- Actual node ring used in the already constructed formal chain. -/
abbrev NodeRing := annulusAlgebra (Integers D w) (maximalIdeal D w)
  (parameter D w htwo hw)

local instance nodeAdic : IsAdicRing
    (annulusIdealOfDefinition (Integers D w) (maximalIdeal D w)
      (parameter D w htwo hw)) :=
  annulus_isAdicRing _ _ _ (maximalIdeal_fg D w)

/-- Polynomial coordinates enter the genuine completed node algebra. -/
def nodePolynomialMap : MvPolynomial (Fin 2) (Integers D w) →+*
    NodeRing D w htwo hw :=
  MvPolynomial.eval₂Hom (algebraMap _ _) (fun i =>
    annulusMk (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (if i=0 then annulusX (Integers D w) (maximalIdeal D w)
       else annulusY (Integers D w) (maximalIdeal D w)))

/-- Send genuine node polynomials to sections on its actual image open.
The open-immersion inverse is the original gluing map on structure sheaves. -/
def nodeSection (i : ULift.{u} ℤ) :
    MvPolynomial (Fin 2) (Integers D w) →+*
      (sourceSpace D w htwo hw).presheaf.obj (op (chartOpen D w htwo hw i)) :=
  (PresheafedSpace.IsOpenImmersion.invApp
      (rootChart D w htwo hw i).toHom ⊤).hom.comp
    ((FormalSpectrum.globalSectionsEquiv
      (annulusIdealOfDefinition (Integers D w) (maximalIdeal D w)
        (parameter D w htwo hw))).symm.toRingHom.comp
      (nodePolynomialMap D w htwo hw))

/-- A genuine line module on the SAME formal covering. Local triviality
means an isomorphism of sheaves on each actual open, not just its point fibre. -/
structure SourceLineBundle where
  line : SourceModules D w htwo hw
  trivial : ∀ i : ULift.{u} ℤ,
    line.over (chartOpen D w htwo hw i) ≅
      SheafOfModules.unit ((sourceRings D w htwo hw).over (chartOpen D w htwo hw i))

variable {D w htwo hw}

/-- The true O-linear coefficient of a section in its actual line chart. -/
def lineCoefficient (L : SourceLineBundle D w htwo hw) (i : ULift.{u} ℤ) :
    L.line.val.obj (op (chartOpen D w htwo hw i)) →ₗ[
      (sourceSpace D w htwo hw).presheaf.obj (op (chartOpen D w htwo hw i))]
      (sourceSpace D w htwo hw).presheaf.obj (op (chartOpen D w htwo hw i)) :=
  ((L.trivial i).hom.val.app (op (Over.mk (𝟙 (chartOpen D w htwo hw i))))).hom

def sectionCoefficient (L : SourceLineBundle D w htwo hw)
    (s : SheafOfModules.unit (sourceRings D w htwo hw) ⟶ L.line)
    (i : ULift.{u} ℤ) :=
  lineCoefficient L i (s.val.app (op (chartOpen D w htwo hw i))
    (1 : (sourceSpace D w htwo hw).presheaf.obj (op (chartOpen D w htwo hw i))))

/-- The genuine tensor-power SHEAF is the associated sheaf of the
sectionwise tensor presheaf. No global equality of the raw tensor
presheaf with a line sheaf is assumed: that would be too strong on
arbitrary opens. -/
def tensorPowerSheaf (M : SourceModules D w htwo hw) (n : ℕ) :
    SourceModules D w htwo hw :=
  (PresheafOfModules.sheafification (𝟙 (sourceRings D w htwo hw).obj)).obj
    (tensorPower (sourceSpace D w htwo hw).presheaf M.val n)

end Iut.SourceFaithful.LocalSourceBindingFormalThetaDomain

#print axioms Iut.SourceFaithful.LocalSourceBindingFormalThetaDomain.nodeSection
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalThetaDomain.SourceLineBundle
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalThetaDomain.tensorPowerSheaf
