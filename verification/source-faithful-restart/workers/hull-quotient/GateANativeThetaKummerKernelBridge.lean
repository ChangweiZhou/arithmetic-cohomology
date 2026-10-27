import Iut.SourceFaithful.Algebra.KummerEtaleKernel
import GateANativeThetaSheetRootOpen

/-! K3 applied to the literal ORIGINAL doubled root algebra and generic node.
Finite free rank is proved before localization. No finite etale assertion on
an unproved original global open, model comparison, or TempObj is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANativeThetaKummerKernelBridge
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateACuspRootAlgebra GateANativeThetaSheetDoubleRoot
open GateANativeThetaSheetRootOpen GateANativeThetaSheetTauRatio
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
  {N : ℕ} (hN : 0 < N) (i : ℤ)

abbrev OriginalNode := annulusAlgebra (Integers D w) (maximalIdeal D w)
  (parameter D w htwo hw)

theorem originalRoot_free : Module.Free (OriginalNode D w htwo hw)
    (OriginalRootRing D w htwo hw hN i) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact GateAKernels.Task3.kummer_free
    (doubledCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (parameter_mem D w htwo hw) hN i)

theorem originalRoot_finite : Module.Finite (OriginalNode D w htwo hw)
    (OriginalRootRing D w htwo hw hN i) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact GateAKernels.Task3.kummer_finite
    (doubledCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (parameter_mem D w htwo hw) hN i)

/-- The original Nth root, not a changed 2Nth-root exponent, gives the basis. -/
theorem originalRoot_basis :
    ∃ b : Module.Basis (Fin N) (OriginalNode D w htwo hw)
      (OriginalRootRing D w htwo hw hN i),
      ∀ j, b j = xi D w htwo hw hN i ^ (j : ℕ) :=
  GateAKernels.Task3.exists_kummerBasis hN
    (doubledCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (parameter_mem D w htwo hw) hN i)

abbrev nodeRho : OriginalNode D w htwo hw :=
  algebraMap (Integers D w) _ (parameter D w htwo hw)
abbrev OriginalGenericNode := Localization.Away (nodeRho D w htwo hw)

/-- Only the actual base parameter is inverted; xy=rho makes both coordinates units. -/
theorem originalGenericNode_coordinates :
    IsUnit (algebraMap (OriginalNode D w htwo hw) (OriginalGenericNode D w htwo hw)
      (overlapX (Integers D w) (maximalIdeal D w) (parameter D w htwo hw))) ∧
    IsUnit (algebraMap (OriginalNode D w htwo hw) (OriginalGenericNode D w htwo hw)
      (overlapY (Integers D w) (maximalIdeal D w) (parameter D w htwo hw))) :=
  ⟨GateAKernels.Task3.isUnit_algebraMap_left
      (overlapX_mul_overlapY (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)),
    GateAKernels.Task3.isUnit_algebraMap_right
      (overlapX_mul_overlapY (Integers D w) (maximalIdeal D w) (parameter D w htwo hw))⟩

end Iut.SourceFaithful.GateANativeThetaKummerKernelBridge
#print axioms Iut.SourceFaithful.GateANativeThetaKummerKernelBridge.originalRoot_free
#print axioms Iut.SourceFaithful.GateANativeThetaKummerKernelBridge.originalRoot_finite
#print axioms Iut.SourceFaithful.GateANativeThetaKummerKernelBridge.originalRoot_basis
#print axioms Iut.SourceFaithful.GateANativeThetaKummerKernelBridge.originalGenericNode_coordinates
