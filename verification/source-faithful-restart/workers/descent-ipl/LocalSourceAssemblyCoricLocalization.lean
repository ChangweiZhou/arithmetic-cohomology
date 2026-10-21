import LocalSourceAssemblyCoricSupport
import Mathlib.RingTheory.PolynomialAlgebra
import Iut.Anabelian.Genuine.Realize

/-!
# Same-core local coordinate binding for actual coric support

From the exact earlier affine base-change isomorphism for the ORIGINAL local
C_v, tensor the genuine coarse coordinate of the SAME descended core. This
DERIVES the local coordinate and computes its restriction on every original
global coordinate. After the retained completion embedding, the result is the
literal polynomialAt used by CoricSupport; numerator/denominator are pinned
jointly, not by independently supplied local zero/pole sets.

The base-change input is the ordinary earlier core descent/localization
statement, not a whole all-log/Lambda or comparison conclusion. Its canonical
inhabitant and actual root-stack multiplicity comparison remain upstream.
No total point evaluation of a function field is introduced. UNVERIFIED.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoricLocalization

open NumberField Iut.Anabelian Polynomial
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoric LocalSourceAssemblyCoricSupport
open scoped TensorProduct

section TensorCoordinate
variable {F K A B : Type*} [Field F] [Field K] [Algebra F K]
  [CommRing A] [Algebra F A] [CommRing B] [Algebra K B]

private def tensorRightCoordinate : A →+* K ⊗[F] A :=
  (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := A)).toRingHom

/-- Scalar extension of the SAME coordinate, on the actual base-changed ring. -/
def coordinateBaseChange (c : A ≃ₐ[F] Polynomial F)
    (b : K ⊗[F] A ≃ₐ[K] B) : B ≃ₐ[K] Polynomial K :=
  b.symm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) c).trans
    (polyEquivTensor' F K).symm)

/-- The restriction is forced by tensor base change; no separate local
coordinate-map compatibility is an input. -/
theorem coordinateBaseChange_right (c : A ≃ₐ[F] Polynomial F)
    (b : K ⊗[F] A ≃ₐ[K] B) (x : A) :
    coordinateBaseChange c b (b (1 ⊗ₜ[F] x)) =
      (c x).map (algebraMap F K) := by
  change (polyEquivTensor' F K).symm
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) c)
      (b.symm (b (1 ⊗ₜ[F] x)))) = _
  rw [b.symm_apply_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change (polyEquivTensor' F K).symm (1 ⊗ₜ[F] c x) = _
  simp only [coe_polyEquivTensor'_symm,
    polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]
end TensorCoordinate

/-- The original K-core, localized at the original valuation-section lift. -/
def originalLocalCore (D : Iut.InitialThetaData.{u})
    (w : FinitePlace (WholeField D)) : Orbicurve (Iut.localCompletion (D.V.sectFin w)) :=
  Iut.localize (D.V.sectFin w)
    (Iut.OrbicurveDataSection.CK D.F D.E D.Fbar D.VBad D.prime)

abbrev LocalCoreRing (D : Iut.InitialThetaData.{u}) (w : FinitePlace (WholeField D)) :=
  (Genuine.realize (originalLocalCore D w).E (originalLocalCore D w).level
    (originalLocalCore D w).M (originalLocalCore D w).pm).A

private abbrev localCoefficientAlgebra (D : Iut.InitialThetaData.{u})
    (w : FinitePlace (WholeField D)) :
    Algebra (WholeField D) (Iut.localCompletion (D.V.sectFin w)) :=
  (finiteValue D w).toAlgebra

private def completionMap (D : Iut.InitialThetaData.{u})
    (w : FinitePlace (WholeField D)) :
    Iut.localCompletion (D.V.sectFin w) →+*
      PadicAlgCl (ActualNonarchPrimeStrip.prime D w) := by
  letI : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w]
      (Iut.localCompletion (D.V.sectFin w)) :=
    Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out
  exact (ActualLocalFieldRealization.completionEmbedding
    (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toRingHom

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (c : CoarseCoordinate h27 D S)
  (w : FinitePlace (WholeField D))
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)

-- Pin all scalar projections to the SAME original selected-place coefficient
-- map; inherited completion-module dictionaries must not choose another map.
local instance : Algebra (WholeField D) Kw := localCoefficientAlgebra D w
local instance : SMul (WholeField D) Kw := (localCoefficientAlgebra D w).toSMul
local instance : Module (WholeField D) Kw := (localCoefficientAlgebra D w).toModule

/-- The RING COMPONENT of the exact earlier SAME-core affine base change.
This alone does not assert its root-stack multiplicity comparison, canonical
provenance or existence. No Lambda, q-value or comparison output is assumed. -/
abbrev CoreCoordinateBaseChange :=
  Kw ⊗[WholeField D] S.core.A ≃ₐ[Kw] LocalCoreRing D w

variable (b : CoreCoordinateBaseChange h27 D S w)

/-- Local coordinate on the ORIGINAL C_v, derived from the earlier base change. -/
def localCoordinate : LocalCoreRing D w ≃ₐ[Kw] Polynomial Kw := by
  exact coordinateBaseChange c b

/-- The actual original global coordinate-ring localization associated to b. -/
def globalCoordinateValue : S.core.A →+* LocalCoreRing D w := by
  exact b.toRingHom.comp
    (tensorRightCoordinate (F := WholeField D) (K := Kw) (A := S.core.A))

theorem localCoordinate_global (x : S.core.A) :
    localCoordinate h27 D S c w b (globalCoordinateValue h27 D S w b x) =
      (c x).map (finiteValue D w) := by
  change coordinateBaseChange c b
    ((b : Kw ⊗[WholeField D] S.core.A ≃ₐ[Kw] LocalCoreRing D w)
      (1 ⊗ₜ[WholeField D] x)) =
    (c x).map (algebraMap (WholeField D) Kw)
  exact coordinateBaseChange_right c b x

/-- The original coordinate is actually the local variable, not an arbitrary
function assumed transcendental over the local coefficient field. -/
theorem localCoordinate_variable :
    localCoordinate h27 D S c w b
      (globalCoordinateValue h27 D S w b (c.symm Polynomial.X)) = Polynomial.X := by
  rw [localCoordinate_global, c.apply_symm_apply, Polynomial.map_X]

/-- Full coordinate-ring realization, not a point evaluation of its fraction field. -/
def coordinateInClosure : LocalCoreRing D w →+*
    Polynomial (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  (Polynomial.mapRingHom (completionMap D w)).comp
    (localCoordinate h27 D S c w b).toRingHom

/-- The coefficient arrow in CoricSupport is precisely the composite of the
original global coordinate localization and original completion embedding. -/
theorem coordinateInClosure_global (x : S.core.A) :
    coordinateInClosure h27 D S c w b (globalCoordinateValue h27 D S w b x) =
      polynomialAt D w (c x) := by
  change (localCoordinate h27 D S c w b
    (globalCoordinateValue h27 D S w b x)).map (completionMap D w) = _
  rw [localCoordinate_global, Polynomial.map_map]
  rfl

/-- SAME global numerator, now in the actual local core coordinate ring. -/
theorem coordinateInClosure_numerator (f : CoreFunctions h27 D S) :
    coordinateInClosure h27 D S c w b
      (globalCoordinateValue h27 D S w b
        (c.symm (rationalCoordinate h27 D S c f).num)) =
      numeratorAt h27 D S c w f := by
  rw [coordinateInClosure_global, c.apply_symm_apply]
  rfl

/-- SAME global denominator, in that identical local coordinate and embedding. -/
theorem coordinateInClosure_denominator (f : CoreFunctions h27 D S) :
    coordinateInClosure h27 D S c w b
      (globalCoordinateValue h27 D S w b
        (c.symm (rationalCoordinate h27 D S c f).denom)) =
      denominatorAt h27 D S c w f := by
  rw [coordinateInClosure_global, c.apply_symm_apply]
  rfl

end Iut.SourceFaithful.LocalSourceAssemblyCoricLocalization

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricLocalization.coordinateBaseChange_right
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricLocalization.localCoordinate_global
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricLocalization.localCoordinate_variable
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricLocalization.coordinateInClosure_global
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricLocalization.coordinateInClosure_numerator
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricLocalization.coordinateInClosure_denominator
