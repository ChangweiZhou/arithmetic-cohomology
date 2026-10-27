import GateANativeMultiplicationChartBridge
import Iut.SourceFaithful.Algebra.TateFractionMorphism

/-! SOURCE ONLY. Transport the ORIGINAL multiplication puncture through an
actual original-coordinate map. This is not an arbitrary additional divisor:
the second localization is at g(PsiSq_eff). Actual coefficient maps and
nonzero/specialization proofs must be instantiated separately; no finite
cover, model equivalence or TempObj is postulated by these constructors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen
attribute [local instance low] Classical.propDecidable
open WeierstrassCurve Polynomial
open ActualOriginalThetaDivisionChartIso
section OriginalPuncture
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

/-- The exact pullback of the ORIGINAL multiplication-cover puncture. -/
abbrev SourcePuncturedRing (g : E.toAffine.CoordinateRing →ₐ[k] R) :=
  Localization.Away (g (sElem E n))

/-- Original E\E[effLevel] maps to the derived source open. -/
def originalPunctureMap (g : E.toAffine.CoordinateRing →ₐ[k] R) :
    Loc E n →ₐ[k] SourcePuncturedRing E n g :=
  IsLocalization.Away.mapₐ (Loc E n) (SourcePuncturedRing E n g) g (sElem E n)

/-- The original coordinate value is literal, including its scalar map. -/
theorem originalPunctureMap_coordinate (g : E.toAffine.CoordinateRing →ₐ[k] R)
    (a : E.toAffine.CoordinateRing) :
    originalPunctureMap E n g (algebraMap E.toAffine.CoordinateRing (Loc E n) a) =
      algebraMap R (SourcePuncturedRing E n g) (g a) := by
  simp only [originalPunctureMap,IsLocalization.Away.mapₐ_apply,
    IsLocalization.Away.map,IsLocalization.map_eq]
  rfl

/-- The original-coordinate injection survives its exact puncture pullback. -/
theorem originalPunctureMap_injective (g : E.toAffine.CoordinateRing →ₐ[k] R)
    (hg : Function.Injective g) : Function.Injective (originalPunctureMap E n g) :=
  IsLocalization.Away.mapₐ_injective_of_injective (sElem E n) hg

/-- ANY actual original coordinate map retains its polynomial x-subalgebra.
This transports the literal PsiSq divisor, not a newly postulated unit. -/
theorem coordinate_polynomial_value (g : E.toAffine.CoordinateRing →ₐ[k] R) (p : k[X]) :
    g (algebraMap k[X] E.toAffine.CoordinateRing p) =
      Polynomial.aeval (g (GateAKernels.TateFraction.xGen E)) p := by
  have h : g.comp (IsScalarTower.toAlgHom k k[X] E.toAffine.CoordinateRing) =
      Polynomial.aeval (g (GateAKernels.TateFraction.xGen E)) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply,IsScalarTower.toAlgHom_apply,Polynomial.aeval_X]
    have hx : algebraMap k[X] E.toAffine.CoordinateRing Polynomial.X =
        GateAKernels.TateFraction.xGen E := rfl
    rw [hx]
  exact AlgHom.congr_fun h p

/-- Extend an actually constructed marked evaluation across the EXACT native
puncture once its original nonvanishing has been proved. -/
def sourcePunctureEvaluation {L : Type*} [Field L] [Algebra k L]
    (g : E.toAffine.CoordinateRing →ₐ[k] R) (e : R →ₐ[k] L)
    (he : e (g (sElem E n)) ≠ 0) : SourcePuncturedRing E n g →ₐ[k] L :=
  IsLocalization.Away.liftAlgHom (g (sElem E n)) (f := e) (isUnit_iff_ne_zero.mpr he)

theorem sourcePunctureEvaluation_value {L : Type*} [Field L] [Algebra k L]
    (g : E.toAffine.CoordinateRing →ₐ[k] R) (e : R →ₐ[k] L)
    (he : e (g (sElem E n)) ≠ 0) (a : R) :
    sourcePunctureEvaluation E n g e he
      (algebraMap R (SourcePuncturedRing E n g) a)=e a := by
  change IsLocalization.Away.lift (g (sElem E n)) (isUnit_iff_ne_zero.mpr he)
    (algebraMap R (SourcePuncturedRing E n g) a)=e a
  rw [IsLocalization.Away.lift_eq]
  rfl

/-- Injectivity of an actually constructed coordinate map guarantees this
original divisor has not become zero. It is not assumed for a desired cover. -/
theorem originalPuncture_ne_zero (g : E.toAffine.CoordinateRing →ₐ[k] R)
    (hg : Function.Injective g) : g (sElem E n) ≠ 0 :=
  fun h => sElem_ne_zero E n (hg (h.trans (map_zero g).symm))

end OriginalPuncture

open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualOriginalThetaQEvaluationPoints ActualThetaKummerSourceTypes
open GateANativeMultiplicationChartBridge
variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D) {R : Type*} [CommRing R] [Algebra (K h27 D w) R]

/-- Compose the already checked native invariant normalization chart with
its exact original puncture pullback. NativeR is never replaced by k[E]. -/
def nativeSourceOpenMap
    (g : (localCurve h27 D w).E.toAffine.CoordinateRing →ₐ[K h27 D w] R) :
    (nativeAffine h27 D w).R →ₐ[K h27 D w]
      SourcePuncturedRing (localCurve h27 D w).E (localCurve h27 D w).level g :=
  (originalPunctureMap (localCurve h27 D w).E (localCurve h27 D w).level g).comp
    (nativeToMultiplicationChart h27 D w)

theorem nativeSourceOpenMap_base
    (g : (localCurve h27 D w).E.toAffine.CoordinateRing →ₐ[K h27 D w] R)
    (a : K h27 D w) :
    nativeSourceOpenMap h27 D w g
      (algebraMap (K h27 D w) (nativeAffine h27 D w).R a) =
      algebraMap (K h27 D w)
        (SourcePuncturedRing (localCurve h27 D w).E (localCurve h27 D w).level g) a :=
  (nativeSourceOpenMap h27 D w g).commutes a

/-- Injectivity of the literal original fixed-field normalization inclusion. -/
theorem nativeDivision_injective :
    Function.Injective (ActualOriginalThetaResidueLocal.nativeToDivision h27 D w) :=
  (AffOrbicurve.ringMap_injective
    (Iut.Anabelian.Genuine.xG (ActualOriginalThetaResidueLocal.E h27 D w))
    (Iut.Anabelian.Genuine.geomField_le_QFieldX
      (ActualOriginalThetaResidueLocal.E h27 D w) (localCurve h27 D w).level
      (localCurve h27 D w).M)).comp
    (ActualOriginalThetaResidueLocal.nativeCoordinateEquiv h27 D w).injective

/-- Injectivity is proved before the additional source open enters the types. -/
theorem nativeChart_injective :
    Function.Injective (nativeToMultiplicationChart h27 D w) :=
  (ActualOriginalThetaDivisionChartIso.chartEquiv
    (localCurve h27 D w).E (localCurve h27 D w).level).symm.injective.comp
      (nativeDivision_injective h27 D w)

/-- The original invariant ring embeds in this derived source open.
Sheet separation, surjectivity and original model equality are not inferred. -/
theorem nativeSourceOpenMap_injective
    (g : (localCurve h27 D w).E.toAffine.CoordinateRing →ₐ[K h27 D w] R)
    (hg : Function.Injective g) : Function.Injective (nativeSourceOpenMap h27 D w g) :=
  (originalPunctureMap_injective (localCurve h27 D w).E
    (localCurve h27 D w).level g hg).comp (nativeChart_injective h27 D w)

end Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.originalPunctureMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.originalPunctureMap_coordinate
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.originalPuncture_ne_zero
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.nativeSourceOpenMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.nativeSourceOpenMap_base

#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.originalPunctureMap_injective
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.nativeSourceOpenMap_injective

#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.coordinate_polynomial_value
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.sourcePunctureEvaluation
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.sourcePunctureEvaluation_value

#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.nativeChart_injective

#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeSourceOpen.nativeDivision_injective
