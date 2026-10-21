import GateBLocalCoricPredicate

/-! Localize actual global κ-corics and EVERY original positive root to the
independent native local predicate, preserving the same whole function values.
The genuine earlier coarse-coordinate choice remains explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
universe u
namespace Iut.SourceFaithful.GateBLocalCoricPreservation
open Iut.Anabelian NumberField Polynomial
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open ActualOriginalAllLogDiagramVerticesCoric LocalSourceAssemblyCoricLocalization
open LocalSourceAssemblyCoricSupport LocalSourceAssemblyCoricScalarRoots
open LocalSourceAssemblyCoricPointIdeals LocalSourceAssemblyNativeCoreBaseChange
open LocalSourceAssemblyOriginalFunctionClosure GateBCompletedCoreNormalization
open GateBLocalCoricPredicate
open scoped TensorProduct
variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (c : CoarseCoordinate h27 D S)
  (w : FinitePlace (WholeField D))
include h27
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)
local notation "Ω" => FunctionClosure h27 D w
local notation "P" => PadicAlgCl (ActualNonarchPrimeStrip.prime D w)
local instance : Algebra (WholeField D) Kw := (finiteValue D w).toAlgebra
local instance : SMul (WholeField D) Kw := (finiteValue D w).toAlgebra.toSMul
local instance : Module (WholeField D) Kw := (finiteValue D w).toAlgebra.toModule

private theorem chart_inverse_global (N : Polynomial (WholeField D)) :
    (chart h27 D S c w).symm (N.map (finiteValue D w)) =
      globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w) (c.symm N) := by
  apply (chart h27 D S c w).injective
  rw [AlgEquiv.apply_symm_apply]
  change _ = localCoordinate h27 D S c w (coreCoordinateBaseChange h27 D S w) _
  rw [localCoordinate_global, c.apply_symm_apply]

/-- The local coefficient expression is the SAME original selected-place map. -/
theorem polynomialInClosure_global (N : Polynomial (WholeField D)) :
    polynomialInClosure h27 D S c w (N.map (finiteValue D w)) = polynomialAt D w N := by
  unfold polynomialInClosure
  rw [chart_inverse_global, coordinateInClosure_global, c.apply_symm_apply]

private theorem coreValue_global (a : S.core.A) :
    completedCoreValue h27 D S w
      (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w) a) =
      sourceFunctionValue h27 D S w (algebraMap S.core.A (CoreFunctions h27 D S) a) := by
  change GateBLocalNormalization.completedValue h27 D S w
    ((coreCoordinateBaseChange h27 D S w).symm
      (coreCoordinateBaseChange h27 D S w (1 ⊗ₜ[WholeField D] a))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact GateBLocalNormalization.completedValue_original h27 D S w a

private theorem rational_fraction (f : CoreFunctions h27 D S) :
    f = algebraMap S.core.A (CoreFunctions h27 D S)
        (c.symm (rationalCoordinate h27 D S c f).num) /
      algebraMap S.core.A (CoreFunctions h27 D S)
        (c.symm (rationalCoordinate h27 D S c f).denom) := by
  apply (rationalCoordinate h27 D S c).injective
  rw [map_div₀]
  simp only [rationalCoordinate, IsFractionRing.algEquivOfAlgEquiv_algebraMap,
    c.apply_symm_apply]
  exact (RatFunc.num_div_denom _).symm

/-- The normalized fraction is the WHOLE original function value, not point evaluation. -/
theorem rationalValue_global (f : CoreFunctions h27 D S) :
    rationalValue h27 D S c w
      ((rationalCoordinate h27 D S c f).num.map (finiteValue D w))
      ((rationalCoordinate h27 D S c f).denom.map (finiteValue D w)) =
      sourceFunctionValue h27 D S w f := by
  unfold rationalValue
  rw [chart_inverse_global, chart_inverse_global, coreValue_global, coreValue_global, ← map_div₀]
  exact congrArg (sourceFunctionValue h27 D S w) (rational_fraction h27 D S c f).symm

private theorem function_constant {f : CoreFunctions h27 D S} {a : WholeField D}
    (h : rationalCoordinate h27 D S c f = RatFunc.C a) :
    sourceFunctionValue h27 D S w f = algebraMap Kw Ω (finiteValue D w a) := by
  have hf : f = algebraMap (WholeField D) (CoreFunctions h27 D S) a := by
    apply (rationalCoordinate h27 D S c).injective
    rw [h]
    exact ((rationalCoordinate h27 D S c).commutes a).symm
  rw [hf]
  change originalClosureEquiv h27 D w
    (LocalSourceAssemblyCoreFunctionLocalization.functionValue h27 D S w
      (algebraMap (WholeField D) (CoreFunctions h27 D S) a)) = _
  rw [LocalSourceAssemblyCoreFunctionLocalization.functionValue_constants]
  exact (originalClosureEquiv h27 D w).commutes _

/-- ALL local critical points and the complete number-field-defined divisor
support satisfy the genuine local κ-coric conditions. -/
theorem kappaCoric_localization (f : CoreFunctions h27 D S)
    (hf : KappaCoric h27 D S c f) :
    LocalKappaCoric h27 D S c w (sourceFunctionValue h27 D S w f) := by
  classical
  let r := rationalCoordinate h27 D S c f
  have hr : r ≠ 0 := fun hz => hf.1
    ((rationalCoordinate h27 D S c).injective (hz.trans (map_zero _).symm))
  refine ⟨r.num.map (finiteValue D w), r.denom.map (finiteValue D w),
    ?_, ?_, ?_, (rationalValue_global h27 D S c w f).symm, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.map_ne_zero (RatFunc.num_ne_zero hr)
  · exact Polynomial.map_ne_zero r.denom_ne_zero
  · exact (RatFunc.isCoprime_num_denom r).map (Polynomial.mapRingHom (finiteValue D w))
  · simpa only [Polynomial.natDegree_map, avoidsCusp, r] using hf.2.1
  · intro x hx
    apply support_algebraic h27 D S c w f
    rw [mem_finiteDivisorSupport h27 D S c w f hf.1]
    simpa only [polynomialInClosure_global, numeratorAt, denominatorAt, r] using hx
  · intro hn
    have hg : ¬ ∃ a : WholeField D, r = RatFunc.C a := by
      rintro ⟨a, ha⟩
      exact hn ⟨finiteValue D w a, function_constant h27 D S c w ha⟩
    obtain ⟨hp, hz⟩ := hf.2.2.1 hg
    constructor
    · simpa only [polynomialInClosure_global, denominatorAt, r] using
        onePole_preserved h27 D S c w hp
    · simpa only [polynomialInClosure_global, numeratorAt, r] using
        twoZeros_preserved h27 D S c w hz
  · intro x hx hc
    letI := hx
    simpa only [polynomialInClosure_global, numeratorAt, denominatorAt, r] using
      LocalSourceAssemblyCoreCriticalDescent.local_coric_critical_values h27 D S w c f hf x hc

/-- EVERY original coric root localizes with its exact marked power equation. -/
theorem infinityCoric_localization {x : Closure h27 D S}
    (hx : InfinityCoric h27 D S c x) :
    LocalInfinityCoric h27 D S c w (sourceClosureValue h27 D S w x) := by
  obtain ⟨n, hn, f, hf, he⟩ := hx
  exact ⟨n, hn, sourceFunctionValue h27 D S w f,
    kappaCoric_localization h27 D S c w f hf,
    sourceClosureValue_root h27 D S w n x f he⟩

end Iut.SourceFaithful.GateBLocalCoricPreservation
#print axioms Iut.SourceFaithful.GateBLocalCoricPreservation.rationalValue_global
#print axioms Iut.SourceFaithful.GateBLocalCoricPreservation.kappaCoric_localization
#print axioms Iut.SourceFaithful.GateBLocalCoricPreservation.infinityCoric_localization
