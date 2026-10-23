import LocalTemperedNativeCoverMarkedPoint
import ActualOriginalThetaConstantCoverComparison

/-!
# The original native coordinate/closure/valuation presentation square

Both existing native equivalences come from the SAME full original
characteristic-zero presentation equality. Eliminating this equality once
proves their scalar compatibility and preservation of the chosen generic
valuation. No new closure, rank-one valuation or analytic point is chosen.

Draft pending scoped verification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable
open NumberField Iut.Anabelian AffOrbicurve TemperedFundamentalGroups

namespace Iut.SourceFaithful.LocalTemperedNativeCoverPresentation

open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaConstantCoverPath

private theorem pair_cast_two {P : Type*} {T U : P → Type*} {x y : P}
    (h : x = y) (ht : T y = T x) (hu : U y = U x) (t : T y) (u : U y) :
    (⟨x, cast ht t, cast hu u⟩ : Σ p, T p × U p) = ⟨y,t,u⟩ := by
  subst y
  rfl

universe u
variable {k : Type u} [Field k] [CharZero k]

def ChartPair (C : Orbicurve k) :=
  Σ P : Σ Y : AffineOrbifold k, {f : Y.etalePi1 →* C.genuinePi1 // Continuous f},
    (P.1.Ω ≃ₐ[k] Genuine.Ω C.E) ×
      (P.1.R ≃ₐ[k] Pi1.Orbifold.CoordRing k (Genuine.xG C.E)
        (Genuine.geomField C.E C.level C.M))

def NativePair (C : Orbicurve k) : ChartPair C :=
  ⟨⟨Genuine.orbifold C.E C.level C.M C.pm,
      ((Genuine.etaleEquiv C.E C.level C.M C.pm).trans
        (Genuine.pi1EquivC C.E C.level C.M C.pm)).toMonoidHom,
      ((Genuine.etaleEquiv C.E C.level C.M C.pm).trans
        (Genuine.pi1EquivC C.E C.level C.M C.pm)).continuous⟩,
    AlgEquiv.refl, AlgEquiv.refl⟩

def ScalarSquare (C : Orbicurve k) (S : ChartPair C) : Prop :=
  ∀ a : S.1.1.R, S.2.1 (algebraMap S.1.1.R S.1.1.Ω a) =
    algebraMap (Pi1.Orbifold.CoordRing k (Genuine.xG C.E)
      (Genuine.geomField C.E C.level C.M)) (Genuine.Ω C.E) (S.2.2 a)

def ValuationSquare (C : Orbicurve k) (O : ValuationSubring k) (S : ChartPair C) : Prop :=
  ((Genuine.orbifold C.E C.level C.M C.pm).V O).comap S.2.1.toRingHom = S.1.1.V O

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D)

/-- Both ORIGINAL equivalences retain the full same presentation and its
comparison proof; the equality is not inferred from unrelated field isos. -/
theorem native_pair :
    (⟨(localCurve h27 D w).temperedPresentation,
        nativeOmegaEquiv h27 D w, nativeCoordinateEquiv h27 D w⟩ :
      ChartPair (localCurve h27 D w)) = NativePair (localCurve h27 D w) := by
  unfold nativeOmegaEquiv nativeCoordinateEquiv NativePair
  exact pair_cast_two (Orbicurve.temperedPresentation_of_charZero (localCurve h27 D w))
    _ _ (AlgEquiv.refl _) (AlgEquiv.refl _)

/-- The SAME generic point of the original native coordinate ring. -/
theorem native_scalar_square (a : (nativeAffine h27 D w).R) :
    nativeOmegaEquiv h27 D w (algebraMap (nativeAffine h27 D w).R
      (nativeAffine h27 D w).Ω a) =
    algebraMap (NativeCoordinateRing h27 D w) (FunctionClosure h27 D w)
      (nativeCoordinateEquiv h27 D w a) := by
  revert a
  change ScalarSquare (localCurve h27 D w)
    ⟨(localCurve h27 D w).temperedPresentation,
      nativeOmegaEquiv h27 D w, nativeCoordinateEquiv h27 D w⟩
  rw [native_pair]
  intro a
  rfl

/-- The ORIGINAL extending valuation is transported by the same equality,
without a norm or rank-one assumption on the generic valuation. -/
theorem native_valuation_comap (O : ValuationSubring (K h27 D w)) :
    ((Genuine.orbifold (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M (localCurve h27 D w).pm).V O).comap
        (nativeOmegaEquiv h27 D w).toRingHom = (nativeAffine h27 D w).V O := by
  change ValuationSquare (localCurve h27 D w) O
    ⟨(localCurve h27 D w).temperedPresentation,
      nativeOmegaEquiv h27 D w, nativeCoordinateEquiv h27 D w⟩
  rw [native_pair]
  ext a
  rfl

end Iut.SourceFaithful.LocalTemperedNativeCoverPresentation

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverPresentation.native_pair
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverPresentation.native_scalar_square
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverPresentation.native_valuation_comap
