import GateBNativeMarkedInertia
import GateBQuotientKernel

/-! Close B1's ORIGINAL local-inertia application, retaining EVERY original
core cover/fiber coordinate. This does not construct the whole Gate B source
strip or replace rational/coric kappa-sol localization by ordinary core pi1. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
universe u
namespace Iut.SourceFaithful.GateBOriginalInertia
open NumberField AffOrbicurve Iut.Anabelian IntermediateField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers LocalSourceAssemblyCoricLocalization
open LocalSourceAssemblyOriginalFunctionClosure GateBOriginalCoreNormalization
open GateBOriginalCoverNormalization GateBLocalNormalization GateBJointCoreNormalization
open GateBCompletedCoverEtale GateBOriginalMarkedPullback GateBNativeMarkedInertia
open LocalGateBCoreRestriction GateBCoreLocalization
variable (h27 : CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)
local notation "Ω" => FunctionClosure h27 D w
local instance : Algebra (WholeField D) Kw := (finiteValue D w).toAlgebra
local instance : SMul (WholeField D) Kw := (finiteValue D w).toAlgebra.toSMul
local instance : Module (WholeField D) Kw := (finiteValue D w).toAlgebra.toModule
local instance : Algebra (WholeField D) Ω :=
  ((functionFieldBase h27 D w).comp (finiteValue D w)).toAlgebra
local instance : SMul (WholeField D) Ω :=
  (((functionFieldBase h27 D w).comp (finiteValue D w)).toAlgebra).toSMul
local instance : Module (WholeField D) Ω :=
  (((functionFieldBase h27 D w).comp (finiteValue D w)).toAlgebra).toModule
local instance : IsScalarTower (WholeField D) Kw Ω :=
  IsScalarTower.of_algebraMap_eq (R := WholeField D) (S := Kw) (A := Ω) fun _ => rfl

/-- Actual native inertia generators fix EVERY marked original cover coordinate. -/
theorem inertiaGenerator_fixes
    (σ : CurveGalois h27 D w)
    (hσ : σ.val ∈ Genuine.Sgen (localCurve h27 D w).E
      (localCurve h27 D w).level (localCurve h27 D w).M)
    (X : Cover h27 D S) (t : Fiber h27 D S X) (x : X.curve.A) :
    σ.val (sourceClosureValue h27 D S w (t.val x)) =
      sourceClosureValue h27 D S w (t.val x) := by
  obtain ⟨f, hf, hi⟩ := GateBGlobalNormalization.exists_polynomialNormalization h27 D S
  let z := sourceParameter h27 D S w f
  have ht : Transcendental Kw z := by
    change Transcendental Kw (coreValue h27 D S w (f Polynomial.X))
    rw [coreValue_source]
    exact originalParameter_transcendental h27 D S w f hf
  obtain ⟨Lg, hLg, ψg, Ll, hLl, ψl, hψg, hψl, hl⟩ :=
    exists_jointCoreNormalization h27 D S w f hf hi
  letI := hLg
  letI := hLl
  obtain ⟨LX, hLX, _, ψX, LA, hLA, _, ψA, _, hXvalue, _, hAvalue, hpull⟩ :=
    exists_originalMarkedPullback h27 D S w z ht Lg Ll ψg ψl hψg hψl hl X t
  letI := hLX
  letI := hLA
  letI : FiniteDimensional (K₀ Kw z) (completedField (K := Kw) z LX) :=
    finiteDimensional_bc ht LX
  have hx : coverValue h27 D S w X t x ∈ completedField (K := Kw) z LX := by
    apply constantsInclusion z LX
    rw [← hXvalue]
    exact (ψX x).val.property
  change σ.val (coverValue h27 D S w X t x) = coverValue h27 D S w X t x
  exact native_inertia_fixes_marked_field (localCurve h27 D w) z ht LA
    (completedField (K := Kw) z LX) ψA hAvalue
    (completedMultiplicity z LX
      (GateBNormalizedCoreMultiplicity.transportMultiplicity ψX.toRingEquiv X.curve.mult))
    (GateBOriginalLocalScheme.originalLocal_mult_one h27 D w) hpull σ hσ _ hx

/-- The ORIGINAL prequotient action kills every original inertia generator. -/
theorem prequotient_kills_generators
    (σ : CurveGalois h27 D w)
    (hσ : σ.val ∈ Genuine.SgenC (localCurve h27 D w).E
      (localCurve h27 D w).level (localCurve h27 D w).M) :
    prequotientCoreMap h27 D S w σ = 1 := by
  rw [Genuine.SgenC_of_charZero] at hσ
  exact (prequotient_eq_one_iff h27 D S w σ).mpr (inertiaGenerator_fixes h27 D S w σ hσ)

/-- B1 closing theorem: original curve inertia fixes all original core covers. -/
theorem original_inertia_fixes : InertiaFixesCoreCovers h27 D S w := by
  classical
  let H := Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level
    (localCurve h27 D w).M (localCurve h27 D w).pm
  let Gens := Genuine.SgenC (localCurve h27 D w).E (localCurve h27 D w).level
    (localCurve h27 D w).M
  letI : CompactSpace H := GaloisPi1.compactSpace_of_isClosed H
    (Genuine.isClosed_Hgp _ _ _ _)
  have hGH : Gens ⊆ H := by
    intro σ hσ
    dsimp only [Gens] at hσ
    rw [Genuine.SgenC_of_charZero] at hσ
    refine ⟨1, Or.inl rfl, ?_⟩
    simpa only [one_smul] using hσ.1
  have hk := GateBQuotientKernel.kernel_le_ker H Gens hGH
    (prequotientCoreMap h27 D S w) (prequotientCoreMap_continuous h27 D S w)
    (prequotient_kills_generators h27 D S w)
  intro σ hσ
  apply (prequotient_eq_one_iff h27 D S w σ).mp
  exact hk ((QuotientGroup.eq_one_iff σ).mp hσ)

/-- B1 ORIGINAL ordinary core localization, with the original continuous
prequotient square; no geometric fixedness premise remains. -/
theorem original_coreLocalization : HasCoreLocalization h27 D S w :=
  (hasCoreLocalization_iff h27 D S w).mpr (original_inertia_fixes h27 D S w)

end Iut.SourceFaithful.GateBOriginalInertia
#print axioms Iut.SourceFaithful.GateBOriginalInertia.inertiaGenerator_fixes
#print axioms Iut.SourceFaithful.GateBOriginalInertia.original_coreLocalization
