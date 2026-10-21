import GateBMarkedSchemePullback

/-! The actual marked compositum pullback for EVERY original global-core cover
and fiber point, over the ORIGINAL local underlined source. All coordinate
values are retained; source-scheme and normality inputs are derived. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
universe u
namespace Iut.SourceFaithful.GateBOriginalMarkedPullback
open AffOrbicurve IntermediateField Iut.Anabelian
open GateBCompletedCoverEtale GateBNormalizedCoreMultiplicity GateBMarkedSchemePullback

/-- Exact marked fields and the ordinary-scheme pullback output. -/
def MarkedPullback
    {k K Ω : Type u} [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [IsAlgClosed Ω] [CharZero k]
    (C X : AffOrbicurve k) (φX : Hom X C)
    (CL A : AffOrbicurve K) (φA : Hom A CL) (z : Ω)
    (Lg : IntermediateField (K₀ k z) Ω) (Ll : IntermediateField (K₀ K z) Ω)
    (ψg : C.A ≃ₐ[k] coordRing k z Lg) (ψl : CL.A ≃ₐ[K] coordRing K z Ll)
    (valueX : X.A →ₐ[k] Ω) (valueA : A.A →ₐ[K] Ω) : Prop :=
  ∃ (LX : IntermediateField (K₀ k z) Ω) (_ : FiniteDimensional (K₀ k z) LX)
    (hX : Lg ≤ LX) (ψX : X.A ≃ₐ[k] coordRing k z LX)
    (LA : IntermediateField (K₀ K z) Ω) (_ : FiniteDimensional (K₀ K z) LA)
    (hA : Ll ≤ LA) (ψA : A.A ≃ₐ[K] coordRing K z LA),
    (∀ b, ψX (φX.f (ψg.symm b)) = ringMap z hX b) ∧
    (∀ a, ((ψX a : LX) : Ω) = valueX a) ∧
    (∀ b, ψA (φA.f (ψl.symm b)) = ringMap z hA b) ∧
    (∀ a, ((ψA a : LA) : Ω) = valueA a) ∧
    SchemePullback z LA (completedField (K := K) z LX)
      (transportMultiplicity ψA.toRingEquiv A.mult)
      (completedMultiplicity z LX (transportMultiplicity ψX.toRingEquiv X.mult))

open NumberField ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers LocalSourceAssemblyCoricLocalization
open LocalSourceAssemblyOriginalFunctionClosure GateBOriginalCoreNormalization
open GateBOriginalCoverNormalization GateBCompletedCoreNormalization
open GateBOriginalLocalCover GateBOriginalLocalValues GateBOriginalLocalNormalization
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

/-- The literal original local source as an affine orbicurve. -/
abbrev originalSource := Genuine.realize (localCurve h27 D w).E (localCurve h27 D w).level
  (localCurve h27 D w).M (localCurve h27 D w).pm

/-- Construct the marked local-source/global-cover pullback on the SAME closure.
The normalizations supplied here are the checked joint original normalizations. -/
theorem exists_originalMarkedPullback
    (z : Ω) (ht : Transcendental Kw z)
    (Lg : IntermediateField (K₀ (WholeField D) z) Ω)
    (Ll : IntermediateField (K₀ Kw z) Ω)
    [FiniteDimensional (K₀ (WholeField D) z) Lg] [FiniteDimensional (K₀ Kw z) Ll]
    (ψg : S.core.A ≃ₐ[WholeField D] coordRing (WholeField D) z Lg)
    (ψl : LocalCoreRing D w ≃ₐ[Kw] coordRing Kw z Ll)
    (hψg : ∀ a, ((ψg a : Lg) : Ω) = coreValue h27 D S w a)
    (hψl : ∀ a, ((ψl a : Ll) : Ω) = completedCoreValue h27 D S w a)
    (hl : Ll = completedField (K := Kw) z Lg)
    (X : Cover h27 D S) (t : Fiber h27 D S X) :
    MarkedPullback S.core X.curve X.toCore (GateBCoreMultiplicityTransport.LocalizedCore D w)
      (originalSource h27 D w) (originalLocalHom h27 D w) z Lg Ll ψg ψl
      (coverValue h27 D S w X t) (realizeValue (localCurve h27 D w)) := by
  obtain ⟨LX, hLX, hX, ψX, hXbase, hXvalue, hZ, heZ⟩ :=
    GateBOriginalCompletedCoverEtale.exists_originalCompletedCover
      h27 D S w z ht Lg Ll ψg ψl hψg hψl hl X t
  letI := hLX
  obtain ⟨LA, hLA, hA, ψA, hAbase, hAvalue⟩ :=
    exists_originalLocalNormalization h27 D S w z Ll ψl hψl
  letI := hLA
  letI : Normal (K₀ Kw z) Ω :=
    GateBOriginalLocalNormalClosure.normal_of_marked_source (localCurve h27 D w) z LA ψA hAvalue
  letI : FiniteDimensional (K₀ Kw z) (completedField (K := Kw) z LX) :=
    finiteDimensional_bc ht LX
  have heA := GateBNormalizedCoverEtale.normalized_etale
    (GateBCoreMultiplicityTransport.LocalizedCore D w) (originalSource h27 D w)
    (originalLocalHom h27 D w) z ht Ll LA hA ψl ψA hAbase
  have hpull := scheme_pullback z ht Ll LA (completedField (K := Kw) z LX) hA hZ
    (transportMultiplicity ψl.toRingEquiv (GateBCoreMultiplicityTransport.LocalizedCore D w).mult)
    (transportMultiplicity ψA.toRingEquiv (originalSource h27 D w).mult)
    (completedMultiplicity z LX (transportMultiplicity ψX.toRingEquiv X.curve.mult))
    (transported_mult_pos _ ψl.toRingEquiv) (transported_mult_finite _ ψl.toRingEquiv)
    (fun q => GateBOriginalLocalScheme.originalLocal_mult_one h27 D w (q.comap ψA.toRingHom))
    heA heZ
  exact ⟨LX, hLX, hX, ψX, LA, hLA, hA, ψA, hXbase, hXvalue, hAbase, hAvalue, hpull⟩

end Iut.SourceFaithful.GateBOriginalMarkedPullback
#print axioms Iut.SourceFaithful.GateBOriginalMarkedPullback.exists_originalMarkedPullback
