import GateBCompletedCoverEtale

/-! Apply completed-cover construction to EVERY ORIGINAL cover and marked
fiber point in the SAME closure. No completed cover, inertia action or field
identification is postulated. The result is still upstream of local pullback. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
universe u
namespace Iut.SourceFaithful.GateBOriginalCompletedCoverEtale
open AffOrbicurve IntermediateField GateBCompletedCoverEtale GateBNormalizedCoreMultiplicity

/-- Exact output of marked original-cover completion. -/
def MarkedCompletedCover
    {k K Ω B : Type u} [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [IsAlgClosed Ω] [CharZero k] [CommRing B] [Algebra K B]
    (C X : AffOrbicurve k) (φ : Hom X C) (z : Ω)
    (Lg : IntermediateField (K₀ k z) Ω) (Ll : IntermediateField (K₀ K z) Ω)
    (ψg : C.A ≃ₐ[k] coordRing k z Lg) (ψl : B ≃ₐ[K] coordRing K z Ll)
    (value : X.A →ₐ[k] Ω) (mL : Ideal B → ℕ) : Prop :=
  ∃ (LX : IntermediateField (K₀ k z) Ω) (_ : FiniteDimensional (K₀ k z) LX)
    (h : Lg ≤ LX) (ψX : X.A ≃ₐ[k] coordRing k z LX),
    (∀ b, ψX (φ.f (ψg.symm b)) = ringMap z h b) ∧
    (∀ a, ((ψX a : LX) : Ω) = value a) ∧
    ∃ hlocal : Ll ≤ completedField (K := K) z LX,
      ∀ (q : Ideal (coordRing K z (completedField (K := K) z LX))), q.IsMaximal →
        (letI := algRing z hlocal; q.ramificationIdx (coordRing K z Ll)) *
          completedMultiplicity z LX (transportMultiplicity ψX.toRingEquiv X.mult) q =
          transportMultiplicity ψl.toRingEquiv mL (q.comap (ringMap z hlocal))

open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers LocalSourceAssemblyCoricLocalization
open LocalSourceAssemblyOriginalFunctionClosure LocalSourceAssemblyNativeCoreBaseChange
open GateBOriginalCoreNormalization GateBOriginalCoverNormalization GateBCompletedCoreNormalization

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

/-- Completed étale equation for EVERY actual original cover/fiber point, using
only the joint marked core normalization already constructed from the source. -/
theorem exists_originalCompletedCover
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
    MarkedCompletedCover S.core X.curve X.toCore z Lg Ll ψg ψl
      (coverValue h27 D S w X t) (GateBCoreMultiplicityTransport.LocalizedCore D w).mult := by
  obtain ⟨LX, hLX, h, ψX, hbase, hvalue⟩ :=
    exists_originalCoverNormalization h27 D S w z Lg ψg hψg X t
  letI := hLX
  have htk : Transcendental (WholeField D) z := ht.restrictScalars (finiteValue D w).injective
  have he := GateBNormalizedCoverEtale.normalized_etale S.core X.curve X.toCore
    z htk Lg LX h ψg ψX hbase
  let h1 : ∀ x ∈ Lg, x ∈ Ll := coreInclusion z Lg Ll hl
  have hs := normalized_stabilizers h27 D S w z Lg Ll ψg ψl hψg hψl h1
  obtain ⟨hlocal, hlocal_etale⟩ := completed_etale z ht Lg LX Ll h hl
    (transportMultiplicity ψg.toRingEquiv S.core.mult)
    (transportMultiplicity ψX.toRingEquiv X.curve.mult)
    (transportMultiplicity ψl.toRingEquiv (GateBCoreMultiplicityTransport.LocalizedCore D w).mult)
    hs he
  exact ⟨LX, hLX, h, ψX, hbase, hvalue, hlocal, hlocal_etale⟩

end Iut.SourceFaithful.GateBOriginalCompletedCoverEtale
#print axioms Iut.SourceFaithful.GateBOriginalCompletedCoverEtale.exists_originalCompletedCover
