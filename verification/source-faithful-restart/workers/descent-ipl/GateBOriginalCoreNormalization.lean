import GateBMarkedNormalization

/-! Normalize the actual descended core INSIDE the same original source closure.
All coordinate values and the actual completion are retained. This is a geometric
adapter for Gate B1; no inertia-fixedness or full source diagram is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
universe u
namespace Iut.SourceFaithful.GateBOriginalCoreNormalization
open NumberField Polynomial Iut.Anabelian AffOrbicurve IntermediateField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open LocalSourceAssemblyOriginalFunctionClosure GateBLocalNormalization

theorem normalized_of_polynomial
    {k Ω A : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [CommRing A] [IsDomain A] [Algebra k A] [IsIntegrallyClosed A]
    [Algebra.FiniteType k A]
    (ι : A →ₐ[k] Ω) (hι : Function.Injective ι)
    (f : Polynomial k →ₐ[k] A) (hf : Function.Injective f)
    (hi : f.toRingHom.IsIntegral) (hz : Transcendental k (ι (f X))) :
    ∃ (L : IntermediateField (K₀ k (ι (f X))) Ω)
      (_ : FiniteDimensional (K₀ k (ι (f X))) L)
      (ψ : A ≃ₐ[k] coordRing k (ι (f X)) L),
      ∀ a, ((ψ a : L) : Ω) = ι a := by
  let z := ι (f X)
  let e := coordRingBotEquiv hz
  let g := f.comp e.symm.toAlgHom
  have hg : Function.Injective g := hf.comp e.symm.injective
  have hgi : g.toRingHom.IsIntegral :=
    (e.symm.toRingHom.isIntegral_of_surjective e.symm.surjective).trans _ _ hi
  have hcomp : ι.comp f = aeval z := by
    ext
    simp only [AlgHom.comp_apply, aeval_X]
    rfl
  have hgvalue : ∀ b, ι (g b) = coordRingVal z b := by
    intro b
    change (ι.comp f) (e.symm b) = coordRingVal z b
    rw [hcomp]
    calc
      aeval z (e.symm b) = coordRingVal z (e (e.symm b)) :=
        (coe_coordRingBotEquiv hz (e.symm b)).symm
      _ = coordRingVal z b := congrArg (coordRingVal z) (e.apply_symm_apply b)
  obtain ⟨L, hL, _, ψ, _, hψ⟩ :=
    GateBMarkedNormalization.exists_marked_coordRing z A g hg hgi ι hι hgvalue
  exact ⟨L, hL, ψ, hψ⟩

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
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

/-- The existing original whole closure localization as a scalar-compatible map. -/
def closureValueAlgHom : Closure h27 D S →ₐ[WholeField D] Ω :=
  { sourceClosureValue h27 D S w with
    commutes' := sourceClosureValue_constants h27 D S w }

/-- The actual global core coordinate values in that same closure. -/
def coreValue : S.core.A →ₐ[WholeField D] Ω :=
  (closureValueAlgHom h27 D S w).comp (genericPoint h27 D S)

theorem coreValue_source (a : S.core.A) :
    coreValue h27 D S w a = sourceFunctionValue h27 D S w
      (algebraMap S.core.A (CoreFunctions h27 D S) a) := by
  change sourceClosureValue h27 D S w (algebraMap S.core.A (Closure h27 D S) a) = _
  rw [IsScalarTower.algebraMap_apply S.core.A (CoreFunctions h27 D S) (Closure h27 D S)]
  exact sourceClosureValue_base h27 D S w _

theorem coreValue_injective : Function.Injective (coreValue h27 D S w) := by
  intro a b hab
  rw [coreValue_source, coreValue_source] at hab
  exact (IsFractionRing.injective S.core.A (CoreFunctions h27 D S))
    ((sourceFunctionValue h27 D S w).injective hab)

set_option maxHeartbeats 1000000 in
/-- Actual finite normalization of the global core, preserving EVERY original
coordinate value, with parameter still transcendental over the completion. -/
theorem exists_originalCoreNormalization
    (f : Polynomial (WholeField D) →ₐ[WholeField D] S.core.A)
    (hf : Function.Injective f) (hi : f.toRingHom.IsIntegral) :
    ∃ (z : Ω) (_ : Transcendental Kw z)
      (L : IntermediateField (K₀ (WholeField D) z) Ω)
      (_ : FiniteDimensional (K₀ (WholeField D) z) L)
      (ψ : S.core.A ≃ₐ[WholeField D] coordRing (WholeField D) z L),
      ∀ a, ((ψ a : L) : Ω) = coreValue h27 D S w a := by
  let z : Ω := coreValue h27 D S w (f X)
  have hzK : Transcendental Kw z := by
    dsimp only [z]
    rw [coreValue_source]
    exact originalParameter_transcendental h27 D S w f hf
  have hz : Transcendental (WholeField D) z :=
    hzK.restrictScalars (finiteValue D w).injective
  obtain ⟨L, hL, ψ, hψ⟩ := normalized_of_polynomial
    (coreValue h27 D S w) (coreValue_injective h27 D S w) f hf hi hz
  exact ⟨z, hzK, L, hL, ψ, hψ⟩

end Iut.SourceFaithful.GateBOriginalCoreNormalization
#print axioms Iut.SourceFaithful.GateBOriginalCoreNormalization.coreValue_source
#print axioms Iut.SourceFaithful.GateBOriginalCoreNormalization.exists_originalCoreNormalization
