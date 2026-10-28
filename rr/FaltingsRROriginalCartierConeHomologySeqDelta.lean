import FaltingsRROriginalCartierConeCycleNormalization
import FaltingsRROriginalCartierConePointDelta

/-! SOURCE ONLY / UNCOMPILED. The existing original seqDelta cycle
identity on arbitrary classes of the SAME two actual complexes. Only
surjectivity of homology-pi and the fixed inr cycle-class naturality are
used. The degree c = n-1 coordinate is retained as its actual eqToIso. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
local macro "coneSeqDeltaData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "c" => (C.codimension : ℤ)
local notation "n" => (C.dimension : ℤ)
local notation "Qσ" => (coneSeqDeltaData% originalPointCommonPolyData) C E σ
local notation "GQ" => (totG ℂ C.dimension Qσ (allSlots Qσ) (allSlots_ok Qσ)).complex
local notation "CP" => originalCartierTotalPrimalCone C E σ
local notation "CD" => originalCartierTotalDualCone C E σ
local notation "inrD" => mappingCone.inr (originalCartierTotalDualArrow C E σ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_separable C₀ E
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "ι" => arithmeticComplexSupportInclusion C₀ σ E
local notation "S0" => insertionSequence ι (complexLine C₀ σ O)
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app (complexLine C₀ σ O)) :=
  closedImmersion_unit_epi ι _ (complexLine_locallyRankOne C₀ σ O hO)
local notation "hs0" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app (complexLine C₀ σ O))

/-- The SECOND original cone adjoint on arbitrary actual homology classes.
The left input is precisely H(inr) y, with only the retained c = n-1
coordinate. The right input is precisely the actual primal quotient of x
inside the original insertion connecting map. -/
theorem originalCartierConeHomologyPairing_seqDelta
    (y : (GQ).homology c) (x : (CP).homology 0) :
    originalCartierConeHomologyPairing C E σ
      ((eqToIso (congrArg (CD).homology
        (show c=n-1 by have h := C.codimension_add_one; omega))).hom
        (homologyMap inrD c y)) x =
    originalPointSerrePairing1 C I E.cartier σ
      (originalCartierCommonDualTotalPointH0 C E σ y)
      ((originalCartierIdealPointKernel1 C E σ).symm
        (PointPair.seqδ φ S0 hs0 (originalCartierPrimalConeQuotientPointH0 C E σ x))) := by
  have cover (A : CochainComplex (ModuleCat ℂ) ℤ) (k : ℤ) (v : A.homology k) :
      ∃ z : A.X k, ∃ hz : A.d k (k+1) z = 0,
        originalCartierTotalCycleClass A k z hz = v := by
    obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.sc k).homologyπ).1 inferInstance v
    let z := (A.sc k).moduleCatCyclesIso.hom a
    refine ⟨z.val, by simpa using z.property, ?_⟩
    change (A.sc k).homologyπ
      ((A.sc k).moduleCatCyclesIso.inv ((A.sc k).moduleCatCyclesIso.hom a)) = _
    rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  obtain ⟨y, hy, rfl⟩ := cover GQ c y
  obtain ⟨x, hx, rfl⟩ := cover CP 0 x
  have hc : c=n-1 := by have h := C.codimension_add_one; omega
  have inr_class (k : ℤ) (hk : k=n-1)
      (v : (GQ).X k) (hv : (GQ).d k (k+1) v = 0) :
      originalCartierConeHomologyPairing C E σ
        ((eqToIso (congrArg (CD).homology hk)).hom
          (homologyMap inrD k (originalCartierTotalCycleClass GQ k v hv)))
        (originalCartierTotalCycleClass CP 0 x hx) =
      originalCartierTotalConePairing C E σ
        ((inrD).f (n-1) ((eqToIso (congrArg (GQ).X hk)).hom v)) x := by
    subst k
    simp only [eqToIso_refl, Iso.refl_hom, ModuleCat.id_apply]
    rw [originalCartierTotalCycleClass_map]
    apply originalCartierConeHomologyPairing_totalCycle C E σ _ _ x hx
    have hv' : (GQ).d (n-1) n v = 0 := by
      simpa only [show n-1+1=n by omega] using hv
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.Hom.comm,
      ModuleCat.comp_apply, hv', map_zero]
  rw [inr_class c hc y hy]
  have cast_eq (k : ℤ) (hk : k=n-1) (v : (GQ).X k) :
      (eqToIso (congrArg (GQ).X hk)).hom v =
        (by simpa only [hk.symm] using v : (GQ).X (n-1)) := by
    subst k
    rfl
  rw [cast_eq c hc y]
  exact originalCartierCone_originalPoint_seqDelta C E σ y hy x hx

end ArithCoh.Faltings.RiemannRochConstruction
