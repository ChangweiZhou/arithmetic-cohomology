module

public import RequestProject.TwistGeneration.ArithmeticTwistResolution
public import RequestProject.ProjectiveTwists.PNTwistP1Regressions

/-!
# Actual-sheaf regressions for finite twist generation

These examples instantiate the constructed presentations, kernels, partial
resolutions, and Mathlib cohomology sequences. The one-generator example uses
one copy of the same twist; its nonpositive-degree specialization is an actual
`FiniteTwistPresentation`. The nontrivial kernel is exhibited by a nonzero
morphism into the categorical kernel, not assumed nonzero.

This module is prepared for the post-integration acceptance run. Its presence
alone is not a claim that a fresh compiler check or the full build has passed.
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory Limits AlgebraicGeometry
open ArithCoh.Projective ArithCoh.P1Geom ArithCoh.Curves

local instance regressionsHasSheafify (X : Scheme.{0}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{0})
local instance regressionsHasWeakSheafify (X : Scheme.{0}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance regressionsHasWeakSheafifyOver (X : Scheme.{0}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance regressionsLocallyBijectiveOver (X : Scheme.{0}) (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{0} :=
  inferInstance

namespace ArithCoh.TwistGeneration.Regressions
variable (R : Type) [CommRing R] (N : ℕ)

/-! ## One actual canonical twist -/

/-- One copy of the canonical `O(n)` is canonically the same sheaf. -/
def singleTwistIso (n : ℤ) :
    twistSum R N (fun _ : Fin 1 => n) ≅ PNTwist R N n :=
  coproductUniqueIso (fun _ : Fin 1 => PNTwist R N n)

/-- Finite presentation comes from the proved finite-sum presentation. -/
instance canonicalTwist_isFinitePresentation (n : ℤ) :
    (PNTwist R N n).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation (space R N).ringCatSheaf).prop_of_iso
    (singleTwistIso R N n)
    (inferInstanceAs ((twistSum R N (fun _ : Fin 1 => n)).IsFinitePresentation))

/-- For `n = -m`, the one-generator isomorphism has exactly the required
nonpositive twist-sum presentation format. -/
def singleNegativeTwistPresentation (m : ℕ) :
    FiniteTwistPresentation R N (PNTwist R N (-(m : ℤ))) where
  degree := m
  rank := 1
  map := (singleTwistIso R N (-(m : ℤ))).hom
  epi := inferInstanceAs (Epi (singleTwistIso R N (-(m : ℤ))).hom)

@[simp] theorem singleNegativeTwistPresentation_rank (m : ℕ) :
    (singleNegativeTwistPresentation R N m).rank = 1 := rfl

@[simp] theorem singleNegativeTwistPresentation_degree (m : ℕ) :
    (singleNegativeTwistPresentation R N m).degree = m := rfl

/-- This genuine one-generator presentation has zero categorical kernel. -/
theorem singleNegativeTwistPresentation_kernel_isZero (m : ℕ) :
    IsZero (kernel (singleNegativeTwistPresentation R N m).map) := by
  change IsZero (kernel (singleTwistIso R N (-(m : ℤ))).hom)
  exact isZero_kernel_of_mono _

/-- Its actual kernel row is short exact. -/
theorem singleNegativeTwistPresentation_shortExact (m : ℕ) :
    (ShortComplex.kernelSequence (singleNegativeTwistPresentation R N m).map).ShortExact :=
  kernelSequence_shortExact _

/-! ## The actual mixed finite sum `O ⊕ O(-1)` -/

/-- The two distinct degrees of the mixed finite sum. -/
def mixedDegrees : Bool → ℤ
  | false => 0
  | true => -1

/-- An actual coproduct of the two canonical twists. -/
def mixedTwists : (space R N).Modules := twistSum R N mixedDegrees

instance mixedTwists_isFinitePresentation : (mixedTwists R N).IsFinitePresentation :=
  inferInstanceAs ((twistSum R N mixedDegrees).IsFinitePresentation)

/-- The actual inclusion of the degree-zero summand. -/
def mixedZeroInclusion : PNTwist R N 0 ⟶ mixedTwists R N :=
  twistSumι R N mixedDegrees false

/-- The actual inclusion of the degree-minus-one summand. -/
def mixedNegativeInclusion : PNTwist R N (-1) ⟶ mixedTwists R N :=
  twistSumι R N mixedDegrees true

/-- The split epimorphism `O ⊕ O(-1) → O`. -/
def mixedProjection : mixedTwists R N ⟶ PNTwist R N 0 :=
  twistSumDesc R N mixedDegrees (fun b => by
    cases b
    · exact 𝟙 _
    · exact 0)

/-- The other projection, used to detect a genuine nonzero kernel element. -/
def mixedNegativeProjection : mixedTwists R N ⟶ PNTwist R N (-1) :=
  twistSumDesc R N mixedDegrees (fun b => by
    cases b
    · exact 0
    · exact 𝟙 _)

@[reassoc (attr := simp)] theorem mixedZeroInclusion_projection :
    mixedZeroInclusion R N ≫ mixedProjection R N = 𝟙 _ := by
  simp [mixedZeroInclusion, mixedProjection, mixedDegrees]

@[reassoc (attr := simp)] theorem mixedNegativeInclusion_projection_zero :
    mixedNegativeInclusion R N ≫ mixedProjection R N = 0 := by
  simp [mixedNegativeInclusion, mixedProjection]

@[reassoc (attr := simp)] theorem mixedNegativeInclusion_projection :
    mixedNegativeInclusion R N ≫ mixedNegativeProjection R N = 𝟙 _ := by
  simp [mixedNegativeInclusion, mixedNegativeProjection, mixedDegrees]

instance mixedProjection_epi : Epi (mixedProjection R N) :=
  (show SplitEpi (mixedProjection R N) from
    { section_ := mixedZeroInclusion R N
      id := mixedZeroInclusion_projection R N }).epi

/-- The degree-minus-one inclusion factors through the actual categorical kernel. -/
def mixedKernelWitness : PNTwist R N (-1) ⟶ kernel (mixedProjection R N) :=
  kernel.lift (mixedProjection R N) (mixedNegativeInclusion R N)
    (mixedNegativeInclusion_projection_zero R N)

@[reassoc (attr := simp)] theorem mixedKernelWitness_ι :
    mixedKernelWitness R N ≫ kernel.ι (mixedProjection R N) = mixedNegativeInclusion R N :=
  kernel.lift_ι _ _ _

/-- A nontrivial base gives a nonzero identity on every canonical P1 twist,
as witnessed by the actual chart section with polynomial coordinate one. -/
theorem canonicalP1Twist_id_ne_zero [Nontrivial R] (n : ℤ) :
    𝟙 (PNTwist R 1 n) ≠ 0 := by
  intro h
  let e := PNTwistP1SecZero R n
  have hs := congrArg (fun f : PNTwist R 1 n ⟶ PNTwist R 1 n =>
    f.app (U₀ R) (e.symm (1 : Polynomial R))) h
  change e.symm (1 : Polynomial R) = 0 at hs
  have h10 : (1 : Polynomial R) = 0 := calc
    1 = e (e.symm 1) := (e.apply_symm_apply 1).symm
    _ = e 0 := congrArg e hs
    _ = 0 := e.map_zero
  exact one_ne_zero h10

/-- The kernel is provably nonzero; nontriviality is a conclusion. -/
theorem mixedKernel_not_isZero [Nontrivial R] :
    ¬ IsZero (kernel (mixedProjection R 1)) := by
  intro h
  have hw : mixedKernelWitness R 1 = 0 := h.eq_zero_of_tgt _
  have hi : mixedNegativeInclusion R 1 = 0 := by
    rw [← mixedKernelWitness_ι R 1, hw, zero_comp]
  apply canonicalP1Twist_id_ne_zero R (-1)
  calc
    𝟙 (PNTwist R 1 (-1)) =
        mixedNegativeInclusion R 1 ≫ mixedNegativeProjection R 1 :=
      (mixedNegativeInclusion_projection R 1).symm
    _ = 0 := by rw [hi, zero_comp]

theorem mixedProjection_shortExact :
    (ShortComplex.kernelSequence (mixedProjection R N)).ShortExact :=
  kernelSequence_shortExact _

/-- The nontrivial example uses the actual canonical base-linear Mathlib LES. -/
theorem mixedProjection_linearSequence_exact (q : ℕ) :
    (kernelCohomologyLinearSequence (baseHom (structureMap R N))
      (mixedProjection R N) q).Exact :=
  kernelCohomologyLinearSequence_exact _ _ _

/-! ## Constructed arbitrary-depth resolutions -/

section Noetherian
variable [IsNoetherianRing R]

/-- Apply the genuine construction to the actual `O(n)`, for every degree and depth. -/
theorem canonicalTwist_resolution_exact (n : ℤ) (d : ℕ) :
    (finiteTwistResolution R N (PNTwist R N n) d).Exact :=
  finiteTwistResolution_exact R N _ d

theorem canonicalTwist_resolution_row_shortExact (n : ℤ) (j : ℕ) :
    (resolutionShortExactRow R N (PNTwist R N n) j).ShortExact :=
  resolutionShortExactRow_shortExact R N _ j

theorem canonicalTwist_resolution_linearSequence_exact (n : ℤ) (j q : ℕ) :
    (resolutionCohomologyLinearSequence R N (PNTwist R N n) j q).Exact :=
  resolutionCohomologyLinearSequence_exact R N _ j q

/-- The target is the mixed actual coproduct; its presentation is constructed. -/
theorem mixedTwists_resolution_exact (d : ℕ) :
    (finiteTwistResolution R N (mixedTwists R N) d).Exact :=
  finiteTwistResolution_exact R N _ d

/-- No kernel finite-presentation hypothesis is supplied. -/
instance mixedKernel_isFinitePresentation :
    (kernel (mixedProjection R N)).IsFinitePresentation :=
  twistSum_kernel_isFinitePresentation R N mixedDegrees (mixedProjection R N)

/-- The constructed procedure is reapplied to the concrete kernel. -/
theorem mixedKernel_resolution_exact (d : ℕ) :
    (finiteTwistResolution R N (kernel (mixedProjection R N)) d).Exact :=
  finiteTwistResolution_exact R N _ d

/-! ## Existing N=1 line-bundle objects and degrees -/

/-- Transport the proved finite presentation to the established `P1Twist`. -/
instance legacyP1Twist_isFinitePresentation (n : ℤ) :
    SheafOfModules.IsFinitePresentation
      (R := (space R 1).ringCatSheaf) (P1Twist R n) :=
  (SheafOfModules.isFinitePresentation (space R 1).ringCatSheaf).prop_of_iso
    (PNTwist_p1_iso R n)
    (inferInstanceAs ((PNTwist R 1 n).IsFinitePresentation))

/-- The same construction genuinely accepts the established P1 line-bundle sheaves. -/
theorem legacyP1Twist_resolution_exact (n : ℤ) (d : ℕ) :
    (finiteTwistResolution R 1 (P1Twist R n) d).Exact :=
  finiteTwistResolution_exact R 1 _ d

/-- The constructed canonical presentation map transports along the actual P1 comparison. -/
def p1ComparedPresentationMap (n : ℤ) :
    resolutionTerm R 1 (PNTwist R 1 n) 0 ⟶ P1Twist R n :=
  resolutionπ R 1 (PNTwist R 1 n) 0 ≫ (PNTwist_p1_iso R n).hom

instance p1ComparedPresentationMap_epi (n : ℤ) : Epi (p1ComparedPresentationMap R n) := by
  dsimp [p1ComparedPresentationMap]
  infer_instance

theorem p1ComparedPresentationMap_shortExact (n : ℤ) :
    (ShortComplex.kernelSequence (p1ComparedPresentationMap R n)).ShortExact :=
  kernelSequence_shortExact _

/-- Explicitly retain all six degrees already covered by the P1 section regressions. -/
theorem p1_six_degrees_resolution_exact (d : ℕ) :
    (finiteTwistResolution R 1 (P1Twist R 0) d).Exact ∧
    (finiteTwistResolution R 1 (P1Twist R (-1)) d).Exact ∧
    (finiteTwistResolution R 1 (P1Twist R (-2)) d).Exact ∧
    (finiteTwistResolution R 1 (P1Twist R 1) d).Exact ∧
    (finiteTwistResolution R 1 (P1Twist R 2) d).Exact ∧
    (finiteTwistResolution R 1 (P1Twist R (-4)) d).Exact :=
  ⟨legacyP1Twist_resolution_exact R 0 d, legacyP1Twist_resolution_exact R (-1) d,
    legacyP1Twist_resolution_exact R (-2) d, legacyP1Twist_resolution_exact R 1 d,
    legacyP1Twist_resolution_exact R 2 d, legacyP1Twist_resolution_exact R (-4) d⟩

end Noetherian

/-- A concrete arithmetic-base instance with a genuinely nonzero kernel and
three constructed presentation stages (`d = 2`). -/
theorem integerMixedKernel_regression :
    ¬ IsZero (kernel (mixedProjection ℤ 1)) ∧
      (finiteTwistResolution ℤ 1 (kernel (mixedProjection ℤ 1)) 2).Exact :=
  ⟨mixedKernel_not_isZero ℤ, mixedKernel_resolution_exact ℤ 1 2⟩

end ArithCoh.TwistGeneration.Regressions
