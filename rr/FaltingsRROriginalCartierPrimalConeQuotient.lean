import RequestProject.SerreLambda.CommonTwistCechComparison
import RequestProject.SerreLambda.S3BSerreCechTotal
import RequestProject.DRR.Divisor.ClosedUnitEpi
import RequestProject.ClosedImmersion.ProjectivePushforward
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import RequestProject.SerreLambda.S3BSerreLocalMap
import RequestProject.TwistGeneration.KernelSequences
import RequestProject.ClosedImmersion.ExactPushforward
import RequestProject.DRR.Divisor.NormLine
import RequestProject.SerreLambda.S3BSerreCechDifferential

/-! SOURCE ONLY / UNCOMPILED. The primal counterpart of the fixed dual
Cartier cone quotient. Every arrow is the actual common S3B augmentation,
original structure-sheaf restriction, or the standard mapping-cone arrow.
No homotopy, supported pairing, or scalar is supplied or selected. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open NumberField CochainComplex
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.ClosedImmersion ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {D : Scheme.{0}} (i : D ⟶ C.X) [IsClosedImmersion i]
  (hI : LocallyRankOne (immersionIdealSheaf i))
local notation "I" => immersionIdealSheaf i
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "PN" => space (𝓞 K) C.dimension
local notation "F" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "G" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "f" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion i)
local instance : IsClosedImmersion C.embedding := C.closed
local instance : (G).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C O (locallyRankOne_unit C.X)

/-- The original ideal row, with its actual structure-ring quotient. The
canonical pullback-unit iso is only used later to compare the supported
scalar receiver; it does not change this row's inclusion. -/
def originalCartierPrimalAmbientRow : ShortComplex (PN).Modules :=
  (ShortComplex.kernelSequence (C := C.X.Modules) (structureSheafMap i)).map
    (Scheme.Modules.pushforward C.embedding)

theorem originalCartierPrimalAmbientRow_shortExact :
    (originalCartierPrimalAmbientRow C i).ShortExact := by
  letI := structureSheafMap_epi i
  exact closedImmersion_pushforward_shortExact C.embedding _
    (kernelSequence_shortExact (structureSheafMap i))

/-- Its literal standard-cover Cech row, extended to integer degrees. -/
def originalCartierPrimalCechRow : ShortComplex (CochainComplex (ModuleCat (𝓞 K)) ℤ) :=
  (originalCartierPrimalAmbientRow C i).map
    (serreSheafCechFunctorZ (𝓞 K) C.dimension)

/-- The SAME common-to-unit total map used by the transpose cone. -/
abbrev originalCartierPrimalTotalArrow :=
  letI : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  commonTwistCechRight (𝓞 K) C.dimension F G f C.dimension_pos

/-- The strict square is the original augmentation square on every
nonnegative degree and the zero target in negative degrees. -/
theorem originalCartierPrimalAugmentation_square :
    letI : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    originalCartierPrimalTotalArrow C i hI ≫
      s3bAugmentation (𝓞 K) C.dimension G C.dimension_pos =
    commonTwistAugmentationCech (𝓞 K) C.dimension F G f C.dimension_pos ≫
      (originalCartierPrimalCechRow C i).f := by
  letI : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  apply HomologicalComplex.hom_ext
  intro k
  by_cases hk : k < 0
  · exact (s3bResolvedCech_isZero (𝓞 K) C.dimension G k (Or.inl hk)).eq_of_tgt _ _
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = (q : ℤ) := ⟨k.toNat, by omega⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (s3bResolvedCoordinates (𝓞 K) C.dimension G q q rfl).injective
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply,
      s3bAugmentation_f_coordinates]
    change s3bAugmentationNatLinear (𝓞 K) C.dimension G C.dimension_pos q
      (((commonTwistCechRight (𝓞 K) C.dimension F G f C.dimension_pos).f q).hom x) = _
    rw [commonTwistCechRight_augmentation]
    change moduleCechLinearMap f q
      (commonTwistAugmentationNatLinear (𝓞 K) C.dimension F G f C.dimension_pos q x) = _
    rw [← commonTwistAugmentationCech_coordinates]
    symm
    exact congrArg (fun g => g.hom
      (((commonTwistAugmentationCech (𝓞 K) C.dimension F G f C.dimension_pos).f q).hom x))
      (SerreCechTotalCoordinates.extendMap_f_hom
        ((serreSheafCechFunctor (𝓞 K) C.dimension).map f) q)

/-- The actual map of cones, with the original two augmentations. -/
def originalCartierPrimalConeRight :
    mappingCone (originalCartierPrimalTotalArrow C i hI) ⟶
      mappingCone (originalCartierPrimalCechRow C i).f :=
  letI : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  mappingCone.map (originalCartierPrimalTotalArrow C i hI)
    (originalCartierPrimalCechRow C i).f
    (commonTwistAugmentationCech (𝓞 K) C.dimension F G f C.dimension_pos)
    (s3bAugmentation (𝓞 K) C.dimension G C.dimension_pos)
    (originalCartierPrimalAugmentation_square C i hI)

/-- No quotient equivalence is selected: this is the standard cokernel
projection following the actual augmentation cone map. -/
def originalCartierPrimalConeQuotientTotal :
    mappingCone (originalCartierPrimalTotalArrow C i hI) ⟶
      (originalCartierPrimalCechRow C i).X₃ :=
  originalCartierPrimalConeRight C i hI ≫
    mappingCone.descShortComplex (originalCartierPrimalCechRow C i)

@[reassoc] theorem originalCartierPrimalConeQuotientTotal_inr :
    mappingCone.inr (originalCartierPrimalTotalArrow C i hI) ≫
      originalCartierPrimalConeQuotientTotal C i hI =
    s3bAugmentation (𝓞 K) C.dimension G C.dimension_pos ≫
      (originalCartierPrimalCechRow C i).g := by
  simp only [originalCartierPrimalConeQuotientTotal, originalCartierPrimalConeRight,
    mappingCone.map, Category.assoc, mappingCone.inr_desc, mappingCone.inr_desc_assoc,
    mappingCone.inr_descShortComplex]

theorem originalCartierPrimalConeQuotientTotal_inl (n : ℤ) :
    (mappingCone.inl (originalCartierPrimalTotalArrow C i hI)).v
        (n+1) n (by omega) ≫
      (originalCartierPrimalConeQuotientTotal C i hI).f n = 0 := by
  simp [originalCartierPrimalConeQuotientTotal, originalCartierPrimalConeRight,
    mappingCone.map, Category.assoc, HomComplex.Cochain.zero_cochain_comp_v]

/-- The original minus-projection triangle, not a new connecting map. -/
@[reassoc] theorem originalCartierPrimalConeRight_boundary :
    letI : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    originalCartierPrimalConeRight C i hI ≫
      (mappingCone.triangle (originalCartierPrimalCechRow C i).f).mor₃ =
    (mappingCone.triangle (originalCartierPrimalTotalArrow C i hI)).mor₃ ≫
      (commonTwistAugmentationCech (𝓞 K) C.dimension F G f C.dimension_pos)⟦(1 : ℤ)⟧' :=
  letI : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  (mappingCone.triangleMap (originalCartierPrimalTotalArrow C i hI)
    (originalCartierPrimalCechRow C i).f
    (commonTwistAugmentationCech (𝓞 K) C.dimension F G f C.dimension_pos)
    (s3bAugmentation (𝓞 K) C.dimension G C.dimension_pos)
    (originalCartierPrimalAugmentation_square C i hI)).comm₃.symm
end ArithCoh.Faltings.RiemannRochConstruction
