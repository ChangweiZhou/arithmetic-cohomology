module

public import RequestProject.SerreLambda.CommonTwistDualTargetNaturality
public import RequestProject.SerreLambda.CommonTwistDualTotalNaturality
public import RequestProject.SerreLambda.S3BSerreTruncationAffine

/-! The actual smart-truncation object and maps needed for the common Serre
roof of one original line-sheaf morphism. Quasi-isomorphisms of the actual
Čech totals are proved through affine evaluation and concentration, retaining
all original columns before truncation. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex Opposite NumberField
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.PNCoh
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
include hL
variable [((Scheme.Modules.pushforward C.embedding).obj L').IsFinitePresentation]
include hL'

local instance commonTwistSerreTruncation_closedImmersion : IsClosedImmersion C.embedding := C.closed

abbrev arithmeticCommonTwistDualComplex (hL : LocallyRankOne L)
    (hL' : LocallyRankOne L') (f : L ⟶ L') :=
  commonTwistDualSheafComplex (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)
    ((Scheme.Modules.pushforward C.embedding).obj L')
    ((Scheme.Modules.pushforward C.embedding).map f)

def arithmeticCommonTwistSerreTruncation :=
  serreNatTruncation (arithmeticCommonTwistDualComplex C L L' hL hL' f) C.codimension

def arithmeticCommonTwistSerreTruncationι :
    arithmeticCommonTwistSerreTruncation C L L' hL hL' f ⟶
      commonTwistDualTotalExtended (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f) :=
  serreNatTruncationι (arithmeticCommonTwistDualComplex C L L' hL hL' f) C.codimension

def arithmeticCommonTwistSerreTruncationLeft :
    s3bSerreTruncation C L ⟶ arithmeticCommonTwistSerreTruncation C L L' hL hL' f :=
  CochainComplex.truncLEMap (commonTwistDualSheafLeftZ (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)
    ((Scheme.Modules.pushforward C.embedding).obj L')
    ((Scheme.Modules.pushforward C.embedding).map f)) (C.codimension : ℤ)

def arithmeticCommonTwistSerreTruncationRight :
    s3bSerreTruncation C L' ⟶ arithmeticCommonTwistSerreTruncation C L L' hL hL' f :=
  CochainComplex.truncLEMap (commonTwistDualSheafRightZ (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)
    ((Scheme.Modules.pushforward C.embedding).obj L')
    ((Scheme.Modules.pushforward C.embedding).map f)) (C.codimension : ℤ)

section Affine
variable (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V)
  (a : Fin (C.dimension + 1)) (ha : V ≤ stdOpen (𝓞 K) C.dimension a)
local instance commonTwistSerreTruncation_evaluationAdditiveExplicit : Functor.Additive (C := (space (𝓞 K) C.dimension).Modules)
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)) where
  map_add := rfl
local instance commonTwistSerreTruncation_evaluationAdditive :
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).Additive where
  map_add := rfl

include hV a ha in
/-- Actual common affine Hom rows are exact outside the original regular
codimension, by the identity source comparison and the proved S3B result. -/
theorem arithmeticCommonTwistDual_affine_exactAt (q : ℕ) (hq : q ≠ C.codimension) :
    (((SheafOfModules.evaluation (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (arithmeticCommonTwistDualComplex C L L' hL hL' f)).ExactAt q := by
  let ψ := ((SheafOfModules.evaluation (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
    (ComplexShape.up ℕ)).map (commonTwistDualSheafLeft (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f))
  letI := commonTwistDualSheafLeft_evaluation_quasiIso (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)
    ((Scheme.Modules.pushforward C.embedding).obj L')
    ((Scheme.Modules.pushforward C.embedding).map f) V hV a ha
  exact (quasiIsoAt_iff_exactAt ψ q
    (s3bDualSheafSectionComplex_affine_exactAt_of_ne_codimension
      C.embedding L C.regularImmersion hL V hV q hq)).mp inferInstance

include hV a ha in
/-- Actual evaluation of the common integer extension retains concentration. -/
theorem arithmeticCommonTwistDualExtended_affine_exactAt (q : ℤ)
    (hq : q ≠ (C.codimension : ℤ)) :
    (((SheafOfModules.evaluation (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
      ((arithmeticCommonTwistDualComplex C L L' hL hL' f).extend ComplexShape.embeddingUpNat)).ExactAt q :=
  serreMapExtendedComplex_exactAt_of_ne
    (SheafOfModules.evaluation (space (𝓞 K) C.dimension).ringCatSheaf (op V))
    (arithmeticCommonTwistDualComplex C L L' hL hL' f) C.codimension
    (arithmeticCommonTwistDual_affine_exactAt C L L' hL hL' f V hV a ha) q hq

include hV a ha in
/-- The canonical common truncation inclusion is a quasi-isomorphism after
actual affine evaluation, by the original kernel and exactness criteria. -/
theorem arithmeticCommonTwistSerreTruncationι_affine_quasiIso :
    QuasiIso (((SheafOfModules.evaluation (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (arithmeticCommonTwistSerreTruncationι C L L' hL hL' f)) :=
  serreMappedTruncationι_quasiIso
    (SheafOfModules.evaluation (space (𝓞 K) C.dimension).ringCatSheaf (op V))
    (arithmeticCommonTwistDualComplex C L L' hL hL' f) C.codimension
    (fun q hq => arithmeticCommonTwistDualExtended_affine_exactAt C L L' hL hL' f
      V hV a ha q (by omega))
end Affine

/-- The actual standard-cover common truncation inclusion is a quasi-isomorphism. -/
theorem arithmeticCommonTwistSerreTruncationι_cech_quasiIso :
    QuasiIso (serreCechTotalMap (𝓞 K) C.dimension
      (arithmeticCommonTwistSerreTruncationι C L L' hL hL' f)) := by
  apply serreCechTotalMap_quasiIso_of_evaluation
  intro I hI
  obtain ⟨a, ha⟩ := hI
  exact arithmeticCommonTwistSerreTruncationι_affine_quasiIso C L L' hL hL' f
    (stdInter (𝓞 K) C.dimension I) (isAffineOpen_stdInter (R := 𝓞 K) ⟨a, ha⟩)
    a (Finset.inf_le ha)

/-- The left common dual total comparison is a quasi-isomorphism on the
actual cover, by the same affine Hom-row comparison. -/
theorem arithmeticCommonTwistDualSheafLeftZ_cech_quasiIso :
    QuasiIso (serreCechTotalMap (𝓞 K) C.dimension
      (commonTwistDualSheafLeftZ (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f))) := by
  apply serreCechTotalMap_quasiIso_of_evaluation
  intro I hI
  obtain ⟨a, ha⟩ := hI
  exact serreDualMapExtended_quasiIso
    (SheafOfModules.evaluation (space (𝓞 K) C.dimension).ringCatSheaf
      (op (stdInter (𝓞 K) C.dimension I))) _
    (commonTwistDualSheafLeft_evaluation_quasiIso (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)
      (stdInter (𝓞 K) C.dimension I) (isAffineOpen_stdInter (R := 𝓞 K) ⟨a, ha⟩)
      a (Finset.inf_le ha))

/-- The actual truncated left comparison is a quasi-isomorphism of Čech
totals, by its natural inclusion square and genuine two-of-three. -/
theorem arithmeticCommonTwistSerreTruncationLeft_cech_quasiIso :
    QuasiIso (serreCechTotalMap (𝓞 K) C.dimension
      (arithmeticCommonTwistSerreTruncationLeft C L L' hL hL' f)) := by
  let u := serreCechTotalMap (𝓞 K) C.dimension
    (arithmeticCommonTwistSerreTruncationLeft C L L' hL hL' f)
  let v := serreCechTotalMap (𝓞 K) C.dimension
    (arithmeticCommonTwistSerreTruncationι C L L' hL hL' f)
  letI := arithmeticCommonTwistSerreTruncationι_cech_quasiIso C L L' hL hL' f
  letI := arithmeticCommonTwistDualSheafLeftZ_cech_quasiIso C L L' hL hL' f
  letI := s3bSerreCechTruncationι_quasiIso C L hL
  haveI : QuasiIso (u ≫ v) := by
    change QuasiIso ((serreCechTotalFunctor (𝓞 K) C.dimension).map _ ≫
      (serreCechTotalFunctor (𝓞 K) C.dimension).map _)
    rw [← Functor.map_comp]
    dsimp only [arithmeticCommonTwistSerreTruncationLeft,
      arithmeticCommonTwistSerreTruncationι, serreNatTruncationι]
    rw [CochainComplex.ιTruncLE_naturality, Functor.map_comp]
    change QuasiIso (serreCechTotalMap (𝓞 K) C.dimension (s3bSerreTruncationι C L) ≫
      serreCechTotalMap (𝓞 K) C.dimension (commonTwistDualSheafLeftZ (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f)))
    infer_instance
  exact quasiIso_of_comp_right u v

end Presented
end ArithCoh.SerreLambda
