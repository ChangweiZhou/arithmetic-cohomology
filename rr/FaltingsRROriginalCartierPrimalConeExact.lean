import FaltingsRROriginalCartierPrimalConeQuotient
import RequestProject.DRR.InsertionMaps.ProjectiveCechExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! SOURCE ONLY / UNCOMPILED. Exactness and the derived boundary of the
already defined ORIGINAL primal Cartier cone quotient. The original owner
is unchanged. Positive Cech degrees use the accepted actual sectionwise
injectivity, quotient lifts and exactness; missing degrees are the actual
zero extension. No H2 vanishing or quotient torsion removal is used.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open NumberField CochainComplex
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.ClosedImmersion
open ArithCoh.DRR.InsertionMaps.ProjectiveCech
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
local instance : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
local instance : (G).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C O (locallyRankOne_unit C.X)
local instance : (originalCartierPrimalAmbientRow C i).X₁.IsQuasicoherent := by
  letI : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  exact inferInstanceAs (F).IsQuasicoherent

include hI in
/-- The actual standard-cover primal row is short exact in ALL integer
degrees. Kernel quasicoherence is supplied by the original ideal line. -/
theorem originalCartierPrimalCechRow_shortExact :
    (originalCartierPrimalCechRow C i).ShortExact := by
  letI : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  haveI : (originalCartierPrimalAmbientRow C i).X₁.IsQuasicoherent :=
    inferInstanceAs (F).IsQuasicoherent
  let S := originalCartierPrimalAmbientRow C i
  let T := S.map (serreSheafCechFunctor (𝓞 K) C.dimension)
  have hS : S.ShortExact := originalCartierPrimalAmbientRow_shortExact C i
  have hT : T.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro q
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · apply (ShortComplex.exact_iff_of_hasForget _).2
      intro x hx
      exact (cochain_exact S hS q x).mp hx
    · apply (ModuleCat.mono_iff_injective _).2
      exact cochain_injective S hS q
    · apply (ModuleCat.epi_iff_surjective _).2
      exact cochain_surjective S hS q
  let e := ComplexShape.embeddingUpNat
  let Z := T.map (e.extendFunctor (ModuleCat (𝓞 K)))
  change Z.ShortExact
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  cases hk : e.r k with
  | none =>
      have hz₁ : IsZero ((T.X₁.extend e).X k) := T.X₁.isZero_extend_X' e k hk
      have hz₂ : IsZero ((T.X₂.extend e).X k) := T.X₂.isZero_extend_X' e k hk
      have hz₃ : IsZero ((T.X₃.extend e).X k) := T.X₃.isZero_extend_X' e k hk
      exact
        { exact := ShortComplex.exact_of_isZero_X₂ _ hz₂
          mono_f := hz₁.mono _
          epi_g := hz₃.epi _ }
  | some q =>
      have hq : e.f q = k := e.f_eq_of_r_eq_some hk
      let E : (Z.map (HomologicalComplex.eval (ModuleCat (𝓞 K))
          (ComplexShape.up ℤ) k)) ≅
          (T.map (HomologicalComplex.eval (ModuleCat (𝓞 K))
            (ComplexShape.up ℕ) q)) :=
        ShortComplex.isoMk (T.X₁.extendXIso e hq)
          (T.X₂.extendXIso e hq) (T.X₃.extendXIso e hq)
          (by
            change (T.X₁.extendXIso e hq).hom ≫ T.f.f q =
              (HomologicalComplex.extendMap T.f e).f k ≫ (T.X₂.extendXIso e hq).hom
            rw [HomologicalComplex.extendMap_f T.f e hq]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
          (by
            change (T.X₂.extendXIso e hq).hom ≫ T.g.f q =
              (HomologicalComplex.extendMap T.g e).f k ≫ (T.X₃.extendXIso e hq).hom
            rw [HomologicalComplex.extendMap_f T.g e hq]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      exact ShortComplex.shortExact_of_iso E.symm
        (hT.map_of_exact (HomologicalComplex.eval (ModuleCat (𝓞 K))
          (ComplexShape.up ℕ) q))

include hI in
/-- The standard projection from the ACTUAL primal Cech-row cone is a
quasi-isomorphism. This is not an assertion about an arbitrary roof map. -/
theorem originalCartierPrimalCechConeQuotient_quasiIso :
    QuasiIso (mappingCone.descShortComplex (originalCartierPrimalCechRow C i)) :=
  mappingCone.quasiIso_descShortComplex (originalCartierPrimalCechRow_shortExact C i hI)

/-- The unchanged total quotient carries the literal minus-projection cone
boundary to the original derived short-exact-row boundary. The shift
comparison is retained explicitly, so no codimension sign is discarded. -/
@[reassoc] theorem originalCartierPrimalConeQuotientTotal_derived_boundary
    [HasDerivedCategory (ModuleCat (𝓞 K))] :
    letI : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    DerivedCategory.Q.map (originalCartierPrimalConeQuotientTotal C i hI) ≫
      DerivedCategory.triangleOfSESδ (originalCartierPrimalCechRow_shortExact C i hI) =
    DerivedCategory.Q.map
      (mappingCone.triangle (originalCartierPrimalTotalArrow C i hI)).mor₃ ≫
      DerivedCategory.Q.map
        ((commonTwistAugmentationCech (𝓞 K) C.dimension F G f C.dimension_pos)⟦(1 : ℤ)⟧') ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app
        (originalCartierPrimalCechRow C i).X₁ := by
  letI : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  let S := originalCartierPrimalCechRow C i
  haveI : QuasiIso (mappingCone.descShortComplex S) :=
    originalCartierPrimalCechConeQuotient_quasiIso C i hI
  unfold originalCartierPrimalConeQuotientTotal
  rw [Functor.map_comp, DerivedCategory.triangleOfSESδ]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, originalCartierPrimalConeRight_boundary,
    Functor.map_comp]
  rw [Category.assoc]
end ArithCoh.Faltings.RiemannRochConstruction
