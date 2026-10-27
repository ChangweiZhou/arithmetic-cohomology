import FaltingsRROriginalCartierSingleBoundary
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
SOURCE ONLY / UNCOMPILED. Direct quotient of the SAME original strict
Cartier cone(total) roof into the ORIGINAL translated supported row.
This avoids replacing that cone by total(sheaf cone). The latter comparison
is separate and must keep the Cech-degree sign on its first summand.
No final point trace or SecondTraceRow is imported.
-/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open NumberField CochainComplex
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh
open ArithCoh.ClosedImmersion ArithCoh.DRR.Divisor
open ArithCoh.DRR.InsertionMaps.ProjectiveCech
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {D : Scheme.{0}} (i : D ⟶ C.X) [IsClosedImmersion i]
  (hI : LocallyRankOne (immersionIdealSheaf i))
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
local notation "R" => 𝓞 K
local notation "I" => immersionIdealSheaf i
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "f" => immersionIdealInclusion i
local notation "c" => (C.codimension : ℤ)
local instance : IsClosedImmersion C.embedding := C.closed

/-- Actual degreewise exactness of the unchanged translated original row.
Only the original kernel quasicoherence is used for local quotient lifts. -/
theorem originalCartierDualTranslatedRow_shortExact :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
    letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
    (originalCartierDualTranslatedRow C i hI hO).ShortExact := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
  letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
  let A := (originalCartierDualAmbientRow C i hI hO).map (serreSheafCechFunctor R C.dimension)
  have hS := originalCartierDualAmbientRow_shortExact C i hI hO
  have hA : A.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro q
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · apply (ShortComplex.exact_iff_of_hasForget _).2
      intro x hx
      exact (cochain_exact (originalCartierDualAmbientRow C i hI hO) hS q x).mp hx
    · apply (ModuleCat.mono_iff_injective _).2
      exact cochain_injective (originalCartierDualAmbientRow C i hI hO) hS q
    · apply (ModuleCat.epi_iff_surjective _).2
      exact cochain_surjective (originalCartierDualAmbientRow C i hI hO) hS q
  let e := ComplexShape.embeddingUpIntGE c
  let Z := A.map (e.extendFunctor (ModuleCat R))
  change Z.ShortExact
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  cases hk : e.r k with
  | none =>
      have hz₁ : IsZero ((A.X₁.extend e).X k) := A.X₁.isZero_extend_X' e k hk
      have hz₂ : IsZero ((A.X₂.extend e).X k) := A.X₂.isZero_extend_X' e k hk
      have hz₃ : IsZero ((A.X₃.extend e).X k) := A.X₃.isZero_extend_X' e k hk
      exact { exact := ShortComplex.exact_of_isZero_X₂ _ hz₂
              mono_f := hz₁.mono _
              epi_g := hz₃.epi _ }
  | some q =>
      have hq : e.f q = k := e.f_eq_of_r_eq_some hk
      let E : (Z.map (HomologicalComplex.eval (ModuleCat R)
          (ComplexShape.up ℤ) k)) ≅
          (A.map (HomologicalComplex.eval (ModuleCat R)
            (ComplexShape.up ℕ) q)) :=
        ShortComplex.isoMk (A.X₁.extendXIso e hq)
          (A.X₂.extendXIso e hq) (A.X₃.extendXIso e hq)
          (by
            change (A.X₁.extendXIso e hq).hom ≫ A.f.f q =
              (HomologicalComplex.extendMap A.f e).f k ≫ (A.X₂.extendXIso e hq).hom
            rw [HomologicalComplex.extendMap_f A.f e hq]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
          (by
            change (A.X₂.extendXIso e hq).hom ≫ A.g.f q =
              (HomologicalComplex.extendMap A.g e).f k ≫ (A.X₃.extendXIso e hq).hom
            rw [HomologicalComplex.extendMap_f A.g e hq]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      exact ShortComplex.shortExact_of_iso E.symm
        (hA.map_of_exact (HomologicalComplex.eval (ModuleCat R)
          (ComplexShape.up ℕ) q))

/-- The SAME original truncation arrow, now in the original Cech totals. -/
abbrev originalCartierDualTotalTruncationArrow :=
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
  letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
 
  serreCechTotalMap R C.dimension (originalCartierDualSheafTruncationArrow C i hI hO)

/-- Exactly the strict right roof of the original total cone. This is the
same construction as originalCartierConeGeometricRoof, with its target
spelled as the actual translated Cartier row to avoid trace-owner imports. -/
def originalCartierDualTranslatedConeRoof :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
    letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
    mappingCone (originalCartierDualTotalTruncationArrow C i hI hO) ⟶ mappingCone (originalCartierDualTranslatedRow C i hI hO).f :=
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
  letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
 
  mappingCone.map (originalCartierDualTotalTruncationArrow C i hI hO) (originalCartierDualTranslatedRow C i hI hO).f
    (s3bSerreGeometricRoofRight C O hO)
    (arithmeticCommonTwistSerreRoofRight C I O hI hO f)
    (arithmeticCommonTwistSerreRoofRight_right C I O hI hO f)

/-- Direct actual quotient to the ORIGINAL translated supported sheaf.
No free homology isomorphism or trace functional occurs in this map. -/
def originalCartierDualTranslatedConeQuotient :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
    letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
    mappingCone (originalCartierDualTotalTruncationArrow C i hI hO) ⟶ (originalCartierDualTranslatedRow C i hI hO).X₃ :=
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
  letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
 
  originalCartierDualTranslatedConeRoof C i hI hO ≫ mappingCone.descShortComplex (originalCartierDualTranslatedRow C i hI hO)

/-- The original projection normalization, as a strict chain equality. -/
@[reassoc] theorem originalCartierDualTranslatedConeQuotient_inr :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
    letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
    mappingCone.inr (originalCartierDualTotalTruncationArrow C i hI hO) ≫
      originalCartierDualTranslatedConeQuotient C i hI hO =
    arithmeticCommonTwistSerreRoofRight C I O hI hO f ≫ (originalCartierDualTranslatedRow C i hI hO).g := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
  letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
  simp only [originalCartierDualTranslatedConeQuotient,
    originalCartierDualTranslatedConeRoof, mappingCone.map, Category.assoc,
    mappingCone.inr_desc, mappingCone.inr_descShortComplex]
  rw [mappingCone.inr_desc_assoc, Category.assoc, mappingCone.inr_descShortComplex]

/-- The first cone summand is killed before taking cohomology. -/
theorem originalCartierDualTranslatedConeQuotient_inl (n : ℤ) :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
    letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
    (mappingCone.inl (originalCartierDualTotalTruncationArrow C i hI hO)).v
      (n + 1) n (by omega) ≫
        (originalCartierDualTranslatedConeQuotient C i hI hO).f n = 0 := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
  letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
  simp [originalCartierDualTranslatedConeQuotient,
    originalCartierDualTranslatedConeRoof, mappingCone.map, Category.assoc,
    HomComplex.Cochain.zero_cochain_comp_v]

/-- The supported target is a genuine quotient model of the translated
row cone, by actual original degreewise exactness. -/
theorem originalCartierDualTranslatedDesc_quasiIso :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
    letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
    QuasiIso (mappingCone.descShortComplex (originalCartierDualTranslatedRow C i hI hO)) :=
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
  letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
 
  mappingCone.quasiIso_descShortComplex
    (originalCartierDualTranslatedRow_shortExact C i hI hO)

/-- Both strict roofs preserve the actual minus-first-projection boundary.
The cochain shift is retained, not replaced by unsigned translation. -/
@[reassoc] theorem originalCartierDualTranslatedConeRoof_boundary :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
    letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
    originalCartierDualTranslatedConeRoof C i hI hO ≫
      (mappingCone.triangle (originalCartierDualTranslatedRow C i hI hO).f).mor₃ =
    (mappingCone.triangle (originalCartierDualTotalTruncationArrow C i hI hO)).mor₃ ≫
      (s3bSerreGeometricRoofRight C O hO)⟦(1 : ℤ)⟧' := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
  letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
  exact (mappingCone.triangleMap
    (originalCartierDualTotalTruncationArrow C i hI hO) (originalCartierDualTranslatedRow C i hI hO).f
    (s3bSerreGeometricRoofRight C O hO)
    (arithmeticCommonTwistSerreRoofRight C I O hI hO f)
    (arithmeticCommonTwistSerreRoofRight_right C I O hI hO f)).comm₃.symm

/-- Derived comparison with the ORIGINAL translated SES connecting arrow.
All Q/shift commutation isomorphisms remain in their original order. -/
@[reassoc] theorem originalCartierDualTranslatedConeQuotient_derived_boundary
    [HasDerivedCategory (ModuleCat R)] :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
    letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
    DerivedCategory.Q.map (originalCartierDualTranslatedConeQuotient C i hI hO) ≫
      DerivedCategory.triangleOfSESδ
        (originalCartierDualTranslatedRow_shortExact C i hI hO) =
    DerivedCategory.Q.map
      (mappingCone.triangle (originalCartierDualTotalTruncationArrow C i hI hO)).mor₃ ≫
      DerivedCategory.Q.map ((s3bSerreGeometricRoofRight C O hO)⟦(1 : ℤ)⟧') ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (originalCartierDualTranslatedRow C i hI hO).X₁ := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
  letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
  haveI : QuasiIso (mappingCone.descShortComplex (originalCartierDualTranslatedRow C i hI hO)) :=
    originalCartierDualTranslatedDesc_quasiIso C i hI hO
  unfold originalCartierDualTranslatedConeQuotient
  rw [Functor.map_comp, DerivedCategory.triangleOfSESδ]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, originalCartierDualTranslatedConeRoof_boundary,
    Functor.map_comp, Category.assoc]

/-- In retained degree c, the direct quotient is exactly the original
Cech degree-zero restriction, not a chosen supported functional. -/
theorem originalCartierDualTranslatedConeQuotient_inr_zero :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
    letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
    (mappingCone.inr (originalCartierDualTotalTruncationArrow C i hI hO)).f (c + (0 : ℤ)) ≫
      (originalCartierDualTranslatedConeQuotient C i hI hO).f (c + (0 : ℤ)) ≫
      (((serreSheafCechFunctor R C.dimension).obj (originalCartierDualAmbientRow C i hI hO).X₃).extendXIso
        (ComplexShape.embeddingUpIntGE c) (i := 0) rfl).hom =
    (arithmeticCommonTwistSerreRoofRight C I O hI hO f).f (c + (0 : ℤ)) ≫
      (((serreSheafCechFunctor R C.dimension).obj (originalCartierDualAmbientRow C i hI hO).X₂).extendXIso
        (ComplexShape.embeddingUpIntGE c) (i := 0) rfl).hom ≫
      ((serreSheafCechFunctor R C.dimension).map (originalCartierDualAmbientRow C i hI hO).g).f 0 := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
  letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
  have h := congrArg (fun u => u.f (c + (0 : ℤ)))
    (originalCartierDualTranslatedConeQuotient_inr C i hI hO)
  simp only [HomologicalComplex.comp_f] at h
  rw [← Category.assoc, h]
  change _ ≫ (HomologicalComplex.extendMap
    ((serreSheafCechFunctor R C.dimension).map (originalCartierDualAmbientRow C i hI hO).g)
    (ComplexShape.embeddingUpIntGE c)).f (c + (0 : ℤ)) ≫ _ = _
  rw [HomologicalComplex.extendMap_f _ _
    (show (ComplexShape.embeddingUpIntGE c).f 0 = c + (0 : ℤ) from rfl)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The residue owner's total(sheaf cone) quotient and the direct original
cone(total) quotient agree on their SHARED second-summand input, after the
actual original supported single-row iso. This strict equality requires no
cone/total isomorphism and discards no first-summand shift sign. -/
@[reassoc] theorem originalCartierDualTranslatedConeQuotient_shared_inr :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
    letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
    serreCechTotalMap R C.dimension
      (mappingCone.inr (originalCartierDualSheafTruncationArrow C i hI hO)) ≫
      originalCartierDualSheafConeQuotientTotal C i hI hO ≫
      (serreCechSingleIso R C.dimension (originalCartierDualAmbientRow C i hI hO).X₃ c).hom =
    mappingCone.inr (originalCartierDualTotalTruncationArrow C i hI hO) ≫
      originalCartierDualTranslatedConeQuotient C i hI hO := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  letI : ((Scheme.Modules.pushforward C.embedding).obj   (arithmeticSerreTarget C O hO)).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C O hO)   (arithmeticSerreTarget_locallyRankOne C O hO)
  letI : (originalCartierDualAmbientRow C i hI hO).X₁.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C O hO)).IsQuasicoherent)
  rw [← Category.assoc, originalCartierDualSheafConeQuotientTotal_inr,
    originalCartierDualTranslatedConeQuotient_inr]
  change (serreCechTotalMap R C.dimension
      (arithmeticCommonTwistSerreToSingle C I O hI hO f) ≫
      serreCechTotalMap R C.dimension
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) c).map (originalCartierDualAmbientRow C i hI hO).g)) ≫
      (serreCechSingleIso R C.dimension (originalCartierDualAmbientRow C i hI hO).X₃ c).hom = _
  rw [Category.assoc, serreCechSingleIso_naturality]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
