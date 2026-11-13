import FaltingsRROriginalCartierSingletonTotal
import FaltingsRROriginalCartierTranslatedCone

/-! SOURCE ONLY / UNCOMPILED. The ORIGINAL direct cone(total) quotient,
localized to an original singleton, is the evaluated ORIGINAL sheaf-cone
quotient. This is a strict chain square, before any point trace. In particular
it does not use a cone/total isomorphism, an arbitrary local lift, or a chosen
homology map. The first summand is retained and killed only by the actual
Cartier quotient. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open NumberField CochainComplex
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {D : Scheme.{0}} (i : D ⟶ C.X) [IsClosedImmersion i]
  (hI : LocallyRankOne (immersionIdealSheaf i))
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
  (a : Fin (C.dimension+1))
local notation "R" => 𝓞 K
local notation "I" => immersionIdealSheaf i
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "u" => immersionIdealInclusion i
local notation "c" => (C.codimension : ℤ)
local notation "S" => originalCartierDualAmbientRow C i hI hO
local notation "Sℤ" => originalCartierDualSingleRow C i hI hO
local notation "T" => originalCartierDualTranslatedRow C i hI hO
local notation "F" => originalCartierSingletonFunctor C a
local notation "Fℤ" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "α" => originalCartierDualSheafTruncationArrow C i hI hO
local notation "αT" => originalCartierDualTotalTruncationArrow C i hI hO
local notation "J₀" => s3bSerreTruncation C O
local notation "J₁" => arithmeticCommonTwistSerreTruncation C I O hI hO u
local notation "p₀" => s3bSerreTruncationToSingle C O hO
local notation "p₁" => arithmeticCommonTwistSerreToSingle C I O hI hO u
local instance : IsClosedImmersion C.embedding := C.closed

@[reassoc] private theorem singletonRow_inr_descShortComplex :
    mappingCone.inr ((Fℤ).map (Sℤ).f) ≫ mappingCone.descShortComplex ((Sℤ).map Fℤ) =
      (Fℤ).map (Sℤ).g :=
  mappingCone.inr_descShortComplex ((Sℤ).map Fℤ)

@[reassoc] private theorem singletonRow_inl_descShortComplex (n : ℤ) :
    (mappingCone.inl ((Fℤ).map (Sℤ).f)).v (n+1) n (by omega) ≫
      (mappingCone.descShortComplex ((Sℤ).map Fℤ)).f n = 0 :=
  mappingCone.inl_v_descShortComplex_f ((Sℤ).map Fℤ) (n+1) n (by omega)

/-- The actual two singleton projections form a strict square for the
original truncation arrow. No local homotopy is selected. -/
def originalCartierDualSingletonConeMap :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    mappingCone αT ⟶ mappingCone ((Fℤ).map α) :=
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
 
  mappingCone.map αT ((Fℤ).map α)
    (originalCartierTotalSingleton C a J₀)
    (originalCartierTotalSingleton C a J₁)
    (originalCartierTotalSingleton_natural C a α)

/-- Evaluate the original two projections and actual Cartier quotient.
This is the local cone map used to read the corrected common Ext cycle. -/
def originalCartierDualSingletonQuotient :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    mappingCone ((Fℤ).map α) ⟶ (Fℤ).obj (Sℤ).X₃ :=
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
 
  mappingCone.map ((Fℤ).map α) ((Fℤ).map (Sℤ).f)
      ((Fℤ).map p₀) ((Fℤ).map p₁)
      (by
        rw [← Functor.map_comp, originalCartierDualSheafTruncation_square,
          Functor.map_comp]) ≫
    mappingCone.descShortComplex ((Sℤ).map Fℤ)

/-- Actual singleton of the supported single-row total, with the original
unsigned translated-Cech isomorphism retained. -/
def originalCartierDualQuotientSingleton :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    (T).X₃ ⟶ (Fℤ).obj (Sℤ).X₃ :=
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
 
  (serreCechSingleIso R C.dimension (S).X₃ c).inv ≫
    originalCartierTotalSingleton C a (Sℤ).X₃

@[reassoc] theorem originalCartierDualSingletonQuotient_inr :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    mappingCone.inr ((Fℤ).map α) ≫
      originalCartierDualSingletonQuotient C i hI hO a =
    (Fℤ).map p₁ ≫ (Fℤ).map (Sℤ).g := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  simp only [originalCartierDualSingletonQuotient, mappingCone.map,
    Category.assoc, mappingCone.inr_desc_assoc, singletonRow_inr_descShortComplex]

theorem originalCartierDualSingletonQuotient_inl (n : ℤ) :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    (mappingCone.inl ((Fℤ).map α)).v (n+1) n (by omega) ≫
      (originalCartierDualSingletonQuotient C i hI hO a).f n = 0 := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  simp [originalCartierDualSingletonQuotient, mappingCone.map, Category.assoc,
    HomComplex.Cochain.zero_cochain_comp_v, singletonRow_inl_descShortComplex]

private theorem cartierDualRightQuotient_singleton :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    arithmeticCommonTwistSerreRoofRight C I O hI hO u ≫ (T).g ≫
      originalCartierDualQuotientSingleton C i hI hO a =
    originalCartierTotalSingleton C a J₁ ≫ (Fℤ).map p₁ ≫ (Fℤ).map (Sℤ).g := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  unfold originalCartierDualQuotientSingleton arithmeticCommonTwistSerreRoofRight
  have h := serreCechSingleIso_naturality R C.dimension (S).g c
  change serreCechTotalMap R C.dimension (Sℤ).g ≫
      (serreCechSingleIso R C.dimension (S).X₃ c).hom =
    (serreCechSingleIso R C.dimension (S).X₂ c).hom ≫ (T).g at h
  simp only [Category.assoc]
  erw [← reassoc_of% h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [originalCartierTotalSingleton_natural, ← Category.assoc]
  erw [originalCartierTotalSingleton_natural]
  rw [Category.assoc]

/-- The SAME global quotient, not just its second-summand formula, agrees
with the actual local quotient. This is the needed original roof/q0 square. -/
@[reassoc] theorem originalCartierDualSingletonQuotient_square :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    originalCartierDualTranslatedConeQuotient C i hI hO ≫
      originalCartierDualQuotientSingleton C i hI hO a =
    originalCartierDualSingletonConeMap C i hI hO a ≫
      originalCartierDualSingletonQuotient C i hI hO a := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  apply HomologicalComplex.hom_ext
  intro n
  apply (mappingCone.ext_from_iff αT (n+1) n rfl _ _).2
  constructor
  · simp only [HomologicalComplex.comp_f, ← Category.assoc,
      originalCartierDualTranslatedConeQuotient_inl, zero_comp]
    simp [originalCartierDualSingletonConeMap, mappingCone.map,
      originalCartierDualSingletonQuotient, Category.assoc,
      HomComplex.Cochain.zero_cochain_comp_v, singletonRow_inl_descShortComplex]
  · have h₁ := congrArg (fun v => v.f n)
      (originalCartierDualTranslatedConeQuotient_inr C i hI hO)
    have h₂ := congrArg (fun v => v.f n)
      (mappingCone.triangleMap αT ((Fℤ).map α)
        (originalCartierTotalSingleton C a J₀)
        (originalCartierTotalSingleton C a J₁)
        (originalCartierTotalSingleton_natural C a α)).comm₂
    have h₃ := congrArg (fun v => v.f n)
      (originalCartierDualSingletonQuotient_inr C i hI hO a)
    have h₄ := congrArg (fun v => v.f n)
      (cartierDualRightQuotient_singleton C i hI hO a)
    dsimp only [mappingCone.triangleMap, mappingCone.triangle,
      Pretriangulated.Triangle.mk_mor₂] at h₂
    simp only [HomologicalComplex.comp_f] at h₁ h₂ h₃ h₄ ⊢
    change _ = (mappingCone.inr αT).f n ≫
      (mappingCone.map αT ((Fℤ).map α)
        (originalCartierTotalSingleton C a J₀)
        (originalCartierTotalSingleton C a J₁)
        (originalCartierTotalSingleton_natural C a α)).f n ≫ _
    calc
      _ = (arithmeticCommonTwistSerreRoofRight C I O hI hO u).f n ≫
          (T).g.f n ≫ (originalCartierDualQuotientSingleton C i hI hO a).f n := by
            rw [← Category.assoc, h₁, Category.assoc]
      _ = (originalCartierTotalSingleton C a J₁).f n ≫
          ((Fℤ).map p₁).f n ≫ ((Fℤ).map (Sℤ).g).f n := h₄
      _ = (originalCartierTotalSingleton C a J₁).f n ≫
          (mappingCone.inr ((Fℤ).map α)).f n ≫
            (originalCartierDualSingletonQuotient C i hI hO a).f n := by
              rw [h₃]
      _ = _ := by rw [← Category.assoc, ← h₂, Category.assoc]

/-- The strict square survives the actual scalar-extension functor and
homology. No assertion about finite-image representatives enters here. -/
theorem originalCartierDualSingletonQuotient_homology
    {A : Type} [CommRing A] (χ : R →+* A) (n : ℤ)
    (x : (((ModuleCat.extendScalars χ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (mappingCone αT)).homology n) :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    homologyMap (((ModuleCat.extendScalars χ).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
      (originalCartierDualQuotientSingleton C i hI hO a)) n
      (homologyMap (((ModuleCat.extendScalars χ).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
        (originalCartierDualTranslatedConeQuotient C i hI hO)) n x) =
    homologyMap (((ModuleCat.extendScalars χ).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
      (originalCartierDualSingletonQuotient C i hI hO a)) n
      (homologyMap (((ModuleCat.extendScalars χ).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
        (originalCartierDualSingletonConeMap C i hI hO a)) n x) := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, ← Functor.map_comp,
    originalCartierDualSingletonQuotient_square, Functor.map_comp,
    homologyMap_comp, ModuleCat.comp_apply]

end ArithCoh.Faltings.RiemannRochConstruction
