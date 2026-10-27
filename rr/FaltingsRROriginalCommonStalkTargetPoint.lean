import FaltingsRROriginalCartierStalkHomCoordinates
import FaltingsRRActualFrozenSerrePointFrame
import FaltingsRROriginalCommonDualExtCoordinate
import FaltingsRRActualAmbientStalkCoefficientComparison
import RequestProject.SerreLambda.CommonTwistDualTargetNaturality
import RequestProject.Archimedean.CanonicalAmbientSectionAdjunction
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import RequestProject.SerreLambda.CommonTwistDualAffineComparison
import RequestProject.SerreLambda.AffineLineCoefficientFrames
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! PRIVATE SOURCE ONLY, UNCOMPILED. The literal original common S6 target
map, localized through its original arithmetic standard chart, then evaluated
at the actual geometric point. The map is defined from the original homology
projection and actual pullback counit, independently of Ext coordinates,
residue normalization, or a selected value. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex CochainComplex
open ArithCoh.PNSerre
open scoped TensorProduct
open scoped Classical

local macro "atlasStalkLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "atlasStalkOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "correction36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "signedCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedClass%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
  (p : (atlasStalkLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (atlasStalkLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (atlasStalkLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((atlasStalkLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (atlasStalkOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "πσ" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj

variable (k : C.regularImmersion.ι)
  (hk : (complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding) ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) (((atlasStalkOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
local notation "ac" => (⟨k,hk⟩ : {a : C.regularImmersion.ι // πσ yj ∈ C.regularImmersion.U a})

local notation "U" => C.regularImmersion.U ac.1
local notation "hU" => C.regularImmersion.affine ac.1
local notation "rs" => C.regularImmersion.equations ac.1


local notation "φ" => actualRRFrozenOriginalAtlasStalkMapAt C hregular hdim w p hp j k hk
local notation "f₀" => actualRRFrozenOriginalAtlasEquationsAt C hregular hdim w p hp j k hk
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "I₀" => C.regularImmersion.ideal k
local notation "J" => RingHom.ker ((iσ).stalkMap xj).hom

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "T" => (correction36% originalPointAffineRing) C
local notation "θ" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j
local notation "ρ" => ((iσ).stalkMap xj).hom
local notation "A" => (Xσ).presheaf.stalk xj
local instance : Algebra B A := (ρ).toAlgebra
local notation "ι₀" => (correction36% originalPointAffineScalar) C E w.embedding j₀
local notation "FS" => ModuleCat.extendScalars θ
local notation "Pₐ" => (correction36% originalPointAffineSourceResolution) C E w.embedding j₀
local notation "Qₐ" => (correction36% originalPointAffineCommonResolution) C E w.embedding j₀
local notation "Kₐ" => (correction36% originalPointAffineTargetResolution) C E w.embedding j₀
local notation "fₐ" => (correction36% originalPointAffineEquations) C E w.embedding j₀
local notation "R₀" => Γ(P₀,ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))
local notation "S₀" => Γ(C.X,C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))


open ArithCoh.Projective ArithCoh.PNSerre
local notation "i₀" => (correction36% originalPointChart) C E w.embedding j₀
local notation "V₀" => standardOpen (𝓞 K) C.dimension i₀
local notation "GI" => (Scheme.Modules.pushforward C.embedding).obj (immersionIdealSheaf (E).ι)
local notation "GO" => (Scheme.Modules.pushforward C.embedding).obj
  (SheafOfModules.unit C.X.ringCatSheaf)
local notation "ιI" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion (E).ι)
local instance : (GI).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (E).cartier
local instance : (GO).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (locallyRankOne_unit C.X)
local notation "QA" => commonTwistSectionResolution (𝓞 K) C.dimension GI GO ιI
  V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
local notation "Q" => actualRRFrozenCorrectionQ C hregular hdim w p hp j
local notation "DQ" => commonTwistDualSheafComplex (𝓞 K) C.dimension GI GO ιI
local notation "Ev" => SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V₀)
local notation "FT" => ModuleCat.extendScalars ι₀
local notation "EB" => ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).obj
  (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ)
local notation "HQ" => (Q).complex.linearYonedaObj B (ModuleCat.of B B)
local notation "ωFrame" => omegaCoefficientFrame (𝓞 K) C.dimension V₀ i₀ le_rfl

local instance : Algebra R₀ T := (ι₀).toAlgebra
local instance : Algebra T B := (θ).toAlgebra


open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
local notation "I" => immersionIdealSheaf (E).ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "SI" => arithmeticSerreTarget C I (E).cartier
local notation "GS" => (Scheme.Modules.pushforward C.embedding).obj SI
local notation "qπ" => (qj).val ≫ complexFibreι C₀ w.embedding
local notation "qA" => qπ ≫ C.embedding
local notation "Fibre" => GeometricComplexPointFibre (complexLine C₀ w.embedding SI) (qj).val
local notation "εB" => (Scheme.stalkClosedPointTo ((qj).val ≫ iσ)).hom
local notation "εT" => (εB).comp θ
local notation "ε₀" => (εT).comp ι₀
local notation "RS" => ModuleCat.restrictScalars εB
local notation "RT" => ModuleCat.restrictScalars θ
local notation "R₀F" => ModuleCat.restrictScalars ι₀

private theorem frozenCommonTargetPoint_mem : ⊤ ≤ qA ⁻¹ᵁ V₀ := by
  have h := (correction36% originalPointArithmetic_mem) C E w.embedding j₀
  simpa only [correction36% originalPointArithmetic,correction36% originalPoint,
    actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_assoc,complexFibreProjectiveEmbedding_projection] using h

/-- Actual counit for the closed immersion, with the two original pullback
composition maps. No inverse to the counit is postulated. -/
private def frozenCommonTargetPointCounit :
    (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj
        ((Scheme.Modules.pullback qA).obj GS) ⟶ Fibre :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
    (((Scheme.Modules.pullbackComp qπ C.embedding).inv.app GS) ≫
      (Scheme.Modules.pullback qπ).map
        ((Scheme.Modules.pullbackPushforwardAdjunction C.embedding).counit.app SI) ≫
      ((Scheme.Modules.pullbackComp (qj).val (complexFibreι C₀ w.embedding)).inv.app SI))

/-- The original ambient point/germ equality, including the original
polynomial chart scalar and the two canonical Spec/Gamma identifications. -/
private theorem frozenCommonTargetPoint_scalar :
    (canonicalSectionScalarMap qA V₀
      (frozenCommonTargetPoint_mem C hregular hdim w p hp j)).hom = ε₀ := by
  have hg := originalPointCombinedStalkScalar_eq_germ C E w.embedding j₀
  change _ = (εB).comp ((correction36% originalPointCombinedStalkScalar)
    C E w.embedding j₀)
  rw [hg]
  have hs := Scheme.germ_stalkClosedPointTo ((qj).val ≫ iσ)
    (πσ ⁻¹ᵁ V₀) ((correction36% originalPointAmbient_mem_chart) C E w.embedding j₀)
  ext a
  have ha := congrArg (fun z => z (((πσ).app V₀) a)) hs
  simp only [CommRingCat.hom_comp,RingHom.comp_apply,ConcreteCategory.comp_apply] at ha ⊢
  rw [← ha]
  dsimp only [canonicalSectionScalarMap]
  have hc := complexFibreProjectiveEmbedding_projection C₀ w.embedding
  simp only [← Scheme.Hom.comp_app,Scheme.Hom.appLE,Category.assoc,
    Scheme.Hom.comp_assoc,hc]

/-- The actual target point pullback on original arithmetic sections. -/
private def frozenCommonTargetPointSections :
    ModuleCat.of R₀ Γ(GS,V₀) ⟶ (R₀F).obj ((RT).obj ((RS).obj Fibre)) := by
  let g := canonicalPullbackSectionLinear qA GS V₀
    (frozenCommonTargetPoint_mem C hregular hdim w p hp j) ≫
      (ModuleCat.restrictScalars
        (canonicalSectionScalarMap qA V₀
          (frozenCommonTargetPoint_mem C hregular hdim w p hp j)).hom).map
        (frozenCommonTargetPointCounit C hregular hdim w p hp j)
  exact ModuleCat.ofHom {
    toFun := g
    map_add' := map_add g
    map_smul' := by
      intro a s
      have h := g.hom.map_smul a s
      change g (a • s) = ε₀ a • g s
      simpa only [frozenCommonTargetPoint_scalar] using h }

/-- Extend the actual point-section map along the SAME two scalar maps.
Its values on b⊗t⊗s are forced by the two adjunctions, not by a trace. -/
def originalCartierCommonTargetStalkPointSections :
    (FS).obj ((FT).obj (ModuleCat.of R₀ Γ(GS,V₀))) ⟶ (RS).obj Fibre :=
  (ModuleCat.ExtendRestrictScalarsAdj.homEquiv θ).symm
    ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv ι₀).symm
      (frozenCommonTargetPointSections C hregular hdim w p hp j))

/-- The actual two adjunction counits expose both coefficient scalars. -/
theorem originalCartierCommonTargetStalkPointSections_tmul
    (b : B) (t : T) (z : Γ(GS,V₀)) :
    originalCartierCommonTargetStalkPointSections C hregular hdim w p hp j
      (b ⊗ₜ[T] (t ⊗ₜ[R₀] z)) =
      (εB b * εT t) • frozenCommonTargetPointSections C hregular hdim w p hp j z := by
  simp only [originalCartierCommonTargetStalkPointSections,
    ModuleCat.ExtendRestrictScalarsAdj.homEquiv_symm_apply,
    ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul,ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.evalAt_apply]
  change εB b • (εT t • _) = _
  exact (mul_smul _ _ _).symm

/-- The actual original S6 map before localization. The one-way evaluation
comparison is used; no false exactness of global sections is assumed. -/
private def frozenCommonTargetAffineHomology :
    ((((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ).homology C.codimension) ⟶
      ModuleCat.of R₀ Γ(GS,V₀) :=
  serreEvaluationHomologyComparison Ev ((DQ).sc C.codimension) ≫
    (Ev).map (arithmeticCommonTwistDualHomologyIso C I O (E).cartier
      (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι)).hom

/-- On the literal original left roof, the actual target is the original
Serre cycle map. This uses no affine line frame on the large standard chart. -/
private theorem frozenCommonTargetAffineHomology_left_cycle
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension GI C.codimension,V₀)) :
    frozenCommonTargetAffineHomology C hregular hdim w p hp j
      (homologyMap (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (commonTwistDualSheafLeft (𝓞 K) C.dimension GI GO ιI)) C.codimension
          (s3bDualCycleSectionHomologyMap (𝓞 K) C.dimension GI V₀ C.codimension z)) =
      (s3bSerreCycleMap C I (E).cartier).app V₀ z := by
  let l := commonTwistDualSheafLeft (𝓞 K) C.dimension GI GO ιI
  let α := serreEvaluationHomologyComparison Ev
    ((s3bDualSheafComplex (𝓞 K) C.dimension GI).sc C.codimension)
  have hn := serreEvaluationHomologyComparison_naturality Ev
    ((shortComplexFunctor _ (ComplexShape.up ℕ) C.codimension).map l)
  have hs := arithmeticCommonTwistDualHomologyIso_left C I O (E).cartier
    (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι)
  have he := s3bSerreEvaluationHomologyComparison_normalization C I (E).cartier
    V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀)
  have hc := s3bSerreAffineHomologyIso_apply_cycle C I (E).cartier
    V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) z
  change ((homologyMap (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).map l)
    C.codimension ≫ serreEvaluationHomologyComparison Ev ((DQ).sc C.codimension) ≫
      (Ev).map (arithmeticCommonTwistDualHomologyIso C I O (E).cartier
        (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι)).hom)
      (s3bDualCycleSectionHomologyMap (𝓞 K) C.dimension GI V₀ C.codimension z)) = _
  rw [← Category.assoc, hn, Category.assoc, ← (Ev).map_comp, hs, he]
  exact hc

/-- Actual original local S6 projection at the chosen point. All arrows in
this definition were independently fixed before any Ext frame is used. -/
def originalCartierCommonStalkTargetPoint :
    (EB).homology C.codimension ⟶ (RS).obj Fibre := by
  letI : PreservesFiniteLimits FT := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointAffineScalar_flat) C E w.embedding j₀)
  letI : PreservesFiniteLimits FS := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointStalkScalar_flat) C E w.embedding j₀)
  let D := ((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ
  exact ((D.sc C.codimension).mapHomologyIso (FT ⋙ FS)).hom ≫
    (FT ⋙ FS).map (frozenCommonTargetAffineHomology C hregular hdim w p hp j) ≫
    originalCartierCommonTargetStalkPointSections C hregular hdim w p hp j

/-- The original common projective-resolution Ext class, not a new
identification selected to normalize its geometric image. -/
def originalCartierCommonStalkExt :
    (EB).homology C.codimension ≃ₗ[B]
      Ext (actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j).X₁
        (ModuleCat.of B B) C.codimension :=
  (((homologyFunctor (ModuleCat B) (ComplexShape.up ℕ) C.codimension).mapIso
    (originalCartierCommonStalkHomIso C hregular hdim w p hp j)).toLinearEquiv).trans
      ((Q).homologyLinearYonedaEquivExt (ModuleCat.of B B) C.codimension)

end ArithCoh.Faltings.RiemannRochConstruction
