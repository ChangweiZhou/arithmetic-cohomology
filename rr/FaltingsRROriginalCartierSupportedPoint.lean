import FaltingsRROriginalCommonTargetNormalization
import FaltingsRROriginalCartierLocalizedQuotientSquare
import RequestProject.Archimedean.OriginalLinePullbackSectionRefinement
import Mathlib.Algebra.Homology.SingleHomology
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

/-! PRIVATE SOURCE ONLY / UNCOMPILED. The actual supported SI section at the SAME original point, with its original support factorization and pullback composition maps. Its localized single-homology map is not defined by a trace or by the desired cone identity. -/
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


local macro "commonPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCommonStalkTargetPoint
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "QS" => restrictQuot (E).ι SI
local notation "GQS" => (Scheme.Modules.pushforward C.embedding).obj QS
local notation "gS" => (insertionSequence (E).ι SI).g
local notation "Dσ" => arithmeticComplexSupport C₀ w.embedding E
local notation "fσ" => arithmeticComplexSupportFirst C₀ w.embedding E
local notation "iEσ" => arithmeticComplexSupportInclusion C₀ w.embedding E
local notation "rE" => actualRRRestrictionSupportPoint C₀ E w.embedding j₀
local notation "gE" => rE ≫ fσ
local notation "CU" => C.embedding ⁻¹ᵁ V₀
local notation "EU" => (E).ι ⁻¹ᵁ CU
local notation "PSI" => (Scheme.Modules.pullback (E).ι).obj SI
local notation "G" => Ev ⋙ FT ⋙ FS
local notation "GZ" => (G).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "c" => (C.codimension : ℤ)
local instance : PreservesFiniteLimits FT :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointAffineScalar_flat) C E w.embedding j₀)
local instance : PreservesFiniteLimits FS :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointStalkScalar_flat) C E w.embedding j₀)
local notation "AS" => originalCartierDualAmbientRow C (E).ι (E).cartier (locallyRankOne_unit C.X)
local notation "SS" => originalCartierDualSingleRow C (E).ι (E).cartier (locallyRankOne_unit C.X)

/-- The actual support point has the SAME composite curve point. -/
theorem originalCartierSupportedPoint_factorization : gE ≫ (E).ι = qπ := by
  rw [Category.assoc,← arithmeticComplexSupportInclusion_first,
    ← Category.assoc,primeHorizontalActualSupport_component]
  congr 1
  simpa only [correction36% originalPoint] using
    actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j

/-- The containing original affine is the same arithmetic standard chart. -/
theorem originalCartierSupportedPoint_mem : ⊤ ≤ gE ⁻¹ᵁ EU := by
  have h := (commonPoint% frozenCommonTargetPoint_mem) C hregular hdim w p hp j
  change ⊤ ≤ (qπ ≫ C.embedding) ⁻¹ᵁ V₀ at h
  simpa only [Scheme.Hom.comp_preimage,originalCartierSupportedPoint_factorization]
    using h

/-- The actual direct support-section receiver in the original double
pullback fibre. No trivialization of SI or of its restriction is used. -/
def originalCartierSupportedPointSection (s : Γ(GQS,V₀)) : Fibre :=
  (((Scheme.Modules.pullbackComp (qj).val (complexFibreι C₀ w.embedding)).inv.app SI).app ⊤)
    (((Scheme.Modules.pullbackCongr
      (originalCartierSupportedPoint_factorization C hregular hdim w p hp j)).hom.app SI).app ⊤
      (((Scheme.Modules.pullbackComp gE (E).ι).hom.app SI).app ⊤
        (canonicalPullbackSection gE PSI EU
          (originalCartierSupportedPoint_mem C hregular hdim w p hp j)
          (show Γ(PSI,EU) from s))))

/-- The actual ambient scalar on these supported sections is the same
geometric point scalar as for SI itself. -/
private theorem cartierSupportedPoint_scalar (a : R₀) :
    canonicalSectionScalarMap gE EU
      (originalCartierSupportedPoint_mem C hregular hdim w p hp j)
        ((E).ι.app CU (C.embedding.app V₀ a)) = ε₀ a := by
  have h := (commonPoint% frozenCommonTargetPoint_scalar) C hregular hdim w p hp j
  rw [← h]
  unfold canonicalSectionScalarMap
  change (C.embedding.app V₀ ≫ (E).ι.app CU ≫ (gE).appLE EU ⊤ _ ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) a = _
  rw [← Scheme.Hom.comp_appLE_assoc,← Scheme.Hom.comp_appLE_assoc,
    originalCartierSupportedPoint_factorization]

/-- The genuine supported section map with its actual ambient scalar. -/
def originalCartierSupportedPointSections :
    ModuleCat.of R₀ Γ(GQS,V₀) ⟶ (R₀F).obj ((RT).obj ((RS).obj Fibre)) :=
  ModuleCat.ofHom {
    toFun := originalCartierSupportedPointSection C hregular hdim w p hp j
    map_add' := by
      intro x y
      simp only [originalCartierSupportedPointSection,canonicalPullbackSection_add,map_add]
    map_smul' := by
      intro a x
      change originalCartierSupportedPointSection C hregular hdim w p hp j (a • x) =
        ε₀ a • originalCartierSupportedPointSection C hregular hdim w p hp j x
      dsimp only [originalCartierSupportedPointSection]
      change _ ( _ (_ (canonicalPullbackSection gE PSI EU _
        (((E).ι.app CU (C.embedding.app V₀ a)) • x)))) = _
      rw [canonicalPullbackSection_smul]
      simp only [Scheme.Modules.Hom.app_smul]
      rw [Scheme.Modules.smul_Spec_def,cartierSupportedPoint_scalar] }

/-- The exact same two scalar-extension adjunctions as for the original
common target, now on its supported quotient sections. -/
def originalCartierSupportedStalkPointSections :
    (FS).obj ((FT).obj (ModuleCat.of R₀ Γ(GQS,V₀))) ⟶ (RS).obj Fibre :=
  (ModuleCat.ExtendRestrictScalarsAdj.homEquiv θ).symm
    ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv ι₀).symm
      (originalCartierSupportedPointSections C hregular hdim w p hp j))

theorem originalCartierSupportedStalkPointSections_tmul
    (b : B) (t : T) (s : Γ(GQS,V₀)) :
    originalCartierSupportedStalkPointSections C hregular hdim w p hp j
      (b ⊗ₜ[T] (t ⊗ₜ[R₀] s)) =
    (εB b * εT t) • originalCartierSupportedPointSection C hregular hdim w p hp j s := by
  simp only [originalCartierSupportedStalkPointSections,
    ModuleCat.ExtendRestrictScalarsAdj.homEquiv_symm_apply,
    ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul,ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.evalAt_apply]
  change εB b • (εT t • _) = _
  exact (mul_smul _ _ _).symm

/-- Restricting an actual SI section to E and evaluating is its original
point-section map. The pullback composition unit, not a trace, proves this. -/
theorem originalCartierSupportedPointSection_restriction (s : Γ(GS,V₀)) :
    originalCartierSupportedPointSection C hregular hdim w p hp j
      (((Scheme.Modules.pushforward C.embedding).map gS).app V₀ s) =
    (commonPoint% frozenCommonTargetPointSections) C hregular hdim w p hp j s := by
  unfold originalCartierSupportedPointSection
  have hcomp := pullbackComp_unit_section gE (E).ι SI CU s
  have hu : ((Scheme.Modules.pullbackComp gE (E).ι).hom.app SI).app ⊤
      (canonicalPullbackSection gE PSI EU _
        (((Scheme.Modules.pullbackPushforwardAdjunction (E).ι).unit.app SI).app CU s)) =
      canonicalPullbackSection (gE ≫ (E).ι) SI CU _ s := by
    apply (ModuleCat.mono_iff_injective
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        ((Scheme.Modules.pullbackComp gE (E).ι).app SI)).inv)).mp inferInstance
    rw [Iso.hom_inv_id_apply]
    change _ = ((Scheme.Modules.pullbackComp gE (E).ι).inv.app SI).app ⊤
      (pullbackSectionTop (gE ≫ (E).ι) SI CU _ s)
    rw [pullbackProjection_sectionTop,pullbackComp_unit_section]
    rfl
  change _ (_ (_ (canonicalPullbackSection gE PSI EU _
    (((Scheme.Modules.pullbackPushforwardAdjunction (E).ι).unit.app SI).app CU s)))) = _
  rw [hu]
  rw [show (((Scheme.Modules.pullbackCongr
      (originalCartierSupportedPoint_factorization C hregular hdim w p hp j)).hom.app SI).app ⊤)
      (canonicalPullbackSection (gE ≫ (E).ι) SI CU _ s) =
      canonicalPullbackSection qπ SI CU _ s from by
        exact pullbackSectionTop_congr _ SI CU _ _ s]
  unfold commonPoint% frozenCommonTargetPointSections
    commonPoint% frozenCommonTargetPointCounit
  let adj := Scheme.Modules.pullbackPushforwardAdjunction C.embedding
  have htri := congrArg (fun f => (f).app V₀ s) (adj.right_triangle_components SI)
  change _ = (((Scheme.Modules.pullbackComp (qj).val (complexFibreι C₀ w.embedding)).inv.app SI).app ⊤)
    (((Scheme.Modules.pullback qπ).map (adj.counit.app SI)).app ⊤
      ((((Scheme.Modules.pullbackComp qπ C.embedding).inv.app GS).app ⊤)
        (pullbackSectionTop qA GS V₀ _ s)))
  congr 1
  rw [pullbackProjection_sectionTop,pullbackComp_unit_section]
  change _ = ((Scheme.Modules.pullback qπ).map (adj.counit.app SI)).app ⊤
    (pullbackSectionTop qπ ((Scheme.Modules.pullback C.embedding).obj GS)
      CU _ ((adj.unit.app GS).app V₀ s))
  rw [ArithCoh.Archimedean.ActualOmegaTensorRefinement.pullbackSectionTop_map,htri]
  rfl

/-- Exact restriction square after both original scalar extensions. -/
@[reassoc] theorem originalCartierSupportedStalkPointSections_restriction :
    (FT ⋙ FS).map ((Ev).map ((Scheme.Modules.pushforward C.embedding).map gS)) ≫
      originalCartierSupportedStalkPointSections C hregular hdim w p hp j =
    originalCartierCommonTargetStalkPointSections C hregular hdim w p hp j := by
  apply ModuleCat.ExtendScalars.hom_ext
  apply ModuleCat.ExtendScalars.hom_ext
  intro s
  simp only [ModuleCat.comp_apply,Functor.comp_map,ModuleCat.ExtendScalars.map_tmul,
    originalCartierSupportedStalkPointSections_tmul,
    originalCartierCommonTargetStalkPointSections_tmul,map_one,mul_one,one_smul]
  exact originalCartierSupportedPointSection_restriction C hregular hdim w p hp j s

/-- Actual local supported single-homology evaluation. Evaluation needs
only its canonical one-way homology comparison: no false exactness premise. -/
def originalCartierLocalizedSupportedPoint :
    ((GZ).obj (SS).X₃).homology c ⟶ (RS).obj Fibre :=
  serreEvaluationHomologyComparison G ((SS).X₃.sc c) ≫
    (G).map (singleObjHomologySelfIso (ComplexShape.up ℤ) c (AS).X₃).hom ≫
      originalCartierSupportedStalkPointSections C hregular hdim w p hp j

end ArithCoh.Faltings.RiemannRochConstruction
