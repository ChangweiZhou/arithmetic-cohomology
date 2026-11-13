import FaltingsRROriginalCommonRefinedResolution
import FaltingsRRFrozenOriginalSerreAffinePoint
import RequestProject.Archimedean.OriginalLinePullbackSectionRefinement
import FaltingsRRFrozenOriginalSerreAffineFrame
import FaltingsRROriginalCommonStalkTargetPoint
import FaltingsRRActualFrozenSerrePointFrame
import FaltingsRROriginalCommonDualExtCoordinate
import FaltingsRRActualAmbientStalkCoefficientComparison
import RequestProject.SerreLambda.CommonTwistDualTargetNaturality
import RequestProject.Archimedean.CanonicalAmbientSectionAdjunction
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import RequestProject.SerreLambda.CommonTwistDualAffineComparison
import RequestProject.SerreLambda.AffineLineCoefficientFrames
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! PRIVATE SOURCE ONLY / UNCOMPILED. Original common target restriction and point counit, on the SAME original closed section. No normalization or target compatibility is assumed. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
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


local notation "V" => actualRRFrozenOriginalSerreAffineOpen C hregular hdim w p hp j k hk
local notation "d" => actualRRFrozenOriginalSerreAffineFrame C hregular hdim w p hp j k hk
local notation "VC" => C.embedding ⁻¹ᵁ V
local notation "Jᵥ" => RingHom.ker (C.embedding.app V).hom
local notation "eV" => (serreTargetCoordinates C I (E).cartier (d).index).e VC (d).preimage_le
local notation "ExtV" => Ext (ModuleCat.of Γ(P₀,V) Γ(GI,V))
  (ModuleCat.of Γ(P₀,V) Γ(omegaPN (𝓞 K) C.dimension,V)) C.codimension


local macro "commonPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCommonStalkTargetPoint
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "affinePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRFrozenOriginalSerreAffinePoint
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "hVU" => actualRRFrozenOriginalSerreAffineOpen_le_originalChart C hregular hdim w p hp j k hk
local notation "EvV" => SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V)
local notation "DU" => ((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ
local notation "DV" => ((EvV).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ
local notation "dual[" n "]" => commonTwistDualSheafTerm (𝓞 K) C.dimension GI GO ιI n

/-- Restriction of the original kernel representative is its original
kernel representative on V. The equation is tested through the monic
inclusion, not inferred from an arbitrary affine isomorphism. -/
private theorem frozenCommonCycles_restrict
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) :
    ((DQ).sc C.codimension).cycles.presheaf.map (homOfLE hVU).op
      ((serreEvaluationCyclesIso Ev ((DQ).sc C.codimension)).hom
        (((DU).sc C.codimension).moduleCatCyclesIso.inv ⟨z,hz⟩)) =
    (serreEvaluationCyclesIso EvV ((DQ).sc C.codimension)).hom
      (((DV).sc C.codimension).moduleCatCyclesIso.inv
        ⟨(dual[C.codimension]).presheaf.map (homOfLE hVU).op z,by
          have hn := congrArg (fun f => f z)
            ((commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
              C.codimension).val.naturality (homOfLE hVU).op)
          simpa only [ConcreteCategory.comp_apply,hz,map_zero] using hn.symm⟩) := by
  let S := (DQ).sc C.codimension
  apply (ModuleCat.mono_iff_injective ((EvV).map S.iCycles)).mp inferInstance
  have hn := congrArg (fun f => f
      ((serreEvaluationCyclesIso Ev S).hom
        (((DU).sc C.codimension).moduleCatCyclesIso.inv ⟨z,hz⟩)))
    (S.iCycles.val.naturality (homOfLE hVU).op)
  change ((EvV).map S.iCycles) (_ _) = _ at hn
  rw [← hn]
  simp only [← ModuleCat.comp_apply,serreEvaluationCyclesIso_hom_i,
    ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

/-- The original common homology projection restricts to the original
adapted-affine target map. This is the accepted evaluation square applied
to its actual cycle, followed by sheaf naturality. -/
theorem originalCartierCommonTargetAffine_restrict_cycle
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) :
    (GS).presheaf.map (homOfLE hVU).op
      ((commonPoint% frozenCommonTargetAffineHomology) C hregular hdim w p hp j
        (originalCartierCommonSectionCycleClass C hregular hdim w p hp j z hz)) =
    (arithmeticCommonTwistDualAffineHomologyIso C I O (E).cartier
      (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι) d).hom
        (originalCartierCommonRestrictedCycleClass C hregular hdim w p hp j k hk z hz) := by
  let S := (DQ).sc C.codimension
  let e := arithmeticCommonTwistDualHomologyIso C I O (E).cartier
    (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι)
  rw [← arithmeticCommonTwistDualHomologyIso_evaluation C I O (E).cartier
    (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι) d]
  unfold commonPoint% frozenCommonTargetAffineHomology
    originalCartierCommonSectionCycleClass originalCartierCommonRestrictedCycleClass
  simp only [← ModuleCat.comp_apply,Category.assoc,
    serreEvaluationHomologyComparison_projection_assoc,
    serreEvaluationHomologyComparison_projection,ModuleCat.comp_apply]
  have he := congrArg (fun f => f _) (e.hom.val.naturality (homOfLE hVU).op)
  have hp := congrArg (fun f => f _) (S.homologyπ.val.naturality (homOfLE hVU).op)
  change (GS).presheaf.map (homOfLE hVU).op ((e.hom.app V₀) _) = _
  rw [← he,← hp,frozenCommonCycles_restrict]

/-- The closed-immersion counit after the original composite pullback unit
is the unit on the original curve module. The only simplification is the
adjunction triangle, followed by ordinary restriction U→V. -/
theorem originalCartierCommonTargetPointSections_restrict (s : Γ(GS,V₀)) :
    (commonPoint% frozenCommonTargetPointSections) C hregular hdim w p hp j s =
    actualRRFrozenOriginalSerreAffinePointSection C hregular hdim w p hp j k hk
      ((GS).presheaf.map (homOfLE hVU).op s) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction C.embedding
  let ε := adj.counit.app SI
  have htri : ε.app (C.embedding ⁻¹ᵁ V₀) ((adj.unit.app GS).app V₀ s) = s := by
    exact congrArg (fun f => (f).app V₀ s) (adj.right_triangle_components SI)
  unfold commonPoint% frozenCommonTargetPointSections
    commonPoint% frozenCommonTargetPointCounit
    actualRRFrozenOriginalSerreAffinePointSection
  change (((Scheme.Modules.pullbackComp (qj).val (complexFibreι C₀ w.embedding)).inv.app SI).app ⊤)
      (((Scheme.Modules.pullback qπ).map ε).app ⊤
        ((((Scheme.Modules.pullbackComp qπ C.embedding).inv.app GS).app ⊤)
          (canonicalPullbackSection qA GS V₀ _ s))) = _
  congr 1
  change ((Scheme.Modules.pullback qπ).map ε).app ⊤
    ((((Scheme.Modules.pullbackComp qπ C.embedding).inv.app GS).app ⊤)
      (pullbackSectionTop qA GS V₀ _ s)) = _
  rw [pullbackProjection_sectionTop,pullbackComp_unit_section]
  change ((Scheme.Modules.pullback qπ).map ε).app ⊤
    (pullbackSectionTop qπ ((Scheme.Modules.pullback C.embedding).obj GS)
      (C.embedding ⁻¹ᵁ V₀) _ ((adj.unit.app GS).app V₀ s)) = _
  rw [ArithCoh.Archimedean.ActualOmegaTensorRefinement.pullbackSectionTop_map,htri]
  unfold pullbackSectionTop canonicalPullbackSection
  rw [pullbackUnit_restrict]
  change _ = ((Scheme.Modules.pullback qπ).obj SI).presheaf.map _
    (((Scheme.Modules.pullback qπ).obj SI).presheaf.map _ _)
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  congr 2

/-- Literal value of the original localized target on the original
extended closed cycle, before any Green-frame identification. -/
theorem originalCartierCommonStalkTargetPoint_extended_cycle
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) :
    originalCartierCommonStalkTargetPoint C hregular hdim w p hp j
      (originalCartierCommonExtendedCycleClass C hregular hdim w p hp j z hz) =
    actualRRFrozenOriginalSerreAffinePointSection C hregular hdim w p hp j k hk
      ((arithmeticCommonTwistDualAffineHomologyIso C I O (E).cartier
        (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι) d).hom
          (originalCartierCommonRestrictedCycleClass C hregular hdim w p hp j k hk z hz)) := by
  unfold originalCartierCommonStalkTargetPoint originalCartierCommonExtendedCycleClass
  simp only [ModuleCat.comp_apply,Iso.inv_hom_id_apply,
    Functor.comp_map,ModuleCat.ExtendScalars.map_tmul]
  rw [originalCartierCommonTargetStalkPointSections_tmul]
  simp only [map_one,mul_one,one_smul]
  rw [originalCartierCommonTargetPointSections_restrict,
    originalCartierCommonTargetAffine_restrict_cycle]

end ArithCoh.Faltings.RiemannRochConstruction
