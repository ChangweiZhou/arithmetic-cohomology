import RequestProject.Archimedean.ThetaFamily.OrderedGraphAffineSlice
import RequestProject.Archimedean.ThetaFamily.OriginalOpenCartesianIdeal
import RequestProject.Archimedean.ThetaFamily.OriginalFixedFactorInclusionCoherence

/-!
# Actual affine ideal transports and their abstract composition boundary

This owner contains the literal point and graph chart comparisons and the
five-factor source isomorphism. The actual transports retain their public names,
module carriers, and five map origins. The source isomorphism and its inclusion
law specialize the same generic definition, whose inclusion proof composes the
five proved triangles before any ordered-parameter schemes are substituted.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart

/-- Compose five inclusion triangles while their objects remain abstract. -/
private theorem fiveFactorIso_inclusion
    {D : Type*} [Category D] {M₀ M₁ M₂ M₃ M₄ M₅ L : D}
    (e₀ : M₀ ≅ M₁) (e₁ : M₁ ≅ M₂) (e₂ : M₂ ≅ M₃)
    (e₃ : M₃ ≅ M₄) (e₄ : M₄ ≅ M₅)
    (a₀ : M₀ ⟶ L) (a₁ : M₁ ⟶ L) (a₂ : M₂ ⟶ L)
    (a₃ : M₃ ⟶ L) (a₄ : M₄ ⟶ L) (a₅ : M₅ ⟶ L)
    (h₀ : e₀.hom ≫ a₁ = a₀) (h₁ : e₁.hom ≫ a₂ = a₁)
    (h₂ : e₂.hom ≫ a₃ = a₂) (h₃ : e₃.hom ≫ a₄ = a₃)
    (h₄ : e₄.hom ≫ a₅ = a₄) :
    (e₀ ≪≫ e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄).hom ≫ a₅ = a₀ := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [h₄, h₃, h₂, h₁, h₀]

/-- The shared five-factor restriction/pullback transport. Its definition
keeps each original map, while actual chart specializations reuse this origin. -/
def fiveFactorChartSourceIso
    {U X Y T : Scheme.{0}} (u : U ⟶ X) (j : X ⟶ Y)
    (δ : U ⟶ T) (t : T ⟶ Y) [IsOpenImmersion u] [IsOpenImmersion t]
    (h : u ≫ j = δ ≫ t) {M : Y.Modules} {N : T.Modules}
    (e : M.restrict t ≅ N) :
    ((Scheme.Modules.pullback j).obj M).restrict u ≅
      (Scheme.Modules.pullback δ).obj N :=
  (Scheme.Modules.restrictFunctorIsoPullback u).app
      ((Scheme.Modules.pullback j).obj M) ≪≫
    (Scheme.Modules.pullbackComp u j).app M ≪≫
    (Scheme.Modules.pullbackCongr h).app M ≪≫
    (Scheme.Modules.pullbackComp δ t).symm.app M ≪≫
    (Scheme.Modules.pullback δ).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback t).symm.app M ≪≫ e)

/-- The five actual pullback/restriction transports preserve an inclusion.
The schemes and modules are abstract at this proof boundary; the receiver
supplies the original graph-chart isomorphism and its proved inclusion law. -/
theorem fiveFactorChartSourceIso_inclusion
    {U X Y T : Scheme.{0}} (u : U ⟶ X) (j : X ⟶ Y)
    (δ : U ⟶ T) (t : T ⟶ Y) [IsOpenImmersion u] [IsOpenImmersion t]
    (h : u ≫ j = δ ≫ t) {M : Y.Modules} {N : T.Modules}
    (ι : M ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (κ : N ⟶ SheafOfModules.unit T.ringCatSheaf)
    (e : M.restrict t ≅ N)
    (he : e.hom ≫ κ = (Scheme.Modules.restrictFunctor t).map ι ≫
      (Scheme.Modules.restrictUnitIso t).hom) :
    (fiveFactorChartSourceIso u j δ t h e).hom ≫
        originalPulledInclusion δ κ =
      (Scheme.Modules.restrictFunctor u).map (originalPulledInclusion j ι) ≫
        (Scheme.Modules.restrictUnitIso u).hom := by
  have ht := fixedFactorRestriction_inclusion t ι
  change (Scheme.Modules.restrictFunctorIsoPullback t).hom.app M ≫
      originalPulledInclusion t ι =
    (Scheme.Modules.restrictFunctor t).map ι ≫
      (Scheme.Modules.restrictUnitIso t).hom at ht
  have hg :
      ((Scheme.Modules.restrictFunctorIsoPullback t).symm.app M ≪≫ e).hom ≫ κ =
        originalPulledInclusion t ι := by
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
    rw [he, ← ht]
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  exact fiveFactorIso_inclusion
    ((Scheme.Modules.restrictFunctorIsoPullback u).app
      ((Scheme.Modules.pullback j).obj M))
    ((Scheme.Modules.pullbackComp u j).app M)
    ((Scheme.Modules.pullbackCongr h).app M)
    ((Scheme.Modules.pullbackComp δ t).symm.app M)
    ((Scheme.Modules.pullback δ).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback t).symm.app M ≪≫ e))
    ((Scheme.Modules.restrictFunctor u).map (originalPulledInclusion j ι) ≫
      (Scheme.Modules.restrictUnitIso u).hom)
    (originalPulledInclusion u (originalPulledInclusion j ι))
    (originalPulledInclusion (u ≫ j) ι)
    (originalPulledInclusion (δ ≫ t) ι)
    (originalPulledInclusion δ (originalPulledInclusion t ι))
    (originalPulledInclusion δ κ)
    (fixedFactorRestriction_inclusion u (originalPulledInclusion j ι))
    (fixedFactorPullbackComp_inclusion u j ι)
    (fixedFactorPullbackCongr_inclusion h ι)
    (fixedFactorPullbackComp_inv_inclusion δ t ι)
    (fixedFactorPullbackMap_inclusion δ
      ((Scheme.Modules.restrictFunctorIsoPullback t).symm.app M ≪≫ e).hom
      (originalPulledInclusion t ι) κ hg)

variable {K : Type} [Field K] [NumberField K]
    {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
    {n : ℕ} {i : Fin n}
    {b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left}
    (d : Data C σ n i b)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)

local notation "X" => complexFibre C σ
local notation "B" => CategoryTheory.Comma.left (orderedParameters C σ n)
local notation "f" => complexFibreMap C σ
local notation "β" => CategoryTheory.Comma.hom (orderedParameters C σ n)
local notation "A" => CommRingCat.carrier (CategoryTheory.Functor.obj
  (AlgebraicGeometry.PresheafedSpace.presheaf
    (AlgebraicGeometry.SheafedSpace.toPresheafedSpace
      (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace
        (AlgebraicGeometry.Scheme.toLocallyRingedSpace X))))
  (Opposite.op (Data.curveOpen d)))
local notation "R" => CommRingCat.carrier (CategoryTheory.Functor.obj
  (AlgebraicGeometry.PresheafedSpace.presheaf
    (AlgebraicGeometry.SheafedSpace.toPresheafedSpace
      (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace
        (AlgebraicGeometry.Scheme.toLocallyRingedSpace B))))
  (Opposite.op (Data.parameterOpen d)))
local notation "u" => IsAffineOpen.fromSpec (Data.curveAffine d)
local notation "t" => tensorToOrderedTotal d
local notation "j" => orderedFibreMap C σ n b hb
local notation "q" => Subtype.val (orderedFibrePoint C σ n b hb i)
local notation "s" => graphOver (complexFibreMap C σ)
  (orderedParameterPoint C σ n i) (orderedParameterPoint_over C σ n i)

local instance idealCurveSectionAlgebra : Algebra ℂ A :=
  affineSectionAlgebra f d.curveOpen
local instance idealParameterSectionAlgebra : Algebra ℂ R :=
  affineSectionAlgebra β d.parameterOpen

private instance orderedGraphClosed : IsClosedImmersion s := by
  letI : IsProper f := complexFibreMap_isProper C σ
  exact familySection_closed (orderedProjection C σ n)
    ⟨s, graphOver_snd f (orderedParameterPoint C σ n i)
      (orderedParameterPoint_over C σ n i)⟩

private instance orderedPointClosed : IsClosedImmersion q := by
  letI : IsProper f := complexFibreMap_isProper C σ
  exact familySection_closed f (orderedFibrePoint C σ n b hb i)

/-- The literal spectrum of the actual specialized section evaluation. -/
def pointSpec : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom
    (GraphSlice.pointEvaluation (coordinateSectionAlgHom d)
      (parameterSectionAlgHom d hb)).toRingHom)

instance pointSpec_isClosedImmersion : IsClosedImmersion (pointSpec d hb) := by
  apply IsClosedImmersion.spec_of_surjective
  intro c
  refine ⟨algebraMap ℂ A c, ?_⟩
  exact ((GraphSlice.pointEvaluation (coordinateSectionAlgHom d)
    (parameterSectionAlgHom d hb)).commutes c).trans (Algebra.algebraMap_self_apply («R» := ℂ) c)

/-- The point chart is cartesian because its left vertical map is the identity
and its right vertical map is the actual affine open immersion. -/
theorem pointSpec_originalPoint_isPullback :
    IsPullback (pointSpec d hb) (𝟙 (Spec (CommRingCat.of ℂ))) u q :=
  IsPullback.of_vert_isIso_mono
    ⟨by simpa only [Category.id_comp] using pointEvaluationSpec_fromSpec d hb⟩

/-- The original graph ideal restricted to the actual tensor chart. -/
def graphChartIdealIso :
    ((s).ker.toModules).restrict t ≅ (graphSpec d).ker.toModules :=
  originalOpenCartesianIdealIso s (graphSpec d) d.parameterAffine.fromSpec t
    (graphSpec_orderedGraph_isPullback d)

theorem graphChartIdealIso_inclusion :
    (graphChartIdealIso d).hom ≫ (graphSpec d).ker.toModulesι =
      (Scheme.Modules.restrictFunctor t).map (s).ker.toModulesι ≫
        (Scheme.Modules.restrictUnitIso t).hom :=
  originalOpenCartesianIdealIso_inclusion s (graphSpec d) d.parameterAffine.fromSpec t
    (graphSpec_orderedGraph_isPullback d)

/-- The same graph chart comparison expressed with the actual pullback. -/
private def graphPullbackIdealIso :
    (Scheme.Modules.pullback t).obj (s).ker.toModules ≅ (graphSpec d).ker.toModules :=
  (Scheme.Modules.restrictFunctorIsoPullback t).symm.app (s).ker.toModules ≪≫
    graphChartIdealIso d

private theorem graphPullbackIdealIso_inclusion :
    (graphPullbackIdealIso d).hom ≫ (graphSpec d).ker.toModulesι =
      originalPulledInclusion t (s).ker.toModulesι := by
  have h := fixedFactorRestriction_inclusion t (s).ker.toModulesι
  change (Scheme.Modules.restrictFunctorIsoPullback t).hom.app (s).ker.toModules ≫
      originalPulledInclusion t (s).ker.toModulesι =
    (Scheme.Modules.restrictFunctor t).map (s).ker.toModulesι ≫
      (Scheme.Modules.restrictUnitIso t).hom at h
  simp only [graphPullbackIdealIso, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, Category.assoc]
  rw [graphChartIdealIso_inclusion, ← h]
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- The original point ideal restricted to its actual affine point chart. -/
def pointChartIdealIso :
    ((q).ker.toModules).restrict u ≅ (pointSpec d hb).ker.toModules :=
  originalOpenCartesianIdealIso q (pointSpec d hb) (𝟙 _) u
    (pointSpec_originalPoint_isPullback d hb)

theorem pointChartIdealIso_inclusion :
    (pointChartIdealIso d hb).hom ≫ (pointSpec d hb).ker.toModulesι =
      (Scheme.Modules.restrictFunctor u).map (q).ker.toModulesι ≫
        (Scheme.Modules.restrictUnitIso u).hom :=
  originalOpenCartesianIdealIso_inclusion q (pointSpec d hb) (𝟙 _) u
    (pointSpec_originalPoint_isPullback d hb)

/-- The exact source transport along the proved actual slice-chart equality. -/
def chartIdealSourceIso :
    ((Scheme.Modules.pullback j).obj (s).ker.toModules).restrict u ≅
      (Scheme.Modules.pullback (sliceSpec d hb)).obj (graphSpec d).ker.toModules :=
  fiveFactorChartSourceIso u j (sliceSpec d hb) t
    (sliceSpec_toOrderedTotal d hb).symm (graphChartIdealIso d)

end ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart
