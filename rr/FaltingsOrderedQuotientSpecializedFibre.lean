import RequestProject.Archimedean.ThetaFamily.OrderedQuotientComparisonIsIso
import RequestProject.Archimedean.ThetaFamily.OrderedQuotientPointCoordinates
import FaltingsOrderedInverseDeterminantPointFibre
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion

/-!
# The original quotient fibre and the literal point-insertion quotient

This source composes the already proved canonical beta isomorphism with
inclusion-normalized specialization and canonical coefficient pullback.
The coefficient is the original E, the ordered list is the actual list of
parameter points, and repeated points and the empty list are allowed.
No exactness, beta invertibility, cohomological finiteness or H1 vanishing
is added as a premise. This is a quotient comparison, not arithmetic RR.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.SheafCoh ArithCoh.Geom

namespace ArithCoh.Archimedean.ThetaFamily

/-- Coefficient transport of the iterated kernel, normalized by its inclusion.
This uses the actual adjunction-kernel map at each insertion. -/
def iteratedCoefficientComparison {X B : Scheme.{0}} (f : X ⟶ B)
    {E F : X.Modules} (e : E ≅ F) (ss : List (FamilySection f)) :
    {a : iteratedKernel f E ss ≅ iteratedKernel f F ss //
      a.hom ≫ iteratedInclusion f F ss = iteratedInclusion f E ss ≫ e.hom} := by
  induction ss with
  | nil =>
      refine ⟨e, ?_⟩
      change e.hom ≫ 𝟙 F = 𝟙 E ≫ e.hom
      exact (Category.comp_id e.hom).trans (Category.id_comp e.hom).symm
  | cons s ss ih =>
      refine ⟨twistDownIsoOfIso s.val ih.val, ?_⟩
      change (twistDownIsoOfIso s.val ih.val).hom ≫
          ((insertionSequence s.val (iteratedKernel f F ss)).f ≫ iteratedInclusion f F ss) =
        ((insertionSequence s.val (iteratedKernel f E ss)).f ≫ iteratedInclusion f E ss) ≫ e.hom
      rw [← Category.assoc, twistDownIsoOfIso_insertion_inclusion, Category.assoc,
        ih.property, Category.assoc]

/-- The cokernel coefficient transport is fixed by the two actual inclusions. -/
def iteratedCokernelCoefficientIso {X B : Scheme.{0}} (f : X ⟶ B)
    {E F : X.Modules} (e : E ≅ F) (ss : List (FamilySection f)) :
    cokernel (iteratedInclusion f E ss) ≅ cokernel (iteratedInclusion f F ss) :=
  cokernel.mapIso _ _ (iteratedCoefficientComparison f e ss).val e
    (iteratedCoefficientComparison f e ss).property.symm

/-- The actual cokernel projection commutes with coefficient transport. -/
theorem iteratedCokernelCoefficientIso_projection {X B : Scheme.{0}} (f : X ⟶ B)
    {E F : X.Modules} (e : E ≅ F) (ss : List (FamilySection f)) :
    cokernel.π (iteratedInclusion f E ss) ≫
      (iteratedCokernelCoefficientIso f e ss).hom =
        e.hom ≫ cokernel.π (iteratedInclusion f F ss) := by
  simp only [iteratedCokernelCoefficientIso, cokernel.mapIso_hom,
    cokernel.map, cokernel.π_desc]

/-- H0 of an actual curve sheaf is Gamma of its actual structural pushforward,
with the existing base scalar action, not an independently chosen equivalence. -/
def complexPushforwardH0GammaEquiv {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    HR (baseHom f) M 0 ≃ₗ[ℂ]
      (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj
        ((Scheme.Modules.pushforward f).obj M) where
  toAddEquiv := (H0AddEquiv (modAb M) ⊤).trans
    (ArithCoh.ClosedImmersion.globalSectionsEquiv f M).symm
  map_smul' r x := by
    change H0AddEquiv (modAb M) ⊤ (H'map (baseAct (baseHom f) M r) 0 ⊤ x) = _
    rw [H'map_apply, H0AddEquiv_comp_mk₀, baseAct_app]
    change baseSec (baseHom f) ⊤ r • (show Γ(M, ⊤) from H0AddEquiv (modAb M) ⊤ x) =
      f.appTop (baseSec (baseHom (𝟙 (Spec (CommRingCat.of ℂ)))) ⊤ r) •
        (show Γ(M, ⊤) from H0AddEquiv (modAb M) ⊤ x)
    have hs : f.appTop (baseSec (baseHom (𝟙 (Spec (CommRingCat.of ℂ)))) ⊤ r) =
        baseSec (baseHom f) ⊤ r := by
      simpa only [← ArithCoh.ClosedImmersion.baseHom_comp, Category.comp_id] using
        ArithCoh.ClosedImmersion.baseSec_preimage f
          (baseHom (𝟙 (Spec (CommRingCat.of ℂ)))) ⊤ r
    rw [hs]

/-- Exterior transport uses the actual exterior functor on the given map in
both directions. -/
def actualExteriorEquiv {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (n : ℕ) (e : V ≃ₗ[ℂ] W) :
    (⋀[ℂ]^n V) ≃ₗ[ℂ] (⋀[ℂ]^n W) :=
  LinearEquiv.ofLinear (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ r).left)
  (hb : b ≫ (orderedParameters C σ r).hom = 𝟙 _)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)

local instance orderedSpecializedHasExt : HasExt.{0}
    (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

local notation "j" => orderedFibreMap C σ r b hb
local notation "f" => complexFibreMap C σ
local notation "ss" => List.ofFn (orderedFibrePoint C σ r b hb)

/-- The literal original coefficient pulls back to E along the actual first projection. -/
def orderedCoefficientFibreIso :
    (Scheme.Modules.pullback j).obj (orderedCoefficient C σ r E) ≅ E :=
  (Scheme.Modules.pullbackComp j
      (pullback.fst f (orderedParameters C σ r).hom)).app E ≪≫
    (Scheme.Modules.pullbackCongr (orderedFibreMap_first C σ r b hb)).app E ≪≫
    (Scheme.Modules.pullbackId (complexFibre C σ)).app E

/-- The genuine point-insertion quotient on the original curve and coefficient. -/
abbrev orderedSpecializedPointQuotient : (complexFibre C σ).Modules :=
  cokernel (iteratedInclusion f E ss)

/-- Specialization of the actual total quotient all the way to the original E.
Both constituent comparisons preserve their original quotient projections. -/
def orderedTotalQuotientSpecializationIso :
    (Scheme.Modules.pullback j).obj (orderedTotalInsertionQuotient C σ r E) ≅
      orderedSpecializedPointQuotient C σ r b hb E :=
  fullOrderedIteratedCokernelIso C σ r b hb hSmooth
      (orderedCoefficient C σ r E) (pullback_locallyRankOne _ E hE) ≪≫
    iteratedCokernelCoefficientIso f (orderedCoefficientFibreIso C σ r b hb E) ss

/-- The full original projection is normalized by the canonical coefficient map. -/
theorem orderedTotalQuotientSpecializationIso_projection :
    (Scheme.Modules.pullback j).map
        (cokernel.π (iteratedInclusion (orderedProjection C σ r)
          (orderedCoefficient C σ r E) (orderedSections C σ r))) ≫
      (orderedTotalQuotientSpecializationIso C σ r b hb hSmooth E hE).hom =
        (orderedCoefficientFibreIso C σ r b hb E).hom ≫
          cokernel.π (iteratedInclusion f E ss) := by
  rw [orderedTotalQuotientSpecializationIso, Iso.trans_hom, ← Category.assoc,
    fullOrderedIteratedCokernelIso_projection,
    iteratedCokernelCoefficientIso_projection]

/-- The SAME original beta, followed by the actual normalized specialization. -/
def orderedQuotientSpecializedPointIso :
    (Scheme.Modules.pullback b).obj (orderedQuotient C σ r E) ≅
      (Scheme.Modules.pushforward f).obj
        (orderedSpecializedPointQuotient C σ r b hb E) :=
  orderedQuotientComparisonIso C σ r b hb hSmooth E hE ≪≫
    (Scheme.Modules.pushforward f).mapIso
      (orderedTotalQuotientSpecializationIso C σ r b hb hSmooth E hE)

/-- Explicit original-beta normalization, with no alternative fibre map. -/
theorem orderedQuotientSpecializedPointIso_hom :
    (orderedQuotientSpecializedPointIso C σ r b hb hSmooth E hE).hom =
      orderedQuotientComparisonMap C σ r b hb E ≫
        (Scheme.Modules.pushforward f).map
          (orderedTotalQuotientSpecializationIso C σ r b hb hSmooth E hE).hom := rfl

/-- Global sections of the original quotient fibre, with its canonical complex scalars,
are the global sections of the literal specialized point quotient pushforward. -/
def orderedQuotientSpecializedPointGammaEquiv :
    orderedQuotientGeometricPointFibre C σ r E b ≃ₗ[ℂ]
      (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj
        ((Scheme.Modules.pushforward f).obj
          (orderedSpecializedPointQuotient C σ r b hb E)) :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    (orderedQuotientSpecializedPointIso C σ r b hb hSmooth E hE)).toLinearEquiv

/-- The canonical beta/specialization comparison lands in H0 of the literal
point-insertion quotient on E. -/
def orderedQuotientSpecializedH0Equiv :
    orderedQuotientGeometricPointFibre C σ r E b ≃ₗ[ℂ]
      pointH C σ (orderedSpecializedPointQuotient C σ r b hb E) 0 :=
  (orderedQuotientSpecializedPointGammaEquiv C σ r b hb hSmooth E hE).trans
    (complexPushforwardH0GammaEquiv f
      (orderedSpecializedPointQuotient C σ r b hb E)).symm

include hSmooth hE in
/-- Finiteness of the specialized quotient H0 is inherited from the actual
rank-r quotient fibre, not assumed from ambient curve cohomology. -/
theorem orderedSpecializedPointQuotientH0_finite :
    FiniteDimensional ℂ (pointH C σ (orderedSpecializedPointQuotient C σ r b hb E) 0) := by
  let e := (orderedQuotientSpecializedH0Equiv C σ r b hb hSmooth E hE).symm.trans
    (orderedQuotientPointChartCoordinates C σ hSmooth r E hE b
      (orderedQuotientPointChartChosen C σ hSmooth r E hE b))
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

include hSmooth hE in
/-- The literal degree-r exterior power above is the genuine top degree. -/
theorem orderedSpecializedPointQuotientH0_finrank :
    Module.finrank ℂ (pointH C σ (orderedSpecializedPointQuotient C σ r b hb E) 0) = r := by
  let e := (orderedQuotientSpecializedH0Equiv C σ r b hb hSmooth E hE).symm.trans
    (orderedQuotientPointChartCoordinates C σ hSmooth r E hE b
      (orderedQuotientPointChartChosen C σ hSmooth r E hE b))
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    using e.finrank_eq

/-- The checked chart-independent inverse determinant fibre comparison, now
transported by the SAME beta to the actual specialized quotient cohomology. -/
def orderedInverseDeterminantSpecializedH0Equiv :
    orderedInverseDeterminantGeometricPointFibre C σ hSmooth r E hE b ≃ₗ[ℂ]
      Module.Dual ℂ (⋀[ℂ]^r
        (pointH C σ (orderedSpecializedPointQuotient C σ r b hb E) 0)) :=
  (orderedInverseDeterminantPointEquiv C σ hSmooth r E hE b).trans
    (actualExteriorEquiv r
      (orderedQuotientSpecializedH0Equiv C σ r b hb hSmooth E hE)).symm.dualMap

/-- The dual exterior transport is normalized on the image of every original
quotient exterior vector, fixing its direction without a scalar ambiguity. -/
theorem orderedInverseDeterminantSpecializedH0Equiv_apply_image
    (v : orderedInverseDeterminantGeometricPointFibre C σ hSmooth r E hE b)
    (w : ⋀[ℂ]^r (orderedQuotientGeometricPointFibre C σ r E b)) :
    orderedInverseDeterminantSpecializedH0Equiv C σ r b hb hSmooth E hE v
        (actualExteriorEquiv r
          (orderedQuotientSpecializedH0Equiv C σ r b hb hSmooth E hE) w) =
      orderedInverseDeterminantPointEquiv C σ hSmooth r E hE b v w := by
  exact congrArg (orderedInverseDeterminantPointEquiv C σ hSmooth r E hE b v)
    ((actualExteriorEquiv r
      (orderedQuotientSpecializedH0Equiv C σ r b hb hSmooth E hE)).symm_apply_apply w)

end ArithCoh.Archimedean.ThetaFamily
