module

public import RequestProject.SerreLambda.CommonTwistDualSheafQuasiIso
public import RequestProject.SerreLambda.CommonTwistDualAffineTarget
public import RequestProject.SerreLambda.S3BSerreEvaluationHomology
public import RequestProject.SerreLambda.SerreSourcePairAffineBasis

/-! The actual common omega-dual roof induces the independently constructed
geometric target map on its top homology sheaf. The square is derived from
actual affine Ext representatives and the original cycle projections, then
detected on a genuine simultaneous-frame basis including the complement. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite NumberField
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda

section EvaluationAssembly
variable {D : Type*} [Category* D] {A B C E T U : D}

/-- Abstract cancellation keeps concrete geometric homology maps opaque. -/
theorem serreEvaluationLeftAssembly (h : A ≅ B)
    (α : A ⟶ C) (β : B ⟶ E) (l : C ⟶ E)
    (t : E ⟶ T) (s : C ⟶ T) (v : A ⟶ T)
    (hn : h.hom ≫ β = α ≫ l) (hl : l ≫ t = s) (hv : α ≫ s = v) :
    β ≫ t = h.inv ≫ v := by
  apply (cancel_epi h.hom).1
  calc
    h.hom ≫ (β ≫ t) = (h.hom ≫ β) ≫ t := (Category.assoc _ _ _).symm
    _ = (α ≫ l) ≫ t := congrArg (fun w => w ≫ t) hn
    _ = α ≫ s := (Category.assoc _ _ _).trans (congrArg (fun w => α ≫ w) hl)
    _ = v := hv
    _ = h.hom ≫ (h.inv ≫ v) := (h.hom_inv_id_assoc v).symm

/-- The right square follows from the actual evaluation and affine squares. -/
theorem serreEvaluationRightAssembly (α : A ⟶ C) [Epi α]
    (r : C ⟶ E) (hr : A ⟶ B) (β : B ⟶ E)
    (t : E ⟶ T) (s : C ⟶ U) (u : B ⟶ T) (v : A ⟶ U) (g : U ⟶ T)
    (hn : hr ≫ β = α ≫ r) (hb : β ≫ t = u)
    (ha : α ≫ s = v) (hu : hr ≫ u = v ≫ g) :
    r ≫ t = s ≫ g := by
  apply (cancel_epi α).1
  calc
    α ≫ (r ≫ t) = (α ≫ r) ≫ t := (Category.assoc _ _ _).symm
    _ = (hr ≫ β) ≫ t := congrArg (fun w => w ≫ t) hn.symm
    _ = hr ≫ u := (Category.assoc _ _ _).trans (congrArg (fun w => hr ≫ w) hb)
    _ = v ≫ g := hu
    _ = α ≫ (s ≫ g) :=
      (congrArg (fun w => w ≫ g) ha.symm).trans (Category.assoc _ _ _)
end EvaluationAssembly

attribute [local irreducible] arithmeticCommonTwistDualHomologyIso
  arithmeticCommonTwistDualAffineHomologyIso s3bSerreHomologyIso s3bSerreAffineHomologyIso
  commonTwistDualSheafLeft commonTwistDualSheafRight serreEvaluationHomologyComparison

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
include hL
variable [((Scheme.Modules.pushforward C.embedding).obj L').IsFinitePresentation]
include hL'
local instance commonTwistDualTargetNaturality_evaluationAdditiveExplicit
    (V : (space (𝓞 K) C.dimension).Opens) :
    Functor.Additive (C := (space (𝓞 K) C.dimension).Modules)
      (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)) where
  map_add := rfl
local instance commonTwistDualTargetNaturality_evaluationAdditive
    (V : (space (𝓞 K) C.dimension).Opens) :
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).Additive where
  map_add := rfl

set_option maxHeartbeats 800000 in
/-- The actual global common target identification evaluates to the actual
affine common target identification under the canonical one-way comparison. -/
theorem arithmeticCommonTwistDualHomologyIso_evaluation
    {V : (space (𝓞 K) C.dimension).Opens} (d : SerreAffineFrameData C L hL V) :
    serreEvaluationHomologyComparison
      (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V))
      ((commonTwistDualSheafComplex (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f)).sc C.codimension) ≫
      (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).map
        (arithmeticCommonTwistDualHomologyIso C L L' hL hL' f).hom =
      (arithmeticCommonTwistDualAffineHomologyIso C L L' hL hL' f d).hom := by
  let F := (Scheme.Modules.pushforward C.embedding).obj L
  let G := (Scheme.Modules.pushforward C.embedding).obj L'
  let u := (Scheme.Modules.pushforward C.embedding).map f
  let E := SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)
  let l := commonTwistDualSheafLeft (𝓞 K) C.dimension F G u
  let l' := (E.mapHomologicalComplex (ComplexShape.up ℕ)).map l
  let h := HomologicalComplex.homologyMap l' C.codimension
  let α := serreEvaluationHomologyComparison E ((s3bDualSheafComplex (𝓞 K) C.dimension F).sc C.codimension)
  let β := serreEvaluationHomologyComparison E
    ((commonTwistDualSheafComplex (𝓞 K) C.dimension F G u).sc C.codimension)
  letI := commonTwistDualSheafLeft_evaluation_quasiIso (𝓞 K) C.dimension F G u
    V d.affine d.index.2.1 d.omega
  have hn := serreEvaluationHomologyComparison_naturality E
    ((shortComplexFunctor _ (ComplexShape.up ℕ) C.codimension).map l)
  change h ≫ β = α ≫ E.map (HomologicalComplex.homologyMap l C.codimension) at hn
  have hl : E.map (HomologicalComplex.homologyMap l C.codimension) ≫
      E.map (arithmeticCommonTwistDualHomologyIso C L L' hL hL' f).hom =
        E.map (s3bSerreHomologyIso C L hL).hom :=
    (E.map_comp (HomologicalComplex.homologyMap l C.codimension)
      (arithmeticCommonTwistDualHomologyIso C L L' hL hL' f).hom).symm.trans
        (E.congr_map (arithmeticCommonTwistDualHomologyIso_left C L L' hL hL' f))
  have H := serreEvaluationLeftAssembly (asIso h) α β
    (E.map (HomologicalComplex.homologyMap l C.codimension))
    (E.map (arithmeticCommonTwistDualHomologyIso C L L' hL hL' f).hom)
    (E.map (s3bSerreHomologyIso C L hL).hom)
    (s3bSerreAffineHomologyIso C L hL V d.affine).hom hn hl
    (s3bSerreEvaluationHomologyComparison_normalization C L hL V d.affine)
  simpa only [arithmeticCommonTwistDualAffineHomologyIso, Iso.trans_hom, Iso.symm_hom] using H

/-- The actual right homology square after evaluation on simultaneous
original frames, proved by the original affine Ext source action. -/
theorem arithmeticCommonTwistDualHomologyIso_right_evaluation
    {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V) (d' : SerreAffineFrameData C L' hL' V)
    (hj : d.index.1 = d'.index.1) (ha : d.index.2.1 = d'.index.2.1) :
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).map
      (HomologicalComplex.homologyMap
        (commonTwistDualSheafRight (𝓞 K) C.dimension
          ((Scheme.Modules.pushforward C.embedding).obj L)
          ((Scheme.Modules.pushforward C.embedding).obj L')
          ((Scheme.Modules.pushforward C.embedding).map f)) C.codimension ≫
        (arithmeticCommonTwistDualHomologyIso C L L' hL hL' f).hom) =
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).map
      ((s3bSerreHomologyIso C L' hL').hom ≫
        (Scheme.Modules.pushforward C.embedding).map (arithmeticSerreTargetMap C hL hL' f)) := by
  let F := (Scheme.Modules.pushforward C.embedding).obj L
  let G := (Scheme.Modules.pushforward C.embedding).obj L'
  let u := (Scheme.Modules.pushforward C.embedding).map f
  let E := SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)
  let r := commonTwistDualSheafRight (𝓞 K) C.dimension F G u
  let α := serreEvaluationHomologyComparison E ((s3bDualSheafComplex (𝓞 K) C.dimension G).sc C.codimension)
  let β := serreEvaluationHomologyComparison E
    ((commonTwistDualSheafComplex (𝓞 K) C.dimension F G u).sc C.codimension)
  let hr := HomologicalComplex.homologyMap
    ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map r) C.codimension
  haveI : Epi α := s3bSerreEvaluationHomologyComparison_epi C L' hL' V d'.affine
  have hn := serreEvaluationHomologyComparison_naturality E
    ((shortComplexFunctor _ (ComplexShape.up ℕ) C.codimension).map r)
  change hr ≫ β = α ≫ E.map (HomologicalComplex.homologyMap r C.codimension) at hn
  have hAffine : hr ≫ (arithmeticCommonTwistDualAffineHomologyIso C L L' hL hL' f d).hom =
      (s3bSerreAffineHomologyIso C L' hL' V d'.affine).hom ≫
        E.map ((Scheme.Modules.pushforward C.embedding).map (arithmeticSerreTargetMap C hL hL' f)) := by
    apply ConcreteCategory.hom_ext
    intro z
    exact arithmeticCommonTwistDualAffineHomologyIso_right C L L' hL hL' f d d' hj ha z
  have H := serreEvaluationRightAssembly α
    (E.map (HomologicalComplex.homologyMap r C.codimension)) hr β
    (E.map (arithmeticCommonTwistDualHomologyIso C L L' hL hL' f).hom)
    (E.map (s3bSerreHomologyIso C L' hL').hom)
    (arithmeticCommonTwistDualAffineHomologyIso C L L' hL hL' f d).hom
    (s3bSerreAffineHomologyIso C L' hL' V d'.affine).hom
    (E.map ((Scheme.Modules.pushforward C.embedding).map (arithmeticSerreTargetMap C hL hL' f)))
    hn (arithmeticCommonTwistDualHomologyIso_evaluation C L L' hL hL' f d)
    (s3bSerreEvaluationHomologyComparison_normalization C L' hL' V d'.affine) hAffine
  exact (E.map_comp (HomologicalComplex.homologyMap r C.codimension)
    (arithmeticCommonTwistDualHomologyIso C L L' hL hL' f).hom).trans
      (H.trans (E.map_comp (s3bSerreHomologyIso C L' hL').hom
        ((Scheme.Modules.pushforward C.embedding).map (arithmeticSerreTargetMap C hL hL' f))).symm)

/-- The genuine common dual sheaf roof induces exactly the independently
constructed Serre target map. Equality is detected on an actual ambient
basis, including opens outside the closed image. -/
theorem arithmeticCommonTwistDualHomologyIso_right :
    HomologicalComplex.homologyMap
      (commonTwistDualSheafRight (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f)) C.codimension ≫
      (arithmeticCommonTwistDualHomologyIso C L L' hL hL' f).hom =
    (s3bSerreHomologyIso C L' hL').hom ≫
      (Scheme.Modules.pushforward C.embedding).map (arithmeticSerreTargetMap C hL hL' f) := by
  apply serreModuleHom_ext_basis (serreSourcePairAffine_isBasis C L L' hL hL')
  intro V hV z
  by_cases he : C.embedding ⁻¹ᵁ V = ⊥
  · haveI := serrePushforwardSection_subsingleton C.embedding (arithmeticSerreTarget C L hL) he
    exact Subsingleton.elim _ _
  · obtain ⟨d, d', hj, ha⟩ := serreSourcePairAffine_frames C L L' hL hL' hV.1 hV.2 he
    exact congrArg (fun u => u.hom z)
      (arithmeticCommonTwistDualHomologyIso_right_evaluation C L L' hL hL' f d d' hj ha)

end Presented
end ArithCoh.SerreLambda
