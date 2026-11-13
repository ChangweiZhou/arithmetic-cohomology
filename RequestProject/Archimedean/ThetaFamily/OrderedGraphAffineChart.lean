import RequestProject.Archimedean.ThetaFamily.OrderedParameterFibre
import RequestProject.Archimedean.ThetaFamily.GraphSliceAlgebra
import RequestProject.Archimedean.AffineSchemePoint
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Actual affine charts of the ordered graph at a parameter point

An affine neighborhood of the selected curve point and an affine neighborhood
of the actual parameter are chosen inside the inverse image of that curve
chart. The coordinate map is `resLE`; the algebra map is the original `appLE`.
Both complex algebra structures are `affineSectionAlgebra` for the original
structural morphisms. The parameter evaluation comes from the genuine point,
using `affinePointSectionHom` and its canonical `ΓSpecIso` formula.

The tensor spectrum embeds into the genuine ordered total space. The spectrum
of the literal graph quotient is proved to be the restriction of the original
ordered graph, including its cartesian square. No ideal/module comparison,
kernel-preservation assertion, flatness of the point, or gluing is asserted.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean.OrderedFamily
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart

variable {K : Type} [Field K] [NumberField K]

/-- Only geometric neighborhood data, all constructed by `chooseData` below. -/
structure Data (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (n : ℕ) (i : Fin n)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left) where
  curveOpen : (complexFibre C σ).Opens
  curveAffine : IsAffineOpen curveOpen
  parameterOpen : (orderedParameters C σ n).left.Opens
  parameterAffine : IsAffineOpen parameterOpen
  parameter_mem : b default ∈ parameterOpen
  mapsTo : parameterOpen ≤ orderedParameterPoint C σ n i ⁻¹ᵁ curveOpen

/-- Actual affine neighborhoods exist without smoothness, distinctness,
or a flatness assumption on the parameter point. -/
def chooseData (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (n : ℕ) (i : Fin n)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left) :
    Data C σ n i b := by
  let eU := exists_isAffineOpen_mem_and_subset
    (X := complexFibre C σ) (x := orderedParameterPoint C σ n i (b default))
    (U := ⊤) (by trivial)
  let U := Classical.choose eU
  have hU := Classical.choose_spec eU
  let eV := exists_isAffineOpen_mem_and_subset
    (X := (orderedParameters C σ n).left) (x := b default)
    (U := orderedParameterPoint C σ n i ⁻¹ᵁ U) hU.2.1
  let V := Classical.choose eV
  have hV := Classical.choose_spec eV
  exact ⟨U, hU.1, V, hV.1, hV.2.1, hV.2.2⟩

variable {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
    {n : ℕ} {i : Fin n}
    {b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left}
    (d : Data C σ n i b)

local notation "X" => complexFibre C σ
local notation "B" => CategoryTheory.Comma.left (orderedParameters C σ n)
local notation "f" => complexFibreMap C σ
local notation "β" => CategoryTheory.Comma.hom (orderedParameters C σ n)
local notation "g" => orderedParameterPoint C σ n i
local notation "U" => d.curveOpen
local notation "V" => d.parameterOpen
local notation "A" => Γ(X, U)
local notation "R" => Γ(B, V)

local instance curveSectionAlgebra : Algebra ℂ A := affineSectionAlgebra f U
local instance parameterSectionAlgebra : Algebra ℂ R := affineSectionAlgebra β V

theorem curve_mem : (b ≫ g) default ∈ U := by
  simpa only [Scheme.Hom.comp_apply] using d.mapsTo d.parameter_mem

/-- The genuine coordinate morphism restricted to the selected opens. -/
def coordinateRestriction : (V).toScheme ⟶ (U).toScheme := (g).resLE U V d.mapsTo

@[reassoc] theorem coordinateRestriction_ι :
    coordinateRestriction d ≫ (U).ι = (V).ι ≫ g :=
  Scheme.Hom.resLE_comp_ι g d.mapsTo

/-- The literal map of original section rings. -/
def coordinateSectionMap : A ⟶ R := (g).appLE U V d.mapsTo

/-- Scalar compatibility is derived from the actual over-base equation. -/
theorem coordinateSectionMap_scalar :
    affineSectionScalarMap f U ≫ coordinateSectionMap d =
      affineSectionScalarMap β V := by
  dsimp only [affineSectionScalarMap, coordinateSectionMap]
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE,
    orderedParameterPoint_over]

/-- The actual `g : A →ₐ[ℂ] R` required by the two-ring specialization. -/
def coordinateSectionAlgHom : A →ₐ[ℂ] R where
  toRingHom := (coordinateSectionMap d).hom
  commutes' c := by
    change (coordinateSectionMap d).hom ((affineSectionScalarMap f U).hom c) =
      (affineSectionScalarMap β V).hom c
    exact congrArg (fun k : CommRingCat.of ℂ ⟶ R => k.hom c)
      (coordinateSectionMap_scalar d)

/-- The spectrum of the section map is the actual restricted coordinate. -/
theorem coordinateSpec_fromSpec :
    Spec.map (coordinateSectionMap d) ≫ d.curveAffine.fromSpec =
      d.parameterAffine.fromSpec ≫ g :=
  IsAffineOpen.SpecMap_appLE_fromSpec g d.curveAffine d.parameterAffine d.mapsTo

/-- A version in the literal open subschemes, before their global inclusions. -/
theorem coordinateSpec_eq_restriction :
    Spec.map (coordinateSectionMap d) =
      d.parameterAffine.isoSpec.inv ≫ coordinateRestriction d ≫
        d.curveAffine.isoSpec.hom := by
  apply (cancel_mono d.curveAffine.fromSpec).1
  rw [coordinateSpec_fromSpec]
  simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc,
    coordinateRestriction_ι]

def curveStructure : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ A))

def parameterStructure : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

theorem curveStructure_fromSpec :
    curveStructure d = d.curveAffine.fromSpec ≫ f :=
  spec_affineSectionScalarMap f U d.curveAffine

theorem parameterStructure_fromSpec :
    parameterStructure d = d.parameterAffine.fromSpec ≫ β :=
  spec_affineSectionScalarMap β V d.parameterAffine

theorem coordinateSpec_over :
    Spec.map (coordinateSectionMap d) ≫ curveStructure d =
      parameterStructure d := by
  change Spec.map (coordinateSectionMap d) ≫ Spec.map (affineSectionScalarMap f U) =
    Spec.map (affineSectionScalarMap β V)
  rw [← Spec.map_comp, coordinateSectionMap_scalar]

/-- The product chart retains the original first and second scalar maps. -/
def tensorToOrderedTotal : Spec (CommRingCat.of (A ⊗[ℂ] R)) ⟶ orderedTotal C σ n :=
  (pullbackSpecIso ℂ A R).inv ≫
    pullback.map (curveStructure d) (parameterStructure d) f β
      d.curveAffine.fromSpec d.parameterAffine.fromSpec (𝟙 _)
      (by simpa only [Category.comp_id] using curveStructure_fromSpec d)
      (by simpa only [Category.comp_id] using parameterStructure_fromSpec d)

instance tensorToOrderedTotal_isOpenImmersion :
    IsOpenImmersion (tensorToOrderedTotal d) := by
  dsimp only [tensorToOrderedTotal]
  infer_instance

def tensorCurveProjection : Spec (CommRingCat.of (A ⊗[ℂ] R)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] R).toRingHom)

def tensorParameterProjection :
    Spec (CommRingCat.of (A ⊗[ℂ] R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : R →ₐ[ℂ] A ⊗[ℂ] R).toRingHom)

@[reassoc] theorem tensorToOrderedTotal_first :
    tensorToOrderedTotal d ≫ pullback.fst f β =
      tensorCurveProjection d ≫ d.curveAffine.fromSpec := by
  simp only [tensorToOrderedTotal, curveStructure, parameterStructure, Category.assoc, pullback.map,
    pullback.lift_fst, pullbackSpecIso_inv_fst_assoc, tensorCurveProjection] <;> rfl

@[reassoc] theorem tensorToOrderedTotal_projection :
    tensorToOrderedTotal d ≫ orderedProjection C σ n =
      tensorParameterProjection d ≫ d.parameterAffine.fromSpec := by
  simp only [tensorToOrderedTotal, curveStructure, parameterStructure, orderedProjection,
    Category.assoc, pullback.map,
    pullback.lift_snd, pullbackSpecIso_inv_snd_assoc, tensorParameterProjection] <;> rfl

/-- The spectrum of the literal graph quotient `a ⊗ r ↦ g*(a) r`. -/
def graphSpec : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⊗[ℂ] R)) :=
  Spec.map (CommRingCat.ofHom
    (GraphSlice.graphQuotient (coordinateSectionAlgHom d)).toRingHom)

@[reassoc] theorem graphSpec_first :
    graphSpec d ≫ tensorCurveProjection d = Spec.map (coordinateSectionMap d) := by
  rw [graphSpec, tensorCurveProjection, ← Spec.map_comp]
  congr 1
  ext a
  change coordinateSectionAlgHom d a * 1 = coordinateSectionAlgHom d a
  exact mul_one _

@[reassoc] theorem graphSpec_projection :
    graphSpec d ≫ tensorParameterProjection d = 𝟙 _ := by
  rw [graphSpec, tensorParameterProjection, ← Spec.map_comp]
  have h : CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : R →ₐ[ℂ] A ⊗[ℂ] R).toRingHom ≫
      CommRingCat.ofHom (GraphSlice.graphQuotient (coordinateSectionAlgHom d)).toRingHom =
        𝟙 (CommRingCat.of R) := by
    ext r
    change coordinateSectionAlgHom d 1 * r = r
    rw [map_one, one_mul]
  rw [h, Spec.map_id]

/-- On the actual affine product the quotient spectrum is the actual graph. -/
theorem graphSpec_eq_graphOver :
    graphSpec d ≫ (pullbackSpecIso ℂ A R).inv =
      graphOver (curveStructure d) (Spec.map (coordinateSectionMap d))
        (coordinateSpec_over d) := by
  dsimp only [curveStructure, parameterStructure]
  apply pullback.hom_ext
  · simpa only [Category.assoc, pullbackSpecIso_inv_fst, graphOver_fst,
      tensorCurveProjection] using graphSpec_first d
  · simpa only [Category.assoc, pullbackSpecIso_inv_snd, graphOver_snd,
      tensorParameterProjection] using graphSpec_projection d

instance graphSpec_isClosedImmersion : IsClosedImmersion (graphSpec d) :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (GraphSlice.graphQuotient (coordinateSectionAlgHom d)).toRingHom)
    (GraphSlice.graphQuotient_surjective (coordinateSectionAlgHom d))

/-- Identification with the original global ordered graph, through its actual chart. -/
theorem graphSpec_toOrderedGraph :
    graphSpec d ≫ tensorToOrderedTotal d =
      d.parameterAffine.fromSpec ≫ graphOver f g (orderedParameterPoint_over C σ n i) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, tensorToOrderedTotal_first, graphSpec_first_assoc,
      coordinateSpec_fromSpec, graphOver_fst]
  · simp only [Category.assoc, tensorToOrderedTotal_projection,
      graphSpec_projection_assoc, Category.id_comp, graphOver_snd, Category.comp_id]

private theorem tensor_hom_ext {Z : Scheme.{0}}
    {k l : Z ⟶ Spec (CommRingCat.of (A ⊗[ℂ] R))}
    (h₁ : k ≫ tensorCurveProjection d = l ≫ tensorCurveProjection d)
    (h₂ : k ≫ tensorParameterProjection d = l ≫ tensorParameterProjection d) : k = l := by
  apply (cancel_mono (pullbackSpecIso ℂ A R).inv).1
  apply pullback.hom_ext
  · simpa only [Category.assoc, pullbackSpecIso_inv_fst, tensorCurveProjection] using h₁
  · simpa only [Category.assoc, pullbackSpecIso_inv_snd, tensorParameterProjection] using h₂

/-- This is an actual open-base-change square of the original ordered graph.
Its proof uses the two product projections and the monic affine open immersion. -/
theorem graphSpec_orderedGraph_isPullback :
    IsPullback (graphSpec d) d.parameterAffine.fromSpec (tensorToOrderedTotal d)
      (graphOver f g (orderedParameterPoint_over C σ n i)) := by
  let s := graphOver f g (orderedParameterPoint_over C σ n i)
  have h := graphSpec_toOrderedGraph d
  have h₁ (c : PullbackCone (tensorToOrderedTotal d) s) :
      c.fst ≫ tensorCurveProjection d ≫ d.curveAffine.fromSpec = c.snd ≫ g := by
    have hc := congrArg (fun k => k ≫ pullback.fst f β) c.condition
    simpa only [s, Category.assoc, tensorToOrderedTotal_first, graphOver_fst] using hc
  have h₂ (c : PullbackCone (tensorToOrderedTotal d) s) :
      c.fst ≫ tensorParameterProjection d ≫ d.parameterAffine.fromSpec = c.snd := by
    have hc := congrArg (fun k => k ≫ orderedProjection C σ n) c.condition
    simpa only [s, Category.assoc, tensorToOrderedTotal_projection,
      graphOver_snd, Category.comp_id] using hc
  apply IsPullback.of_isLimit (c := PullbackCone.mk (graphSpec d) d.parameterAffine.fromSpec h)
  refine PullbackCone.IsLimit.mk h (fun c => c.fst ≫ tensorParameterProjection d) ?_ ?_ ?_
  · intro c
    apply tensor_hom_ext d
    · rw [Category.assoc, graphSpec_first]
      apply (cancel_mono d.curveAffine.fromSpec).1
      simpa only [Category.assoc, coordinateSpec_fromSpec] using
        (congrArg (fun k => k ≫ g) (h₂ c)).trans (h₁ c).symm
    · simp only [Category.assoc, graphSpec_projection, Category.comp_id]
  · intro c
    simpa only [Category.assoc] using h₂ c
  · intro c m hm₁ _
    have hm := congrArg (fun k => k ≫ tensorParameterProjection d) hm₁
    simpa only [Category.assoc, graphSpec_projection, Category.comp_id] using hm

variable (hb : b ≫ CategoryTheory.Comma.hom (orderedParameters C σ n) = 𝟙 _)

private theorem parameter_range : Set.range b ⊆ Set.range (V).ι := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨b x, ?_⟩, rfl⟩
  simpa only [Subsingleton.elim x (default : Spec (CommRingCat.of ℂ))] using d.parameter_mem

/-- The genuine parameter point, factored through the actual affine open. -/
def parameterPointOnOpen : AffineSchemePoint β V :=
  ⟨IsOpenImmersion.lift (V).ι b (parameter_range d), by
    rw [IsOpenImmersion.lift_fac_assoc]
    exact hb⟩

/-- The literal `b : R →ₐ[ℂ] ℂ` for graph specialization, using original scalars. -/
def parameterSectionAlgHom : R →ₐ[ℂ] ℂ where
  toRingHom := (affinePointSectionHom d.parameterAffine
    (parameterPointOnOpen d hb).val).hom
  commutes' c :=
    ((affinePoint_over_iff_commutes β d.parameterAffine
      (parameterPointOnOpen d hb).val).mp (parameterPointOnOpen d hb).property) c

/-- Its value is the original section pullback followed by canonical `ΓSpecIso`. -/
theorem parameterSectionAlgHom_eq_appTop :
    CommRingCat.ofHom (parameterSectionAlgHom d hb).toRingHom =
      (V).topIso.inv ≫ (parameterPointOnOpen d hb).val.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom :=
  affinePointSectionHom_eq_appTop d.parameterAffine (parameterPointOnOpen d hb).val

theorem parameterSpec_fromSpec :
    Spec.map (CommRingCat.ofHom (parameterSectionAlgHom d hb).toRingHom) ≫
        d.parameterAffine.fromSpec = b := by
  change Spec.map (affinePointSectionHom d.parameterAffine
    (parameterPointOnOpen d hb).val) ≫ d.parameterAffine.fromSpec = b
  rw [spec_affinePointSectionHom]
  simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc,
    parameterPointOnOpen, IsOpenImmersion.lift_fac]

/-- The specialized evaluation is the original global point `b ≫ g_i`.
The endpoint is an equality of scheme maps, not an assumed ideal comparison. -/
theorem pointEvaluationSpec_fromSpec :
    Spec.map (CommRingCat.ofHom
      (GraphSlice.pointEvaluation (coordinateSectionAlgHom d)
        (parameterSectionAlgHom d hb)).toRingHom) ≫ d.curveAffine.fromSpec =
      (orderedFibrePoint C σ n b hb i).val := by
  change Spec.map (coordinateSectionMap d ≫
      CommRingCat.ofHom (parameterSectionAlgHom d hb).toRingHom) ≫
        d.curveAffine.fromSpec = b ≫ g
  rw [Spec.map_comp, Category.assoc, coordinateSpec_fromSpec,
    ← Category.assoc, parameterSpec_fromSpec]

end ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart
