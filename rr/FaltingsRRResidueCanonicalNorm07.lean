import FaltingsRRResidueCanonicalNorm06

/-!
# Residue norm on `omegaAdj`: chart-independence, part VII (frame lift and uniqueness)

* `conormalWedge_cast_injective`: the literal conormal wedge, transported to the
  ambient degree, determines the quotient value (abstract linear algebra).
* `exists_frameLift`: on a nested refinement, the adjunction value of the frame
  generator is the projection of an ambient vector whose conormal wedge is the
  signed ambient wedge.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Faltings.ResidueCanonicalNorm

section Abstract

variable {R N M Q : Type*} [CommRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] {n d : ℕ}
  (f : N →ₗ[R] M) (b : Module.Basis (Fin n) R N)
  (g : M →ₗ[R] Q) (hExact : Function.Exact f g) (hg : Function.Surjective g)
  (q : Module.Basis (Fin 1) R Q) (e : M ≃ₗ[R] N × Q)
  (hf : ∀ x, e (f x) = (x, 0)) (he : ∀ x, g x = (e x).2)

include hExact hg q e hf he in
/-- The conormal wedge in the ambient degree determines the quotient value. -/
theorem conormalWedge_cast_injective (hd : n + 1 = d) (y y' : M)
    (hw : exteriorPower.ιMulti R d
        (fun j => (Fin.snoc (fun v => f (b v)) y : Fin (n + 1) → M) (Fin.cast hd.symm j)) =
      exteriorPower.ιMulti R d
        (fun j => (Fin.snoc (fun v => f (b v)) y' : Fin (n + 1) → M) (Fin.cast hd.symm j))) :
    g y = g y' := by
  apply (conormalWedgeEquiv f b g hExact hg q e hf he).injective
  rw [conormalWedgeEquiv_apply, conormalWedgeEquiv_apply]
  apply (ComplexFibreNormalizedNestedAdjunction.exteriorDegreeEquiv (R := R) (M := M) hd).injective
  rw [ComplexFibreNormalizedNestedAdjunction.exteriorDegreeEquiv_wedge,
    ComplexFibreNormalizedNestedAdjunction.exteriorDegreeEquiv_wedge]
  exact hw

/-- Tensoring with a generator of a free rank-one module is injective. -/
theorem tmul_left_injective_of_equiv {D L : Type*} [AddCommGroup D] [Module R D]
    [AddCommGroup L] [Module R L] (ψ : D ≃ₗ[R] R) (φ : D) (hφ : ψ φ = 1) :
    Function.Injective (fun u : L => φ ⊗ₜ[R] u) := by
  intro u u' huu
  have key : ∀ w : L, (TensorProduct.lid R L) (TensorProduct.map ψ.toLinearMap LinearMap.id
      (φ ⊗ₜ[R] w)) = w := by
    intro w
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
    simp only [LinearEquiv.coe_coe, hφ, LinearMap.id_apply, one_smul]
  rw [← key u, ← key u']
  exact congrArg _ (congrArg _ huu)

end Abstract

section FrameLift

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)) {S T : CommRingCat}
  (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ S) (g : S ⟶ T)
  [IsOpenImmersion (Spec.map (f ≫ g))]
  (k : C.regularImmersion.ι) (a : Spec T ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (q : Module.Basis (Fin 1) T (nestedKaehlerModule C σ i f g))

local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

theorem originalRRNormalGenerator_tmul_injective :
    Function.Injective (fun u : ⋀[T]^C.dimension (nestedAmbientModule C σ i f g) =>
      originalRRNormalGenerator C σ i f g k a h ⊗ₜ[T] u) := by
  refine tmul_left_injective_of_equiv
    ((normalDeterminantAssociativity C σ i f g).symm.trans
      (dualDeterminantFrame (conormalBasis C σ i (f ≫ g) k a h)))
    (originalRRNormalGenerator C σ i f g k a h) ?_
  simp only [originalRRNormalGenerator, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]

include hSmooth in
theorem nestedKaehlerProjection_surjective :
    Function.Surjective (nestedKaehlerProjection C σ i f g) := by
  letI : Algebra (chartRing C.toProjectiveFlatRelativeCurve σ i) S := f.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  have := complexFibreDoubleCotangent_surjective C.toProjectiveFlatRelativeCurve σ hSmooth i S T
  rw [nestedKaehlerProjection, doubleExtendLinearMap_eq_baseChange]
  exact this

/-- **Frame lift.** The adjunction value of the signed frame generator is the
projection of an ambient vector whose ordered conormal wedge is the signed ambient
wedge. -/
theorem exists_frameLift :
    ∃ x : nestedAmbientModule C σ i f g,
      nestedKaehlerProjection C σ i f g x =
        normalizedNestedAdjunction C σ i f g k a h hSmooth q
          (originalRRNormalGenerator C σ i f g k a h ⊗ₜ[T]
            ((-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension
              (nestedAmbientBasis C σ i f g))) ∧
      exteriorPower.ιMulti T C.dimension
          (fun j => (Fin.snoc (fun v => nestedCotangentInjection C σ i f g
            (nestedEquationBasis C σ i f g k a h v)) x : Fin (C.codimension + 1) → _)
            (Fin.cast C.codimension_add_one.symm j)) =
        (-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension (nestedAmbientBasis C σ i f g) := by
  obtain ⟨x, hx⟩ := nestedKaehlerProjection_surjective C σ i f g hSmooth
    (normalizedNestedAdjunction C σ i f g k a h hSmooth q
      (originalRRNormalGenerator C σ i f g k a h ⊗ₜ[T]
        ((-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension (nestedAmbientBasis C σ i f g))))
  refine ⟨x, hx, ?_⟩
  have hl := normalizedNestedAdjunction_generator_lift C σ i f g k a h hSmooth q x
  rw [hx] at hl
  have h2 := (normalizedNestedAdjunction C σ i f g k a h hSmooth q).injective hl
  have h3 := originalRRNormalGenerator_tmul_injective C σ i f g k a h h2
  rw [← h3, nestedAmbientDegreeEquiv_wedge]

end FrameLift

section WedgeTransport

/-- Scalar extension transports a wedge identity. -/
theorem wedge_transport {T R : Type*} [CommRing T] [CommRing R] [Algebra T R]
    {M M' : Type*} [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module R M']
    (κ : R ⊗[T] M →ₗ[R] M') (d : ℕ) (v w : Fin d → M) (c : T)
    (hvw : exteriorPower.ιMulti T d v = c • exteriorPower.ιMulti T d w) :
    exteriorPower.ιMulti R d (fun j => κ ((1 : R) ⊗ₜ[T] v j)) =
      algebraMap T R c • exteriorPower.ιMulti R d (fun j => κ ((1 : R) ⊗ₜ[T] w j)) := by
  have := congrArg (fun z => exteriorPower.map d κ
    (scalarExtensionExteriorMap (R := T) (S := R) d ((1 : R) ⊗ₜ[T] z))) hvw
  simp only [TensorProduct.tmul_smul, ← algebraMap_smul R c, map_smul,
    scalarExtensionExteriorMap_tmul_wedge, one_smul, exteriorPower.map_apply_ιMulti] at this
  exact this

end WedgeTransport

section NestedToCommon

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame

variable {A S T R : CommRingCat.{0}} (f : A ⟶ S) (g : S ⟶ T) (τ : T ⟶ R)

/-- The canonical comparison of the nested scalar extension, followed by one more
extension, with the single extension along the composite. -/
def nestedToCommon (X : ModuleCat.{0} A) :
    (ModuleCat.extendScalars τ.hom).obj
        ((ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj X)) ⟶
      (ModuleCat.extendScalars ((f ≫ g) ≫ τ).hom).obj X :=
  (ModuleCat.extendScalars τ.hom).map ((ModuleCat.extendScalarsComp f.hom g.hom).inv.app X) ≫
    (ModuleCat.extendScalarsComp (f ≫ g).hom τ.hom).inv.app X

theorem nestedToCommon_naturality {X Y : ModuleCat.{0} A} (u : X ⟶ Y) :
    (ModuleCat.extendScalars τ.hom).map
        ((ModuleCat.extendScalars g.hom).map ((ModuleCat.extendScalars f.hom).map u)) ≫
      nestedToCommon f g τ Y =
    nestedToCommon f g τ X ≫ (ModuleCat.extendScalars ((f ≫ g) ≫ τ).hom).map u := by
  have h1 := (ModuleCat.extendScalarsComp f.hom g.hom).inv.naturality u
  have h2 := (ModuleCat.extendScalarsComp (f ≫ g).hom τ.hom).inv.naturality u
  simp only [Functor.comp_map] at h1 h2
  unfold nestedToCommon
  rw [← Category.assoc, ← Functor.map_comp]
  erw [h1]
  simp only [Functor.map_comp, Category.assoc]
  erw [h2]
  rfl

theorem nestedToCommon_one_tmul_one_tmul (X : ModuleCat.{0} A) (x : X) :
    nestedToCommon f g τ X ((1 : R) ⊗ₜ[T, τ.hom]
        (((ModuleCat.extendScalarsComp f.hom g.hom).hom.app X) ((1 : T) ⊗ₜ[A, (f ≫ g).hom] x))) =
      ((1 : R) ⊗ₜ[A, ((f ≫ g) ≫ τ).hom] x : (ModuleCat.extendScalars ((f ≫ g) ≫ τ).hom).obj X) := by
  have e1 : (ModuleCat.extendScalarsComp f.hom g.hom).inv.app X
      ((ModuleCat.extendScalarsComp f.hom g.hom).hom.app X ((1 : T) ⊗ₜ[A, (f ≫ g).hom] x)) =
      ((1 : T) ⊗ₜ[A, (f ≫ g).hom] x) :=
    ((ModuleCat.extendScalarsComp f.hom g.hom).app X).hom_inv_id_apply _
  have e2 : (ModuleCat.extendScalarsComp (f ≫ g).hom τ.hom).inv.app X
      ((ModuleCat.extendScalarsComp (f ≫ g).hom τ.hom).hom.app X
        ((1 : R) ⊗ₜ[A, ((f ≫ g) ≫ τ).hom] x)) = ((1 : R) ⊗ₜ[A, ((f ≫ g) ≫ τ).hom] x) :=
    ((ModuleCat.extendScalarsComp (f ≫ g).hom τ.hom).app X).hom_inv_id_apply _
  have h := ModuleCat.extendScalarsComp_hom_app_one_tmul (f ≫ g).hom τ.hom X x
  unfold nestedToCommon
  rw [ConcreteCategory.comp_apply, ModuleCat.ExtendScalars.map_tmul]
  erw [e1]
  rw [h] at e2
  exact e2

theorem nestedToCommon_one_tmul_compHom (X : ModuleCat.{0} A)
    (z : (ModuleCat.extendScalars (f ≫ g).hom).obj X) :
    nestedToCommon f g τ X ((1 : R) ⊗ₜ[T, τ.hom]
        (((ModuleCat.extendScalarsComp f.hom g.hom).hom.app X) z)) =
      (ModuleCat.extendScalarsComp (f ≫ g).hom τ.hom).inv.app X ((1 : R) ⊗ₜ[T, τ.hom] z) := by
  have e1 : (ModuleCat.extendScalarsComp f.hom g.hom).inv.app X
      ((ModuleCat.extendScalarsComp f.hom g.hom).hom.app X z) = z :=
    ((ModuleCat.extendScalarsComp f.hom g.hom).app X).hom_inv_id_apply _
  unfold nestedToCommon
  rw [ConcreteCategory.comp_apply, ModuleCat.ExtendScalars.map_tmul]
  erw [e1]
  rfl

theorem nestedToCommon_map_one_tmul {X Y : ModuleCat.{0} A} (u : X ⟶ Y)
    (x : (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj X)) :
    nestedToCommon f g τ Y ((1 : R) ⊗ₜ[T, τ.hom]
        ((ModuleCat.extendScalars g.hom).map ((ModuleCat.extendScalars f.hom).map u) x)) =
      (ModuleCat.extendScalars ((f ≫ g) ≫ τ).hom).map u
        (nestedToCommon f g τ X ((1 : R) ⊗ₜ[T, τ.hom] x)) := by
  have h := congrArg (fun φ => φ ((1 : R) ⊗ₜ[T, τ.hom] x)) (nestedToCommon_naturality f g τ u)
  simp only [ConcreteCategory.comp_apply, ModuleCat.ExtendScalars.map_tmul] at h
  exact h

end NestedToCommon

section CommonFrame

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
open ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)) {S T R : CommRingCat.{0}}
  (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ S) (g : S ⟶ T) (τ : T ⟶ R)
  [IsOpenImmersion (Spec.map (f ≫ g))] [IsOpenImmersion (Spec.map τ)]
  (k : C.regularImmersion.ι) (a : Spec T ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)

local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

theorem nestedToCommon_equationBasis (v : Fin C.codimension) :
    nestedToCommon f g τ (polynomialConormalModule C.toProjectiveFlatRelativeCurve σ i)
        ((1 : R) ⊗ₜ[T, τ.hom] nestedEquationBasis C σ i f g k a h v) =
      conormalBasis C σ i ((f ≫ g) ≫ τ) k (Spec.map τ ≫ a)
        (OriginalConormalFrameRefinement.factorization C σ i (f ≫ g) τ k a h) v := by
  rw [conormalBasis_refine C σ i (f ≫ g) τ k a h v, nestedEquationBasis, Module.Basis.map_apply]
  exact nestedToCommon_one_tmul_compHom f g τ _ _

theorem nestedToCommon_ambientBasis (j : Fin C.dimension) :
    nestedToCommon f g τ (polynomialAmbientModule C.toProjectiveFlatRelativeCurve σ i)
        ((1 : R) ⊗ₜ[T, τ.hom] nestedAmbientBasis C σ i f g j) =
      extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i ((f ≫ g) ≫ τ) j := by
  rw [nestedAmbientBasis, Module.Basis.map_apply, extendedAmbientBasis_apply,
    extendedAmbientBasis_apply]
  exact nestedToCommon_one_tmul_one_tmul f g τ _ _

/-- The cotangent injection on the common receiver. -/
abbrev commonCotangentInjection :=
  (ModuleCat.extendScalars ((f ≫ g) ≫ τ).hom).map (ModuleCat.ofHom
    (complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i).cotangentComplex)

/-- The Kähler projection on the common receiver. -/
abbrev commonKaehlerProjection :=
  (ModuleCat.extendScalars ((f ≫ g) ≫ τ).hom).map (ModuleCat.ofHom (X := polynomialAmbientModule
      C.toProjectiveFlatRelativeCurve σ i)
    (Y := ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
      (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))
    (complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i).toKaehler)

theorem nestedToCommon_kaehlerProjection (x : nestedAmbientModule C σ i f g) :
    nestedToCommon f g τ (ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
      (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))
        ((1 : R) ⊗ₜ[T, τ.hom] nestedKaehlerProjection C σ i f g x) =
      commonKaehlerProjection C σ i f g τ
        (nestedToCommon f g τ (polynomialAmbientModule C.toProjectiveFlatRelativeCurve σ i)
          ((1 : R) ⊗ₜ[T, τ.hom] x)) :=
  nestedToCommon_map_one_tmul f g τ _ x

theorem nestedToCommon_cotangentInjection (x : nestedConormalModule C σ i f g) :
    nestedToCommon f g τ (polynomialAmbientModule C.toProjectiveFlatRelativeCurve σ i)
        ((1 : R) ⊗ₜ[T, τ.hom] nestedCotangentInjection C σ i f g x) =
      commonCotangentInjection C σ i f g τ
        (nestedToCommon f g τ (polynomialConormalModule C.toProjectiveFlatRelativeCurve σ i)
          ((1 : R) ⊗ₜ[T, τ.hom] x)) :=
  nestedToCommon_map_one_tmul f g τ _ x

theorem nestedToCommon_frameWedge (x : nestedAmbientModule C σ i f g)
    (hx : exteriorPower.ιMulti T C.dimension
          (fun j => (Fin.snoc (fun v => nestedCotangentInjection C σ i f g
            (nestedEquationBasis C σ i f g k a h v)) x : Fin (C.codimension + 1) → _)
            (Fin.cast C.codimension_add_one.symm j)) =
        (-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension (nestedAmbientBasis C σ i f g)) :
    exteriorPower.ιMulti R C.dimension
        (fun j => (Fin.snoc (fun v => commonCotangentInjection C σ i f g τ
          (conormalBasis C σ i ((f ≫ g) ≫ τ) k (Spec.map τ ≫ a)
            (OriginalConormalFrameRefinement.factorization C σ i (f ≫ g) τ k a h) v))
          (nestedToCommon f g τ (polynomialAmbientModule C.toProjectiveFlatRelativeCurve σ i)
            ((1 : R) ⊗ₜ[T, τ.hom] x)) : Fin (C.codimension + 1) → _)
          (Fin.cast C.codimension_add_one.symm j)) =
      (-1 : R) ^ i.val • exteriorPower.ιMulti R C.dimension
        (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i ((f ≫ g) ≫ τ)) := by
  letI : Algebra T R := τ.hom.toAlgebra
  have hw := wedge_transport (T := T) (R := R)
    (nestedToCommon f g τ (polynomialAmbientModule C.toProjectiveFlatRelativeCurve σ i)).hom
    C.dimension _ _ _ hx
  have hs : algebraMap T R ((-1 : T) ^ i.val) = (-1 : R) ^ i.val := by
    rw [map_pow, map_neg, map_one]
  rw [hs] at hw
  convert hw using 2
  · funext j
    generalize Fin.cast C.codimension_add_one.symm j = m
    refine Fin.lastCases ?_ (fun v => ?_) m
    · simp only [Fin.snoc_last]
      rfl
    · simp only [Fin.snoc_castSucc]
      erw [nestedToCommon_cotangentInjection C σ i f g τ,
        nestedToCommon_equationBasis C σ i f g τ k a h v]
  · congr 1
    funext j
    exact (nestedToCommon_ambientBasis C σ i f g τ j).symm

end CommonFrame



section CommonUnique

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)) {R : CommRingCat.{0}}
  (F : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ R) [IsOpenImmersion (Spec.map F)]
  (k : C.regularImmersion.ι) (aR : Spec R ⟶ (conormalCover C k).toScheme)
  (hR : refinedChartMap C.toProjectiveFlatRelativeCurve σ i F ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = aR ≫ (conormalCover C k).ι)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

/-- The common-receiver wedge condition characterizing the frame value. -/
def IsCommonFrameLift (y : extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i F) : Prop :=
  exteriorPower.ιMulti R C.dimension
      (fun j => (Fin.snoc (fun v => (ModuleCat.extendScalars F.hom).map (ModuleCat.ofHom
          (complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i).cotangentComplex)
        (conormalBasis C σ i F k aR hR v)) y : Fin (C.codimension + 1) → _)
        (Fin.cast C.codimension_add_one.symm j)) =
    (-1 : R) ^ i.val • exteriorPower.ιMulti R C.dimension
      (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i F)

set_option maxHeartbeats 1000000 in
include hSmooth in
/-- **Uniqueness of the frame value on the common receiver.** -/
theorem commonFrameLift_unique
    (qR : Module.Basis (Fin 1) R ((ModuleCat.extendScalars F.hom).obj
      (ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
        (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))))
    (y y' : extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i F)
    (hy : IsCommonFrameLift C σ i F k aR hR y) (hy' : IsCommonFrameLift C σ i F k aR hR y') :
    (ModuleCat.extendScalars F.hom).map (ModuleCat.ofHom (X := polynomialAmbientModule
        C.toProjectiveFlatRelativeCurve σ i)
      (Y := ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
        (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))
      (complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i).toKaehler) y =
    (ModuleCat.extendScalars F.hom).map (ModuleCat.ofHom (X := polynomialAmbientModule
        C.toProjectiveFlatRelativeCurve σ i)
      (Y := ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
        (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))
      (complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i).toKaehler) y' := by
  letI : Algebra (chartRing C.toProjectiveFlatRelativeCurve σ i) R := F.hom.toAlgebra
  let P := complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i
  let E := complexFibreCotangentBaseChange C.toProjectiveFlatRelativeCurve σ hSmooth i R
  let eM : (ModuleCat.extendScalars F.hom).obj (polynomialAmbientModule
      C.toProjectiveFlatRelativeCurve σ i) ≃ₗ[R] R ⊗[chartRing C.toProjectiveFlatRelativeCurve σ i]
        P.CotangentSpace := LinearEquiv.refl R _
  let eN : (ModuleCat.extendScalars F.hom).obj (polynomialConormalModule
      C.toProjectiveFlatRelativeCurve σ i) ≃ₗ[R] R ⊗[chartRing C.toProjectiveFlatRelativeCurve σ i]
        P.Cotangent := LinearEquiv.refl R _
  let eQ : (ModuleCat.extendScalars F.hom).obj (ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
        (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i))) ≃ₗ[R]
      R ⊗[chartRing C.toProjectiveFlatRelativeCurve σ i]
        KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) := LinearEquiv.refl R _
  let fR := ((ModuleCat.extendScalars F.hom).map (ModuleCat.ofHom P.cotangentComplex)).hom
  let gR := ((ModuleCat.extendScalars F.hom).map (ModuleCat.ofHom (X := polynomialAmbientModule
        C.toProjectiveFlatRelativeCurve σ i)
      (Y := ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
        (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i))) P.toKaehler)).hom
  have hfR : ∀ x, eM (fR x) = P.cotangentComplex.baseChange R (eN x) := fun x => rfl
  have hgR : ∀ x, eQ (gR x) = P.toKaehler.baseChange R (eM x) := fun x => rfl
  let e' := eM.trans (E.val.trans (LinearEquiv.prodCongr eN.symm eQ.symm))
  have hf : ∀ x, e' (fR x) = (x, 0) := by
    intro x
    change (LinearEquiv.prodCongr eN.symm eQ.symm) (E.val (eM (fR x))) = (x, 0)
    rw [hfR, E.property.1]
    rfl
  have he : ∀ x, gR x = (e' x).2 := by
    intro x
    apply eQ.injective
    rw [hgR, E.property.2]
    rfl
  have hExact : Function.Exact fR gR := by
    intro y
    have := (complexFibreCotangentBaseChange_exact C.toProjectiveFlatRelativeCurve σ hSmooth i R) (eM y)
    exact this
  have hsurj : Function.Surjective gR :=
    complexFibreCotangentBaseChange_surjective C.toProjectiveFlatRelativeCurve σ hSmooth i R
  exact conormalWedge_cast_injective fR (conormalBasis C σ i F k aR hR) gR hExact hsurj
    qR e' hf he C.codimension_add_one y y' (hy.trans hy'.symm)

end CommonUnique

end ArithCoh.Faltings.ResidueCanonicalNorm
