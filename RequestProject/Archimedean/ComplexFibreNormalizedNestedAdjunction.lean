import RequestProject.Archimedean.ComplexFibreNestedAdjunctionReceiver
import RequestProject.Archimedean.ComplexFibreLocalizedAdjunction

/-!
# Normalized adjunction on the literal nested receiver

The conormal basis is the transported original arithmetic equation basis.
The only frame supplied here is a rank-one basis of the literal twice-extended
Kähler quotient. The ambient degree is transported using the curve's proved
codimension relation, and the adjunction map is the named geometric constructor.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction

/-- Canonical change of exterior degree along an equality of natural numbers. -/
def exteriorDegreeEquiv
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m n : ℕ} (h : m = n) : (⋀[R]^m M) ≃ₗ[R] (⋀[R]^n M) := by
  cases h
  exact LinearEquiv.refl R _

/-- Degree transport preserves the ordered wedge, with its explicit index cast. -/
theorem exteriorDegreeEquiv_wedge
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m n : ℕ} (h : m = n) (v : Fin m → M) :
    exteriorDegreeEquiv (R := R) h (exteriorPower.ιMulti R m v) =
      exteriorPower.ιMulti R n (fun j => v (Fin.cast h.symm j)) := by
  cases h
  rfl

/-- Two extension-of-scalars functors give a map between the literal nested
module objects, without first converting a tensor expression into that target. -/
def doubleExtendLinearMap
    {A S T : CommRingCat} (f : A ⟶ S) (g : S ⟶ T)
    {M N : ModuleCat A} (u : M →ₗ[A] N) :
    (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj M) →ₗ[T]
      (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj N) :=
  ((ModuleCat.extendScalars g.hom).map
    ((ModuleCat.extendScalars f.hom).map (ModuleCat.ofHom (X := M) (Y := N) u))).hom

/-- The functorial construction is the actual twice-base-changed linear map.
The comparison is proved for abstract modules before any geometric carrier is
substituted, so it introduces no compatibility hypothesis. -/
theorem doubleExtendLinearMap_eq_baseChange
    {A S T : CommRingCat} (f : A ⟶ S) (g : S ⟶ T)
    {M N : ModuleCat A} (u : M →ₗ[A] N) :
    letI : Algebra A S := f.hom.toAlgebra
    letI : Algebra S T := g.hom.toAlgebra
    doubleExtendLinearMap f g u = (u.baseChange S).baseChange T := by
  letI : Algebra A S := f.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  rfl

/-- The bundled and literal double-extension carriers are the same module.
The identity comparison is checked before applying exterior or dual functors. -/
def doubleExtendCarrierEquiv
    {A S T : CommRingCat} (f : A ⟶ S) (g : S ⟶ T) (M : ModuleCat A) :
    letI : Algebra A S := f.hom.toAlgebra
    letI : Algebra S T := g.hom.toAlgebra
    (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj M) ≃ₗ[T]
      (T ⊗[S] (S ⊗[A] M)) := by
  letI : Algebra A S := f.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  exact LinearEquiv.refl T _

/-- Both the equation and quotient bases use the same identity carrier
comparisons as the determinant and quotient transports. -/
def doubleExtendBasisAsTensor
    {A S T : CommRingCat} (f : A ⟶ S) (g : S ⟶ T)
    {M : ModuleCat A} {ι : Type*}
    (b : Module.Basis ι T
      ((ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj M))) :
    letI : Algebra A S := f.hom.toAlgebra
    letI : Algebra S T := g.hom.toAlgebra
    Module.Basis ι T (T ⊗[S] (S ⊗[A] M)) := by
  letI : Algebra A S := f.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  exact b.map (doubleExtendCarrierEquiv f g M)

private def exteriorCarrierEquiv
    {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N) :
    (⋀[R]^n M) ≃ₗ[R] (⋀[R]^n N) :=
  LinearEquiv.ofLinear (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by
      have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext x
        exact e.apply_symm_apply x
      rw [← exteriorPower.map_comp, h, exteriorPower.map_id])
    (by
      have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
        ext x
        exact e.symm_apply_apply x
      rw [← exteriorPower.map_comp, h, exteriorPower.map_id])

private theorem exteriorCarrierEquiv_wedge
    {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N) (v : Fin n → M) :
    exteriorCarrierEquiv n e (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti R n (e ∘ v) :=
  exteriorPower.map_apply_ιMulti (n := n) e.toLinearMap v

private theorem exteriorCarrierInverseDual_wedge
    {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N)
    (φ : Module.Dual R (⋀[R]^n M)) (v : Fin n → M) :
    (exteriorCarrierEquiv n e).symm.dualMap φ
      (exteriorPower.ιMulti R n (e ∘ v)) = φ (exteriorPower.ιMulti R n v) := by
  rw [← exteriorCarrierEquiv_wedge n e v]
  exact congrArg φ ((exteriorCarrierEquiv n e).symm_apply_apply _)

/-- Fix the scalar ring before instantiating a composition with large carriers. -/
private def composeLinear
    {R U V W : Type*} [Semiring R]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    [Module R U] [Module R V] [Module R W]
    (p : U ≃ₗ[R] V) (q : V ≃ₗ[R] W) : U ≃ₗ[R] W :=
  p ≪≫ₗ q

/-- Build the determinant source transport over plain modules with its scalar
and both endpoints fixed before any nested carrier is substituted. -/
private def adjunctionCarrierSourceMap
    {R N M N' M' : Type*} [CommRing R]
    [AddCommGroup N] [AddCommGroup M] [AddCommGroup N'] [AddCommGroup M']
    [Module R N] [Module R M] [Module R N'] [Module R M']
    (n : ℕ) (eN : N ≃ₗ[R] N') (eM : M ≃ₗ[R] M') :
    ((Module.Dual R (⋀[R]^n N)) ⊗[R] (⋀[R]^(n + 1) M)) ≃ₗ[R]
      ((Module.Dual R (⋀[R]^n N')) ⊗[R] (⋀[R]^(n + 1) M')) :=
  TensorProduct.congr
    (R := R) (R₂ := R) (σ₁₂ := RingHom.id R) (σ₂₁ := RingHom.id R)
    (exteriorCarrierEquiv n eN).symm.dualMap (exteriorCarrierEquiv (n + 1) eM)

/-- Transport normalization is checked over plain modules before any bundled
extension-of-scalars carriers are substituted. -/
private theorem adjunctionCarrierTransport_lift
    {R N M Q N' M' Q' : Type*} [CommRing R]
    [AddCommGroup N] [AddCommGroup M] [AddCommGroup Q]
    [AddCommGroup N'] [AddCommGroup M'] [AddCommGroup Q']
    [Module R N] [Module R M] [Module R Q]
    [Module R N'] [Module R M'] [Module R Q']
    (n : ℕ) (eN : N ≃ₗ[R] N') (eM : M ≃ₗ[R] M') (eQ : Q ≃ₗ[R] Q')
    (J : ((Module.Dual R (⋀[R]^n N')) ⊗[R] (⋀[R]^(n + 1) M')) ≃ₗ[R] Q')
    (u : N →ₗ[R] M) (v : M →ₗ[R] Q)
    (b : Module.Basis (Fin n) R N) (φ : Module.Dual R (⋀[R]^n N)) (x : M)
    (w : Fin n → M') (y : Q')
    (hi : eM ∘ (fun j => u (b j)) = w) (hv : eQ (v x) = y)
    (hJ : J (((exteriorCarrierEquiv n eN).symm.dualMap φ) ⊗ₜ[R]
        exteriorPower.ιMulti R (n + 1) (Fin.snoc w (eM x))) =
      (exteriorCarrierEquiv n eN).symm.dualMap φ
        (exteriorPower.ιMulti R n (b.map eN)) • y) :
    composeLinear (R := R) (adjunctionCarrierSourceMap n eN eM)
      (composeLinear (R := R) J eQ.symm)
      (φ ⊗ₜ[R] exteriorPower.ιMulti R (n + 1)
        (Fin.snoc (fun j => u (b j)) x)) =
      φ (exteriorPower.ιMulti R n b) • v x := by
  apply eQ.injective
  rw [map_smul, hv]
  simp only [composeLinear, adjunctionCarrierSourceMap, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply,
    exteriorCarrierEquiv_wedge, Fin.comp_snoc]
  rw [hi]
  exact hJ.trans (congrArg (fun t => t • y) (exteriorCarrierInverseDual_wedge n eN φ b))

set_option maxHeartbeats 800000 in
/-- Transport through the identity carrier comparisons, with the required
inverse-dual orientation on the conormal determinant. -/
def doubleExtendAdjunctionAsModules
    {A S T : CommRingCat} (f : A ⟶ S) (g : S ⟶ T)
    {N M Q : ModuleCat A} {n : ℕ}
    (e : letI : Algebra A S := f.hom.toAlgebra
      letI : Algebra S T := g.hom.toAlgebra
      ((Module.Dual T (⋀[T]^n (T ⊗[S] (S ⊗[A] N)))) ⊗[T]
        (⋀[T]^(n + 1) (T ⊗[S] (S ⊗[A] M)))) ≃ₗ[T] (T ⊗[S] (S ⊗[A] Q))) :
    ((Module.Dual T (⋀[T]^n
      ((ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj N)))) ⊗[T]
        (⋀[T]^(n + 1)
          ((ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj M)))) ≃ₗ[T]
      (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj Q) := by
  letI : Algebra A S := f.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  let sourceMap := adjunctionCarrierSourceMap (R := T) n
    (doubleExtendCarrierEquiv f g N) (doubleExtendCarrierEquiv f g M)
  let targetOnly := composeLinear (R := T) e (doubleExtendCarrierEquiv f g Q).symm
  exact composeLinear (R := T) sourceMap targetOnly

/-- Identity carrier transport preserves the lift formula. The premise is a
formula for the specified literal map, instantiated below by the proved lift
formula of complexFibreLocalizedTensorAdjunction. -/
private theorem doubleExtendAdjunctionAsModules_lift
    {A S T : CommRingCat} (f : A ⟶ S) (g : S ⟶ T)
    {N M Q : ModuleCat A} {n : ℕ}
    (e : letI : Algebra A S := f.hom.toAlgebra
      letI : Algebra S T := g.hom.toAlgebra
      ((Module.Dual T (⋀[T]^n (T ⊗[S] (S ⊗[A] N)))) ⊗[T]
        (⋀[T]^(n + 1) (T ⊗[S] (S ⊗[A] M)))) ≃ₗ[T] (T ⊗[S] (S ⊗[A] Q)))
    (u : N →ₗ[A] M) (v : M →ₗ[A] Q)
    (b : Module.Basis (Fin n) T
      ((ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj N)))
    (φ : Module.Dual T (⋀[T]^n
      ((ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj N))))
    (x : (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj M))
    (he : letI : Algebra A S := f.hom.toAlgebra
      letI : Algebra S T := g.hom.toAlgebra
      let φ' := (exteriorCarrierEquiv n (doubleExtendCarrierEquiv f g N)).symm.dualMap φ
      e.toFun (φ' ⊗ₜ[T] exteriorPower.ιMulti T (n + 1)
        (Fin.snoc (fun j => (u.baseChange S).baseChange T
          (doubleExtendBasisAsTensor f g b j)) (doubleExtendCarrierEquiv f g M x))) =
        φ' (exteriorPower.ιMulti T n (doubleExtendBasisAsTensor f g b)) •
          (v.baseChange S).baseChange T (doubleExtendCarrierEquiv f g M x)) :
    doubleExtendAdjunctionAsModules f g e
      (φ ⊗ₜ[T] exteriorPower.ιMulti T (n + 1)
        (Fin.snoc (fun j => doubleExtendLinearMap f g u (b j)) x)) =
      φ (exteriorPower.ιMulti T n b) • doubleExtendLinearMap f g v x := by
  letI : Algebra A S := f.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  exact adjunctionCarrierTransport_lift (R := T) n
    (doubleExtendCarrierEquiv f g N) (doubleExtendCarrierEquiv f g M)
    (doubleExtendCarrierEquiv f g Q) e
    (doubleExtendLinearMap f g u) (doubleExtendLinearMap f g v) b φ x
    (fun j => (u.baseChange S).baseChange T (doubleExtendBasisAsTensor f g b j))
    ((v.baseChange S).baseChange T (doubleExtendCarrierEquiv f g M x)) rfl rfl he

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {S T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ S) (g : S ⟶ T)

local instance chartComplexAlgebra :
    Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

/-- The quotient retains both actual extensions of scalars, A → S → T. -/
abbrev nestedKaehlerModule : ModuleCat T :=
  (ModuleCat.extendScalars g.hom).obj
    ((ModuleCat.extendScalars f.hom).obj
      (ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
        (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i))))

/-- The actual cotangent-complex injection, extended first to S and then to T. -/
abbrev nestedCotangentInjection :
    nestedConormalModule C σ i f g →ₗ[T] nestedAmbientModule C σ i f g :=
  doubleExtendLinearMap f g
    (M := polynomialConormalModule C.toProjectiveFlatRelativeCurve σ i)
    (N := ComplexFibreAmbientDifferentialFrame.polynomialAmbientModule
      C.toProjectiveFlatRelativeCurve σ i)
    (complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i).cotangentComplex

/-- The actual Kähler projection on the same literal two-stage carrier. -/
abbrev nestedKaehlerProjection :
    nestedAmbientModule C σ i f g →ₗ[T] nestedKaehlerModule C σ i f g :=
  doubleExtendLinearMap f g
    (M := ComplexFibreAmbientDifferentialFrame.polynomialAmbientModule
      C.toProjectiveFlatRelativeCurve σ i)
    (N := ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
      (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))
    (complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i).toKaehler

/-- The original ambient degree and the adjunction degree agree by the curve
record itself; no rank equality is an additional hypothesis. -/
def nestedAmbientDegreeEquiv :
    (⋀[T]^(C.codimension + 1) (nestedAmbientModule C σ i f g)) ≃ₗ[T]
      (⋀[T]^C.dimension (nestedAmbientModule C σ i f g)) :=
  exteriorDegreeEquiv C.codimension_add_one

theorem nestedAmbientDegreeEquiv_wedge
    (v : Fin (C.codimension + 1) → nestedAmbientModule C σ i f g) :
    nestedAmbientDegreeEquiv C σ i f g
        (exteriorPower.ιMulti T (C.codimension + 1) v) =
      exteriorPower.ιMulti T C.dimension
        (fun j => v (Fin.cast C.codimension_add_one.symm j)) :=
  exteriorDegreeEquiv_wedge C.codimension_add_one v

/-- The entire source degree change is typed before the geometric adjunction
is instantiated. The normal determinant factor is the literal nested dual. -/
def nestedAdjunctionDegreeEquiv :
    nestedAdjunctionModule C σ i f g ≃ₗ[T]
      ((Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g))) ⊗[T]
        (⋀[T]^(C.codimension + 1) (nestedAmbientModule C σ i f g))) :=
  TensorProduct.congr
    (LinearEquiv.refl T
      (Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g))))
    (nestedAmbientDegreeEquiv C σ i f g).symm

variable [IsOpenImmersion (Spec.map (f ≫ g))]
variable (k : C.regularImmersion.ι)
variable (a : Spec T ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)
variable (hSmooth : SmoothOfRelativeDimension 1
  (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (q : Module.Basis (Fin 1) T (nestedKaehlerModule C σ i f g))

/-- Actual local adjunction with the original normal factor. The supplied
quotient basis is genuine module data, not an adjunction compatibility. -/
def normalizedNestedAdjunction :
    nestedAdjunctionModule C σ i f g ≃ₗ[T] nestedKaehlerModule C σ i f g := by
  letI : Algebra (chartRing C.toProjectiveFlatRelativeCurve σ i) S := f.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  let namedJ := complexFibreLocalizedTensorAdjunction C.toProjectiveFlatRelativeCurve σ
    hSmooth i S T (n := C.codimension)
    (doubleExtendBasisAsTensor f g (nestedEquationBasis C σ i f g k a h))
    (doubleExtendBasisAsTensor f g q)
  let nestedJ := doubleExtendAdjunctionAsModules f g
    (N := polynomialConormalModule C.toProjectiveFlatRelativeCurve σ i)
    (M := ComplexFibreAmbientDifferentialFrame.polynomialAmbientModule
      C.toProjectiveFlatRelativeCurve σ i)
    (Q := ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
      (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i))) namedJ
  exact composeLinear (R := T) (nestedAdjunctionDegreeEquiv C σ i f g) nestedJ

/-- The named localized lift, specialized to the actual equation basis before
normalizing the independent ambient degree transport. Its type is inferred. -/
private def normalizedNestedAdjunction_raw_lift
    (φ : Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g)))
    (x : nestedAmbientModule C σ i f g) :=
  letI : Algebra (chartRing C.toProjectiveFlatRelativeCurve σ i) S := f.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  let P := complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i
  let N := polynomialConormalModule C.toProjectiveFlatRelativeCurve σ i
  let M := ComplexFibreAmbientDifferentialFrame.polynomialAmbientModule
    C.toProjectiveFlatRelativeCurve σ i
  let b := nestedEquationBasis C σ i f g k a h
  let namedJ := complexFibreLocalizedTensorAdjunction C.toProjectiveFlatRelativeCurve σ
    hSmooth i S T (doubleExtendBasisAsTensor f g b) (doubleExtendBasisAsTensor f g q)
  let he := complexFibreLocalizedTensorAdjunction_lift C.toProjectiveFlatRelativeCurve σ
    hSmooth i S T (doubleExtendBasisAsTensor f g b) (doubleExtendBasisAsTensor f g q)
    ((exteriorCarrierEquiv C.codimension (doubleExtendCarrierEquiv f g N)).symm.dualMap φ)
    (doubleExtendCarrierEquiv f g M x)
  doubleExtendAdjunctionAsModules_lift f g (N := N) (M := M)
    (Q := ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
      (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))
    (n := C.codimension) namedJ
    P.cotangentComplex P.toKaehler b φ x he

/-- The lift formula uses the actual doubly base-changed cotangent injection
and explicitly transports its ordered wedge into the original ambient degree. -/
theorem normalizedNestedAdjunction_lift
    (φ : Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g)))
    (x : nestedAmbientModule C σ i f g) :
    normalizedNestedAdjunction C σ i f g k a h hSmooth q
      (φ ⊗ₜ[T] nestedAmbientDegreeEquiv C σ i f g
        (exteriorPower.ιMulti T (C.codimension + 1)
          (Fin.snoc (fun j => nestedCotangentInjection C σ i f g
            (nestedEquationBasis C σ i f g k a h j)) x))) =
      φ (exteriorPower.ιMulti T C.codimension
        (nestedEquationBasis C σ i f g k a h)) •
          nestedKaehlerProjection C σ i f g x := by
  simpa only [normalizedNestedAdjunction, composeLinear, nestedAdjunctionDegreeEquiv,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.symm_apply_apply, nestedCotangentInjection, nestedKaehlerProjection] using
    normalizedNestedAdjunction_raw_lift C σ i f g k a h hSmooth q φ x

/-- The transported original dual generator has unit residue coefficient.
This is exactly the established original-normal generator normalization. -/
theorem normalizedNestedAdjunction_generator_lift
    (x : nestedAmbientModule C σ i f g) :
    normalizedNestedAdjunction C σ i f g k a h hSmooth q
      (normalDeterminantAssociativity C σ i f g
        ((dualDeterminantFrame
          (conormalBasis C σ i (f ≫ g) k a h)).symm 1) ⊗ₜ[T]
        nestedAmbientDegreeEquiv C σ i f g
          (exteriorPower.ιMulti T (C.codimension + 1)
            (Fin.snoc (fun j => nestedCotangentInjection C σ i f g
              (nestedEquationBasis C σ i f g k a h j)) x))) =
      nestedKaehlerProjection C σ i f g x := by
  rw [normalizedNestedAdjunction_lift, nestedNormal_generator_evaluation, one_smul]

/-- The quotient frame only establishes invertibility; it does not change the
actual adjunction map, as in conormalTensorAdjunction_auxiliary_independent. -/
theorem normalizedNestedAdjunction_quotient_basis_independent
    (q' : Module.Basis (Fin 1) T (nestedKaehlerModule C σ i f g)) :
    normalizedNestedAdjunction C σ i f g k a h hSmooth q =
      normalizedNestedAdjunction C σ i f g k a h hSmooth q' := rfl

end ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
