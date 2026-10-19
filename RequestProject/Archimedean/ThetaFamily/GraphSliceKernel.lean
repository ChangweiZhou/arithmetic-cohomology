import RequestProject.Archimedean.ThetaFamily.GraphSliceAlgebra
import RequestProject.Archimedean.ThetaFamily.FlatKernelModuleComparison
import RequestProject.Archimedean.ThetaFamily.SliceModuleComposite

/-!
# The original graph ideal module on a parameter point slice

The actual parameter ring acts through the second tensor factor. The
graph quotient is that same ring, flat over itself. Specialization uses
the original parameter evaluation `b`, without a flatness assumption on
that evaluation. The final comparison retains the literal inclusion on
every `1 ⊗ x` of the original graph ideal.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ThetaFamily.GraphSlice

variable {A R : Type} [CommRing A] [CommRing R]
  [Algebra ℂ A] [Algebra ℂ R]
  (g : A →ₐ[ℂ] R) (b : R →ₐ[ℂ] ℂ)

local notation "T" => A ⊗[ℂ] R

attribute [local instance] graphParameterAlgebra graphParameterSMul
  graphParameterModule graphParameterBaseTower

private def graphSliceKernelTransport :
    letI : Algebra T R := graphParameterQuotientAlgebra g
    letI : IsScalarTower R T R := graphParameterQuotientTower g
    letI : Algebra R ℂ := b.toRingHom.toAlgebra
    letI : IsScalarTower ℂ R ℂ :=
      IsScalarTower.of_algebraMap_eq fun z => b.commutes z |>.symm
    let B := ℂ ⊗[R] T
    letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
    let φ : B →ₐ[ℂ] (ℂ ⊗[R] R) :=
      Algebra.TensorProduct.map (.id ℂ ℂ) (IsScalarTower.toAlgHom R T R)
    RingHom.ker φ.toRingHom →ₛₗ[
        (graphSliceBaseChangeAlgebraEquiv (A := A) b).toRingEquiv.toRingHom]
      RingHom.ker (pointEvaluation g b).toRingHom := by
  letI : Algebra T R := graphParameterQuotientAlgebra g
  letI : IsScalarTower R T R := graphParameterQuotientTower g
  letI : Algebra R ℂ := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R ℂ :=
    IsScalarTower.of_algebraMap_eq fun z => b.commutes z |>.symm
  let B := ℂ ⊗[R] T
  letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
  let e : B ≃ₐ[ℂ] A := graphSliceBaseChangeAlgebraEquiv (A := A) b
  let q : (ℂ ⊗[R] R) ≃ₐ[ℂ] ℂ := graphQuotientBaseChangeAlgebraEquiv b
  let φ : B →ₐ[ℂ] (ℂ ⊗[R] R) :=
    Algebra.TensorProduct.map (.id ℂ ℂ) (IsScalarTower.toAlgHom R T R)
  have square (x : B) : pointEvaluation g b (e x) = q (φ x) :=
    graphSliceBaseChangeAlgebraEquiv_square g b x
  exact
    { toFun x := ⟨e x.1, by
        change pointEvaluation g b (e x.1) = 0
        rw [square]
        rw [show φ x.1 = 0 from x.property, map_zero]⟩
      map_add' x y := Subtype.ext (e.map_add x y)
      map_smul' r x := Subtype.ext (e.map_mul r x) }

private theorem graphSliceKernelTransport_bijective :
    letI : Algebra T R := graphParameterQuotientAlgebra g
    letI : IsScalarTower R T R := graphParameterQuotientTower g
    letI : Algebra R ℂ := b.toRingHom.toAlgebra
    letI : IsScalarTower ℂ R ℂ :=
      IsScalarTower.of_algebraMap_eq fun z => b.commutes z |>.symm
    Function.Bijective (graphSliceKernelTransport g b) := by
  letI : Algebra T R := graphParameterQuotientAlgebra g
  letI : IsScalarTower R T R := graphParameterQuotientTower g
  letI : Algebra R ℂ := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R ℂ :=
    IsScalarTower.of_algebraMap_eq fun z => b.commutes z |>.symm
  let B := ℂ ⊗[R] T
  letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
  let e : B ≃ₐ[ℂ] A := graphSliceBaseChangeAlgebraEquiv (A := A) b
  let q : (ℂ ⊗[R] R) ≃ₐ[ℂ] ℂ := graphQuotientBaseChangeAlgebraEquiv b
  let φ : B →ₐ[ℂ] (ℂ ⊗[R] R) :=
    Algebra.TensorProduct.map (.id ℂ ℂ) (IsScalarTower.toAlgHom R T R)
  have square (x : B) : pointEvaluation g b (e x) = q (φ x) :=
    graphSliceBaseChangeAlgebraEquiv_square g b x
  constructor
  · intro x y h
    exact Subtype.ext (e.injective (congrArg Subtype.val h))
  · intro y
    let x := e.symm y.1
    have hx : x ∈ RingHom.ker φ.toRingHom := by
      apply q.injective
      change q (φ x) = q 0
      calc
        q (φ x) = pointEvaluation g b (e x) := (square x).symm
        _ = 0 := by
          change pointEvaluation g b (e (e.symm y.1)) = 0
          rw [AlgEquiv.apply_symm_apply]
          exact y.property
        _ = q 0 := (map_zero q).symm
    exact ⟨⟨x, hx⟩, Subtype.ext (e.apply_symm_apply y.1)⟩

private def graphSliceIdealData :
    { e : (ModuleCat.extendScalars (R := T) (S := A)
          (graphSlice (A := A) b).toRingHom).obj
          (ModuleCat.of T (RingHom.ker (graphQuotient g).toRingHom)) ≅
        ModuleCat.of A (RingHom.ker (pointEvaluation g b).toRingHom) //
      ∀ x : RingHom.ker (graphQuotient g).toRingHom,
        (e.hom
          ((1 : A) ⊗ₜ[T,(graphSlice (A := A) b).toRingHom] x)).1 =
            graphSlice (A := A) b x.1 } := by
  letI : Algebra T R := graphParameterQuotientAlgebra g
  letI : IsScalarTower R T R := graphParameterQuotientTower g
  letI : Algebra R ℂ := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R ℂ :=
    IsScalarTower.of_algebraMap_eq fun z => b.commutes z |>.symm
  let B := ℂ ⊗[R] T
  letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
  let e : B ≃ₐ[ℂ] A := graphSliceBaseChangeAlgebraEquiv (A := A) b
  have e_tmul (c : ℂ) (t : T) :
      e (c ⊗ₜ[R] t) = algebraMap ℂ A c * graphSlice (A := A) b t :=
    graphSliceBaseChangeAlgebraEquiv_tmul b c t
  let φ : B →ₐ[ℂ] (ℂ ⊗[R] R) :=
    Algebra.TensorProduct.map (.id ℂ ℂ) (IsScalarTower.toAlgHom R T R)
  let f := graphSliceKernelTransport g b
  have hf : Function.Bijective f := graphSliceKernelTransport_bijective g b
  let t : T →+* B :=
    (Algebra.TensorProduct.includeRight : T →ₐ[R] B).toRingHom
  have factor : (graphSlice (A := A) b).toRingHom =
      e.toRingEquiv.toRingHom.comp t := by
    apply RingHom.ext
    intro x
    change graphSlice (A := A) b x = e ((1 : ℂ) ⊗ₜ[R] x)
    rw [e_tmul, map_one, one_mul]
  let M : ModuleCat T := ModuleCat.of T (RingHom.ker (algebraMap T R))
  let J : ModuleCat B := ModuleCat.of B (RingHom.ker φ.toRingHom)
  let N : ModuleCat A :=
    ModuleCat.of A (RingHom.ker (pointEvaluation g b).toRingHom)
  have hμ : Function.Surjective (algebraMap T R) := by
    change Function.Surjective (graphQuotient g)
    exact graphQuotient_surjective g
  let kIso : (ModuleCat.extendScalars (R := T) (S := B) t).obj M ≅ J := by
    dsimp only [M, J, t]
    exact flatKernelModuleIso (R := R) (S := T) (Q := R) («A» := ℂ) hμ
  let fTyped : J →ₛₗ[e.toRingEquiv.toRingHom] N := f
  have hfTyped : Function.Bijective fTyped := hf
  let comp0 := ChosenChartProduct.sliceCompositeExtensionIso
    (R := T) («T» := B) (S := A)
    (graphSlice (A := A) b).toRingHom t e.toRingEquiv
  let comp1 := comp0 factor M J N
  let comp2 := comp1 kIso
  let comp3 := comp2 fTyped
  let iso := comp3 hfTyped
  refine ⟨iso, ?_⟩
  intro x
  let xM : M := by
    dsimp only [M]
    exact x
  let norm0 := ChosenChartProduct.sliceCompositeExtensionIso_one_tmul
    (R := T) («T» := B) (S := A)
    (graphSlice (A := A) b).toRingHom t e.toRingEquiv
  let norm1 := norm0 factor M J N
  let norm2 := norm1 kIso fTyped hfTyped
  have hn := norm2 xM
  have hh : iso.hom ((1 : A) ⊗ₜ[T,(graphSlice (A := A) b).toRingHom] x) =
      fTyped (kIso.hom ((1 : B) ⊗ₜ[T,t] x)) := hn
  refine (congrArg (fun y : N =>
    (show RingHom.ker (pointEvaluation g b).toRingHom from y).1) hh).trans ?_
  change e ((kIso.hom ((1 : B) ⊗ₜ[T,t] x)).1) = _
  have hk := flatKernelModuleIso_tmul
    (R := R) (S := T) (Q := R) («A» := ℂ) hμ (1 : ℂ) (1 : T) x
  change (kIso.hom (((1 : ℂ) ⊗ₜ[R] (1 : T)) ⊗ₜ[T,t] x)).1 =
    (1 : ℂ) ⊗ₜ[R] ((1 : T) * x.1) at hk
  rw [show (1 : B) = (1 : ℂ) ⊗ₜ[R] (1 : T) from rfl, hk, one_mul]
  exact (e_tmul 1 x.1).trans (by rw [map_one, one_mul])

/-- The original graph ideal, extended along the literal parameter slice,
is the original graph-point evaluation ideal. -/
def graphSliceIdealIso :
    (ModuleCat.extendScalars (R := T) (S := A)
      (graphSlice (A := A) b).toRingHom).obj
      (ModuleCat.of T (RingHom.ker (graphQuotient g).toRingHom)) ≅
    ModuleCat.of A (RingHom.ker (pointEvaluation g b).toRingHom) :=
  (graphSliceIdealData g b).val

/-- The comparison preserves the original ideal inclusion on every `1 ⊗ x`. -/
theorem graphSliceIdealIso_one_tmul
    (x : RingHom.ker (graphQuotient g).toRingHom) :
    ((graphSliceIdealIso g b).hom
      ((1 : A) ⊗ₜ[T,(graphSlice (A := A) b).toRingHom] x)).1 =
        graphSlice (A := A) b x.1 :=
  (graphSliceIdealData g b).property x

end ArithCoh.Archimedean.ThetaFamily.GraphSlice
