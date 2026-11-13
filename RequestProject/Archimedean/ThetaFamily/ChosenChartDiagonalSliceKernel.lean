module

public import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalSliceFlatKernel
public import RequestProject.Archimedean.ThetaFamily.SliceModuleComposite
public import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalSliceKernelTransport
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The actual diagonal ideal module on a point slice

The parameter algebra acts through the SECOND tensor factor. Specializing
that algebra by the actual point evaluation preserves the multiplication
kernel because its quotient is the parameter algebra itself, hence flat.
The final comparison is normalized on every original ideal element.

The receiving sheaf theorem must use this literal inclusion normalization.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (a : ℂ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "A" => SectionRing C σ hSmooth p
attribute [local instance] sliceKernelSectionAlgebra
local notation "T" => A ⊗[ℂ] A
attribute [local instance] sliceParameterAlgebra sliceParameterSMul sliceParameterModule
  sliceParameterBaseTower sliceParameterQuotientAlgebra sliceParameterQuotientTower

/-- The construction keeps the point-dependent scalar structure inside a
single scope, so its parameter can never be guessed by instance search. -/
def diagonalSliceIdealData :
    { e : (ModuleCat.extendScalars (diagonalSlice C σ hSmooth p a).toRingHom).obj
        (ModuleCat.of T (RingHom.ker (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom)) ≅
        ModuleCat.of A (RingHom.ker (evaluation C σ hSmooth p a).toRingHom) //
      ∀ x : RingHom.ker (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom,
        (e.hom ((1 : A) ⊗ₜ[T,(diagonalSlice C σ hSmooth p a).toRingHom] x)).1 =
          diagonalSlice C σ hSmooth p a x.1 } := by
  letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
  letI : IsScalarTower ℂ A ℂ :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (evaluation C σ hSmooth p a).commutes z |>.symm
  let B := ℂ ⊗[A] T
  letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
  let e : B ≃ₐ[ℂ] A := diagonalSliceBaseChangeAlgebraEquiv C σ hSmooth p a
  have e_tmul (c : ℂ) (t : T) :
      e (c ⊗ₜ[A] t) = algebraMap ℂ A c * diagonalSlice C σ hSmooth p a t :=
    diagonalSliceBaseChangeAlgebraEquiv_tmul C σ hSmooth p a c t
  let φ : B →ₐ[ℂ] (ℂ ⊗[A] A) :=
    Algebra.TensorProduct.map (.id ℂ ℂ) (IsScalarTower.toAlgHom A T A)
  let f := diagonalSliceKernelTransport C σ hSmooth p a
  have hf : Function.Bijective f :=
    diagonalSliceKernelTransport_bijective C σ hSmooth p a
  let t : T →+* B := (Algebra.TensorProduct.includeRight : T →ₐ[A] B).toRingHom
  have parameter_action (r : T) (b : B) :
      @SMul.smul T B (Module.compHom B t).toSMul r b = r • b := rfl
  have factor : (diagonalSlice C σ hSmooth p a).toRingHom =
      e.toRingEquiv.toRingHom.comp t := by
    apply RingHom.ext
    intro x
    change diagonalSlice C σ hSmooth p a x = e ((1 : ℂ) ⊗ₜ[A] x)
    rw [e_tmul, map_one, one_mul]
  let M : ModuleCat T := ModuleCat.of T (RingHom.ker (algebraMap T A))
  let J : ModuleCat B := ModuleCat.of B (RingHom.ker φ.toRingHom)
  let N : ModuleCat A := ModuleCat.of A (RingHom.ker (evaluation C σ hSmooth p a).toRingHom)
  let kIso : (ModuleCat.extendScalars (R := T) (S := B) t).obj M ≅ J := by
    dsimp only [M, J, t]
    exact diagonalSliceFlatKernelIso C σ hSmooth p a
  let fTyped : J →ₛₗ[e.toRingEquiv.toRingHom] N := f
  have hfTyped : Function.Bijective fTyped := hf
  let comp0 := sliceCompositeExtensionIso (R := T) («T» := B) (S := A)
    (diagonalSlice C σ hSmooth p a).toRingHom t e.toRingEquiv
  let comp1 := comp0 factor M J N
  let comp2 := comp1 kIso
  let comp3 := comp2 fTyped
  let iso := comp3 hfTyped
  refine ⟨iso, ?_⟩
  intro x
  let xM : M := by
    dsimp only [M]
    exact x
  let norm0 := sliceCompositeExtensionIso_one_tmul (R := T) («T» := B) (S := A)
    (diagonalSlice C σ hSmooth p a).toRingHom t e.toRingEquiv
  let norm1 := norm0 factor M J N
  let norm2 := norm1 kIso fTyped hfTyped
  have hn := norm2 xM
  have hh : iso.hom ((1 : A) ⊗ₜ[T,(diagonalSlice C σ hSmooth p a).toRingHom] x) =
      fTyped (kIso.hom ((1 : B) ⊗ₜ[T,t] x)) := hn
  refine (congrArg (fun y : N =>
    (show RingHom.ker (evaluation C σ hSmooth p a).toRingHom from y).1) hh).trans ?_
  change e ((kIso.hom ((1 : B) ⊗ₜ[T,t] x)).1) = _
  have hk := diagonalSliceFlatKernelIso_tmul C σ hSmooth p a (1 : ℂ) (1 : T) x
  change (kIso.hom (((1 : ℂ) ⊗ₜ[A] (1 : T)) ⊗ₜ[T,t] x)).1 =
    (1 : ℂ) ⊗ₜ[A] ((1 : T) * x.1) at hk
  rw [show (1 : B) = (1 : ℂ) ⊗ₜ[A] (1 : T) from rfl, hk, one_mul]
  exact (e_tmul 1 x.1).trans (by rw [map_one, one_mul])

/-- The original diagonal ideal, pulled back along the literal slice ring
map, is the original evaluation kernel. No ideal or inclusion comparison
is a hypothesis. -/
def diagonalSliceIdealIso :
    (ModuleCat.extendScalars (diagonalSlice C σ hSmooth p a).toRingHom).obj
      (ModuleCat.of T (RingHom.ker (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom)) ≅
      ModuleCat.of A (RingHom.ker (evaluation C σ hSmooth p a).toRingHom) :=
  (diagonalSliceIdealData C σ hSmooth p a).val

/-- The inclusion triangle on every original diagonal ideal element. -/
theorem diagonalSliceIdealIso_one_tmul
    (x : RingHom.ker (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom) :
    ((diagonalSliceIdealIso C σ hSmooth p a).hom
      ((1 : A) ⊗ₜ[T,(diagonalSlice C σ hSmooth p a).toRingHom] x)).1 =
      diagonalSlice C σ hSmooth p a x.1 :=
  (diagonalSliceIdealData C σ hSmooth p a).property x

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
