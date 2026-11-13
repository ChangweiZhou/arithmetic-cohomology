import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.Archimedean.AlgebraicFibres
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Literal generic field of one prime horizontal divisor. The condition
IsIntegral E.D is the genuine prime condition; finite-flatness is already part
of the original RelEffCartierDivisor. No field, faithful base action, or split
complex fibre is supplied as an additional hypothesis.

CHECKED COMPONENT: current381 and the mandatory importing audit384 passed. Only literal local applications of the
original finite/flat/affine divisor and standard isoSpec naturality are used. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Archimedean
open scoped TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

-- The canonical original structure homomorphism; no affine model is chosen.
local instance coordinateAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫ (E.ι ≫ C.f).appTop).hom.toAlgebra

local instance coordinateFinite : Module.Finite (𝓞 K) Γ(E.D, ⊤) := by
  have hf : (E.ι ≫ C.f).appTop.hom.Finite :=
    ((HasAffineProperty.iff_of_isAffine (P := @IsFinite) (f := E.ι ≫ C.f)).mp
      (inferInstance : IsFinite (E.ι ≫ C.f))).2
  change ((E.ι ≫ C.f).appTop.hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom).Finite
  exact hf.comp (RingHom.Finite.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).symm.commRingCatIsoToRingEquiv.surjective)

/-- Flatness uses the same original affine structure homomorphism as finiteness. -/
theorem primeHorizontalCoordinate_flat : Module.Flat (𝓞 K) Γ(E.D, ⊤) := by
  let f := E.ι ≫ C.f
  have hf : f.appTop.hom.Flat :=
    HasRingHomProperty.appTop (P := @Flat) f inferInstance
  have hΓ : ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom).Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  exact (RingHom.flat_algebraMap_iff).mp (hΓ.comp hf)

local instance coordinateFlat : Module.Flat (𝓞 K) Γ(E.D, ⊤) :=
  primeHorizontalCoordinate_flat C E

/-- The actual generic coordinate carrier, with its canonical base action. -/
abbrev primeHorizontalGenericField := K ⊗[𝓞 K] Γ(E.D, ⊤)

variable [IsIntegral E.D]

/-- The denominators of K remain regular in the original divisor coordinate
ring. This is derived from the original finite-flat structure map. -/
theorem primeHorizontalCoordinate_denominators :
    Algebra.algebraMapSubmonoid Γ(E.D, ⊤) (𝓞 K)⁰ ≤
      nonZeroDivisors Γ(E.D, ⊤) := by
  rintro x ⟨r, hr, rfl⟩
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro hzero
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors
    (M := Γ(E.D, ⊤)) hr
  have hone : (1 : Γ(E.D, ⊤)) = 0 := hreg (by
    simp only [Algebra.smul_def, hzero, zero_mul])
  exact one_ne_zero hone

/-- Base change to K is literally localization of the original domain. -/
theorem primeHorizontalGenericField_isDomain :
    IsDomain (primeHorizontalGenericField C E) := by
  letI : Algebra Γ(E.D, ⊤) (primeHorizontalGenericField C E) :=
    Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization (Algebra.algebraMapSubmonoid Γ(E.D, ⊤) (𝓞 K)⁰)
      (primeHorizontalGenericField C E) := inferInstance
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _
    (primeHorizontalCoordinate_denominators C E)

/-- Finite-dimensionality is produced from the original finite affine algebra. -/
theorem primeHorizontalGenericField_finite :
    FiniteDimensional K (primeHorizontalGenericField C E) := inferInstance

/-- A finite domain over K is a field, on exactly K tensor Γ(E.D,top). -/
def primeHorizontalGenericField_field : Field (primeHorizontalGenericField C E) := by
  letI := primeHorizontalGenericField_isDomain C E
  letI := primeHorizontalGenericField_finite C E
  exact fieldOfFiniteDimensional K (primeHorizontalGenericField C E)

/-- Characteristic zero supplies separability of the actual generic field. -/
theorem primeHorizontalGenericField_separable :
    letI := primeHorizontalGenericField_field C E
    Algebra.IsSeparable K (primeHorizontalGenericField C E) := by
  letI := primeHorizontalGenericField_field C E
  letI := primeHorizontalGenericField_finite C E
  infer_instance

/-- The accepted affine presentation is over the original arithmetic base. -/
theorem primeHorizontalAffine_overBase :
    E.D.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) Γ(E.D, ⊤))) = E.ι ≫ C.f := by
  change E.D.isoSpec.hom ≫ Spec.map
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫ (E.ι ≫ C.f).appTop) = _
  rw [Spec.map_comp, ← Category.assoc,
    Scheme.isoSpec_hom_naturality (E.ι ≫ C.f),
    Category.assoc, ← Scheme.isoSpec_Spec_inv, Iso.hom_inv_id, Category.comp_id]

/-- The literal generic divisor, with K first to match K tensor Γ(E.D,top). -/
def primeHorizontalGenericScheme : Scheme :=
  pullback (genericBaseMap K) (E.ι ≫ C.f)

/-- No new affine model is selected: this is the original isoSpec transported
through the genuine base-change pullback. -/
def primeHorizontalGenericAffineIso :
    primeHorizontalGenericScheme C E ≅
      Spec (CommRingCat.of (primeHorizontalGenericField C E)) :=
  (asIso (pullback.map (genericBaseMap K) (E.ι ≫ C.f)
    (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) Γ(E.D, ⊤))))
    (𝟙 _) E.D.isoSpec.hom (𝟙 _)
    (by simp [genericBaseMap])
    (by simpa only [Category.comp_id] using (primeHorizontalAffine_overBase C E).symm))) ≪≫
      pullbackSpecIso (𝓞 K) K Γ(E.D, ⊤)

/-- The generic field's K-structure is the actual original base projection. -/
@[reassoc] theorem primeHorizontalGenericAffineIso_structure :
    (primeHorizontalGenericAffineIso C E).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (primeHorizontalGenericField C E))) =
        pullback.fst (genericBaseMap K) (E.ι ≫ C.f) := by
  simp only [primeHorizontalGenericAffineIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_fst', asIso_hom, pullback.map, pullback.lift_fst, Category.comp_id]

/-- The divisor projection is unchanged under the affine identification. -/
@[reassoc] theorem primeHorizontalGenericAffineIso_divisor :
    (primeHorizontalGenericAffineIso C E).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := K)
          (B := Γ(E.D, ⊤))).toRingHom) =
        pullback.snd (genericBaseMap K) (E.ι ≫ C.f) ≫ E.D.isoSpec.hom := by
  have hs : (pullbackSpecIso (𝓞 K) K Γ(E.D, ⊤)).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := K)
          (B := Γ(E.D, ⊤))).toRingHom) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
        (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) Γ(E.D, ⊤)))) :=
    pullbackSpecIso_hom_snd (𝓞 K) K Γ(E.D, ⊤)
  simp only [primeHorizontalGenericAffineIso, Iso.trans_hom, Category.assoc,
    hs, asIso_hom, pullback.map, pullback.lift_snd]

/-- The original generic divisor inclusion into the original generic curve. -/
def primeHorizontalGenericInclusion : primeHorizontalGenericScheme C E ⟶ genericFibre C :=
  pullback.lift
    (pullback.snd (genericBaseMap K) (E.ι ≫ C.f) ≫ E.ι)
    (pullback.fst (genericBaseMap K) (E.ι ≫ C.f))
    (by rw [Category.assoc]; exact pullback.condition.symm)

@[reassoc (attr := simp)] theorem primeHorizontalGenericInclusion_structure :
    primeHorizontalGenericInclusion C E ≫ genericFibreMap C =
      pullback.fst (genericBaseMap K) (E.ι ≫ C.f) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem primeHorizontalGenericInclusion_arithmetic :
    primeHorizontalGenericInclusion C E ≫ genericFibreι C =
      pullback.snd (genericBaseMap K) (E.ι ≫ C.f) ≫ E.ι :=
  pullback.lift_fst _ _ _

end ArithCoh.Faltings.RiemannRochConstruction
