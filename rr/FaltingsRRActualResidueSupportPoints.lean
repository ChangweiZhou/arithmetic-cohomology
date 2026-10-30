import FaltingsRRActualResidueTraceEmbedding
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.Algebra.Pi
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Original support points from SAME generic horizontal field. Immediate
consumer: same native trace determinant evaluated on actual residue support,
then SAME-e Jacobian normalization/intrinsic arithmetic-surface FRR. Private
source-body reuse of reviewed original finite-coordinate split/point maps;
no spectrum presentation,point list,evaluation or comparison scalar assumed. -/
noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueSupportGeometry
section Split

variable (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

local instance : Algebra.FormallyUnramified K L :=
  Algebra.FormallyUnramified.of_isSeparable K L

local instance : IsReduced (ℂ ⊗[K] L) :=
  Algebra.FormallyUnramified.isReduced_of_field ℂ (ℂ ⊗[K] L)

local instance : IsArtinianRing (ℂ ⊗[K] L) :=
  IsArtinianRing.of_finite ℂ (ℂ ⊗[K] L)

/-- The components of the actual complexified generic coordinate algebra. -/
private abbrev primeHorizontalPointIndex := MaximalSpectrum (ℂ ⊗[K] L)

private instance primeHorizontalPointIndex_finite : Finite (primeHorizontalPointIndex K L) :=
  inferInstanceAs (Finite (MaximalSpectrum (ℂ ⊗[K] L)))

local instance (i : primeHorizontalPointIndex K L) :
    Field ((ℂ ⊗[K] L) ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal

private def primeHorizontalResidueEquiv (i : primeHorizontalPointIndex K L) :
    ((ℂ ⊗[K] L) ⧸ i.asIdeal) ≃ₐ[ℂ] ℂ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℂ ((ℂ ⊗[K] L) ⧸ i.asIdeal))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

/-- The actual reduced Artinian coordinate split, with no comparison-scalar input. -/
private def primeHorizontalCoordinateSplit :
    (ℂ ⊗[K] L) ≃ₐ[ℂ] (primeHorizontalPointIndex K L → ℂ) :=
  ((IsArtinianRing.equivPi (ℂ ⊗[K] L)).restrictScalars ℂ).trans
    (AlgEquiv.piCongrRight (primeHorizontalResidueEquiv K L))

/-- The `i`-th coordinate of the actual split. -/
private def primeHorizontalCoordinate (i : primeHorizontalPointIndex K L) :
    (ℂ ⊗[K] L) →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : primeHorizontalPointIndex K L ↦ ℂ) i).comp
    (primeHorizontalCoordinateSplit K L).toAlgHom

/-- The field embedding obtained by restricting an actual tensor coordinate. -/
private def primeHorizontalEmbedding (i : primeHorizontalPointIndex K L) : L →ₐ[K] ℂ :=
  ((primeHorizontalCoordinate K L i).restrictScalars K).comp
    Algebra.TensorProduct.includeRight

@[simp]
private theorem primeHorizontalCoordinate_one_tmul (i : primeHorizontalPointIndex K L) (l : L) :
    primeHorizontalCoordinate K L i (1 ⊗ₜ[K] l) = primeHorizontalEmbedding K L i l := rfl

@[simp]
private theorem primeHorizontalCoordinate_tmul_one (i : primeHorizontalPointIndex K L) (z : ℂ) :
    primeHorizontalCoordinate K L i (z ⊗ₜ[K] (1 : L)) = z := by
  simpa using (primeHorizontalCoordinate K L i).commutes z

/-- Literal evaluation normalization, including the complex scalar factor. -/
@[simp]
private theorem primeHorizontalCoordinate_tmul (i : primeHorizontalPointIndex K L) (z : ℂ) (l : L) :
    primeHorizontalCoordinate K L i (z ⊗ₜ[K] l) =
      z * primeHorizontalEmbedding K L i l := by
  calc
    _ = primeHorizontalCoordinate K L i
        ((z ⊗ₜ[K] (1 : L)) * (1 ⊗ₜ[K] l)) := by simp
    _ = _ := by rw [map_mul, primeHorizontalCoordinate_tmul_one,
      primeHorizontalCoordinate_one_tmul]

@[simp]
private theorem primeHorizontalCoordinateSplit_tmul (z : ℂ) (l : L)
    (i : primeHorizontalPointIndex K L) :
    primeHorizontalCoordinateSplit K L (z ⊗ₜ[K] l) i =
      z * primeHorizontalEmbedding K L i l :=
  primeHorizontalCoordinate_tmul K L i z l

/-- Distinct components give distinct embeddings; prime horizontals introduce no jets. -/
private theorem primeHorizontalEmbedding_injective :
    Function.Injective (primeHorizontalEmbedding K L) := by
  classical
  intro i j h
  have hc : primeHorizontalCoordinate K L i = primeHorizontalCoordinate K L j := by
    apply Algebra.TensorProduct.ext'
    intro z l
    simp only [primeHorizontalCoordinate_tmul, h]
  by_contra hij
  obtain ⟨a, ha⟩ := (primeHorizontalCoordinateSplit K L).surjective
    (Function.update 0 i 1)
  have he := AlgHom.congr_fun hc a
  change primeHorizontalCoordinateSplit K L a i =
    primeHorizontalCoordinateSplit K L a j at he
  rw [ha] at he
  simp [Function.update_of_ne (Ne.symm hij)] at he

/-- The finite disjoint union is the spectrum of the literal complex tensor algebra. -/
private def primeHorizontalSpectrumSplit :
    (∐ fun _ : primeHorizontalPointIndex K L ↦ Spec (CommRingCat.of ℂ)) ≅
      Spec (CommRingCat.of (ℂ ⊗[K] L)) :=
  asIso (sigmaSpec (fun _ : primeHorizontalPointIndex K L ↦ CommRingCat.of ℂ)) ≪≫
    Scheme.Spec.mapIso (primeHorizontalCoordinateSplit K L).toRingEquiv.toCommRingCatIso.op

/-- Every coproduct component is the spectrum of the corresponding actual coordinate. -/
@[reassoc]
private theorem primeHorizontalSpectrumSplit_component (i : primeHorizontalPointIndex K L) :
    Sigma.ι (fun _ : primeHorizontalPointIndex K L ↦ Spec (CommRingCat.of ℂ)) i ≫
        (primeHorizontalSpectrumSplit K L).hom =
      Spec.map (CommRingCat.ofHom (primeHorizontalCoordinate K L i).toRingHom) := by
  change Sigma.ι _ i ≫
      (sigmaSpec (fun _ : primeHorizontalPointIndex K L ↦ CommRingCat.of ℂ) ≫
        Spec.map (CommRingCat.ofHom (primeHorizontalCoordinateSplit K L).toRingHom)) = _
  rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp]
  rfl

/-- The actual base change of the generic prime horizontal spectrum. -/
private abbrev primeHorizontalComplexScheme :=
  pullback (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- The coordinate split followed by the canonical tensor-spectrum pullback comparison. -/
private def primeHorizontalPullbackSplit :
    (∐ fun _ : primeHorizontalPointIndex K L ↦ Spec (CommRingCat.of ℂ)) ≅
      primeHorizontalComplexScheme K L :=
  primeHorizontalSpectrumSplit K L ≪≫ (pullbackSpecIso K ℂ L).symm

/-- The point is a component of the actual pullback, not an unrelated rational point. -/
private def primeHorizontalComplexPoint (i : primeHorizontalPointIndex K L) :
    Spec (CommRingCat.of ℂ) ⟶ primeHorizontalComplexScheme K L :=
  Spec.map (CommRingCat.ofHom (primeHorizontalCoordinate K L i).toRingHom) ≫
    (pullbackSpecIso K ℂ L).inv

@[reassoc]
private theorem primeHorizontalPullbackSplit_component (i : primeHorizontalPointIndex K L) :
    Sigma.ι (fun _ : primeHorizontalPointIndex K L ↦ Spec (CommRingCat.of ℂ)) i ≫
        (primeHorizontalPullbackSplit K L).hom = primeHorizontalComplexPoint K L i := by
  simp only [primeHorizontalPullbackSplit, Iso.trans_hom, Iso.symm_hom,
    primeHorizontalComplexPoint, ← Category.assoc, primeHorizontalSpectrumSplit_component]

/-- The complex structure morphism of each actual component is the identity. -/
@[reassoc (attr := simp)]
private theorem primeHorizontalComplexPoint_fst (i : primeHorizontalPointIndex K L) :
    primeHorizontalComplexPoint K L i ≫ pullback.fst _ _ = 𝟙 _ := by
  rw [primeHorizontalComplexPoint, Category.assoc, pullbackSpecIso_inv_fst,
    ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext z
  exact primeHorizontalCoordinate_tmul_one K L i z

/-- The other projection is the original generic-coordinate embedding. -/
@[reassoc (attr := simp)]
private theorem primeHorizontalComplexPoint_snd (i : primeHorizontalPointIndex K L) :
    primeHorizontalComplexPoint K L i ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (primeHorizontalEmbedding K L i).toRingHom) := by
  rw [primeHorizontalComplexPoint, Category.assoc, pullbackSpecIso_inv_snd,
    ← Spec.map_comp]
  rfl

/-- The actual complex components are pairwise distinct as scheme morphisms. -/
private theorem primeHorizontalComplexPoint_injective :
    Function.Injective (primeHorizontalComplexPoint K L) := by
  intro i j h
  apply primeHorizontalEmbedding_injective K L
  have hs := congrArg (fun f ↦ f ≫ pullback.snd
    (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))) h
  simp only [primeHorizontalComplexPoint_snd] at hs
  have he := Spec.map_injective hs
  ext l
  exact congrArg (fun f : CommRingCat.of L ⟶ CommRingCat.of ℂ ↦ f.hom l) he


end Split
section Original

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)

-- Re-enable the checked Field owner locally; do not redeclare its algebra.
attribute [local instance] coordinateAlgebra
local instance genericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E
local instance genericFinite : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance genericSeparable : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

/-- The actual complex pullback of the original generic divisor. -/
private def primeHorizontalOriginalComplexScheme : Scheme :=
  pullback (complexEmbeddingMap K σ)
    (pullback.fst (genericBaseMap K) (E.ι ≫ C.f))

/-- Its comparison with the tensor-field pullback is the base change of the
original divisor isoSpec, rather than a new unrelated point presentation. -/
private def primeHorizontalOriginalComplexAffineIso :
    letI : Algebra K ℂ := σ.toAlgebra
    primeHorizontalOriginalComplexScheme C E σ ≅
      primeHorizontalComplexScheme K (primeHorizontalGenericField C E) := by
  letI : Algebra K ℂ := σ.toAlgebra
  exact asIso (pullback.map (complexEmbeddingMap K σ)
    (pullback.fst (genericBaseMap K) (E.ι ≫ C.f))
    (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))
    (Spec.map (CommRingCat.ofHom (algebraMap K (primeHorizontalGenericField C E))))
    (𝟙 _) (primeHorizontalGenericAffineIso C E).hom (𝟙 _)
    (by simp [complexEmbeddingMap]; rfl)
    (by simpa only [Category.comp_id] using
      (primeHorizontalGenericAffineIso_structure C E).symm))

@[reassoc (attr := simp)] theorem primeHorizontalOriginalComplexAffineIso_fst :
    (primeHorizontalOriginalComplexAffineIso C E σ).hom ≫ pullback.fst _ _ =
      pullback.fst (complexEmbeddingMap K σ)
        (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)) := by
  simp only [primeHorizontalOriginalComplexAffineIso, asIso_hom,
    pullback.map, pullback.lift_fst, Category.comp_id]

@[reassoc (attr := simp)] theorem primeHorizontalOriginalComplexAffineIso_snd :
    (primeHorizontalOriginalComplexAffineIso C E σ).hom ≫ pullback.snd _ _ =
      pullback.snd (complexEmbeddingMap K σ)
        (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)) ≫
          (primeHorizontalGenericAffineIso C E).hom := by
  simp only [primeHorizontalOriginalComplexAffineIso, asIso_hom, pullback.map, pullback.lift_snd]

/-- The actual inclusion into the original complex curve, on both projections. -/
private def primeHorizontalOriginalComplexInclusion :
    primeHorizontalOriginalComplexScheme C E σ ⟶ complexFibre C σ :=
  pullback.lift
    (pullback.snd (complexEmbeddingMap K σ)
      (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)) ≫
        primeHorizontalGenericInclusion C E)
    (pullback.fst (complexEmbeddingMap K σ)
      (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)))
    (by rw [Category.assoc, primeHorizontalGenericInclusion_structure]
        exact pullback.condition.symm)

@[reassoc (attr := simp)] theorem primeHorizontalOriginalComplexInclusion_base :
    primeHorizontalOriginalComplexInclusion C E σ ≫ complexFibreMap C σ =
      pullback.fst (complexEmbeddingMap K σ)
        (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem primeHorizontalOriginalComplexInclusion_generic :
    primeHorizontalOriginalComplexInclusion C E σ ≫ complexFibreToGeneric C σ =
      pullback.snd (complexEmbeddingMap K σ)
        (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)) ≫
          primeHorizontalGenericInclusion C E :=
  pullback.lift_fst _ _ _

@[reassoc] theorem primeHorizontalOriginalComplexInclusion_arithmetic :
    primeHorizontalOriginalComplexInclusion C E σ ≫ complexFibreι C σ =
      (pullback.snd (complexEmbeddingMap K σ)
        (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)) ≫
          pullback.snd (genericBaseMap K) (E.ι ≫ C.f)) ≫ E.ι := by
  rw [complexFibreι, ← Category.assoc,
    primeHorizontalOriginalComplexInclusion_generic, Category.assoc,
    primeHorizontalGenericInclusion_arithmetic, ← Category.assoc]

/-- The literal original complex support is the finite disjoint union of the
actual coordinate embeddings of the prime horizontal generic field. -/
private def primeHorizontalOriginalSupportSplit :
    letI : Algebra K ℂ := σ.toAlgebra
    (∐ fun _ : primeHorizontalPointIndex K (primeHorizontalGenericField C E) ↦
      Spec (CommRingCat.of ℂ)) ≅ primeHorizontalOriginalComplexScheme C E σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  exact primeHorizontalPullbackSplit K (primeHorizontalGenericField C E) ≪≫
    (primeHorizontalOriginalComplexAffineIso C E σ).symm

/-- A rational point of the ORIGINAL complex curve, induced by an actual
component of the prime horizontal support. -/
private def primeHorizontalOriginalPoint :
    letI : Algebra K ℂ := σ.toAlgebra
    primeHorizontalPointIndex K (primeHorizontalGenericField C E) →
      ComplexRationalPoint C σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i
  exact ⟨primeHorizontalComplexPoint K (primeHorizontalGenericField C E) i ≫
      (primeHorizontalOriginalComplexAffineIso C E σ).inv ≫
        primeHorizontalOriginalComplexInclusion C E σ, by
    rw [Category.assoc, Category.assoc,
      primeHorizontalOriginalComplexInclusion_base]
    have h := primeHorizontalOriginalComplexAffineIso_fst C E σ
    rw [← h, Iso.inv_hom_id_assoc, primeHorizontalComplexPoint_fst]⟩

/-- The produced points occur in the original support inclusion, not merely
in a set-theoretic bijection of points. -/
@[reassoc] theorem primeHorizontalOriginalPoint_component :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ i : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
    Sigma.ι (fun _ : primeHorizontalPointIndex K (primeHorizontalGenericField C E) ↦
      Spec (CommRingCat.of ℂ)) i ≫
        (primeHorizontalOriginalSupportSplit C E σ).hom ≫
          primeHorizontalOriginalComplexInclusion C E σ =
      (primeHorizontalOriginalPoint C E σ i).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i
  simp only [primeHorizontalOriginalSupportSplit, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, primeHorizontalPullbackSplit_component,
    primeHorizontalOriginalPoint]


end Original
end ResidueSupportGeometry

variable {K : Type} [Field K] [NumberField K]
  (C : ArithCoh.RelativeCanonical.LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
attribute [local instance] coordinateAlgebra
local instance residueSupportGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance residueSupportGenericFinite :
    FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance residueSupportGenericSeparable :
    Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E

/-- Literal components of the complexified ORIGINAL horizontal field. -/
abbrev actualHorizontalResidueSupportIndex (σ : K →+* ℂ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  MaximalSpectrum (ℂ ⊗[K] primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E)

/-- Actual original complex-curve point,constructed through original affine
and generic-fibre maps;not a supplied list of points. -/
def actualHorizontalResidueSupportPoint (σ : K →+* ℂ) :
    actualHorizontalResidueSupportIndex C E σ →
      ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  exact ResidueSupportGeometry.primeHorizontalOriginalPoint C.toProjectiveFlatRelativeCurve E σ

/-- SAME generic coordinate embedding underlying that actual support point. -/
def actualHorizontalResidueSupportEmbedding (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) :
    letI : Algebra K ℂ := σ.toAlgebra
    primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E →ₐ[K] ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  ResidueSupportGeometry.primeHorizontalEmbedding K
    (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) i

/-- The produced original point has the literal SAME generic-coordinate
Spec map before the original horizontal inclusion. -/
theorem actualHorizontalResidueSupportPoint_generic (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) :
    letI : Algebra K ℂ := σ.toAlgebra
    (actualHorizontalResidueSupportPoint C E σ i).val ≫
      complexFibreToGeneric C.toProjectiveFlatRelativeCurve σ =
    Spec.map (CommRingCat.ofHom (actualHorizontalResidueSupportEmbedding C E σ i).toRingHom) ≫
      (primeHorizontalGenericAffineIso C.toProjectiveFlatRelativeCurve E).inv ≫
        primeHorizontalGenericInclusion C.toProjectiveFlatRelativeCurve E := by
  letI : Algebra K ℂ := σ.toAlgebra
  let C₀ := C.toProjectiveFlatRelativeCurve
  let L := primeHorizontalGenericField C₀ E
  have hi :
      (ResidueSupportGeometry.primeHorizontalOriginalComplexAffineIso C₀ E σ).inv ≫
        pullback.snd (complexEmbeddingMap K σ)
          (pullback.fst (genericBaseMap K) (E.ι ≫ C₀.f)) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))
        (Spec.map (CommRingCat.ofHom (algebraMap K L))) ≫
          (primeHorizontalGenericAffineIso C₀ E).inv := by
    apply (cancel_mono (primeHorizontalGenericAffineIso C₀ E).hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [← ResidueSupportGeometry.primeHorizontalOriginalComplexAffineIso_snd,
      Iso.inv_hom_id_assoc]
  change (ResidueSupportGeometry.primeHorizontalComplexPoint K L i ≫
    (ResidueSupportGeometry.primeHorizontalOriginalComplexAffineIso C₀ E σ).inv ≫
      ResidueSupportGeometry.primeHorizontalOriginalComplexInclusion C₀ E σ) ≫ _ = _
  rw [Category.assoc,Category.assoc,
    ResidueSupportGeometry.primeHorizontalOriginalComplexInclusion_generic]
  have hh := congrArg (fun f => ResidueSupportGeometry.primeHorizontalComplexPoint K L i ≫
    f ≫ primeHorizontalGenericInclusion C₀ E) hi
  simpa only [← Category.assoc,ResidueSupportGeometry.primeHorizontalComplexPoint_snd,
    actualHorizontalResidueSupportEmbedding] using hh

/-- Literal Γ(E,O) coordinate map of the produced actual point. -/
def actualHorizontalResidueSupportCoordinateMap (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) : Γ(E.D,⊤) →+* ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  (actualHorizontalResidueSupportEmbedding C E σ i).toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := K) (B := Γ(E.D,⊤))).toRingHom

/-- The actual complex point restricts to EXACTLY this original affine
coordinate map on E,with its genuine closed immersion into original C. -/
theorem actualHorizontalResidueSupportPoint_arithmetic (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) :
    (actualHorizontalResidueSupportPoint C E σ i).val ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ =
    Spec.map (CommRingCat.ofHom (actualHorizontalResidueSupportCoordinateMap C E σ i)) ≫
      E.D.isoSpec.inv ≫ E.ι := by
  letI : Algebra K ℂ := σ.toAlgebra
  let C₀ := C.toProjectiveFlatRelativeCurve
  let u := Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := K) (B := Γ(E.D,⊤))
  have hi : (primeHorizontalGenericAffineIso C₀ E).inv ≫
      pullback.snd (genericBaseMap K) (E.ι ≫ C₀.f) =
      Spec.map (CommRingCat.ofHom u.toRingHom) ≫ E.D.isoSpec.inv := by
    apply (cancel_mono E.D.isoSpec.hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [← primeHorizontalGenericAffineIso_divisor,Iso.inv_hom_id_assoc]
  rw [complexFibreι,← Category.assoc,actualHorizontalResidueSupportPoint_generic]
  simp only [Category.assoc,primeHorizontalGenericInclusion_arithmetic]
  have hh := congrArg (fun f => Spec.map
    (CommRingCat.ofHom (actualHorizontalResidueSupportEmbedding C E σ i).toRingHom) ≫ f ≫ E.ι) hi
  calc
    _ = Spec.map (CommRingCat.ofHom
      (actualHorizontalResidueSupportEmbedding C E σ i).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom u.toRingHom) ≫ E.D.isoSpec.inv) ≫ E.ι := by
      simpa only [Category.assoc] using hh
    _ = _ := by
      simp only [← Category.assoc]
      rw [← Spec.map_comp]
      rfl

/-- Every embedding of SAME original generic field occurs once among these
actual support components;the cardinality is a conclusion of the actual split. -/
theorem actualHorizontalResidueSupportEmbedding_bijective (σ : K →+* ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    Function.Bijective (actualHorizontalResidueSupportEmbedding C E σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let I := actualHorizontalResidueSupportIndex C E σ
  letI : Fintype I := Fintype.ofFinite I
  have hc : Fintype.card I = Module.finrank K L := by
    have h := (ResidueSupportGeometry.primeHorizontalCoordinateSplit K L).toLinearEquiv.finrank_eq
    simpa only [Module.finrank_baseChange,Module.finrank_fintype_fun_eq_card] using h.symm
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨ResidueSupportGeometry.primeHorizontalEmbedding_injective K L,
    hc.trans (AlgHom.card K L ℂ).symm⟩

open ArithCoh.Projective ArithCoh.SerreLambda
variable (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- SAME native c-prime factors through the produced ORIGINAL support points,
with a complete support order produced. The generic-coordinate evaluations
are those of the actual point maps proved above;the omegaAdj residue-frame
and metric comparison remain subsequent actual receivers. -/
def actualHorizontalNativeResidueTraceScalar_support_factorization (σ : K →+* ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  let r := (actualHorizontalUnitH0DetData C E).basis.map
    (actualHorizontalUnitH0GenericEquiv C E)
  let sw := (actualHorizontalResidueH0DetData C E).basis.map
    (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha)
  let s := sw.reindex (sw.indexEquiv r)
  let f := actualHorizontalResidueSupportEmbedding C E σ
  let F := Equiv.ofBijective f (actualHorizontalResidueSupportEmbedding_bijective C E σ)
  have result : ∃ e : Fin (actualHorizontalUnitH0DetData C E).rank ≃
      actualHorizontalResidueSupportIndex C E σ,
      σ (actualHorizontalNativeResidueTraceScalar C E k V hV hj ha) =
        Matrix.det (fun a i => f (e a) (r i)) * Matrix.det (fun a j => f (e a) (s j)) := by
    obtain ⟨eτ,hτ⟩ := actualHorizontalTraceScalar_embedding_factorization C E r s σ
    let e := eτ.trans F.symm
    refine ⟨e,?_⟩
    have he (a : Fin (actualHorizontalUnitH0DetData C E).rank) : f (e a) = eτ a := by
      change F (F.symm (eτ a)) = eτ a
      exact F.apply_symm_apply _
    simp_rw [he]
    exact hτ
  exact result

end ArithCoh.Faltings.RiemannRochConstruction
