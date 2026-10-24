import FaltingsPrimeHorizontalField
import FaltingsPrimeHorizontalSplit

/-! Actual complex points of the original prime horizontal divisor.
These points are produced from its literal generic coordinate field and the
original affine/pullback morphisms. This file does not yet assert the iterated
kernel/inclusion identity or apply a one-point norm law to the whole divisor.
CHECKED COMPONENT: current383 and the mandatory importing audit384 passed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction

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
def primeHorizontalOriginalComplexScheme : Scheme :=
  pullback (complexEmbeddingMap K σ)
    (pullback.fst (genericBaseMap K) (E.ι ≫ C.f))

/-- Its comparison with the tensor-field pullback is the base change of the
original divisor isoSpec, rather than a new unrelated point presentation. -/
def primeHorizontalOriginalComplexAffineIso :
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
def primeHorizontalOriginalComplexInclusion :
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
def primeHorizontalOriginalSupportSplit :
    letI : Algebra K ℂ := σ.toAlgebra
    (∐ fun _ : primeHorizontalPointIndex K (primeHorizontalGenericField C E) ↦
      Spec (CommRingCat.of ℂ)) ≅ primeHorizontalOriginalComplexScheme C E σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  exact primeHorizontalPullbackSplit K (primeHorizontalGenericField C E) ≪≫
    (primeHorizontalOriginalComplexAffineIso C E σ).symm

/-- A rational point of the ORIGINAL complex curve, induced by an actual
component of the prime horizontal support. -/
def primeHorizontalOriginalPoint :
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

end ArithCoh.Faltings.RiemannRochConstruction

-- Exact imported dependency endpoints and actual application endpoints.
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalCoordinateSplit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalCoordinateSplit_tmul
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalEmbedding_injective
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalSpectrumSplit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalPullbackSplit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalPullbackSplit_component
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalComplexPoint_injective
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericField_isDomain
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericField_field
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericField_separable
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericAffineIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericAffineIso_structure
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericAffineIso_divisor
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalSupportSplit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalPoint
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalPoint_component
