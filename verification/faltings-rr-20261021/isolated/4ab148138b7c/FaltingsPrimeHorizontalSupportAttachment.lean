import FaltingsPrimeHorizontalOriginalPoints
import FaltingsRROriginalQuotientDefinitions

/-! Literal comparison of the already constructed prime-horizontal points with
its already constructed supported insertion. No new support or inclusion is
selected. This is the projection-normalized input to the ordered kernel map.
SOURCE-ONLY candidate: the ordered kernel/inclusion equality is not asserted. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)

/-- The original iterated support and the actual insertion support differ only
by the existing pullback-pasting and pullback-symmetry isomorphisms. -/
def primeHorizontalActualSupportIso :
    primeHorizontalOriginalComplexScheme C E σ ≅ arithmeticComplexSupport C σ E :=
  pullbackRightPullbackFstIso (genericBaseMap K) (E.ι ≫ C.f)
      (complexEmbeddingMap K σ) ≪≫
    pullbackSymmetry (complexArithmeticBaseMap K σ) (E.ι ≫ C.f)

@[reassoc] theorem primeHorizontalActualSupportIso_first :
    (primeHorizontalActualSupportIso C E σ).hom ≫
        arithmeticComplexSupportFirst C σ E =
      pullback.snd (complexEmbeddingMap K σ)
        (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)) ≫
          pullback.snd (genericBaseMap K) (E.ι ≫ C.f) := by
  simp only [primeHorizontalActualSupportIso, Iso.trans_hom,
    arithmeticComplexSupportFirst, Category.assoc,
    pullbackSymmetry_hom_comp_fst]
  exact pullbackRightPullbackFstIso_hom_snd (genericBaseMap K) (E.ι ≫ C.f)
    (complexEmbeddingMap K σ)

@[reassoc] theorem primeHorizontalActualSupportIso_map :
    (primeHorizontalActualSupportIso C E σ).hom ≫
        arithmeticComplexSupportMap C σ E =
      pullback.fst (complexEmbeddingMap K σ)
        (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)) := by
  simp only [primeHorizontalActualSupportIso, Iso.trans_hom,
    arithmeticComplexSupportMap, Category.assoc,
    pullbackSymmetry_hom_comp_snd]
  exact pullbackRightPullbackFstIso_hom_fst (genericBaseMap K) (E.ι ≫ C.f)
    (complexEmbeddingMap K σ)

/-- The actual inclusion, not merely its image or a cohomology isomorphism. -/
@[reassoc] theorem primeHorizontalActualSupportIso_inclusion :
    (primeHorizontalActualSupportIso C E σ).hom ≫
      arithmeticComplexSupportInclusion C σ E =
        primeHorizontalOriginalComplexInclusion C E σ := by
  apply (cancel_mono (complexFibreDirectIso C σ).hom).1
  apply pullback.hom_ext
  · simp only [Category.assoc, complexFibreDirectIso_hom_fst,
      arithmeticComplexSupportInclusion_first,
      primeHorizontalActualSupportIso_first_assoc,
      primeHorizontalOriginalComplexInclusion_arithmetic]
  · simp only [Category.assoc, complexFibreDirectIso_hom_snd,
      arithmeticComplexSupportInclusion_map,
      primeHorizontalActualSupportIso_map,
      primeHorizontalOriginalComplexInclusion_base]

instance primeHorizontalOriginalComplexInclusion_closed :
    IsClosedImmersion (primeHorizontalOriginalComplexInclusion C E σ) := by
  rw [← primeHorizontalActualSupportIso_inclusion C E σ]
  infer_instance

attribute [local instance] coordinateAlgebra
local instance actualSupportGenericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E
local instance actualSupportGenericFinite : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance actualSupportGenericSeparable : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

/-- Distinct components of the prime support give distinct ORIGINAL curve
points, because the literal support inclusion is a closed immersion. -/
theorem primeHorizontalOriginalPoint_injective :
    letI : Algebra K ℂ := σ.toAlgebra
    Function.Injective (primeHorizontalOriginalPoint C E σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i j h
  apply primeHorizontalComplexPoint_injective K (primeHorizontalGenericField C E)
  apply (cancel_mono (primeHorizontalOriginalComplexAffineIso C E σ).inv).1
  apply (cancel_mono (primeHorizontalOriginalComplexInclusion C E σ)).1
  exact congrArg Subtype.val h

/-- The accepted component formula now lands in the literal insertion support. -/
@[reassoc] theorem primeHorizontalActualSupport_component :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ i : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
    Sigma.ι (fun _ : primeHorizontalPointIndex K (primeHorizontalGenericField C E) ↦
      Spec (CommRingCat.of ℂ)) i ≫
      (primeHorizontalOriginalSupportSplit C E σ).hom ≫
      (primeHorizontalActualSupportIso C E σ).hom ≫
      arithmeticComplexSupportInclusion C σ E =
        (primeHorizontalOriginalPoint C E σ i).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i
  rw [primeHorizontalActualSupportIso_inclusion]
  exact primeHorizontalOriginalPoint_component C E σ i

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupportIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupportIso_first
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupportIso_map
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupportIso_inclusion
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalComplexInclusion_closed
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalPoint_injective
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupport_component
