import FaltingsPrimeHorizontalOrderedKernel
import FaltingsOrderedCohomologicalDeterminantFibre
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointNormTransport

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! actual finite-prime point-norm iteration. No norm square is
an input: each step is the accepted pointUpNorm on the literal suffix line.
The total quotient-exterior identification is the separate original suffix
transitivity application, not part of the definitions below. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)

local instance primeTelescopeHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
local instance primeTelescopePointHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ)))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))
local instance primeTelescopePointInjectives : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ)))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives (TopCat.of (Spec (CommRingCat.of ℂ)))

/-- Typed receiver for the existing pointUpNorm before substituting a large
suffix carrier. The two actual finite-dimensional instances are explicit;
no coordinate, insertion map, metric, or norm law is changed. -/
private def primeHorizontalOrderedPointUpNorm_receiver
    (p : ComplexRationalPoint C σ) (M : (complexFibre C σ).Modules)
    (hM : LocallyRankOne M)
    (d0 : FiniteDimensional ℂ (pointH C σ M 0))
    (d1 : FiniteDimensional ℂ (pointH C σ M 1))
    (η : {ν : pointLambda C σ (twistDown p.val M) → ℝ //
      ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a})
    (κ : GeometricComplexPointFibre M p.val → ℝ) :
    {ν : pointLambda C σ M → ℝ // ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a} := by
  letI : FiniteDimensional ℂ (pointH C σ M 0) := d0
  letI : FiniteDimensional ℂ (pointH C σ M 1) := d1
  let ν : pointLambda C σ M → ℝ := pointUpNorm C σ p M hM η.val κ
  have hν : ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a :=
    pointUpNorm_smul C σ p M hM η.val κ η.property
  exact ⟨ν, hν⟩

/-- The original suffix point, without computing an actual prime list. -/
private abbrev primeHorizontalListSuffixPoint
    (ss : List (FamilySection (complexFibreMap C σ))) (i : Fin ss.length) :
    ComplexRationalPoint C σ := ss[i.val]

/-- Name the existing suffix carrier once; no isomorphic replacement. -/
private abbrev primeHorizontalListSuffixLine
    (N : (complexFibre C σ).Modules)
    (ss : List (FamilySection (complexFibreMap C σ))) (n : ℕ) :
    (complexFibre C σ).Modules :=
  iteratedKernel (complexFibreMap C σ) N (ss.drop n)

private theorem primeHorizontalListSuffix_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ss : List (FamilySection (complexFibreMap C σ))) (n : ℕ) :
    LocallyRankOne (primeHorizontalListSuffixLine C σ N ss n) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  exact iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN (ss.drop n)

private theorem primeHorizontalListSuffix_finite
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ss : List (FamilySection (complexFibreMap C σ))) (n r : ℕ) :
    FiniteDimensional ℂ (pointH C σ (primeHorizontalListSuffixLine C σ N ss n) r) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  exact complexFibre_line_cohomology_finite C σ
    (primeHorizontalListSuffixLine C σ N ss n)
    (primeHorizontalListSuffix_locallyRankOne C σ hSmooth N hN ss n) r

private theorem primeHorizontalListSuffix_eq
    (N : (complexFibre C σ).Modules)
    (ss : List (FamilySection (complexFibreMap C σ))) (i : Fin ss.length) :
    primeHorizontalListSuffixLine C σ N ss i.val =
      twistDown (primeHorizontalListSuffixPoint C σ ss i).val
        (primeHorizontalListSuffixLine C σ N ss (i.val + 1)) :=
  congrArg (iteratedKernel (complexFibreMap C σ) N) (List.drop_eq_getElem_cons i.isLt)

/-- The same equality cast as the original successor, closed before its
pointUpNorm application. No norm or point coordinate is changed. -/
private def primeHorizontalListInputNorm
    (N : (complexFibre C σ).Modules)
    (ss : List (FamilySection (complexFibreMap C σ))) (i : Fin ss.length)
    (η : {ν : pointLambda C σ (primeHorizontalListSuffixLine C σ N ss i.val) → ℝ //
      ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a}) :
    {ν : pointLambda C σ
      (twistDown (primeHorizontalListSuffixPoint C σ ss i).val
        (primeHorizontalListSuffixLine C σ N ss (i.val + 1))) → ℝ //
      ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a} :=
  Eq.mp (congrArg
    (fun M : (complexFibre C σ).Modules =>
      {ν : pointLambda C σ M → ℝ // ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a})
    (primeHorizontalListSuffix_eq C σ N ss i)) η

/-- The unchanged pointUpNorm application, with explicit output and all
original carrier/rank/cast producers already named outside this declaration. -/
private def primeHorizontalListNormSuccessor
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ss : List (FamilySection (complexFibreMap C σ))) (i : Fin ss.length)
    (η : {ν : pointLambda C σ (primeHorizontalListSuffixLine C σ N ss i.val) → ℝ //
      ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a})
    (κ : GeometricComplexPointFibre
      (primeHorizontalListSuffixLine C σ N ss (i.val + 1))
      (primeHorizontalListSuffixPoint C σ ss i).val → ℝ) :
    {ν : pointLambda C σ (primeHorizontalListSuffixLine C σ N ss (i.val + 1)) → ℝ //
      ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a} :=
  primeHorizontalOrderedPointUpNorm_receiver C σ
    (primeHorizontalListSuffixPoint C σ ss i)
    (primeHorizontalListSuffixLine C σ N ss (i.val + 1))
    (primeHorizontalListSuffix_locallyRankOne C σ hSmooth N hN ss (i.val + 1))
    (primeHorizontalListSuffix_finite C σ hSmooth N hN ss (i.val + 1) 0)
    (primeHorizontalListSuffix_finite C σ hSmooth N hN ss (i.val + 1) 1)
    (primeHorizontalListInputNorm C σ N ss i η) κ

/-- The original drop-zero equality cast, named separately from Fin.induction. -/
private def primeHorizontalListInitialNorm
    (N : (complexFibre C σ).Modules)
    (ss : List (FamilySection (complexFibreMap C σ)))
    (ν : pointLambda C σ (iteratedKernel (complexFibreMap C σ) N ss) → ℝ)
    (hν : ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a) :
    {η : pointLambda C σ (primeHorizontalListSuffixLine C σ N ss 0) → ℝ //
      ∀ (c : ℂ) a, η (c • a) = ‖c‖ * η a} :=
  Eq.mp (congrArg
    (fun M : (complexFibre C σ).Modules =>
      {η : pointLambda C σ M → ℝ // ∀ (c : ℂ) a, η (c • a) = ‖c‖ * η a})
    (congrArg (iteratedKernel (complexFibreMap C σ) N) (List.drop_zero (l := ss)).symm))
    ⟨ν, hν⟩

/-- The exact Fin.induction callback type. Normalize only its two numeric
index projections before comparing pointLambda carriers. -/
private def primeHorizontalListFinSuccessor
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ss : List (FamilySection (complexFibreMap C σ)))
    (κ : ∀ i : Fin ss.length,
      GeometricComplexPointFibre
        (primeHorizontalListSuffixLine C σ N ss (i.val + 1))
        (primeHorizontalListSuffixPoint C σ ss i).val → ℝ)
    (i : Fin ss.length)
    (η : {ν : pointLambda C σ
      (primeHorizontalListSuffixLine C σ N ss i.castSucc.val) → ℝ //
      ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a}) :
    {ν : pointLambda C σ
      (primeHorizontalListSuffixLine C σ N ss i.succ.val) → ℝ //
      ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a} := by
  have η0 : {ν : pointLambda C σ
      (primeHorizontalListSuffixLine C σ N ss i.val) → ℝ //
      ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a} := by
    simpa only [Fin.val_castSucc] using η
  simpa only [Fin.val_succ] using
    (primeHorizontalListNormSuccessor C σ hSmooth N hN ss i η0 (κ i))

/-- Exactly the original Fin.induction, with a declared result type instead
of an inferred telescope containing the complete zero and successor terms. -/
private def primeHorizontalListUpNorm
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ss : List (FamilySection (complexFibreMap C σ)))
    (ν : pointLambda C σ (iteratedKernel (complexFibreMap C σ) N ss) → ℝ)
    (hν : ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a)
    (κ : ∀ i : Fin ss.length,
      GeometricComplexPointFibre
        (primeHorizontalListSuffixLine C σ N ss (i.val + 1))
        (primeHorizontalListSuffixPoint C σ ss i).val → ℝ) :
    (j : Fin (ss.length + 1)) →
      {η : pointLambda C σ (primeHorizontalListSuffixLine C σ N ss j.val) → ℝ //
        ∀ (c : ℂ) a, η (c • a) = ‖c‖ * η a} :=
  Fin.induction (n := ss.length)
    (motive := fun j : Fin (ss.length + 1) =>
      {η : pointLambda C σ (primeHorizontalListSuffixLine C σ N ss j.val) → ℝ //
        ∀ (c : ℂ) a, η (c • a) = ‖c‖ * η a})
    (primeHorizontalListInitialNorm C σ N ss ν hν)
    (primeHorizontalListFinSuccessor C σ hSmooth N hN ss κ)

/-- Specialize the same successor only after its whole type has been closed
with an abstract list. No actual point model is unfolded by the recursion. -/
def primeHorizontalOrderedNormSuccessor
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (i : Fin (primeHorizontalOrderedPoints C E σ).length)
    (η : {ν : pointLambda C σ (iteratedKernel (complexFibreMap C σ) N
      ((primeHorizontalOrderedPoints C E σ).drop i.val)) → ℝ //
      ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a})
    (κ : GeometricComplexPointFibre (iteratedKernel (complexFibreMap C σ) N
      ((primeHorizontalOrderedPoints C E σ).drop (i.val + 1)))
      ((primeHorizontalOrderedPoints C E σ)[i.val]).val → ℝ) :=
  primeHorizontalListNormSuccessor C σ hSmooth N hN
    (primeHorizontalOrderedPoints C E σ) i η κ

/-- The original fixed-prime family is one literal specialization of the
unchanged finite recursion. It introduces no different list or ordering. -/
def primeHorizontalOrderedUpNorm
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ν : pointLambda C σ
      (iteratedKernel (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ)) → ℝ)
    (hν : ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a)
    (κ : ∀ i : Fin (primeHorizontalOrderedPoints C E σ).length,
      GeometricComplexPointFibre
        (iteratedKernel (complexFibreMap C σ) N
          ((primeHorizontalOrderedPoints C E σ).drop (i.val + 1)))
        ((primeHorizontalOrderedPoints C E σ)[i.val]).val → ℝ) :=
  primeHorizontalListUpNorm C σ hSmooth N hN
    (primeHorizontalOrderedPoints C E σ) ν hν κ

#print axioms primeHorizontalOrderedPointUpNorm_receiver
#print axioms primeHorizontalListInputNorm
#print axioms primeHorizontalListInitialNorm
#print axioms primeHorizontalListNormSuccessor
#print axioms primeHorizontalListFinSuccessor
#print axioms primeHorizontalListUpNorm
#print axioms primeHorizontalOrderedNormSuccessor
#print axioms primeHorizontalOrderedUpNorm
end ArithCoh.Faltings.RiemannRochConstruction
