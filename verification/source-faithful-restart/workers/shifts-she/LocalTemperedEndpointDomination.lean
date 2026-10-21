import LocalTemperedEndpointClass
import TemperedFundamentalGroups.SemistableReduction.ZariskiConnectedProof
import TemperedFundamentalGroups.SemistableReduction.W10MainComponent

/-!
# Target domination from the existing original W10 theorem

These are exactly the smooth integral curve and complete mixed-characteristic
DVR hypotheses used by the original source domination theorem. The endpoint
changes, but R, O, all model objects and the chosen x-line do not. The target
R-algebra map need not be injective. Its separably closed field is algebraically
closed because the base field has characteristic zero.

StrongComponentAS is the existing proved theorem, not an extra hypothesis.
This module constructs target domination; it does not construct a compatible
two-endpoint family or a tempered path.
-/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Pi1.Orbifold
open TemperedFundamentalGroups TemperedFundamentalGroups.GaloisLimit

namespace Iut.SourceFaithful.LocalTemperedEndpointDomination

variable {K : Type u} [Field K] [CharZero K]
  {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [PerfectField (IsLocalRing.ResidueField O)]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [Subsingleton A]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [Field Ω₁] [IsSepClosed Ω₀] [IsSepClosed Ω₁]
  [Algebra K Ω₀] [Algebra R Ω₀] [IsScalarTower K R Ω₀]
  [Algebra K Ω₁] [Algebra R Ω₁] [IsScalarTower K R Ω₁]
  (V₀ : ValuationSubring Ω₀) (hV₀ : V₀.comap (algebraMap K Ω₀) = O)
  (V₁ : ValuationSubring Ω₁) (hV₁ : V₁.comap (algebraMap K Ω₁) = O)

/-- The original W10 domination theorem, specialized to the actual target
endpoint and the SAME canonical x-line. All geometric inputs are proved in
the pinned dependency; no StrongComponentAS premise is added. -/
theorem target_isDominating (p : ℕ) (hp : p.Prime)
    (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1) :
    IsDominating (tempFibre O R A V₁ hV₁)
      (galClassW O R A Ω₁ (Level.IsW (exists_finite_aeval (K := K) hR).choose)) := by
  letI : CharZero Ω₁ := Algebra.charZero_of_charZero K Ω₁
  exact isDominating_galClassW V₁ hV₁
    (SemistableReduction.Statement.strongComponentAS_of
      SemistableReduction.Statement.zariskiConnected) p hp hpm hR

/-- The source-pointed form required by CompatibleExtension, now a consequence
of original W10 target domination and the constructed endpoint class transfer. -/
theorem targetDominating (p : ℕ) (hp : p.Prime)
    (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1) :
    LocalTemperedCompatibleExtension.TargetDominating (A := A) V₀ hV₀ V₁ hV₁
      (x := (exists_finite_aeval (K := K) hR).choose) := by
  exact LocalTemperedEndpointClass.targetDominating_of_isDominating (A := A)
    V₀ hV₀ V₁ hV₁ (target_isDominating (A := A) V₁ hV₁ p hp hpm hR)

end Iut.SourceFaithful.LocalTemperedEndpointDomination

#print axioms Iut.SourceFaithful.LocalTemperedEndpointDomination.target_isDominating
#print axioms Iut.SourceFaithful.LocalTemperedEndpointDomination.targetDominating
