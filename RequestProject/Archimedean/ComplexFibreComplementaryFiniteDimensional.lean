module

public import RequestProject.Archimedean.ComplexFibreAnalyticSerrePerfectPairing

/-!
# Finite-dimensional actual complementary holomorphic sections

The proved anti-linear correspondence with original H1 transports finite
generation to the actual complementary coefficient carrier. Its dimension
equals that of H1 by the proved complex-linear dual equivalence. A finite
basis and literal coefficient expansions are then available on this carrier.

The carrier itself does not depend on the metric choices. Those choices are
explicit arguments to the finiteness proof and basis construction, rather
than uninferrable parameters of a global typeclass instance.

For the unit line, arbitrary original frames still contribute their inverse
frame multiplier. This source does not identify those coefficients directly
with ordinary holomorphic one-form coefficients: multiplication by the actual
unit-section coefficients, with the resulting Jacobian-only transition,
remains a separate construction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance complementaryFiniteDimensionalPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "Comp" => ComplexFibreComplementaryHolomorphicSections C σ hSmooth L
local notation "H1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H

include P A H in
/-- Actual finite-dimensionality follows from the accepted semilinear H1
equivalence. No finiteness premise on complementary sections is supplied. -/
theorem complexFibreComplementaryHolomorphic_finiteDimensional :
    FiniteDimensional ℂ Comp :=
  Module.Finite.of_surjective
    (complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth L H P A).toLinearMap
    (complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth L H P A).surjective

/-- The dimension of the actual coefficient carrier is the actual H1
dimension, using the proved linear Serre dual equivalence. -/
theorem complexFibreComplementaryHolomorphic_finrank_eq_h1 :
    Module.finrank ℂ Comp = Module.finrank ℂ H1 := by
  calc
    Module.finrank ℂ Comp = Module.finrank ℂ (Module.Dual ℂ H1) :=
      (complexFibreComplementaryHolomorphicEquivH1Dual C σ hSmooth L P A H).finrank_eq
    _ = Module.finrank ℂ H1 := Subspace.dual_finrank_eq

/-- The same dimension is the dimension of the actual adjoint kernel. -/
theorem complexFibreComplementaryHolomorphic_finrank_eq_harmonic :
    Module.finrank ℂ Comp =
      Module.finrank ℂ (ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :=
  (complexFibreComplementaryHolomorphic_finrank_eq_h1 C σ hSmooth L P A H).trans
    (complexFibreIntegratedH1_finrank_eq_harmonic C σ hSmooth L P A H)

/-- A finite basis whose vectors are actual global complementary holomorphic
sections, indexed by the proved original H1 dimension. -/
def complexFibreComplementaryHolomorphicBasis :
    Module.Basis (Fin (Module.finrank ℂ H1)) ℂ Comp := by
  letI : FiniteDimensional ℂ Comp :=
    complexFibreComplementaryHolomorphic_finiteDimensional C σ hSmooth L P A H
  exact Module.finBasisOfFinrankEq ℂ Comp
    (complexFibreComplementaryHolomorphic_finrank_eq_h1 C σ hSmooth L P A H)

/-- Every actual complementary section has its finite basis expansion. -/
theorem complexFibreComplementaryHolomorphicBasis_sum_repr (t : Comp) :
    (∑ k : Fin (Module.finrank ℂ H1),
      (complexFibreComplementaryHolomorphicBasis C σ hSmooth L P A H).repr t k •
        complexFibreComplementaryHolomorphicBasis C σ hSmooth L P A H k) = t :=
  (complexFibreComplementaryHolomorphicBasis C σ hSmooth L P A H).sum_repr t

/-- Basis vectors retain holomorphy on every original chart target. -/
theorem complexFibreComplementaryHolomorphicBasis_analyticOnNhd
    (k : Fin (Module.finrank ℂ H1)) (i : ComplexFibreLineFrameChartIndex C σ L) :
    AnalyticOnNhd ℂ
      ((complexFibreComplementaryHolomorphicBasis C σ hSmooth L P A H k).val i)
      (complexFibreLineFrameChart C σ hSmooth L i).target :=
  (complexFibreComplementaryHolomorphicBasis C σ hSmooth L P A H k).property.1 i

/-- The finite expansion holds literally for every original coefficient,
including the carrier's specified zero extension outside the chart. -/
theorem complexFibreComplementaryHolomorphicBasis_coefficient_sum
    (t : Comp) (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    (∑ k : Fin (Module.finrank ℂ H1),
      (complexFibreComplementaryHolomorphicBasis C σ hSmooth L P A H).repr t k *
        (complexFibreComplementaryHolomorphicBasis C σ hSmooth L P A H k).val i z) = t.val i z := by
  have he := congrArg (fun s : Comp => s.val i z)
    (complexFibreComplementaryHolomorphicBasis_sum_repr C σ hSmooth L P A H t)
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul] using he

end ArithCoh.Archimedean
