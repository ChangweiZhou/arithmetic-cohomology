module

public import RequestProject.Archimedean.CohomologyBridge_ComparisonFibre
public import RequestProject.Archimedean.CohomologyBridge_Torsion
public import RequestProject.Archimedean.CohomologyBridge_MetricCompat

/-!
# Gap-2 bridge, part 4: the master assembly

The single entry point for the analytic↔algebraic cohomology bridge:
comparison isomorphisms + torsion isolation + metric compatibility.

PROVED (`cohomology_bridge_master`): for a comparison fibre with torsion
and metric data, the master comparison isos hold, torsion is eliminated
(the determinant lattice is exactly `J`), and the metric defect is the
unique positive scalar of the log-defect identity.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Mumford.IntegralLinesOmegaSq
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
  (J : DetLattice K) [Algebra (𝓞 K) ℂ] [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)]

local instance bridgeAssemblyPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The master bridge package: comparison fibre + torsion data + metric data. -/
structure CohomologyBridgeMaster where
  comparison : CohomologyComparisonData C σ hSmooth L
  torsion : IntegralDetTorsionData J
  metric : DetMetricCompatData J

/-- The master bridge theorem. -/
theorem cohomology_bridge_master (B : CohomologyBridgeMaster C σ hSmooth L J)
    (x : (modAb (complexLine C σ L)).H' 0 ⊤)
    (y : LatCoe J ⊗[𝓞 K] ℂ) (hy : y ≠ 0)
    (h0 : B.torsion.h0_torsion_vanishes) (h1 : B.torsion.h1_torsion_finite) :
    (masterH0AddEquiv C σ hSmooth L B.comparison x =
      complexFibreAlgebraicToDolbeaultH0 C σ hSmooth L x)
    ∧ (J.ideal * B.torsion.tors = J.ideal)
    ∧ (Real.log (B.metric.analytic.quillen.quillenNorm (B.metric.integral.ident y)
        / B.metric.integral.latNorm y) = Real.log B.metric.defect) :=
  ⟨masterH0_realizes C σ hSmooth L B.comparison x,
    torsion_correction_elim B.torsion h0 h1,
    DetMetricCompatData.log_defect B.metric y hy⟩

end ArithCoh.Archimedean
