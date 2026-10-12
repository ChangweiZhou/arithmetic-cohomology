module

public import RequestProject.Archimedean.ComplexFibreSerreWedgeChangeVariables
public import RequestProject.Archimedean.ComplexFibreLiteralSerreIntegral

/-!
# Actual Serre wedge transport across two independent finite partitions

We use the already proved weighted Jacobian change-of-variables theorem
with the receiving weight taken from ANOTHER original finite smooth
partition Q. On a common overlap, the inverse of the receiving chart
applied to the transported coordinate returns the same original point.
There is no assumed compatibility between P and Q.

This gives the pairwise weighted integral identity required for a future
common-refinement/double-sum proof of global partition independence.
The complete double-sum proof, dualizing-sheaf comparison, algebraic
cup/residue trace, GAGA and integral determinant transport are NOT claimed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance twoPartitionSerrePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The previously defined metric-free analytic Serre integral is
DEFINITIONALLY the finite sum of these partition-weighted original
oriented wedge coefficients. -/
theorem complexFibreLiteralSerreIntegral_eq_partitionWedge
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreLiteralSerreIntegral C σ hSmooth L P α t =
      ∑ i : P.frames, ∫ z,
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
          complexFibreSerreWedgeCoefficient C σ hSmooth L α t i.val z :=
  rfl

/-- A receiving partition weight is unchanged under the literal chart
inverse identity; hence the original Serre wedge integrals with that
weight transport across the real Jacobian of the actual partial chart.
This works for TWO INDEPENDENT actual partitions P, Q. -/
theorem complexFibreSerreWedge_twoPartitions_overlap_integral
    (P Q : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i : P.frames) (j : Q.frames)
    (s : Set ℂ) (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val)).source) :
    (∫ z in s,
      (Q.weight j ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) *
        complexFibreSerreWedgeCoefficient C σ hSmooth L α t i.val z) =
      ∫ z in ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val)) '' s,
        (Q.weight j ((complexFibreLineFrameChart C σ hSmooth L j.val).symm z) : ℂ) *
          complexFibreSerreWedgeCoefficient C σ hSmooth L α t j.val z := by
  let φi := complexFibreLineFrameChart C σ hSmooth L i.val
  let φj := complexFibreLineFrameChart C σ hSmooth L j.val
  let T := φi.symm.trans φj
  have hpoint (z : ℂ) (hz : z ∈ T.source) :
      φj.symm (T z) = φi.symm z := by
    change φj.symm (φj (φi.symm z)) = φi.symm z
    exact φj.left_inv hz.2
  have hchange :=
    complexFibreSerreWedgeIntegral_change_chart C σ hSmooth L α t
      i.val j.val s hs hsub (fun w => (Q.weight j (φj.symm w) : ℂ))
  calc
    (∫ z in s, (Q.weight j (φi.symm z) : ℂ) *
        complexFibreSerreWedgeCoefficient C σ hSmooth L α t i.val z) =
      ∫ z in s, (Q.weight j (φj.symm (T z)) : ℂ) *
        complexFibreSerreWedgeCoefficient C σ hSmooth L α t i.val z := by
      apply setIntegral_congr_fun hs
      intro z hz
      change (Q.weight j (φi.symm z) : ℂ) * _ =
        (Q.weight j (φj.symm (T z)) : ℂ) * _
      rw [hpoint z (hsub hz)]
    _ = ∫ z in T '' s,
          (Q.weight j (φj.symm z) : ℂ) *
            complexFibreSerreWedgeCoefficient C σ hSmooth L α t j.val z := hchange

end ArithCoh.Archimedean
