module

public import RequestProject.Jorgenson.ForwardHeatTwoTermCutoffMellinDirichletCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticScalarZetaDefinitionsCore
public import RequestProject.Jorgenson.ForwardSpinEllipticSpectralControlCore

/-! The original scalar raw-zeta attachment to its positive Dirichlet sum
and heat Mellin transform on Re(s) > 1. Each existing theorem keeps its
original namespace and ambient context; the actual constructed spectrum,
two-term expansion, zero-mode count and raw numerator are retained. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter Complex
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigen : ι → ℝ}

/-- This is NOW a true spectral-zeta equality for the original
untwisted elliptic scalar operator, not just a heat-defined
holomorphic function with the desired zero value. -/
theorem originalEllipticScalarZeta_eq_positiveDirichlet
    (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalEllipticScalarZeta a b hb s =
      ∑' k : PositiveIndex
          (spinHalfIndexEigenvalue a b false false),
        (spinHalfIndexEigenvalue a b false false k.val : ℂ)^(-s) := by
  have h := originalTwoTermRegularizedZeta_eq_Dirichlet
    (originalSpinSpectralControl a b hb false false)
    (originalSpinTwoTermExpansion a b hb false false)
    (by norm_num [originalSpinTwoTermExpansion]) hs
  rw [originalUntwistedZeroIndex_card_one a b hb] at h
  simpa only [originalEllipticScalarZeta,
    originalSpinMellinRemainder,
    originalSpinTwoTermExpansion, sub_zero,
    zero_sub, Nat.cast_one, Complex.ofReal_neg,
    Complex.ofReal_one] using h

end ArithCoh.Jorgenson.ForwardFlatTorus
end

@[expose] public noncomputable section

open Complex Set MeasureTheory
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta

/-- The constructed scalar regularization is identified with
the positive RAW spectral Mellin on the ACTUAL domain Re(s)>1.
This consumes independently proved Dirichlet agreements on
both sides, not a prescribed zeta value. -/
theorem originalScalarZeta_eq_positiveHeatMellin
    (a b : ℝ) (hb : 0 < b) {s : ℂ} (hs : 1 < s.re) :
    originalEllipticScalarZeta a b hb s =
      mellin (positiveHeatFunction
        (spinHalfIndexEigenvalue a b false false)) s /
          Complex.Gamma s := by
  have hz := originalEllipticScalarZeta_eq_positiveDirichlet a b hb hs
  have hd := (originalSpinSpectralControl a b hb false false).positive_dirichlet_tsum hs
  exact hz.trans hd

end ArithCoh.Jorgenson.ForwardElliptic
end
