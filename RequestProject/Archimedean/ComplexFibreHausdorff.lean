module

public import RequestProject.Archimedean.ComplexFibrePointTopology
public import RequestProject.Archimedean.GlobalPointHausdorff

/-!
# Hausdorffness of the actual complex fibre's rational points

The existing complex-rational-point carrier and its explicit analytic topology
are unchanged. Algebraic properness of the constructed complex fibre supplies
separatedness, and the generic genuine-point theorem is transported along the
accepted homeomorphism. No smoothness or analytic compactness is assumed.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual unchanged complex-rational-point carrier is Hausdorff for its
explicit global analytic topology, by the proved algebraic properness of its fibre. -/
theorem complexRationalPoint_t2Space :
    letI := complexRationalPointTopology C σ
    T2Space (ComplexRationalPoint C σ) := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreMap_isProper C σ
  letI : IsSeparated (complexFibreMap C σ) := inferInstance
  letI := GlobalSchemePoint.t2Space_of_isSeparated (complexFibreMap C σ)
  exact (complexRationalPointHomeomorphGlobal C σ).symm.t2Space

end ArithCoh.Archimedean
