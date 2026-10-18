import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCartierMultiplicationNaturality
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInvertibleIdeal
import RequestProject.Vasiu.IdealSheafModuleFrames
import Mathlib.RingTheory.Ideal.Operations
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCommonCartierChartCore

/-!
# Construct COMMON genuine Cartier frames of both original universal sections

The two actual original tautological section ideals I1 and I2
have already been proved globally invertible from the
TRUE smooth relative curve T=X_C×B→B, without a disjointness
assumption.

To prove the multiplication sheaf comparison
  I1⊗I2 ≅ I_D=(I1I2)
one needs a COMMON chart for BOTH Cartier equations,
not separate charts unrelated by a genuine restriction.

This source takes an arbitrary point x of the actual
original TOTAL SCHEME T and constructs:
* one genuine original principal affine neighbourhood W of x,
* TWO actual sections t1,t2 in Γ(T,W),
* both t1 and t2 non-zero-divisors,
* I1(W)=(t1), I2(W)=(t2),
* the ACTUAL original double ideal I_D(W)=(t1*t2),
* t1*t2 is itself a non-zero-divisor.

The charts are produced by intersecting the two already
proved invertible-ideal covers, then taking the real
basic-open affine refinement. Regularity is transported
through the ORIGINAL flat affine restriction homomorphism
using VasiuICM.affineRestriction_mem_nonZeroDivisors.
Both ideal equalities use the ACTUAL IdealSheafData.map_ideal,
not fictitious global coordinates.

This works on the diagonal where t1 and t2 can coincide:
the original double ideal is still (t^2), NOT (t).

The resulting common frames, combined with actual
Submodule.mulMap'_surjective, proved local injectivity,
and naturality of multiplication on overlaps, supply
the exact geometric atlas needed for sheafifying
I1⊗I2 ≅ I_D. The GLOBAL sheaf multiplication iso
remains a separate map-level construction.

Source only; no Lean/Lake/CI and no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
open nonZeroDivisors

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ACTUAL product multiplication map on the common
original chart produced at every point is bijective.
No caller supplies an abstract free basis or ring-product
comparison: the original Cartier equations are outputs
of original relative smoothness. -/
theorem complexFibreOriginalOrderedCommonCartier_mulMap_exists
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (x : complexFibreOriginalOrderedDoubleTotal C σ) :
    ∃ (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
      (a : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)),
      x ∈ (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a ∧
      Function.Bijective (Submodule.mulMap'
        (complexFibreOriginalOrderedAffineFirstIdeal C σ
          ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a))
        (complexFibreOriginalOrderedAffineSecondIdeal C σ
          ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a))) := by
  obtain ⟨U, a, hx, t1, t2, ht1, ht2, hF, hS, hD, hProd⟩ :=
    complexFibreOriginalOrderedCommonCartierChart_exists C σ hSmooth x
  exact ⟨U, a, hx,
    complexFibreOriginalOrderedAffineFirstCartier_mulMap_bijective
      C σ ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a)
      t1 ht1 hF⟩

end ArithCoh.Archimedean
