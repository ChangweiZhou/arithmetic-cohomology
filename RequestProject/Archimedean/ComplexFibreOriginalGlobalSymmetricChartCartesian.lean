import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricChartPreimage
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairChartIdentification
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict

/-!
# ACTUAL cartesian local chart squares for the SAME original global quotient q

The original ordered base is B=X_C×_(Spec ℂ)X_C.
For any actual affine original curve open U:
  j_U:B_U=U×_ℂU → B
is an open immersion, and
  i_U:Q_U=Spec Γ(B_U)^τ → 𝒬_glued
is a true quotient-colimit chart open immersion.
The genuine original local fixed-ring quotient is
  q_U:B_U→Q_U, while the SAME global q:B→𝒬_glued
was constructed from their actual scheme natural transformation.

Iteration 61 already proves the literal scheme square COMMUTES:
  j_U≫q = q_U≫i_U.
Iteration 70 proves the essential original saturated OPEN equality:
  q⁻¹(i_U.opensRange) = W_U = j_U.opensRange.
Equality of image opens alone would not supply the Cartier/sheaf
base change; this module now uses the exact two equalities and the
PINNED IsOpenImmersion.isPullback to produce the ACTUAL CARTESIAN
square of schemes

       B_U  --q_U--> Q_U
        |             |
       j_U           i_U
        |             |
        v             v
        B -----q----> 𝒬_glued.

This is genuine scheme-level base change, retaining the original
nilpotent sheaf structure, not just equality of underlying points.

The next distinct gap is proving the GLOBAL q finite using its
cartesian restriction to the actual affine quotient-chart OPEN COVER
and existing finite local q_U. Proving this still does not establish
the global categorical quotient for arbitrary nonaffine targets,
the original ramified diagonal, or universal Cartier D descent.

No Lean/Lake/CI, kernel or axiom audit; new source U only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- The true original source chart open W_U is LITERALLY
the range of the actual original open immersion
j_U:B_U→B, as an equality of SCHEME ZARISKI opens. -/
theorem complexFibreOriginalSymmetricPairChart_opensRange :
    let jU := complexFibreOriginalSymmetricOrderedChartToPair C σ U
    letI : IsOpenImmersion jU :=
      complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
    jU.opensRange = complexFibreOriginalSymmetricPairOpen C σ U := by
  let jU := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  letI : IsOpenImmersion jU :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  apply TopologicalSpace.Opens.ext
  intro b
  change b ∈ Set.range jU ↔
    b ∈ complexFibreOriginalSymmetricPairOpen C σ U
  exact Set.ext_iff.mp
    (complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen C σ U) b

/-- The SAME original global q:B→𝒬_glued pulls back
the actual quotient chart i_U's range to the EXACT
range of its true source open immersion j_U. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_chart_preimage_opensRange :
    let q := complexFibreOriginalGlobalSymmetricQuotient C σ
    let iU := complexFibreOriginalSymmetricGluedChart C σ U
    let jU := complexFibreOriginalSymmetricOrderedChartToPair C σ U
    letI : IsOpenImmersion iU :=
      complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
    letI : IsOpenImmersion jU :=
      complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
    q ⁻¹ᵁ iU.opensRange = jU.opensRange := by
  letI : IsOpenImmersion
      (complexFibreOriginalSymmetricGluedChart C σ U) :=
    complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
  letI : IsOpenImmersion
      (complexFibreOriginalSymmetricOrderedChartToPair C σ U) :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  rw [complexFibreOriginalGlobalSymmetricQuotient_chart_preimage C σ U]
  exact (complexFibreOriginalSymmetricPairChart_opensRange C σ U).symm

/-- ACTUAL SCHEME-THEORETIC CARTESIAN square on the
original complex curve's pair product atlas.
This is strictly stronger than pointwise saturation.

Both open immersions are the existing original ones,
and the finite q_U is the SAME fixed-invariant chart map;
no alternative quotient representation is chosen. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_chart_isPullback :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    IsPullback
      (complexFibreOriginalSymmetricPairQuotientChart C σ U)
      (complexFibreOriginalSymmetricOrderedChartToPair C σ U)
      (complexFibreOriginalSymmetricGluedChart C σ U)
      (complexFibreOriginalGlobalSymmetricQuotient C σ) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let jU := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let iU := complexFibreOriginalSymmetricGluedChart C σ U
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  letI : IsOpenImmersion jU :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  letI : IsOpenImmersion iU :=
    complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
  apply IsOpenImmersion.isPullback
  · exact complexFibreOriginalGlobalSymmetricQuotient_chart C σ U
  · exact complexFibreOriginalGlobalSymmetricQuotient_chart_preimage_opensRange C σ U

end ArithCoh.Archimedean
