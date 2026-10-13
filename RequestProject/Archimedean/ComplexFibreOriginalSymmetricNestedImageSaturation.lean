import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientTripleRefinement
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedQuotientOpenImage
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientSurjective

/-!
# EXACT saturation of genuine nested original source opens under invariant quotient

Let U⊆V be genuine affine opens of the ORIGINAL complex curve.
The original ordered products B_U and B_V are actual schemes,
r_UV:B_U→B_V is their genuine open immersion, and the
invariant quotient charts Q_U,Q_V and their maps q_U,q_V,t_UV
are built from the actual original structure-sheaf regular functions.

The previous source proves the IMAGE of the original quotient
transition t_UV is the true Zariski-open union
  I_UV = ⋃ { D_QV(Nτ(v)) | D_BV(Nτ(v)) ⊆ image(r_UV) }.
It also proves the ACTUAL original cartesian pullback identity
  q_V^-1 D_QV(Nτ(v)) = D_BV(Nτ(v))
for each norm, and the exact q/r/t scheme square.

This module proves the missing *saturation* equality
  q_V^-1(I_UV) = image(r_UV)
as a literal equation of ZARISKI OPEN SUBSCHEMES of B_V.

The forward implication uses the true quotient norm-basic
open cover and each original norm-open containment. The
reverse implication uses only the actual original r_UV point
lift and commuting q/r/t scheme square (not an assumed
fibre-orbit comparison or generic closed-point density).

This is the critical input for arbitrary quotient-image
intersections inside a common Q_W, hence effective gluing.
We DO NOT claim that intersection or global Sym² is now
constructed by this module.

No Lean/Lake/CI/kernel run; uncompiled source candidate U.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {U V : (complexFibre C σ).affineOpens}
  (hUV : U.1 ≤ V.1)

/-- Pulling back the EXACT TRUE ORIGINAL quotient image open
of t_UV along the original q_V recovers precisely the
open source image of r_UV. No orbit-fibre classification
or assumption about geometric closed points is used. -/
theorem complexFibreOriginalSymmetricNestedImage_saturation :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (complexFibreOriginalSymmetricPairQuotientChart C σ V) ⁻¹ᵁ
      complexFibreOriginalSymmetricNestedQuotientImageOpen C σ hUV =
        complexFibreOriginalSymmetricNestedChartImageOpen C σ hUV := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let qV := complexFibreOriginalSymmetricPairQuotientChart C σ V
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let O := complexFibreOriginalSymmetricNestedChartImageOpen C σ hUV
  let I := complexFibreOriginalSymmetricNestedQuotientImageOpen C σ hUV
  letI : IsOpenImmersion r :=
    complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hUV
  apply TopologicalSpace.Opens.ext
  intro x
  constructor
  · intro hx
    have hxI : qV x ∈ I := hx
    obtain ⟨v, hv, hmem⟩ :=
      (TopologicalSpace.Opens.mem_iSup.mp hxI).elim fun v h =>
        (TopologicalSpace.Opens.mem_iSup.mp h).elim fun hv hmem =>
          ⟨v, hv, hmem⟩
    have hOriginal : x ∈
        complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v := by
      have hp : x ∈ qV ⁻¹ᵁ
        complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v := hmem
      rw [complexFibreOriginalSymmetricQuotientNormBasicOpen_preimage] at hp
      exact hp
    exact hv hOriginal
  · intro hx
    obtain ⟨z, hz⟩ := (Scheme.Hom.mem_opensRange).mp hx
    have hScheme := congrArg
      (fun f :
        complexFibreOriginalSymmetricOrderedChart C σ U ⟶
        originalInvolutiveAffineQuotient
          (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V) =>
        f z)
      (complexFibreOriginalSymmetricQuotientTransition_square C σ hUV)
    have hPoint : qV (r z) = t (qU z) := by
      simpa only [Scheme.Hom.comp_apply] using hScheme
    have hInRange : qV x ∈ Set.range t := by
      refine ⟨qU z, ?_⟩
      rw [← hz] at hPoint
      exact hPoint.symm
    rw [← complexFibreOriginalSymmetricQuotientTransition_range_eq_open
      C σ hUV] 
    exact hInRange

end ArithCoh.Archimedean
