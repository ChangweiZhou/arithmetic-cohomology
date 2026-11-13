import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedChartOpen
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientBasicPullback

/-!
# Original orbit norms commute with genuine nested chart restriction

The original B_U=U×_C U charts, genuine scheme involutions,
and the quotient schemes Q_U=Spec Γ(B_U)^τ are now constructed.
For original affine curve opens U⊆V, the actual original
restriction r_UV:B_U→B_V and target transition t_UV:Q_U→Q_V
are known to commute with q_U,q_V (iteration 35), and r_UV
is itself a true open immersion with exact original image
(iteration 36).

To compare quotient opens locally, one MUST prove that
the actual orbit norm of a regular function v on B_V
restricts to the orbit norm of the SAME actual restricted
function on B_U, not merely assume that two denominators
cut out the same reduced topological subset.

We prove equality in the ORIGINAL fixed SUBALGEBRAS:
   ρ_UV(NτV(v)) = NτU(r_UV^*v)
using the true original Γ pullback and its scheme-swap
equivariance. Then both true principal-open preimage
equations follow:
   r_UV^{-1} D_BV(NτV(v)) = D_BU(NτU(r^*v)),
   t_UV^{-1} D_QV(NτV(v)) = D_QU(NτU(r^*v)).
These are EXACT Zariski opens of the original schemes,
including nonclosed points and nilpotent rings. They are
the first missing actual denominator-level inputs for
proving the quotient transition t_UV is an open immersion.

Neither t_UV openness nor global quotient gluing is
claimed. No Lean/Lake/CI: source candidates U only.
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
  (v : complexFibreOriginalSymmetricOrderedChartRing C σ V)

/-- Restrict the ACTUAL original regular function v along
the genuine original pair-chart open immersion B_U→B_V.
This is the same map used to define invariant restrictions. -/
noncomputable def complexFibreOriginalSymmetricRestrictedSection :
    complexFibreOriginalSymmetricOrderedChartRing C σ U := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact complexFibreOriginalSymmetricOrderedChartRestrictAlgHom C σ hUV v

/-- Strongest algebraic statement: the ACTUAL original norm
n(v)=v τ(v) is functorial under the actual Γ(B_V)→Γ(B_U)
restriction as an equality of INVOLUTION-FIXED SUBALGEBRA
elements, not merely in the ambient ring or pointwise. -/
theorem complexFibreOriginalSymmetricRestrictedOrbitNorm :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV)
      (complexFibreOriginalSymmetricChartOrbitNorm C σ V v) =
    complexFibreOriginalSymmetricChartOrbitNorm C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  apply Subtype.ext
  change
    complexFibreOriginalSymmetricOrderedChartRestrictAlgHom C σ hUV
      (v * complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V v) =
    (complexFibreOriginalSymmetricOrderedChartRestrictAlgHom C σ hUV v) *
      complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
        (complexFibreOriginalSymmetricOrderedChartRestrictAlgHom C σ hUV v)
  rw [map_mul, complexFibreOriginalSymmetricOrderedChartRestrictAlgHom_swap]

/-- ORIGINAL source principal-open naturality: the same
scheme restriction r_UV pulls the true original
B_V norm-open back to the original B_U norm-open
of the actual restricted regular section. -/
theorem complexFibreOriginalSymmetricRestrictedNormOpen_preimage :
    (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV) ⁻¹ᵁ
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v =
    complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  let f := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  rw [complexFibreOriginalSymmetricChartOrbitNormOpen]
  rw [Scheme.preimage_basicOpen_top]
  change B.basicOpen
      (f.appTop.hom
        (complexFibreOriginalSymmetricChartOrbitNorm C σ V v :
          complexFibreOriginalSymmetricOrderedChartRing C σ V)) =
    B.basicOpen
      (complexFibreOriginalSymmetricChartOrbitNorm C σ U
        (complexFibreOriginalSymmetricRestrictedSection C σ hUV v) :
          complexFibreOriginalSymmetricOrderedChartRing C σ U)
  congr 1
  exact congrArg Subtype.val
    (complexFibreOriginalSymmetricRestrictedOrbitNorm C σ hUV v)

/-- ORIGINAL QUOTIENT TARGET principal-open naturality:
the genuine t_UV:Spec S_U→Spec S_V pulls the actual
norm-principal open on Spec S_V back to the same original
norm-principal open on Spec S_U. -/
theorem complexFibreOriginalSymmetricQuotientRestrictedNormBasic_preimage :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (complexFibreOriginalSymmetricQuotientTransition C σ hUV) ⁻¹ᵁ
      (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v) =
      complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U
        (complexFibreOriginalSymmetricRestrictedSection C σ hUV v) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  change Spec.map (CommRingCat.ofHom
      (complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV).toRingHom) ⁻¹ᵁ
    PrimeSpectrum.basicOpen
      (complexFibreOriginalSymmetricChartOrbitNorm C σ V v) =
    PrimeSpectrum.basicOpen
      (complexFibreOriginalSymmetricChartOrbitNorm C σ U
        (complexFibreOriginalSymmetricRestrictedSection C σ hUV v))
  rw [SpecMap_preimage_basicOpen]
  congr 1
  exact complexFibreOriginalSymmetricRestrictedOrbitNorm C σ hUV v

end ArithCoh.Archimedean
