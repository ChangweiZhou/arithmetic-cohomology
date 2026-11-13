import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedQuotientInjective
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientSurjective
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedQuotientNormCover

/-!
# The original nested invariant quotient transition has an EXACT OPEN IMAGE

For the genuine original curve affine opens U⊆V, t_UV:Q_U→Q_V
is the real Spec morphism of the fixed-ring restriction
S_V=Γ(U_V×U_V)^τ_V → S_U=Γ(U_U×U_U)^τ_U.

Previous original source producers establish:
- q_U, q_V are surjective on ALL prime-spectrum scheme points;
- r_UV:B_U→B_V is a literal open immersion;
- O=image(r_UV) is a true swap-stable Zariski open;
- every point of O has a norm-basic neighborhood
  D_BV(NτV(v)) contained in O, with the actual section witness v;
- t_UV^-1 of corresponding D_QV(NτV(v)) cover Q_U;
- the original q/r/t square commutes strictly on schemes.

There is a particularly short DIRECT way to show that the
corresponding quotient basic opens also exhaust the IMAGE
of t_UV in Q_V, not just its source preimage.

For each v with D_BV(NτV(v))⊆O and y∈D_QV(NτV(v)),
use q_V surjectivity to lift y to x∈B_V. The actual
q_V^-1 basic-open identity forces x∈D_BV(NτV(v))⊆O.
Lift x through r_UV to z∈B_U. Then the ORIGINAL
commutative q/r/t square gives t_UV(q_U z)=q_V x=y.
Thus the entire TARGET principal open lies in image(t_UV).

Conversely the existing source quotient-cover construction
puts t_UV(y) in some such target basic open for every y∈Q_U.

We therefore construct a literal original target scheme
OPEN, as the iSup of those genuine norm-basic opens, and
prove its underlying point carrier is EXACTLY range(t_UV).
This is a global geometric result and does not rely on
the invalid implication "source-locally isomorphic ⇒ open immersion".

The remaining final step is proving this already continuous,
injective map with exact open range is a homeomorphism onto
that open AND its original local ring maps are isomorphisms
from the existing full-target-open scheme isomorphisms.
That yields IsOpenImmersion of t_UV; a separate proof is
required for effective quotient chart gluing.

No Lean/Lake/CI; new source candidate U.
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

/-- A fixed norm-principal open of the ORIGINAL quotient Q_V
whose source lies inside the actual original chart image O
is ENTIRELY in the image of the SAME nested quotient
transition t_UV, by literal q_V surjectivity and q/r/t. -/
theorem complexFibreOriginalSymmetricQuotientNormBasic_subset_transition_range
    (v : complexFibreOriginalSymmetricOrderedChartRing C σ V)
    (hvContain :
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v ≤
        complexFibreOriginalSymmetricNestedChartImageOpen C σ hUV) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v :
      Set (originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V))) ⊆
      Set.range (complexFibreOriginalSymmetricQuotientTransition C σ hUV) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let qV := complexFibreOriginalSymmetricPairQuotientChart C σ V
  let W := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v
  let O := complexFibreOriginalSymmetricNestedChartImageOpen C σ hUV
  letI : IsOpenImmersion r :=
    complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hUV
  intro y hy
  obtain ⟨x, hx⟩ :=
    (complexFibreOriginalSymmetricPairQuotientChart_surjective C σ V) y
  have hxW : x ∈ complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v := by
    have ht : x ∈ qV ⁻¹ᵁ W := by
      change qV x ∈ W
      rw [hx]
      exact hy
    rw [complexFibreOriginalSymmetricQuotientNormBasicOpen_preimage] at ht
    exact ht
  have hxO : x ∈ O := hvContain hxW
  obtain ⟨z, hz⟩ := (Scheme.Hom.mem_opensRange).mp hxO
  refine ⟨qU z, ?_⟩
  have h := congrArg
    (fun f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V) => f z)
    (complexFibreOriginalSymmetricQuotientTransition_square C σ hUV)
  have hpoint : qV (r z) = t (qU z) := by
    simpa only [Scheme.Hom.comp_apply] using h
  rw [← hz] at hx
  exact hpoint.symm.trans hx

/-- The true original ZARISKI OPEN of the quotient Q_V
formed as the union of those norm-basic opens whose original
ordered preimages lie in the genuine nested source image.

This is a concrete open in an actual Spec of invariant
regular functions, not a proposed global Sym² chart. -/
def complexFibreOriginalSymmetricNestedQuotientImageOpen :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (originalInvolutiveAffineQuotient
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)).Opens := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let O := complexFibreOriginalSymmetricNestedChartImageOpen C σ hUV
  exact ⨆ (v : complexFibreOriginalSymmetricOrderedChartRing C σ V)
      (_hv : complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v ≤ O),
        complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v

/-- The original quotient transition has EXACTLY the
ZARISKI OPEN above as its underlying image:
    range(t_UV) = ⋃ D_QV(NτV(v)),
over original v whose source D_BV(NτV(v)) lies inside image(r_UV).

Both inclusions use true original scheme-point lifts,
not only the closed ℂ-points of the complex curve. -/
theorem complexFibreOriginalSymmetricQuotientTransition_range_eq_open :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    Set.range (complexFibreOriginalSymmetricQuotientTransition C σ hUV) =
      (complexFibreOriginalSymmetricNestedQuotientImageOpen C σ hUV :
        Set (originalInvolutiveAffineQuotient
          (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V))) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    obtain ⟨v, hv, hmem⟩ :=
      complexFibreOriginalSymmetricNestedQuotientNorm_exists C σ hUV z
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨v, TopologicalSpace.Opens.mem_iSup.mpr ⟨hv, hmem⟩⟩
  · intro y hy
    obtain ⟨v, hv, hmem⟩ :=
      (TopologicalSpace.Opens.mem_iSup.mp hy).elim fun v h =>
        (TopologicalSpace.Opens.mem_iSup.mp h).elim fun hv hmem =>
          ⟨v, hv, hmem⟩
    exact complexFibreOriginalSymmetricQuotientNormBasic_subset_transition_range
      C σ hUV v hv hmem

end ArithCoh.Archimedean
