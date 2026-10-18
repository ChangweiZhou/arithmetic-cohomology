import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNormCoverWitness
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedNormSquares
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientTransition

/-!
# Original quotient source Q_U is COVERED by genuine norm-principal local-iso domains

The earlier original-curve modules produce:
- the actual original ordered-product open immersion r_UV:B_U→B_V;
- the actual involution-fixed quotient charts q_U:B_U→Q_U,
  q_V:B_V→Q_V and their literal commuting square with t_UV;
- q_U SURJECTIVE on all scheme points by the genuine
  original integral fixed-ring inclusion (iteration 46);
- the ACTUAL r_UV image O⊆B_V stable under τ_V;
- for every p∈O, an actual original regular function v∈Γ(B_V)
  with p∈D_BV(NτV(v))⊆O (iteration 47);
- the TRUE quotient norm-basic pullback equations
  q_V⁻¹(D_QV(NτV(v))) = D_BV(NτV(v)).

Here we combine exactly those producers and prove the actual
Zariski-open equality on the original local quotient Q_U:

  ⋁ { t_UV⁻¹(D_QV(NτV(v))) :
        v∈Γ(B_V), D_BV(NτV(v))⊆image(r_UV) } = ⊤.

Proof: given any actual scheme point y∈Q_U, choose an
original x∈B_U with q_U(x)=y; r_UV(x) belongs to the
true swap-stable source image O. Produce the original norm
witness v around r_UV(x). The original quotient open-preimage
theorem puts q_V(r_UV(x)) in D_QV(NτV(v)), while the true
q/r/t scheme square identifies that point with t_UV(y).

Thus the domains where iteration 45 supplies a true
conditional local target quotient isomorphism cover ALL
Q_U. This does not YET prove IsOpenImmersion(t_UV):
one still needs the pinned source-local open-immersion
criterion and the exact local-iso ↔ restricted morphism
identification. The global Sym² gluing remains downstream.

No Lean/Lake/CI; this is a U source candidate.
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

/-- The literal open source image O⊆B_V of the original
nested affine chart B_U→B_V. This is defined using the
actual source open immersion, not selected points. -/
def complexFibreOriginalSymmetricNestedChartImageOpen :
    (complexFibreOriginalSymmetricOrderedChart C σ V).Opens := by
  letI : IsOpenImmersion
      (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV) :=
    complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hUV
  exact (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).opensRange

/-- For EVERY underlying scheme point y of the actual original
quotient Q_U, some genuine original norm section v on B_V
has D_BV(NτV(v))⊆image(B_U) and puts t_UV(y)
inside the corresponding TRUE quotient norm-basic open. -/
theorem complexFibreOriginalSymmetricNestedQuotientNorm_exists
    (y :
      letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    ∃ v : complexFibreOriginalSymmetricOrderedChartRing C σ V,
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v ≤
        complexFibreOriginalSymmetricNestedChartImageOpen C σ hUV ∧
      (complexFibreOriginalSymmetricQuotientTransition C σ hUV y) ∈
        complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let qV := complexFibreOriginalSymmetricPairQuotientChart C σ V
  let O := complexFibreOriginalSymmetricNestedChartImageOpen C σ hUV
  have hsur : Function.Surjective qU :=
    complexFibreOriginalSymmetricPairQuotientChart_surjective C σ U
  obtain ⟨x, hx⟩ := hsur y
  have hStable :
      complexFibreOriginalSymmetricOrderedChartSwap C σ V ⁻¹ᵁ O = O :=
    complexFibreOriginalSymmetricNestedChartRange_swap_fixed C σ hUV
  haveI : IsOpenImmersion r :=
    complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hUV
  have hrx : r x ∈ O :=
    (Scheme.Hom.mem_opensRange).mpr ⟨x, rfl⟩
  obtain ⟨v, hmem, hsub⟩ :=
    complexFibreOriginalSymmetricInvariantOpen_exists_normWitness
      C σ V O hStable (r x) hrx
  refine ⟨v, hsub, ?_⟩
  have hTarget : qV (r x) ∈
      complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v := by
    have hpre : r x ∈ qV ⁻¹ᵁ
        complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v := by
      rw [complexFibreOriginalSymmetricQuotientNormBasicOpen_preimage]
      exact hmem
    exact hpre
  have hPoint : qV (r x) = t (qU x) := by
    have h := congrArg
      (fun f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
        originalInvolutiveAffineQuotient
          (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V) => f x)
      (complexFibreOriginalSymmetricQuotientTransition_square C σ hUV)
    simpa only [Scheme.Hom.comp_apply] using h
  have hty : t (qU x) ∈
      complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v :=
    hPoint ▸ hTarget
  rw [hx] at hty
  exact hty

/-- EXACT ORIGINAL QUOTIENT OPEN COVER by the source-local
norm-principal loci which are the domains of iteration 45's
conditional t_n scheme ISOMORPHISMS.

The double iSup is indexed by TRUE original sections and
their ACTUAL source-image containment propositions. No
formal gluing atlas or conditional local point-evaluation
surjectivity is assumed. -/
theorem complexFibreOriginalSymmetricNestedQuotientNorm_preimage_cover :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (⨆ (v : complexFibreOriginalSymmetricOrderedChartRing C σ V)
      (_hv : complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v ≤
        complexFibreOriginalSymmetricNestedChartImageOpen C σ hUV),
      complexFibreOriginalSymmetricQuotientTransition C σ hUV ⁻¹ᵁ
        complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v) =
      ⊤ := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  apply top_unique
  intro y _
  obtain ⟨v, hv, hmem⟩ :=
    complexFibreOriginalSymmetricNestedQuotientNorm_exists C σ hUV y
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨v, TopologicalSpace.Opens.mem_iSup.mpr ⟨hv, hmem⟩⟩

end ArithCoh.Archimedean
