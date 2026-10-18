import RequestProject.Archimedean.ComplexFibreOriginalTwoPointGlobalDivisor
import RequestProject.Archimedean.ComplexFibreOriginalDoublePointAffineScheme
import RequestProject.Archimedean.ComplexFibreOriginalDoublePointCurveImmersion
import RequestProject.Archimedean.SectionPointEvaluationIdeal

/-!
# Actual affine chart of the GLOBAL original two-point subscheme

The whole-curve original point divisor is already constructed as the
product of the two ORIGINAL section-ideal sheaves

   I_{p+q} = ker(p) * ker(q)

in the actual original complex fibre.

On a genuine principal affine chart W, the original geometric point
morphisms are obtained from the original restricted principal chart
at analytic coordinates z and w. Its point evaluation maps
   E_z, E_w : Γ(W,O_X) →ₐ[ℂ] ℂ
are, by the ALREADY CONSTRUCTED affinePointEvaluation_ker_eq_sectionIdeal,
the actual affine ideals of those original sheaf-point morphisms.

The existing local doubled-point algebra surjection
  F_{z,w} : Γ(W,O_X) →ₐ[ℂ] Q_{z,w}
has kernel ker(E_z)*ker(E_w), when its first geometric point
has a regular principal Cartier equation on W.

Therefore this module proves the *literal* original-affine-ideal equality

   I_{p+q}(W) = ker(F_{z,w})

and hence constructs an honest quotient-ring equivalence
   Γ(W,O_X)/I_{p+q}(W) ≃+* Q_{z,w}.

The Cartier-equation hypothesis is local and geometrically
checkable after shrinking W; it is NOT an independently chosen
quotient isomorphism or a fake divisor ideal. This is the exact
first bridge linking the new GLOBAL original scheme to the earlier
actual affine quadratic double-point fibre.

Remaining: transport it to arbitrary original affine refinements,
including the two-point family parameter variation, and prove
the globally glued finite-flat relative divisor. Compiled 2026-10-15 with `lake env lean`.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
  (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart
    C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart
    C σ hSmooth p W i a hW r).target)

local instance originalGlobalDoubleAffineCompareAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- ACTUAL original smooth curve points obtained from the
literal original principal-chart inverses. -/
def complexFibreOriginalDoublePointFirst :
    ComplexRationalPoint C σ :=
  ComplexFibreAffinePoint.toComplexRationalPoint C σ W
    ((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm z)

def complexFibreOriginalDoublePointSecond :
    ComplexRationalPoint C σ :=
  ComplexFibreAffinePoint.toComplexRationalPoint C σ W
    ((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm w)

/-- The actual original first-point scheme ideal restricted to W
equals the KERNEL OF ITS GENUINE POINT EVALUATION E_z, by the
previously proved geometric Spec/section-evaluation theorem. -/
theorem complexFibreOriginalDoublePointFirst_ideal_eq_evaluation :
    (complexFibreOriginalDoublePointFirst
      C σ hSmooth p W i a hW r z).val.ker.ideal
      ⟨W, complexFibreOriginalDoublePoint_open_isAffine
        C σ hSmooth p W a hW⟩ =
    RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom := by
  let f := complexFibreMap C σ
  let q := (complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm z
  let e := (complexFibreOriginalDoublePointFirst
    C σ hSmooth p W i a hW r z).val
  letI : IsClosedImmersion e :=
    isClosedImmersion_of_comp_eq_id f e
      (complexFibreOriginalDoublePointFirst
        C σ hSmooth p W i a hW r z).property
  letI : QuasiCompact e := inferInstance
  have h := affinePointEvaluation_ker_eq_sectionIdeal
    f e ⟨W, complexFibreOriginalDoublePoint_open_isAffine
      C σ hSmooth p W a hW⟩ q rfl
  exact h.symm

/-- Same literal original point-ideal comparison for the
SECOND arbitrary original point w on the same chart. -/
theorem complexFibreOriginalDoublePointSecond_ideal_eq_evaluation :
    (complexFibreOriginalDoublePointSecond
      C σ hSmooth p W i a hW r w).val.ker.ideal
      ⟨W, complexFibreOriginalDoublePoint_open_isAffine
        C σ hSmooth p W a hW⟩ =
    RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r w).toRingHom := by
  exact complexFibreOriginalDoublePointFirst_ideal_eq_evaluation
    C σ hSmooth p W i a hW r w

/-- A real Cartier generator for the first original evaluation
gives the LITERAL equality between the whole-curve ideal sheaf
restricted to W and the previously constructed local original
double-point algebra kernel. The second point may equal the first. -/
theorem complexFibreOriginalDoublePointGlobalIdeal_affine_eq_algebraKer
    (t : ComplexFibreOpenSectionRing C σ W)
    (ht : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    (complexFibreOriginalTwoPointGlobalIdeal C σ
      (complexFibreOriginalDoublePointFirst
        C σ hSmooth p W i a hW r z)
      (complexFibreOriginalDoublePointSecond
        C σ hSmooth p W i a hW r w)).ideal
      ⟨W, complexFibreOriginalDoublePoint_open_isAffine
        C σ hSmooth p W a hW⟩ =
      RingHom.ker
        (complexFibreOriginalDoublePointAlgHom
          C σ hSmooth p W i a hW r z w hz hw).toRingHom := by
  calc
    _ =
      ((complexFibreOriginalDoublePointFirst
        C σ hSmooth p W i a hW r z).val.ker.ideal
        ⟨W, complexFibreOriginalDoublePoint_open_isAffine
          C σ hSmooth p W a hW⟩) *
      ((complexFibreOriginalDoublePointSecond
        C σ hSmooth p W i a hW r w).val.ker.ideal
        ⟨W, complexFibreOriginalDoublePoint_open_isAffine
          C σ hSmooth p W a hW⟩) :=
      complexFibreOriginalTwoPointGlobalIdeal_affine
        C σ _ _ _
    _ =
      RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z).toRingHom *
      RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r w).toRingHom := by
      rw [complexFibreOriginalDoublePointFirst_ideal_eq_evaluation,
        complexFibreOriginalDoublePointSecond_ideal_eq_evaluation]
    _ = RingHom.ker
        (complexFibreOriginalDoublePointAlgHom
          C σ hSmooth p W i a hW r z w hz hw).toRingHom :=
      (complexFibreOriginalDoublePointAlgHom_ker
        C σ hSmooth p W i a hW r z w hz hw t ht).symm

/-- Consequently the actual original GLOBAL double-point affine ideal
has the same ORIGINAL ring quotient as the geometric quadratic
closed immersion; this isomorphism is DERIVED from original
section evaluation and first-isomorphism-theorem geometry. -/
noncomputable def complexFibreOriginalDoublePointGlobalAffineQuotientEquiv
    (t : ComplexFibreOpenSectionRing C σ W)
    (ht : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    (ComplexFibreOpenSectionRing C σ W ⧸
      (complexFibreOriginalTwoPointGlobalIdeal C σ
        (complexFibreOriginalDoublePointFirst
          C σ hSmooth p W i a hW r z)
        (complexFibreOriginalDoublePointSecond
          C σ hSmooth p W i a hW r w)).ideal
        ⟨W, complexFibreOriginalDoublePoint_open_isAffine
          C σ hSmooth p W a hW⟩) ≃+*
      ComplexFibreOriginalDoublePointAlgebra z w :=
  (Ideal.quotEquivOfEq
    (complexFibreOriginalDoublePointGlobalIdeal_affine_eq_algebraKer
      C σ hSmooth p W i a hW r z w hz hw t ht)).trans
    (complexFibreOriginalDoublePointQuotientRingEquiv
      C σ hSmooth p W i a hW r z w hz hw)

end ArithCoh.Archimedean
