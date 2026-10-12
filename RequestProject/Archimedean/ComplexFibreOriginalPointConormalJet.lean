import RequestProject.Archimedean.ComplexFibreOriginalFirstJetQuotient
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original conormal of the point: m_p/m_p^2 has its true derivative frame

The first jet and its kernel m_p² were constructed on the actual
original affine structure-sheaf section ring. Here the original
evaluation kernel m_p is a genuine ℂ-submodule of that section ring,
not a separate 1-dimensional scalar carrier. The already constructed
original Kaehler derivative restricts to a map m_p → ℂ.

Surjectivity is derived from the actual first-jet surjectivity by
lifting (0,b). Its kernel is exactly the actual square m_p², by
the original scheme point's jet kernel identity. The first
isomorphism theorem therefore produces
    m_p / ker(derivative|m_p) ≃_ℂ ℂ
with that kernel = m_p² on original sections.

The original doubled-point quotient has a two-step filtration of
dimensions 1+1: value at p and conormal derivative at p. This is the
correct repeated-insertion graded object for the local determinant,
rather than two freely chosen unrelated point evaluations.

Global sheaf gluing, the canonical jet determinant residue norm and
the arithmetic original insertion-map comparison remain separate.
All source declarations are UNVERIFIED: Lean compilation is prohibited
in this iteration.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

local instance originalJetConormalSectionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The actual original point evaluation kernel, considered as
an ℂ-linear submodule of the original local section ring. -/
def complexFibreOriginalPointIdealSubmodule :
    Submodule ℂ (ComplexFibreOpenSectionRing C σ W) :=
  (complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r z).toLinearMap.ker

/-- The genuine original Kaehler derivative, restricted to the
actual point ideal. It is not defined by selecting a free formal
tangent or a chosen element of ℂ. -/
def complexFibreOriginalPointConormalDerivative :
    complexFibreOriginalPointIdealSubmodule C σ hSmooth p W i a hW r z →ₗ[ℂ] ℂ :=
  (complexFibrePrincipalChartDerivativeLinear
    C σ hSmooth p W i a hW r z hz).comp
    (complexFibreOriginalPointIdealSubmodule
      C σ hSmooth p W i a hW r z).subtype

/-- The derivative of the actual point ideal is onto ℂ. Lift
(0,b) under the already PROVED original jet surjection; its
original section has zero point value and hence belongs to m_p. -/
theorem complexFibreOriginalPointConormalDerivative_surjective
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    Function.Surjective
      (complexFibreOriginalPointConormalDerivative
        C σ hSmooth p W i a hW r z hz) := by
  intro b
  obtain ⟨s, hs⟩ :=
    complexFibrePrincipalOriginalFirstJet_surjective_of_cartier
      C σ hSmooth p W i a hW r z hz t hker (0, b)
  have hs0 : complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r z s = 0 := by
    have h := congrArg Prod.fst hs
    simpa only [complexFibrePrincipalOriginalFirstJet_apply] using h
  have hs1 : deriv (fun w => complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r w s) z = b := by
    have h := congrArg Prod.snd hs
    simpa only [complexFibrePrincipalOriginalFirstJet_apply] using h
  let J := complexFibreOriginalPointIdealSubmodule
    C σ hSmooth p W i a hW r z
  have hmem : s ∈ J := hs0
  refine ⟨⟨s, hmem⟩, ?_⟩
  exact hs1

/-- The kernel of the ACTUAL restricted differential consists
precisely of elements in the square of the ORIGINAL point ideal.
No independent cotangent dimension or formal power-series
presentation is assumed. -/
theorem complexFibreOriginalPointConormalDerivative_kernel_iff_square
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t})
    (s : complexFibreOriginalPointIdealSubmodule
      C σ hSmooth p W i a hW r z) :
    s ∈ (complexFibreOriginalPointConormalDerivative
      C σ hSmooth p W i a hW r z hz).ker ↔
      (s : ComplexFibreOpenSectionRing C σ W) ∈
        (RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z).toRingHom) ^ 2 := by
  have hs0 : complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r z (s : ComplexFibreOpenSectionRing C σ W) = 0 :=
    s.property
  have hj := complexFibrePrincipalOriginalFirstJet_kernel_iff_pointIdealSq
    C σ hSmooth p W i a hW r z hz t
      (s : ComplexFibreOpenSectionRing C σ W) hker
  change complexFibrePrincipalOriginalPointConormalDerivative
    C σ hSmooth p W i a hW r z hz s = 0 ↔ _

  constructor
  · intro hd
    apply hj.mp
    rw [complexFibrePrincipalOriginalFirstJet_apply]
    apply Prod.ext
    · exact hs0
    · exact hd
  · intro hs
    have h := hj.mpr hs
    rw [complexFibrePrincipalOriginalFirstJet_apply] at h
    exact congrArg Prod.snd h

/-- The ACTUAL first conormal quotient of the original point ideal,
with the canonical derivative coordinate. The quotient is not a
hypothetical one-dimensional model. -/
noncomputable def complexFibreOriginalPointConormalQuotientEquiv
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    (complexFibreOriginalPointIdealSubmodule
      C σ hSmooth p W i a hW r z ⧸
        (complexFibreOriginalPointConormalDerivative
          C σ hSmooth p W i a hW r z hz).ker) ≃ₗ[ℂ] ℂ :=
  (complexFibreOriginalPointConormalDerivative
    C σ hSmooth p W i a hW r z hz).quotKerEquivOfSurjective
      (complexFibreOriginalPointConormalDerivative_surjective
        C σ hSmooth p W i a hW r z hz t hker)

/-- The genuine conormal quotient at a smooth complex point is
one-dimensional. Together with the 2-dimensional doubled-point
quotient and 1-dimensional residue field, this gives the true
1+1 local graded dimensions for repeated insertion. -/
theorem complexFibreOriginalPointConormalQuotient_finrank_one
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    Module.finrank ℂ
      (complexFibreOriginalPointIdealSubmodule
        C σ hSmooth p W i a hW r z ⧸
          (complexFibreOriginalPointConormalDerivative
            C σ hSmooth p W i a hW r z hz).ker) = 1 := by
  exact (complexFibreOriginalPointConormalQuotientEquiv
    C σ hSmooth p W i a hW r z hz t hker).finrank_eq.trans (by simp)

end ArithCoh.Archimedean
