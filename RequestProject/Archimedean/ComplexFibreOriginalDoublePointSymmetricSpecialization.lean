import RequestProject.Archimedean.ComplexFibreOriginalDoublePointAffineScheme
import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoNormalForm
import RequestProject.Mumford.SymmetricSquareChart
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Original geometric double-point fibre versus the symmetric-square polynomial

The ACTUAL original complex-curve section-ring evaluation constructed
in ComplexFibreOriginalDoublePointAffineScheme maps to the genuine
length-two quotient quadratic algebra

  Q(z,w) = QuadraticAlgebra ℂ 0 (w-z),
  ε² = (w-z)ε.

Mumford.SymmetricSquareChart independently constructs the
universal symmetric-square quadratic algebra with equation
  θ² = (z+w)θ - zw.
This source uses Mathlib's already constructed changeGeneratorEquiv
to identify these two genuine quadratic algebras by the exact
coordinate shift ε=θ-z.

The same comparison sends the original curve's ACTUAL centered
regular section τ_z to θ-z. It is not an abstract replacement for
the source scheme's section/evaluation map.

This is the precise FIBREWISE bridge to the existing universal
Mumford symmetric-square fixture. It does NOT pretend that the
formal quadratic fixture is already the global Sym² of the
ORIGINAL complex curve or that arbitrary chart restrictions glue.

Source-only, no Lean compilation / new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- The conventional symmetric quadratic algebra at the original
pair of complex coordinates, with characteristic polynomial
T²-(z+w)T+zw. -/
abbrev complexFibreOriginalSymmetricPointAlgebra (z w : ℂ) :=
  QuadraticAlgebra ℂ (-(z*w)) (z+w)

/-- Exactly the existing Mathlib change of quadratic generator:
the normalized first-jet coordinate ε is θ-z in the symmetric
presentation. No unproved inverse of an ad-hoc ring map appears. -/
def complexFibreOriginalDoublePointSymmetricEquiv (z w : ℂ) :
    QuadraticAlgebra ℂ (0 : ℂ) (w-z) ≃ₐ[ℂ]
      complexFibreOriginalSymmetricPointAlgebra z w :=
  QuadraticAlgebra.changeGeneratorEquiv
    (-(z*w)) (z+w) (1 : ℂˣ) (-z)
    (by simp; ring)
    (by simp; ring)

/-- The original collision generator is the symmetric-square root
minus the first actual original point coordinate. -/
theorem complexFibreOriginalDoublePointSymmetricEquiv_omega (z w : ℂ) :
    complexFibreOriginalDoublePointSymmetricEquiv z w
      (QuadraticAlgebra.omega :
        QuadraticAlgebra ℂ (0 : ℂ) (w-z)) =
      (QuadraticAlgebra.omega :
        complexFibreOriginalSymmetricPointAlgebra z w) -
      algebraMap ℂ (complexFibreOriginalSymmetricPointAlgebra z w) z := by
  change QuadraticAlgebra.changeGenerator
    (-(z*w)) (z+w) (1 : ℂ) (-z) _ _
      (QuadraticAlgebra.omega : QuadraticAlgebra ℂ (0 : ℂ) (w-z)) = _
  rw [QuadraticAlgebra.changeGenerator_omega]
  simp [sub_eq_add_neg]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

local instance originalSymmetricPointSectionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The genuine ORIGINAL affine section ring maps to the
conventionally normalized two-point symmetric polynomial quotient.
Both components are actual constructed algebra homomorphisms. -/
def complexFibreOriginalDoublePointSymmetricAlgHom :
    ComplexFibreOpenSectionRing C σ W →ₐ[ℂ]
      complexFibreOriginalSymmetricPointAlgebra z w :=
  (complexFibreOriginalDoublePointSymmetricEquiv z w).toAlgHom.comp
    (complexFibreOriginalDoublePointAlgHom
      C σ hSmooth p W i a hW r z w hz hw)


/-- The original complex curve's ACTUAL affine regular section
centered at its first point maps to θ-z in the existing symmetric
quadratic convention. This proves the comparison against the
genuine original section map, not only against two polynomial
coordinate presentations. -/
theorem complexFibreOriginalDoublePointSymmetric_centered :
    complexFibreOriginalDoublePointSymmetricAlgHom
      C σ hSmooth p W i a hW r z w hz hw
      (complexFibreOriginalLengthTwoCenteredCoordinate
        C σ hSmooth p W i a hW r z) =
      (QuadraticAlgebra.omega :
        complexFibreOriginalSymmetricPointAlgebra z w) -
      algebraMap ℂ (complexFibreOriginalSymmetricPointAlgebra z w) z := by
  let f := complexFibreOriginalDoublePointAlgHom
    C σ hSmooth p W i a hW r z w hz hw
  let e := complexFibreOriginalDoublePointSymmetricEquiv z w
  have hcenter :=
    complexFibreOriginalLengthTwoCenteredCoordinate_jet
      C σ hSmooth p W i a hW r z w hz hw
  have hvalue :
      f (complexFibreOriginalLengthTwoCenteredCoordinate
        C σ hSmooth p W i a hW r z) =
        (QuadraticAlgebra.omega :
          QuadraticAlgebra ℂ (0 : ℂ) (w-z)) := by
    apply QuadraticAlgebra.ext
    · exact congrArg Prod.fst hcenter
    · exact congrArg Prod.snd hcenter
  change e (f (complexFibreOriginalLengthTwoCenteredCoordinate
    C σ hSmooth p W i a hW r z)) = _
  rw [hvalue, complexFibreOriginalDoublePointSymmetricEquiv_omega]

end ArithCoh.Archimedean
