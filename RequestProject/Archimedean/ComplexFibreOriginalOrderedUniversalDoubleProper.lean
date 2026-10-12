import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleSections
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Properness and finite-support frontier of the ORIGINAL universal double divisor

The exact original ordered pair base B and relative closed
subscheme D2 were constructed as
  B = X_ℂ×_S X_ℂ,  T=X_ℂ×_S B,
  D2=(ker(s1)*ker(s2)).subscheme ↪ T.
The structure morphism T→B is a base change of the ORIGINAL
proper complex curve; the immersion D2→T is the actual
closed subscheme immersion.

This file derives properness of D2→B from the REAL morphisms,
rather than assuming a finite-flat conclusion.

In the pinned Mathlib, a proper finite-type morphism with finite
topological fibres is finite (Zariski main theorem). We explicitly
record the ONLY additional geometric prerequisite as the concrete
finite-fibre assertion about the original D2→B morphism,
without assuming a rank-two module or finite-flatness.

The genuine fibre finiteness theorem is the following source
frontier: the source's geometric support is a union of the TWO
actual closed tautological sections. The next module will deduce
finite fibres directly from that support identity. This file
does not conceal it in an arbitrary IsFinite or Flat premise.

No Lean compilation or new branch. Source-only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- ACTUAL original ordered relative total curve T→B is proper:
it is literally the base change of the original proper curve
X_ℂ→Spec ℂ, not an assumed properness field. -/
theorem complexFibreOriginalOrderedDoubleProjection_isProper :
    IsProper (complexFibreOriginalOrderedDoubleProjection C σ) := by
  letI : IsProper (complexFibreMap C σ) :=
    complexFibreMap_isProper C σ
  change IsProper
    (pullback.snd (complexFibreMap C σ)
      (complexFibreOriginalOrderedPairToBase C σ))
  infer_instance

/-- The relative length-two closed subscheme is PROPER over the
original ordered pair parameter scheme B, without a finiteness
or fibre-length assumption. -/
theorem complexFibreOriginalOrderedDoubleToParameters_isProper :
    IsProper (complexFibreOriginalOrderedDoubleToParameters C σ) := by
  letI : IsProper (complexFibreOriginalOrderedDoubleProjection C σ) :=
    complexFibreOriginalOrderedDoubleProjection_isProper C σ
  letI : IsClosedImmersion (complexFibreOriginalOrderedDoubleImmersion C σ) :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  change IsProper
    (complexFibreOriginalOrderedDoubleImmersion C σ ≫
      complexFibreOriginalOrderedDoubleProjection C σ)
  infer_instance

/-- The exact remaining intermediate geometric input for
relative FINITENESS is a statement about actual finite
geometric fibres, not a supplied quotient algebra or IsFinite.
This producer packages the correct pinned Zariski-main application. -/
theorem complexFibreOriginalOrderedDoubleToParameters_isFinite_of_finiteFibres
    (hFib : ∀ b : complexFibreOriginalOrderedPairBase C σ,
      ((complexFibreOriginalOrderedDoubleToParameters C σ) ⁻¹' {b}).Finite) :
    IsFinite (complexFibreOriginalOrderedDoubleToParameters C σ) := by
  let f := complexFibreOriginalOrderedDoubleToParameters C σ
  letI : IsProper f :=
    complexFibreOriginalOrderedDoubleToParameters_isProper C σ
  letI : LocallyQuasiFinite f :=
    LocallyQuasiFinite.of_finite_preimage_singleton f hFib
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end ArithCoh.Archimedean
