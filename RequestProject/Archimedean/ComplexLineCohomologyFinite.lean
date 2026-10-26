import RequestProject.Archimedean.ComplexProjectiveAmbientComparison
import RequestProject.RelativeCanonical.LocalLineFramesCore
import RequestProject.ClosedImmersion.ProjectiveLinePushforwardCore
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.ProjectiveFiniteness.ProjectiveCohomologyCore
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Finiteness.Basic

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Algebraic cohomology of an arbitrary line on the actual complex fibre

SOURCE-ONLY: this consumer has not been compiled. The constructed canonical
projective embedding and the source-pinned narrow finite-presentation,
projective-finiteness, and derived-transport owners need their qualified common
context. No isomorphism, embedding, atlas, or cohomological finiteness seed is
an input to the theorem below.

The carrier is the original `ArithCoh.Curves.HR` in every degree. Its complex
action comes from the actual `complexFibreMap`, and is transported by the
genuine over-base linear closed-immersion comparison. The compactness used
below is algebraic Zariski compactness. No analytic finiteness or H0 descent
enters this proof, and no positive-degree vanishing is claimed.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Projective ArithCoh.ProjectiveFiniteness ArithCoh.ClosedImmersion

namespace ArithCoh.Archimedean

/-- Every genuine locally rank-one sheaf on the literal complex fibre has
finite original algebraic cohomology over its actual complex base, in every
degree. The line need not descend from the arithmetic curve. -/
theorem complexFibre_line_cohomology_finite
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) (q : ℕ) :
    Module.Finite ℂ (HR (baseHom (complexFibreMap C σ)) E q) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : CompactSpace (complexFibre C σ) :=
    QuasiCompact.compactSpace_of_compactSpace (complexFibreMap C σ)
  letI : (complexFibre C σ).IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (complexFibreMap C σ)]
    infer_instance
  obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas E
    (ArithCoh.SerreLambda.localFrames_of_locallyRankOne E hE)
  let i := complexFibreCanonicalProjectiveEmbedding C σ
  letI : IsClosedImmersion i :=
    complexFibreCanonicalProjectiveEmbedding_isClosedImmersion C σ
  let P := (Scheme.Modules.pushforward i).obj E
  letI : P.IsFinitePresentation :=
    projective_pushforward_isFinitePresentation i E A
  letI : Module.Finite ℂ (HR (baseHom (structureMap ℂ C.dimension)) P q) :=
    projective_fp_sheaf_cohomology_finite ℂ C.dimension P q
  exact Module.Finite.equiv
    (closedImmersion_sheafH_over_linearEquiv i E q
      (complexFibreMap C σ) (structureMap ℂ C.dimension)
      (complexFibreCanonicalProjectiveEmbedding_over C σ))

end ArithCoh.Archimedean
