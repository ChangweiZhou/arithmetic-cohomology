import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricFinite
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricSurjective
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.Topology.Maps.Basic

/-!
# Original symmetric quotient: topological descent on the genuine glued scheme

This file starts at the FIRST missing leaf of the arbitrary-target (nonaffine)
categorical quotient problem, working backward from the desired global descent.

The morphism q is the SAME original scheme map from the actual complex fibre
ordered-pair scheme B to the actual colimit of the original invariant affine
quotient charts. Earlier source iterations construct this map, show it is
surjective on all scheme points, and show it is finite (under the original
generic-fibre smoothness assumption).

Consequently q is universally closed and is a topological quotient map.
A saturated ORIGINAL Zariski open O of B therefore descends to a genuine open
of the constructed quotient scheme Q. A continuous function on B that is
CONSTANT ON THE ENTIRE q-fibres has a unique continuous factor Q -> Y for
an arbitrary topological target Y.

The hypothesis "constant on q-fibres" is NOT replaced with mere invariance
under the swap: the missing geometric prime-orbit/fibre classification is
precisely what must justify that implication. Likewise a continuous factor
does NOT constitute a morphism of schemes: structure-sheaf descent and
nonaffine scheme-chart gluing remain open independent tasks.

Source-level candidate U only. No Lean/Lake/CI/kernel/axiom acceptance.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The SAME original global finite and surjective scheme quotient candidate
is a TOPOLOGICAL quotient map. This does not claim a categorical quotient of
schemes; it uses universal closedness of the actual finite scheme morphism. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_isQuotientMap
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    IsQuotientMap (complexFibreOriginalGlobalSymmetricQuotient C σ) := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  letI : IsFinite q :=
    complexFibreOriginalGlobalSymmetricQuotient_isFinite C σ hSmooth
  letI : IsProper q := inferInstance
  letI : UniversallyClosed q := inferInstance
  exact q.isClosedMap.isQuotientMap q.continuous
    (complexFibreOriginalGlobalSymmetricQuotient_surjective C σ)

/-- Every TRUE original Zariski open whose point set is SATURATED under
the entire original q-fibre relation has a descended Zariski OPEN on the
actual glued quotient target. The saturation equation is explicit: swap
invariance alone is insufficient until the q-fibre orbit theorem is proved.

This is equality of scheme opens (not an assertion about descent of their
structure sheaves). -/
theorem complexFibreOriginalGlobalSymmetricQuotient_saturatedOpen_descends
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (O : (complexFibreOriginalOrderedPairBase C σ).Opens)
    (hSat :
      (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹'
          ((complexFibreOriginalGlobalSymmetricQuotient C σ) ''
            (O : Set (complexFibreOriginalOrderedPairBase C σ))) =
        (O : Set (complexFibreOriginalOrderedPairBase C σ))) :
    ∃ V : (complexFibreOriginalSymmetricGluedScheme C σ).Opens,
      (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ V = O := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  have hq : IsQuotientMap q :=
    complexFibreOriginalGlobalSymmetricQuotient_isQuotientMap C σ hSmooth
  let V : (complexFibreOriginalSymmetricGluedScheme C σ).Opens :=
    ⟨q '' (O : Set (complexFibreOriginalOrderedPairBase C σ)), by
      apply hq.isOpen_preimage.mp
      change IsOpen (q ⁻¹'
        (q '' (O : Set (complexFibreOriginalOrderedPairBase C σ))))
      rw [hSat]
      exact O.isOpen⟩
  refine ⟨V, ?_⟩
  apply TopologicalSpace.Opens.ext
  intro x
  change x ∈ q ⁻¹'
      (q '' (O : Set (complexFibreOriginalOrderedPairBase C σ))) ↔
      x ∈ O
  rw [hSat]

/-- Backward from arbitrary-target categorical factorization: the genuine
original topological quotient already supplies the UNIQUE CONTINUOUS factor
of any continuous map that is constant on its full geometric/topological
fibres. This theorem works for NONAFFINE target topological spaces.

The actual scheme quotient still requires (1) proving that swap invariance
implies this fibre-constancy, and (2) descent of regular functions on affine
target charts with cocycle compatibility. Neither is assumed here. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_continuous_existsUnique
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    {Y : Type*} [TopologicalSpace Y]
    (f : complexFibreOriginalOrderedPairBase C σ → Y)
    (hf : Continuous f)
    (hFib : ∀ x x' : complexFibreOriginalOrderedPairBase C σ,
      complexFibreOriginalGlobalSymmetricQuotient C σ x =
        complexFibreOriginalGlobalSymmetricQuotient C σ x' →
      f x = f x') :
    ∃! g : complexFibreOriginalSymmetricGluedScheme C σ → Y,
      Continuous g ∧ ∀ x : complexFibreOriginalOrderedPairBase C σ,
        g (complexFibreOriginalGlobalSymmetricQuotient C σ x) = f x := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  have hq : IsQuotientMap q :=
    complexFibreOriginalGlobalSymmetricQuotient_isQuotientMap C σ hSmooth
  have hsurj : Function.Surjective q :=
    complexFibreOriginalGlobalSymmetricQuotient_surjective C σ
  let s : complexFibreOriginalSymmetricGluedScheme C σ →
      complexFibreOriginalOrderedPairBase C σ :=
    fun y => Classical.choose (hsurj y)
  have hs : ∀ y, q (s y) = y :=
    fun y => Classical.choose_spec (hsurj y)
  let g : complexFibreOriginalSymmetricGluedScheme C σ → Y :=
    fun y => f (s y)
  have hfac : ∀ x, g (q x) = f x := by
    intro x
    exact hFib (s (q x)) x (hs (q x))
  have hcomp : g ∘ q = f := by
    funext x
    exact hfac x
  have hcont : Continuous g :=
    hq.continuous_iff.mpr (by rw [hcomp]; exact hf)
  refine ⟨g, ⟨hcont, hfac⟩, ?_⟩
  intro g' hg'
  funext y
  obtain ⟨x, rfl⟩ := hsurj y
  exact (hg'.2 x).trans (hfac x).symm

end ArithCoh.Archimedean
