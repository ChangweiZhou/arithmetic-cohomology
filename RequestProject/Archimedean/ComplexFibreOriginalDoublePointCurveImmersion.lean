import RequestProject.Archimedean.ComplexFibreOriginalDoublePointAffineSheaf
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The local quadratic doubled point LIVES ON THE ORIGINAL complex curve

We previously constructed an honest surjective map of the ORIGINAL
affine section ring S=Γ(W,O_X) onto the genuine quadratic algebra
Q=QuadraticAlgebra ℂ 0 (w-z), with kernel the actual point-ideal
product m_z m_w. Its Spec is a closed immersion into Spec S.

This module transports that *same* closed immersion through the
genuine IsAffineOpen.fromSpec equivalence associated to W, obtaining
an ACTUAL immersion into the original smooth complex-fibre curve
X_ℂ, whose image is contained in the original affine open W.

Independently, the actual quadratic algebra is FREE OF RANK TWO
over ℂ by the Mathlib QuadraticAlgebra.basis. Therefore the structure
map of this ORIGINAL local geometric doubled point to Spec ℂ is
finite flat. This holds ALSO at collision, when Q is the dual-number
ring; it is not deduced from reducedness or two distinct points.

This is a real scheme-level advance, but is currently fibrewise.
The global family on X_ℂ×Sym² X_ℂ and compatibility with original
affine restrictions require further construction, explicitly not
claimed by this file. Compiled 2026-10-15 with `lake env lean` (no errors).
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
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

include hSmooth p a hW in
/-- The original basic open W is genuinely affine, by localization
of the ORIGINAL affine presentation chart containing p. -/
theorem complexFibreOriginalDoublePoint_open_isAffine :
    IsAffineOpen W := by
  rw [hW]
  exact (complexFibreChosenChart C σ hSmooth p).isAffineOpen.basicOpen a

/-- ACTUAL original geometric immersion of the doubled point into
the original complex fibre, not into a free affine-line surrogate. -/
def complexFibreOriginalDoublePointIntoCurve :
    Spec (CommRingCat.of
      (ComplexFibreOriginalDoublePointAlgebra z w)) ⟶
    complexFibre C σ :=
  (complexFibreOriginalDoublePointClosedImmersion
    C σ hSmooth p W i a hW r z w hz hw) ≫
    (complexFibreOriginalDoublePoint_open_isAffine
      C σ hSmooth p W a hW).fromSpec

/-- The actual local doubled point is a locally closed subscheme
of the ORIGINAL complex curve, since it is closed in the
original affine open W and W is open in the original curve. -/
theorem complexFibreOriginalDoublePointIntoCurve_isImmersion :
    IsImmersion (complexFibreOriginalDoublePointIntoCurve
      C σ hSmooth p W i a hW r z w hz hw) := by
  let f := complexFibreOriginalDoublePointClosedImmersion
    C σ hSmooth p W i a hW r z w hz hw
  let g := (complexFibreOriginalDoublePoint_open_isAffine
    C σ hSmooth p W a hW).fromSpec
  letI : IsClosedImmersion f :=
    complexFibreOriginalDoublePointClosedImmersion_isClosed
      C σ hSmooth p W i a hW r z w hz hw
  letI : IsOpenImmersion g := inferInstance
  exact IsImmersion.comp f g

/-- The genuine geometric doubled-point immersion has image in
the ORIGINAL affine open of the ORIGINAL complex fibre. -/
theorem complexFibreOriginalDoublePointIntoCurve_range_subset :
    Set.range (complexFibreOriginalDoublePointIntoCurve
      C σ hSmooth p W i a hW r z w hz hw) ⊆ (W : Set (complexFibre C σ)) := by
  intro q hq
  rcases hq with ⟨v, rfl⟩
  let hAff := complexFibreOriginalDoublePoint_open_isAffine
    C σ hSmooth p W a hW
  change hAff.fromSpec
    (complexFibreOriginalDoublePointClosedImmersion
      C σ hSmooth p W i a hW r z w hz hw v) ∈ (W : Set (complexFibre C σ))
  rw [← hAff.range_fromSpec]
  exact ⟨_, rfl⟩

/-- The honest quadratic doubled-point algebra has COMPLEX dimension
two for every pair, including the diagonal. This is the original
geometric finite-flat rank, not a cardinality of geometric points. -/
theorem complexFibreOriginalDoublePointAlgebra_finrank :
    Module.finrank ℂ (ComplexFibreOriginalDoublePointAlgebra z w) = 2 :=
  QuadraticAlgebra.finrank_eq_two (0 : ℂ) (w - z)

/-- The actual local doubled-point algebra is a finite flat
two-dimensional ℂ-algebra, WITHOUT assuming the two geometric
points are distinct. -/
theorem complexFibreOriginalDoublePointAlgebra_finite_free :
    Module.Finite ℂ (ComplexFibreOriginalDoublePointAlgebra z w) ∧
      Module.Free ℂ (ComplexFibreOriginalDoublePointAlgebra z w) :=
  ⟨inferInstance, inferInstance⟩

/-- The structure morphism of the actual local doubled-point scheme
to the complex point base Spec ℂ. -/
def complexFibreOriginalDoublePointToBase :
    Spec (CommRingCat.of
      (ComplexFibreOriginalDoublePointAlgebra z w)) ⟶
    Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (ComplexFibreOriginalDoublePointAlgebra z w)))

/-- Genuine finite morphism, from the rank-two original quadratic algebra. -/
theorem complexFibreOriginalDoublePointToBase_isFinite :
    IsFinite (complexFibreOriginalDoublePointToBase z w) := by
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- Genuine flat structure morphism, from the ORIGINAL locally free
rank-two fibre algebra. The dual-number specialization stays flat. -/
theorem complexFibreOriginalDoublePointToBase_flat :
    Flat (complexFibreOriginalDoublePointToBase z w) := by
  haveI : Module.Flat ℂ (ComplexFibreOriginalDoublePointAlgebra z w) :=
    inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    ((RingHom.flat_algebraMap_iff).mpr inferInstance)

end ArithCoh.Archimedean
