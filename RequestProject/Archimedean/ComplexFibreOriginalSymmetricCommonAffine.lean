import RequestProject.Archimedean.ComplexFibreOriginalSymmetricChartDiagonal
import RequestProject.Archimedean.ComplexFibreProjectiveEmbedding
import RequestProject.SerreLambda.HomogeneousAvoidance
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Common affine neighborhoods of TWO actual original complex-fibre SCHEME POINTS

The prior bisection stopped at S1c: one must put any two original
points of the smooth projective complex fibre in the SAME affine open,
rather than merely choosing unrelated affine neighborhoods.

No new homogeneous prime avoidance is necessary. The existing
`SerreLambda.finite_subset_Proj_basicAffine` is valid for ANY finite
set of scheme points of the graded projective spectrum.

Crucially, there is no need to identify the complex projective ambient
with an independently chosen P^N_C, or assert that its affine charts
are polynomial algebras. The *original* actual morphism

  X_C --complexFibreι--> C.X --C.embedding--> P^N_{O_K}

is AFFINE: Spec(C)→Spec(O_K) is a morphism of affine schemes, so
its base change complexFibreι is affine; C.embedding is an actual
closed immersion and therefore affine; their composite is affine.

Given ANY scheme points p,q in X_C, select one homogeneous affine
basic open V in original P^N_{O_K} containing the images of BOTH.
Pull back V along this AFFINE original morphism. The result is an
ACTUAL affine open U of X_C containing both p and q.

This covers arbitrary underlying scheme points, including generic
points; it is not limited to rational/closed complex points.

Compiler/CI not run: source candidate U; no theorem acceptance claimed.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- A general geometric consequence of the already proved homogeneous
finite prime avoidance: any affine morphism to a genuine projective
spectrum has a common affine neighborhood for ANY two points of
its source. The source need not itself be projective. -/
theorem commonAffineOfAffineMapToProj
    {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {Y : Scheme} (f : Y ⟶ Proj 𝒜)
    [IsAffineHom f] (p q : Y) :
    ∃ U : Y.affineOpens, p ∈ U.1 ∧ q ∈ U.1 := by
  classical
  let s : Finset (Proj 𝒜) := {f p, f q}
  obtain ⟨n, g, hn, hg, hAffine, hmem⟩ :=
    ArithCoh.SerreLambda.finite_subset_Proj_basicAffine 𝒜 s
  let W : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 g
  let U : Y.affineOpens := ⟨f ⁻¹ᵁ W, hAffine.preimage f⟩
  refine ⟨U, ?_, ?_⟩
  · change f p ∈ Proj.basicOpen 𝒜 g
    exact hmem (f p) (by simp [s])
  · change f q ∈ Proj.basicOpen 𝒜 g
    exact hmem (f q) (by simp [s])

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ACTUAL complex-fibre projection X_C→C.X is affine.
This is obtained by base change of the genuine affine morphism
Spec(C)→Spec(O_K), *not* by treating the complex fibre as a
closed subscheme of the arithmetic total space. -/
theorem complexFibreOriginalToArithmetic_isAffineHom :
    IsAffineHom (complexFibreι C σ) := by
  have hBase : IsAffineHom (complexArithmeticBaseMap K σ) := by
    rw [complexArithmeticBaseMap_eq_spec K σ]
    infer_instance
  exact MorphismProperty.of_isPullback
    (complexFibre_isPullback C σ).flip hBase

/-- The genuine complex-fibre morphism into the ORIGINAL arithmetic
projective space is affine. Closed immersions are affine, so
affineness survives composition with the original projective
embedding. No complex ambient-iso hypothesis is introduced. -/
theorem complexFibreOriginalToArithmeticProjective_isAffineHom :
    IsAffineHom (complexFibreι C σ ≫ C.embedding) := by
  letI : IsAffineHom (complexFibreι C σ) :=
    complexFibreOriginalToArithmetic_isAffineHom C σ
  letI : IsClosedImmersion C.embedding := C.closed
  infer_instance

/-- S1c: ANY TWO SCHEME POINTS on the actual original complex
fibre lie inside ONE ACTUAL AFFINE OPEN of that same curve.

The affine open is the preimage of a homogeneous projective
affine basic open that contains the two images. Neither
point distinctness nor closedness nor rationality is assumed. -/
theorem complexFibreOriginalTwoPoints_commonAffine
    (p q : complexFibre C σ) :
    ∃ U : (complexFibre C σ).affineOpens,
      p ∈ U.1 ∧ q ∈ U.1 := by
  letI : IsAffineHom (complexFibreι C σ ≫ C.embedding) :=
    complexFibreOriginalToArithmeticProjective_isAffineHom C σ
  exact commonAffineOfAffineMapToProj
    (ArithCoh.Projective.grading (𝓞 K) C.dimension)
    (complexFibreι C σ ≫ C.embedding) p q

/-- Apply the just-constructed common-affine geometry to the ACTUAL
ordered parameter SCHEME B=X_C×X_C. This works for every scheme point
of B, not merely pairs of complex rational points. -/
theorem complexFibreOriginalOrderedPair_commonAffineProjections
    (b : complexFibreOriginalOrderedPairBase C σ) :
    ∃ U : (complexFibre C σ).affineOpens,
      (complexFibreOriginalOrderedFirst C σ b) ∈ U.1 ∧
      (complexFibreOriginalOrderedSecond C σ b) ∈ U.1 :=
  complexFibreOriginalTwoPoints_commonAffine C σ
    (complexFibreOriginalOrderedFirst C σ b)
    (complexFibreOriginalOrderedSecond C σ b)

end ArithCoh.Archimedean
