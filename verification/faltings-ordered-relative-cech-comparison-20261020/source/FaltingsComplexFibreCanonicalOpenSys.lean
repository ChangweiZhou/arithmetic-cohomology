import RequestProject.Archimedean.ComplexProjectiveAmbientComparison
import RequestProject.PNCohomology.StandardAffineIntersectionsCore

/-!
# Concrete standard-open system on the original complex fibre

The two imports reuse the existing canonical projective embedding and
standard-intersection owners. Verification evidence is recorded in the capsule.

The finite index is exactly Fin (C.dimension + 1). The scheme map is the
constructed canonical closed embedding, not a supplied cover or comparison.
No assertion of affineness is made at the empty finite subset.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Pull back the existing standard projective OpenSys along the actual
canonical closed embedding of the original complex fibre. -/
def complexFibreCanonicalOpenSys :
    OpenSys (complexFibre C σ).toTopCat (Fin (C.dimension + 1)) where
  O I := complexFibreCanonicalProjectiveEmbedding C σ ⁻¹ᵁ
    (pnSys ℂ C.dimension).O I
  union I J := by
    rw [(pnSys ℂ C.dimension).union, Scheme.Hom.preimage_inf]

/-- The opens are literally inverse images of the existing finite standard
intersections, with no new choice of affine chart. -/
theorem complexFibreCanonicalOpenSys_O
    (I : Finset (Fin (C.dimension + 1))) :
    (complexFibreCanonicalOpenSys C σ).O I =
      complexFibreCanonicalProjectiveEmbedding C σ ⁻¹ᵁ
        stdInter ℂ C.dimension I := rfl

/-- The augmentation open is the whole actual complex fibre; it is not
asserted affine. -/
theorem complexFibreCanonicalOpenSys_empty :
    (complexFibreCanonicalOpenSys C σ).O ∅ = ⊤ := by
  change complexFibreCanonicalProjectiveEmbedding C σ ⁻¹ᵁ
    (pnSys ℂ C.dimension).O ∅ = ⊤
  rw [pnSys_empty, Scheme.Hom.preimage_top]

/-- The actual finite singleton opens cover the original complex fibre. -/
theorem complexFibreCanonicalOpenSys_cov :
    (complexFibreCanonicalOpenSys C σ).O ∅ ≤
      ⨆ j, (complexFibreCanonicalOpenSys C σ).O {j} := by
  change complexFibreCanonicalProjectiveEmbedding C σ ⁻¹ᵁ
      (pnSys ℂ C.dimension).O ∅ ≤
    ⨆ j, complexFibreCanonicalProjectiveEmbedding C σ ⁻¹ᵁ
      (pnSys ℂ C.dimension).O {j}
  rw [← Scheme.Hom.preimage_iSup]
  exact (complexFibreCanonicalProjectiveEmbedding C σ).preimage_mono
    (pnSys_cov (R := ℂ) (N := C.dimension))

/-- All nonempty finite intersections are affine: use the accepted projective
intersection theorem and the accepted closed embedding, which is affine. -/
theorem complexFibreCanonicalOpenSys_isAffine
    {I : Finset (Fin (C.dimension + 1))} (hI : I.Nonempty) :
    IsAffineOpen ((complexFibreCanonicalOpenSys C σ).O I) := by
  letI : IsClosedImmersion (complexFibreCanonicalProjectiveEmbedding C σ) :=
    complexFibreCanonicalProjectiveEmbedding_isClosedImmersion C σ
  exact (isAffineOpen_stdInter (R := ℂ) (N := C.dimension) hI).preimage
    (complexFibreCanonicalProjectiveEmbedding C σ)

end ArithCoh.Archimedean

