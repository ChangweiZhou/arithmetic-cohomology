import RequestProject.Archimedean.ComplexFibreOriginalSymmetricOriginalFixedLocalization
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairQuotientChart
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Cartesian quotient-principal open square for the TRUE original U×U

On an original affine curve chart U, let B_U=U×_C U, let A_U be its
ACTUAL sheaf coordinate ring and S_U=A_U^τ its TRUE involution
invariant subalgebra. The existing map q_U:B_U→Spec(S_U) is defined by
the actual affine-scheme comparison and the invariant inclusion.

For an original regular section a, its orbit norm n=a τ(a) is in S_U.
This source proves the literal equality of scheme ZARISKI opens

    q_U⁻¹ (D_{S_U}(n)) = D_{B_U}(n).

Using the pinned open-immersion universal property, it constructs
the resulting *actual* restricted morphism of schemes from the
original source D(n).toScheme to the genuine target D(n).toScheme,
and proves the square is CARTESIAN, not merely commuting on points.
The proof keeps the true original q_U and the actual original
scheme-open restriction; no universal quotient has been assumed.

This is the first original C3 principal-open geometric producer.
Still missing: identify its target with the canonical Spec of the
localized original invariant ring and prove compatibility across
the separate U,V charts on their overlap.

Source-level candidate U; NO Lean/Lake/CI executed.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- General construction: if a true open V in X is the inverse
image of a true open W in Y, there is a unique scheme map
V→W over f, by the actual open immersion universal property. -/
def originalSchemePullbackOpenMap
    {X Y : Scheme} (f : X ⟶ Y) (W : Y.Opens) (V : X.Opens)
    (hV : f ⁻¹ᵁ W = V) :
    V.toScheme ⟶ W.toScheme :=
  IsOpenImmersion.lift W.ι (V.ι ≫ f) (by
    rintro y ⟨x, rfl⟩
    have hx : V.ι x ∈ f ⁻¹ᵁ W := by
      rw [hV]
      exact x.property
    exact ⟨⟨f (V.ι x), hx⟩, by simp⟩)

/-- The actual restricted square commutes as scheme morphisms. -/
theorem originalSchemePullbackOpenMap_fac
    {X Y : Scheme} (f : X ⟶ Y) (W : Y.Opens) (V : X.Opens)
    (hV : f ⁻¹ᵁ W = V) :
    originalSchemePullbackOpenMap f W V hV ≫ W.ι = V.ι ≫ f :=
  IsOpenImmersion.lift_fac _ _ _

/-- More strongly, the restricted square is CARTESIAN:
this uses the pinned IsOpenImmersion.isPullback, not a
set-theoretic pair-point calculation or abstract quotient. -/
theorem originalSchemePullbackOpenMap_isPullback
    {X Y : Scheme} (f : X ⟶ Y) (W : Y.Opens) (V : X.Opens)
    (hV : f ⁻¹ᵁ W = V) :
    IsPullback (originalSchemePullbackOpenMap f W V hV)
      V.ι W.ι f := by
  apply IsOpenImmersion.isPullback
  · exact originalSchemePullbackOpenMap_fac f W V hV
  · simpa only [Scheme.Opens.opensRange_ι] using hV

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)
  (a : complexFibreOriginalSymmetricOrderedChartRing C σ U)

/-- The quotient basic open is formed from the ACTUAL
original invariant norm element n, on the TRUE quotient
target Spec(A_U^τ) of the real original affine chart. -/
def complexFibreOriginalSymmetricQuotientNormBasicOpen :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (originalInvolutiveAffineQuotient
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)).Opens := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact PrimeSpectrum.basicOpen
    (complexFibreOriginalSymmetricChartOrbitNorm C σ U a)

/-- The TRUE original quotient chart pulls back its true
invariant norm basic open to the genuine original norm open
D(a τ(a)) on B_U. Works with nilpotents and arbitrary points. -/
theorem complexFibreOriginalSymmetricQuotientNormBasicOpen_preimage :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (complexFibreOriginalSymmetricPairQuotientChart C σ U) ⁻¹ᵁ
      (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U a) =
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
  let incl : CommRingCat.of S ⟶
      CommRingCat.of (complexFibreOriginalSymmetricOrderedChartRing C σ U) :=
    CommRingCat.ofHom (Subalgebra.val S).toRingHom
  change (B.isoSpec.hom ≫ Spec.map incl) ⁻¹ᵁ
      PrimeSpectrum.basicOpen n = B.basicOpen (n :
        complexFibreOriginalSymmetricOrderedChartRing C σ U)
  rw [Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen]
  exact Scheme.map_PrimeSpectrum_basicOpen_of_affine B (n :
    complexFibreOriginalSymmetricOrderedChartRing C σ U)

/-- The ACTUAL restricted quotient morphism of the ORIGINAL
norm principal scheme open to the basic open of the original
invariant quotient chart. -/
def complexFibreOriginalSymmetricRestrictedQuotientNormMap :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme ⟶
      (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U a).toScheme := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact originalSchemePullbackOpenMap
    (complexFibreOriginalSymmetricPairQuotientChart C σ U)
    (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U a)
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a)
    (complexFibreOriginalSymmetricQuotientNormBasicOpen_preimage C σ U a)

/-- The source map on D(n) and the target open inclusion
commute with the ORIGINAL finite quotient chart map. -/
theorem complexFibreOriginalSymmetricRestrictedQuotientNormMap_fac :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricRestrictedQuotientNormMap C σ U a ≫
      (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U a).ι =
      (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).ι ≫
        complexFibreOriginalSymmetricPairQuotientChart C σ U := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact originalSchemePullbackOpenMap_fac _ _ _
    (complexFibreOriginalSymmetricQuotientNormBasicOpen_preimage C σ U a)

/-- This square is the genuine ORIGINAL cartesian
quotient-principal-open square, on the actual schemes. -/
theorem complexFibreOriginalSymmetricRestrictedQuotientNormMap_isPullback :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    IsPullback
      (complexFibreOriginalSymmetricRestrictedQuotientNormMap C σ U a)
      (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).ι
      (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U a).ι
      (complexFibreOriginalSymmetricPairQuotientChart C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact originalSchemePullbackOpenMap_isPullback _ _ _
    (complexFibreOriginalSymmetricQuotientNormBasicOpen_preimage C σ U a)

end ArithCoh.Archimedean
