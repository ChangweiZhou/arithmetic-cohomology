module

public import RequestProject.DRR.Divisor.OriginalTwoStageIntegralQuotientDefectEquiv
public import RequestProject.DRR.Divisor.OriginalFiniteStageGradedFiltration

/-!
# R27 — transport an ACTUAL finite 3x3 filtration along the original quotient defect

The independent R25 original GEOMETRIC finite total quotient projection
has now been compared to the chosen R26 split total quotient:
the original two-term model comparison was strictified over the REAL
double-kernel injection using its existing integral kernel homotopy.
The resulting true quotient projection is homotopic to the original
geometric projection, and is factored as
            q_strict = theta ∘ q_split
with theta an actual O_K-linear automorphism of the SAME global
H0_S6(Q_EF) (NOT assumed to be 1).

It would be INCORRECT to change the total quotient map in an
ExactTwoTerm sequence without also transporting the original
supported quotient row: the four 3x3 maps would cease to commute.

This module therefore proves a GENERIC true finite-row operation:
  - postcompose the TOTAL row quotient with theta,
  - conjugate the SUPPORTED row's inclusion/projection by theta,
  - keep the first and second ORIGINAL kernel-insertion rows unchanged.

It proves exactness of BOTH transported rows and both
FiltrationSquare compatibilities as literal module-map identities.
No equality of determinant maps is supplied as a hypothesis.

Specialized to the original E/F finite insertion tower this builds
an actual finite-projective 3x3 `ExactTwoTerm` diagram whose TOTAL
quotient arrow is the R27 homotopy-corrected original geometric
projection, including its actual degree-one extension block.
The supported subquotient arrows are the geometrically transported
ones, so their difference from the R26 *original* supported
inclusion/restriction maps is EXACTLY theta.

The resulting graded determinant comparison and the numeric
determinant of theta are SEPARATE tasks. The latter must not be
silently set to 1. NO Lean compilation or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {A B C D E F : Type*}
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- Original short exact row with its quotient coordinate
transported by an honest integral automorphism. -/
def ExactRow.transportQuotient
    (V : ExactRow R A D F) (θ : F ≃ₗ[R] F) :
    ExactRow R A D F where
  i := V.i
  q := θ.toLinearMap ∘ₗ V.q
  injective := V.injective
  surjective := θ.surjective.comp V.surjective
  exact := by
    intro x
    change θ (V.q x) = 0 ↔ ∃ a, V.i a = x
    constructor
    · intro hx
      apply (V.exact x).mp
      apply θ.injective
      simpa only [map_zero] using hx
    · intro hx
      have h := (V.exact x).mpr hx
      rw [h, map_zero]

/-- Original short exact row with its MIDDLE term's coordinates
conjugated by the SAME integral automorphism. -/
def ExactRow.transportMiddle
    (U : ExactRow R C F E) (θ : F ≃ₗ[R] F) :
    ExactRow R C F E where
  i := θ.toLinearMap ∘ₗ U.i
  q := U.q ∘ₗ θ.symm.toLinearMap
  injective := θ.injective.comp U.injective
  surjective := by
    intro e
    obtain ⟨f,hf⟩ := U.surjective e
    refine ⟨θ f, ?_⟩
    simpa only [LinearMap.comp_apply, LinearEquiv.symm_apply_apply] using hf
  exact := by
    intro f
    change U.q (θ.symm f) = 0 ↔ ∃ c, θ (U.i c) = f
    constructor
    · intro hf
      obtain ⟨c,hc⟩ := (U.exact (θ.symm f)).mp hf
      refine ⟨c, ?_⟩
      have hh := congrArg θ hc
      exact hh.trans (θ.apply_symm_apply f)
    · rintro ⟨c,hc⟩
      apply (U.exact (θ.symm f)).mpr
      refine ⟨c, ?_⟩
      rw [← hc, θ.symm_apply_apply]

/-- The FOUR genuine exact rows still form a filtration square
after transporting the total QUOTIENT and the supported
MIDDLE via the SAME integral automorphism.

All three squares are proved from the EXISTING map equalities,
not from any determinant-line assumption. -/
theorem FiltrationSquare.transportTotalQuotient
    {P : ExactRow R A B C} {Q : ExactRow R B D E}
    {U : ExactRow R C F E} {V : ExactRow R A D F}
    (H : FiltrationSquare P Q U V) (θ : F ≃ₗ[R] F) :
    FiltrationSquare P Q
      (U.transportMiddle θ) (V.transportQuotient θ) where
  injection := H.injection
  middle := by
    apply LinearMap.ext
    intro b
    change θ (V.q (Q.i b)) = θ (U.i (P.q b))
    rw [LinearMap.congr_fun H.middle b]
  quotient := by
    apply LinearMap.ext
    intro d
    change U.q (θ.symm (θ (V.q d))) = Q.q d
    rw [θ.symm_apply_apply]
    exact LinearMap.congr_fun H.quotient d

end ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ORIGINAL E/F staged total finite two-term sequence, with the
R27 forced genuine geometric quotient defect automorphism applied
to its degree-zero quotient map. The degree-one row remains the
identity on the real kernel projective module. -/
def originalFiniteStageGeometricTotalExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactTwoTerm
      (originalTwoStageKernelFiniteModel C E F N hN).d
      (originalTwoStageAmbientFiniteModel C E F N hN).d
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) where
  row0 := (originalFiniteStageTotalExact C E F N hN).row0.transportQuotient
    (originalTwoStageTotalQuotientDefectEquiv C E F N hN)
  row1 := (originalFiniteStageTotalExact C E F N hN).row1
  square_i := (originalFiniteStageTotalExact C E F N hN).square_i
  square_q := by
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

/-- The total quotient map of the transported exact finite row
is LITERALLY the homotopy-corrected original GEOMETRIC finite
quotient projection from R27 in BOTH finite degrees. -/
theorem originalFiniteStageGeometricTotalExact_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExtensionModel.ambientProjection
      (originalFiniteStageGeometricTotalExact C E F N hN) =
        originalTwoStageStrictTotalProjection C E F N hN := by
  apply TwoTermHom.ext'
  · exact (originalTwoStageStrictTotalProjection_factor C E F N hN).symm
  · rfl

/-- The new STRICT geometric-normalized total finite quotient
map remains CHAIN-HOMOTOPIC over O_K to the independent original
R25 geometric quotient model comparison. Nothing is killed in
the original degree-one differential or integral H1. -/
def originalFiniteStageGeometricTotalExact_augmentationHomotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHomotopy
      (originalFiniteTotalQuotientProjection C E F N hN
        (originalTwoStageAmbientFiniteModel C E F N hN))
      (ExtensionModel.ambientProjection
        (originalFiniteStageGeometricTotalExact C E F N hN)) := by
  rw [originalFiniteStageGeometricTotalExact_projection]
  exact originalTwoStageStrictTotalProjection_geometricHomotopy C E F N hN

/-- The authentic supported quotient row, transported by exactly
the SAME genuine geometric defect theta, so the finite
3x3 original E/F filtration STILL COMMUTES. -/
def originalFiniteStageGeometricSupportedExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactTwoTerm
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (restrictQuot E.ι (twistDown F.ι N))))
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N)))
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C (restrictQuot F.ι N))) where
  row0 := (originalFiniteStageSupportedExact C E F N hN).row0.transportMiddle
    (originalTwoStageTotalQuotientDefectEquiv C E F N hN)
  row1 := (originalFiniteStageSupportedExact C E F N hN).row1
  square_i := by
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  square_q := by
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

/-- Both actual finite 3x3 degree-zero maps survive the forced
geometric quotient transport. This is the REAL original E/F
finite filtration square, with no unproved determinant claim. -/
theorem originalFiniteStageGeometricFiltrationSquare0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    FiltrationSquare
      (originalFiniteStageFirstExact C E F N hN).row0
      (originalFiniteStageSecondExact C E F N hN).row0
      (originalFiniteStageGeometricSupportedExact C E F N hN).row0
      (originalFiniteStageGeometricTotalExact C E F N hN).row0 :=
  (originalFiniteStageFiltrationSquare0 C E F N hN).transportTotalQuotient
    (originalTwoStageTotalQuotientDefectEquiv C E F N hN)

/-- Original degree-one filtration is UNCHANGED: it remains the
identity on the SAME nonacyclic finite projective degree-one
module with all original H1 extension information. -/
theorem originalFiniteStageGeometricFiltrationSquare1
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    FiltrationSquare
      (originalFiniteStageFirstExact C E F N hN).row1
      (originalFiniteStageSecondExact C E F N hN).row1
      (originalFiniteStageGeometricSupportedExact C E F N hN).row1
      (originalFiniteStageGeometricTotalExact C E F N hN).row1 :=
  originalFiniteStageFiltrationSquare1 C E F N hN

end ArithCoh.DRR.Divisor
