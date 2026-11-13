import FaltingsRRPublicNames
import FaltingsRRLineBundleFinalAssembly
import FaltingsRRHorizontalTraceRestrictionIntersection
import FaltingsRRActualOriginalOmegaPointMetric
import RequestProject.Archimedean.ComplexFibreGreenPartitionIndependence
import RequestProject.Archimedean.ComplexFibreCartierGreenWeight

/-! # Partition independence on the FRR side (roadmap M5(g), arch lane)

Consumers of `arakelovMultiplicativeGreen_partition_independent`
(`RequestProject/Archimedean/ComplexFibreGreenPartitionIndependence`). Two partition
families `P P'` (one per infinite place) share the area densities `A`.

Unconditional:
* the Cartier Green chart data (`complexFibreCartierGreen*`), the Green-residue ω point
  metric `actualOriginalOmegaPointCore`, the off-diagonal Green intersection
  `actualRRPrimeGreenIntersection`;
* `χ(0)`: `actualRRGreenLambdaNorm … 0` and `actualRRGreenHaarChi … 0`.

Conditional (`P` still enters here, through the private point-fibre Green datum of
`FaltingsRRActualFiniteSignedPointGreenNorm`, which this file does not open: no new
private-name lookups):
* `hcore`: the public point core `actualRRFiniteSheafListPointCore` is `P`-independent.
  It gives the diagonal `actualRRHorizontalSelfRestrictionDegree`, the kernel, and the
  whole pairing `actualRRIntersection`.
* `hlog`: the public log ratio `actualRROmegaGreenResidueLogRatio` is `P`-independent
  (its residue half is proved `P`-free here; its Green half reads coordinate and
  coefficient of the private datum). With `hcore` it gives κ_ω.
* χ(D): by `RR.riemannRoch` at `P` and at `P'`, χ(D) − χ(0) = (D·D − κ_ω D)/2, so χ(D)
  is `P`-independent as soon as D·D and κ_ω D are. The λ-norm itself uses `P` through
  the same private datum (horizontal power-tail norms of the fold).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.SerreLambda
open scoped Classical

namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ## Cartier Green chart data (one place) -/
section CartierGreen
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance arakelovRRPartitionCartierTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P Q : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (q : ComplexRationalPoint C σ)

theorem arakelovCartierGreenRegularPartInChart_partition_independent :
    complexFibreCartierGreenRegularPartInChart C σ hSmooth P A hConnected q =
      complexFibreCartierGreenRegularPartInChart C σ hSmooth Q A hConnected q := by
  funext z
  unfold complexFibreCartierGreenRegularPartInChart
  rw [arakelovLogRegularPart_partition_independent C σ hSmooth P Q A hConnected q]

theorem arakelovCartierGreenInPrincipalChart_partition_independent
    (W : (complexFibre C σ).Opens)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
    (a : ComplexFibreChartSectionRing C σ hSmooth q)
    (hW : W = (complexFibre C σ).basicOpen a) (r : ComplexFibreAffinePoint C σ W) :
    complexFibreCartierGreenInPrincipalChart C σ hSmooth P A hConnected q W i a hW r =
      complexFibreCartierGreenInPrincipalChart C σ hSmooth Q A hConnected q W i a hW r := by
  funext z
  unfold complexFibreCartierGreenInPrincipalChart
  rw [arakelovMultiplicativeGreen_partition_independent C σ hSmooth P Q A hConnected q]

theorem arakelovCartierGreenNormCoefficient_partition_independent
    (W : (complexFibre C σ).Opens)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
    (a : ComplexFibreChartSectionRing C σ hSmooth q)
    (hW : W = (complexFibre C σ).basicOpen a) (r : ComplexFibreAffinePoint C σ W)
    (t : ComplexFibreOpenSectionRing C σ W) :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a hW r t =
      complexFibreCartierGreenNormCoefficient C σ hSmooth Q A hConnected q W i a hW r t := by
  unfold complexFibreCartierGreenNormCoefficient
  rw [arakelovCartierGreenRegularPartInChart_partition_independent C σ hSmooth P Q A
    hConnected q]

theorem arakelovCartierGreenWeight_partition_independent
    (W : (complexFibre C σ).Opens)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
    (a : ComplexFibreChartSectionRing C σ hSmooth q)
    (hW : W = (complexFibre C σ).basicOpen a) (r : ComplexFibreAffinePoint C σ W)
    (t : ComplexFibreOpenSectionRing C σ W) :
    complexFibreCartierGreenWeight C σ hSmooth P A hConnected q W i a hW r t =
      complexFibreCartierGreenWeight C σ hSmooth Q A hConnected q W i a hW r t := by
  unfold complexFibreCartierGreenWeight
  rw [arakelovCartierGreenRegularPartInChart_partition_independent C σ hSmooth P Q A
    hConnected q]

end CartierGreen

/-! ## The Green-residue ω point metric (one place) -/
section OmegaResidue
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (i : actualHorizontalResidueSupportIndex C E σ)
local instance arakelovRRPartitionOmegaTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable (P Q : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

theorem arakelovOriginalOmegaPointCore_partition_independent :
    OriginalOmegaPointMetric.actualOriginalOmegaPointCore C E σ hSmooth i P A hConnected =
      OriginalOmegaPointMetric.actualOriginalOmegaPointCore C E σ hSmooth i Q A hConnected := by
  have hcoef : OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient C E σ hSmooth i
      P A hConnected =
      OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient C E σ hSmooth i
        Q A hConnected := by
    unfold OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient
    rw [arakelovLogRegularPart_partition_independent C.toProjectiveFlatRelativeCurve σ hSmooth
      P Q A hConnected]
  unfold OriginalOmegaPointMetric.actualOriginalOmegaPointCore
  simp only [hcoef]

end OmegaResidue

/-! ## The intersection pairing -/
section Intersection
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance arakelovRRPartitionPlaceTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P P' : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- Off-diagonal archimedean intersection: unconditional. -/
theorem arakelovPrimeGreenIntersection_partition_independent
    (p q : RR.Prime C) (w : InfinitePlace K) :
    actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w =
      actualRRPrimeGreenIntersection C hregular hdim hSmooth P' A hConnected p q w := by
  unfold actualRRPrimeGreenIntersection
  simp only [arakelovNormalizedLogPotential_partition_independent C w.embedding hSmooth
    (P w) (P' w) (A w) (hConnected w)]

/-- The residual hypothesis: the public point-fibre Green core is `P`-independent. -/
abbrev ArakelovPointCorePartitionIndependent : Prop :=
  ∀ (w : InfinitePlace K) (d : RR.Prime C →₀ ℤ) (ps : List (RR.Prime C))
    (q : ComplexRationalPoint C w.embedding),
    actualRRFiniteSheafListPointCore C hregular hdim w.embedding hSmooth
        (P w) (A w) (hConnected w) d ps q =
      actualRRFiniteSheafListPointCore C hregular hdim w.embedding hSmooth
        (P' w) (A w) (hConnected w) d ps q

variable {C hregular hdim hSmooth P P' A hConnected} in
theorem arakelovRestrictionNormLogScale_partition_independent
    (hcore : ArakelovPointCorePartitionIndependent C hregular hdim hSmooth P P' A hConnected)
    (E : RelEffCartierDivisor C.f) [IsIntegral E.D] (w : InfinitePlace K)
    (D : RR.Divisor C) (t : ℝ) :
    actualRRRestrictionNormLogScale C E w.embedding hregular hdim hSmooth
        (P w) (A w) (hConnected w) D t =
      actualRRRestrictionNormLogScale C E w.embedding hregular hdim hSmooth
        (P' w) (A w) (hConnected w) D t := by
  have hG : actualRRRestrictionCanonicalFrameGram C E w.embedding hregular hdim hSmooth
        (P w) (A w) (hConnected w) D t =
      actualRRRestrictionCanonicalFrameGram C E w.embedding hregular hdim hSmooth
        (P' w) (A w) (hConnected w) D t := by
    unfold actualRRRestrictionCanonicalFrameGram
    simp only [hcore w]
  unfold actualRRRestrictionNormLogScale actualRRRestrictionCanonicalFrameNorm
  rw [hG]

variable {C hregular hdim hSmooth P P' A hConnected} in
theorem arakelovHorizontalSelfRestrictionDegree_partition_independent
    (hcore : ArakelovPointCorePartitionIndependent C hregular hdim hSmooth P P' A hConnected)
    (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥) :
    actualRRHorizontalSelfRestrictionDegree C hregular hdim hSmooth P A hConnected p hp =
      actualRRHorizontalSelfRestrictionDegree C hregular hdim hSmooth P' A hConnected p hp := by
  unfold actualRRHorizontalSelfRestrictionDegree actualRRMetrizedHorizontalRestriction
  simp only [arakelovRestrictionNormLogScale_partition_independent hcore]

variable {C hregular hdim hSmooth P P' A hConnected} in
theorem arakelovPrimeIntersectionKernel_partition_independent
    (hcore : ArakelovPointCorePartitionIndependent C hregular hdim hSmooth P P' A hConnected)
    (p q : RR.Prime C) :
    actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected p q =
      actualRRPrimeIntersectionKernel C hregular hdim hSmooth P' A hConnected p q := by
  unfold actualRRPrimeIntersectionKernel
  split_ifs with hpq hp
  · exact arakelovHorizontalSelfRestrictionDegree_partition_independent hcore p hp
  · rfl
  · simp only [arakelovPrimeGreenIntersection_partition_independent C hregular hdim hSmooth
      P P' A hConnected p q]

variable {C hregular hdim hSmooth P P' A hConnected} in
/-- The Arakelov intersection pairing is `P`-independent, given `hcore`. -/
theorem arakelovIntersection_partition_independent
    (hcore : ArakelovPointCorePartitionIndependent C hregular hdim hSmooth P P' A hConnected) :
    actualRRIntersection C hregular hdim hSmooth P A hConnected =
      actualRRIntersection C hregular hdim hSmooth P' A hConnected := by
  have hk : actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected =
      actualRRPrimeIntersectionKernel C hregular hdim hSmooth P' A hConnected :=
    funext fun p => funext fun q =>
      arakelovPrimeIntersectionKernel_partition_independent hcore p q
  unfold actualRRIntersection
  simp only [hk]

end Intersection

/-! ## χ at the zero divisor (unconditional) -/
section ChiZero
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance arakelovRRPartitionChiTopology (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- On a divisor with empty support the fold is `ν0` for every partition. -/
theorem arakelovFiniteSignedNorm_partition_independent_of_support_empty
    (σ : K →+* ℂ) (P₁ P₂ : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (ν0 : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ (c : ℂ) x, ν0 (c • x) = ‖c‖ * ν0 x)
    (hν0Pos : ∀ x, x ≠ 0 → 0 < ν0 x)
    (d : RR.Prime C →₀ ℤ) (hd : d.support = ∅) :
    actualRRFiniteSignedNorm C σ hSmooth P₁ A hConnected hregular hdim ν0 hν0Hom hν0Pos d =
      actualRRFiniteSignedNorm C σ hSmooth P₂ A hConnected hregular hdim ν0 hν0Hom hν0Pos d := by
  unfold actualRRFiniteSignedNorm
  generalize hL : d.support.toList = L
  have h0 : L = [] := by rw [← hL, hd, Finset.toList_empty]
  subst h0
  rfl

variable
  (P P' : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C w.embedding (complexLine C w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)

/-- The λ-norm of O is `P`-independent. -/
theorem arakelovGreenLambdaNorm_zero_partition_independent :
    actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos 0 =
      actualRRGreenLambdaNorm C hregular hdim hSmooth P' A hConnected ν0 hν0Hom hν0Pos 0 := by
  funext w x
  unfold actualRRGreenLambdaNorm
  rw [arakelovFiniteSignedNorm_partition_independent_of_support_empty C hregular hdim hSmooth
    w.embedding (P w) (P' w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w)
    (0 : RR.Divisor C).1 Finsupp.support_zero]

/-- χ(0) is `P`-independent (unconditional). -/
theorem arakelovGreenHaarChi_zero_partition_independent :
    actualRRGreenHaarChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos 0 =
      actualRRGreenHaarChi C hregular hdim hSmooth P' A hConnected ν0 hν0Hom hν0Pos 0 := by
  unfold actualRRGreenHaarChi
  rw [arakelovGreenLambdaNorm_zero_partition_independent C hregular hdim hSmooth P P' A
    hConnected ν0 hν0Hom hν0Pos]

end ChiZero

/-! ## κ_ω and χ (LCI surfaces) -/
section Canonical
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance arakelovRRPartitionLCITopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P P' : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition
    C.toProjectiveFlatRelativeCurve w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity
    C.toProjectiveFlatRelativeCurve w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅
    omegaAdj C)

/-- The second residual hypothesis: the ω-defect log ratio is `P`-independent. Its
residue half is `P`-free (`arakelovOriginalOmegaPointCore_partition_independent`); its
Green half is read off the private datum whose core is `actualRRFiniteSheafListPointCore`. -/
abbrev ArakelovOmegaLogRatioPartitionIndependent : Prop :=
  ∀ (p : RR.Prime C.toProjectiveFlatRelativeCurve) (hp : (C.f p.1).asIdeal = ⊥)
    (w : InfinitePlace K) (j),
    actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected
        omega_rel eOmega p hp w j =
      actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P' A hConnected
        omega_rel eOmega p hp w j

variable {C hregular hdim hSmooth P P' A hConnected omega_rel eOmega} in
theorem arakelovTraceAdjunctionDefect_partition_independent
    (hlog : ArakelovOmegaLogRatioPartitionIndependent C hregular hdim hSmooth P P' A hConnected
      omega_rel eOmega)
    (p : RR.Prime C.toProjectiveFlatRelativeCurve) (hp : (C.f p.1).asIdeal = ⊥) :
    actualRRTraceAdjunctionDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp =
      actualRRTraceAdjunctionDefect C hregular hdim hSmooth P' A hConnected
        omega_rel eOmega p hp := by
  unfold actualRRTraceAdjunctionDefect
  simp only [hlog p hp]

variable {C hregular hdim hSmooth P P' A hConnected omega_rel eOmega} in
/-- κ_ω is `P`-independent, given `hcore` and `hlog`. -/
theorem arakelovLineBundleCanonicalPairing_partition_independent
    (hcore : ArakelovPointCorePartitionIndependent C.toProjectiveFlatRelativeCurve hregular hdim
      hSmooth P P' A hConnected)
    (hlog : ArakelovOmegaLogRatioPartitionIndependent C hregular hdim hSmooth P P' A hConnected
      omega_rel eOmega)
    (D : RR.Divisor C.toProjectiveFlatRelativeCurve) :
    actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hConnected
        omega_rel eOmega D =
      actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P' A hConnected
        omega_rel eOmega D := by
  have hδ : ∀ p, actualRRPrimeTraceDefect C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p =
      actualRRPrimeTraceDefect C hregular hdim hSmooth P' A hConnected omega_rel eOmega p := by
    intro p
    unfold actualRRPrimeTraceDefect
    split_ifs with hp
    · exact arakelovTraceAdjunctionDefect_partition_independent hlog p hp
    · rfl
  unfold actualRRLineBundleCanonicalPairing
  rw [arakelovIntersection_partition_independent hcore]
  simp only [hδ]

variable (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding
      (complexLine C.toProjectiveFlatRelativeCurve w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))

include hGI in
/-- By RR at `P` and at `P'`: χ(D) depends on `P` only through D·D and κ_ω(D). -/
theorem arakelovGreenHaarChi_partition_independent_of_pairing
    (D : RR.Divisor C.toProjectiveFlatRelativeCurve)
    (hI : (actualRRIntersection C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
        P A hConnected).pair D D =
      (actualRRIntersection C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
        P' A hConnected).pair D D)
    (hκ : actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hConnected
        omega_rel eOmega D =
      actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P' A hConnected
        omega_rel eOmega D) :
    actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
        P A hConnected ν0 hν0Hom hν0Pos D =
      actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
        P' A hConnected ν0 hν0Hom hν0Pos D := by
  have hP := RR.riemannRoch C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel eOmega hGI D
  have hP' := RR.riemannRoch C hregular hdim hSmooth P' A ν0 hν0Hom hν0Pos omega_rel eOmega
    hGI D
  have h0 := arakelovGreenHaarChi_zero_partition_independent C.toProjectiveFlatRelativeCurve
    hregular hdim hSmooth P P' A hConnected ν0 hν0Hom hν0Pos
  rw [hP, hP', ← hI, ← hκ]
  exact congrArg (fun x => _ + x) h0

variable {C hregular hdim hSmooth P P' A hConnected omega_rel eOmega} in
include hGI in
/-- χ(D) is `P`-independent, given `hcore` and `hlog`. -/
theorem arakelovGreenHaarChi_partition_independent
    (hcore : ArakelovPointCorePartitionIndependent C.toProjectiveFlatRelativeCurve hregular hdim
      hSmooth P P' A hConnected)
    (hlog : ArakelovOmegaLogRatioPartitionIndependent C hregular hdim hSmooth P P' A hConnected
      omega_rel eOmega)
    (D : RR.Divisor C.toProjectiveFlatRelativeCurve) :
    actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
        P A hConnected ν0 hν0Hom hν0Pos D =
      actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
        P' A hConnected ν0 hν0Hom hν0Pos D :=
  arakelovGreenHaarChi_partition_independent_of_pairing C hregular hdim hSmooth P P' A
    hConnected omega_rel eOmega ν0 hν0Hom hν0Pos hGI D
    (by rw [arakelovIntersection_partition_independent hcore])
    (arakelovLineBundleCanonicalPairing_partition_independent hcore hlog D)

end Canonical

end ArithCoh.Faltings.RiemannRochConstruction
