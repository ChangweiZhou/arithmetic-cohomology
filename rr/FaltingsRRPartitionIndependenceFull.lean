import FaltingsRRPublicNamesUnfold
import FaltingsRRPartitionIndependence

/-! # Unconditional partition independence on the FRR side (roadmap M5(g), arch lane)

Discharges the two residual hypotheses of `FaltingsRRPartitionIndependence`:
`ArakelovPointCorePartitionIndependent` (`arakelovPointCorePartitionIndependent_holds`) and
`ArakelovOmegaLogRatioPartitionIndependent` (`arakelovOmegaLogRatioPartitionIndependent_holds`).
Hence the Arakelov intersection pairing, κ_ω and χ(D) do not depend on the finite frame
partitions `P` (`…_partition_independent_unconditional`).

The partition enters the private point-fibre Green datum (reached through the public names of
`FaltingsRRPublicNamesUnfold`) only through
* the Cartier Green norm coefficient, which is the parameter of the type
  `RR.horizontalGreenDataType` the Green frame/pole datum is chosen from (`Classical.choice`):
  that type is literally equal for `P` and `P'`, so the packed choice is equal
  (`arakelovGreenDataPack_partition_independent`);
* the chart section `(RR.horizontalGreenData …).1`, from which the support chart is chosen
  (`Classical.choose`, through `RR.horizontalSupportCoordinatesOf`): equal by the previous item;
* the multiplicative Green function in the other/all support products (`P`-free by
  `arakelovMultiplicativeGreen_partition_independent`);
* proofs (irrelevant).
The signed datum recursion is then `P`-free by induction.
-/
noncomputable section
set_option autoImplicit false

namespace ArithCoh.Faltings.RiemannRochConstruction
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.SerreLambda
open scoped Classical TensorProduct

/-- `Classical.choice` over a family of types at two equal parameters. -/
theorem arakelovSigma_choice_eq {α : Type} {β : α → Type} {x y : α} (h : x = y)
    (hx : Nonempty (β x)) (hy : Nonempty (β y)) :
    (⟨x, Classical.choice hx⟩ : Sigma β) = ⟨y, Classical.choice hy⟩ := by
  subst h
  rfl

section OnePlace
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance arakelovFullPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance arakelovFullSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (P P' : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

omit [IsIntegral C.X] in
theorem arakelovCartierGreenNormCoefficient_fun_partition_independent :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected =
      complexFibreCartierGreenNormCoefficient C σ hSmooth P' A hConnected := by
  funext q W i a hW r t
  exact arakelovCartierGreenNormCoefficient_partition_independent C σ hSmooth P P' A hConnected
    q W i a hW r t

omit [IsIntegral C.X] in
/-- Extensionality for the point-fibre Green datum. -/
theorem arakelovPointGreenDatum_ext {M : C.X.Modules} {q : ComplexRationalPoint C σ}
    {d d' : RR.PointGreenDatum C σ M q} (h1 : d.coordinate = d'.coordinate)
    (h2 : d.coefficient = d'.coefficient) : d = d' := by
  cases d
  cases d'
  dsimp only [RR.PointGreenDatum.coordinate, RR.PointGreenDatum.coefficient] at h1 h2
  subst h1
  subst h2
  rfl

section Horizontal
variable (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)
local instance arakelovFullHorizontalIntegral :
    IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
  RR.horizontalCartier_isIntegral C hregular hdim p hp

/-- The chosen Green datum, packed with its norm coefficient. -/
abbrev arakelovGreenDataPack (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    Σ c, RR.horizontalGreenDataType C hregular hdim σ hSmooth p hp j c :=
  ⟨_, RR.horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j⟩

/-- The packed chosen Green datum is `P`-independent: the type it is chosen from is. -/
theorem arakelovGreenDataPack_partition_independent
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    arakelovGreenDataPack C hregular hdim σ hSmooth P A hConnected p hp j =
      arakelovGreenDataPack C hregular hdim σ hSmooth P' A hConnected p hp j :=
  arakelovSigma_choice_eq
    (congrFun (arakelovCartierGreenNormCoefficient_fun_partition_independent C σ hSmooth P P' A
      hConnected) (RR.horizontalOrderedPoint C hregular hdim σ p hp j)) _ _

theorem arakelovGreenData_fst_partition_independent
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    (RR.horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j).1 =
      (RR.horizontalGreenData C hregular hdim σ hSmooth P' A hConnected p hp j).1 :=
  congrArg (fun z => z.2.1)
    (arakelovGreenDataPack_partition_independent C hregular hdim σ hSmooth P P' A hConnected p hp j)

/-- The Green coordinates read off a packed datum. -/
def arakelovGreenCoordinatesOf (j : RR.HorizontalSupportIndex C hregular hdim σ p hp)
    (z : Σ c, RR.horizontalGreenDataType C hregular hdim σ hSmooth p hp j c) :
    GeometricComplexPointFibre (RR.horizontalOrderedPoint C hregular hdim σ p hp j).val.ker.toModules
      (RR.horizontalOrderedPoint C hregular hdim σ p hp j).val ≃ₗ[ℂ] ℂ :=
  cartierGeometricPointCoordinates (RR.horizontalOrderedPoint C hregular hdim σ p hp j).val.ker
    ⟨(complexFibre C σ).basicOpen z.2.1, (complexFibreChosenChart C σ hSmooth
      (RR.horizontalOrderedPoint C hregular hdim σ p hp j)).isAffineOpen.basicOpen z.2.1⟩
    z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 (RR.horizontalOrderedPoint C hregular hdim σ p hp j).val
    z.2.2.2.2.2.2.1

/-- The Green pole coefficient read off a packed datum. -/
def arakelovGreenCoefficientOf (j : RR.HorizontalSupportIndex C hregular hdim σ p hp)
    (z : Σ c, RR.horizontalGreenDataType C hregular hdim σ hSmooth p hp j c) : ℝ :=
  z.1 ((complexFibre C σ).basicOpen z.2.1) ((complexFibre C σ).basicOpen_le z.2.1) z.2.1 rfl
    z.2.2.1 z.2.2.2.1 0

theorem arakelovGreenCoordinates_eq_of_pack
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    RR.horizontalGreenCoordinates C hregular hdim σ hSmooth P A hConnected p hp j =
      arakelovGreenCoordinatesOf C hregular hdim σ hSmooth p hp j
        (arakelovGreenDataPack C hregular hdim σ hSmooth P A hConnected p hp j) := rfl

theorem arakelovGreenCoordinates_partition_independent
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    RR.horizontalGreenCoordinates C hregular hdim σ hSmooth P A hConnected p hp j =
      RR.horizontalGreenCoordinates C hregular hdim σ hSmooth P' A hConnected p hp j := by
  rw [arakelovGreenCoordinates_eq_of_pack, arakelovGreenCoordinates_eq_of_pack,
    arakelovGreenDataPack_partition_independent C hregular hdim σ hSmooth P P' A hConnected p hp j]

theorem arakelovGreenCoefficient_eq_of_pack
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    RR.horizontalGreenCoefficient C hregular hdim σ hSmooth P A hConnected p hp j =
      arakelovGreenCoefficientOf C hregular hdim σ hSmooth p hp j
        (arakelovGreenDataPack C hregular hdim σ hSmooth P A hConnected p hp j) := rfl

theorem arakelovGreenCoefficient_partition_independent
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    RR.horizontalGreenCoefficient C hregular hdim σ hSmooth P A hConnected p hp j =
      RR.horizontalGreenCoefficient C hregular hdim σ hSmooth P' A hConnected p hp j := by
  rw [arakelovGreenCoefficient_eq_of_pack, arakelovGreenCoefficient_eq_of_pack,
    arakelovGreenDataPack_partition_independent C hregular hdim σ hSmooth P P' A hConnected p hp j]

theorem arakelovOtherGreenProduct_partition_independent
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    RR.horizontalOtherGreenProduct C hregular hdim σ hSmooth P A hConnected p hp j =
      RR.horizontalOtherGreenProduct C hregular hdim σ hSmooth P' A hConnected p hp j := by
  rw [RR.horizontalOtherGreenProduct_eq, RR.horizontalOtherGreenProduct_eq]
  simp only [arakelovMultiplicativeGreen_partition_independent C σ hSmooth P P' A hConnected]

theorem arakelovAllGreenProduct_partition_independent (q : ComplexRationalPoint C σ) :
    RR.horizontalAllGreenProduct C hregular hdim σ hSmooth P A hConnected p hp q =
      RR.horizontalAllGreenProduct C hregular hdim σ hSmooth P' A hConnected p hp q := by
  rw [RR.horizontalAllGreenProduct_eq, RR.horizontalAllGreenProduct_eq]
  simp only [arakelovMultiplicativeGreen_partition_independent C σ hSmooth P P' A hConnected]

/-- The selected support coordinate only sees the chart section and the chart family. -/
theorem arakelovSupportCoordinatesOf_congr
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp)
    (X X' : ComplexFibreChartSectionRing C σ hSmooth (RR.horizontalOrderedPoint C hregular hdim σ p hp j))
    (hXX : X = X')
    (hX : Set.range (RR.horizontalOrderedPoint C hregular hdim σ p hp j).val ⊆
      ((complexFibre C σ).basicOpen X : Set (complexFibre C σ)))
    (hX' : Set.range (RR.horizontalOrderedPoint C hregular hdim σ p hp j).val ⊆
      ((complexFibre C σ).basicOpen X' : Set (complexFibre C σ)))
    (F : RR.horizontalSupportChartFamily C hregular hdim σ hSmooth p hp j X)
    (F' : RR.horizontalSupportChartFamily C hregular hdim σ hSmooth p hp j X')
    (hF : ∀ U hU e W hAway hWG hqW,
      F U hU e W hAway hWG hqW = F' U hU e W hAway (hXX ▸ hWG) hqW) :
    RR.horizontalSupportCoordinatesOf C hregular hdim σ hSmooth p hp j X hX F =
      RR.horizontalSupportCoordinatesOf C hregular hdim σ hSmooth p hp j X' hX' F' := by
  subst hXX
  have hFF : F = F' := funext fun U => funext fun hU => funext fun e => funext fun W =>
    funext fun hAway => funext fun hWG => funext fun hqW => hF U hU e W hAway hWG hqW
  subst hFF
  rfl

theorem arakelovSupportChartCoordinates_partition_independent
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    ∀ U hU e W hAway hWG hqW,
      RR.horizontalSupportChartCoordinates C hregular hdim σ hSmooth P A hConnected p hp j
          U hU e W hAway hWG hqW =
        RR.horizontalSupportChartCoordinates C hregular hdim σ hSmooth P' A hConnected p hp j
          U hU e W hAway
          ((arakelovGreenData_fst_partition_independent C hregular hdim σ hSmooth P P' A
            hConnected p hp j) ▸ hWG) hqW := by
  intro U hU e W hAway hWG hqW
  have hc := arakelovGreenCoordinates_partition_independent C hregular hdim σ hSmooth P P' A
    hConnected p hp j
  unfold RR.horizontalGreenCoordinates at hc
  unfold RR.horizontalSupportChartCoordinates
  rw [RR.horizontalSupportAtChart_eq_1, RR.horizontalSupportAtChart_eq_1]
  beta_reduce
  rw [hc]

theorem arakelovSupportCoordinates_partition_independent
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    RR.horizontalSupportCoordinates C hregular hdim σ hSmooth P A hConnected p hp j =
      RR.horizontalSupportCoordinates C hregular hdim σ hSmooth P' A hConnected p hp j := by
  rw [RR.horizontalSupportCoordinates_eq, RR.horizontalSupportCoordinates_eq]
  unfold RR.horizontalSupportCoordinatesAt
  exact arakelovSupportCoordinatesOf_congr C hregular hdim σ hSmooth p hp j _ _
    (arakelovGreenData_fst_partition_independent C hregular hdim σ hSmooth P P' A hConnected p hp j)
    _ _ _ _
    (arakelovSupportChartCoordinates_partition_independent C hregular hdim σ hSmooth P P' A
      hConnected p hp j)

theorem arakelovSupportPointGreenDatum_partition_independent
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    RR.horizontalSupportPointGreenDatum C hregular hdim σ hSmooth P A hConnected p hp j =
      RR.horizontalSupportPointGreenDatum C hregular hdim σ hSmooth P' A hConnected p hp j := by
  apply arakelovPointGreenDatum_ext
  · rw [RR.horizontalSupportPointGreenDatum_coordinate,
      RR.horizontalSupportPointGreenDatum_coordinate]
    exact arakelovSupportCoordinates_partition_independent C hregular hdim σ hSmooth P P' A
      hConnected p hp j
  · rw [RR.horizontalSupportPointGreenDatum_coefficient,
      RR.horizontalSupportPointGreenDatum_coefficient,
      arakelovGreenCoefficient_partition_independent C hregular hdim σ hSmooth P P' A hConnected
        p hp j,
      arakelovOtherGreenProduct_partition_independent C hregular hdim σ hSmooth P P' A hConnected
        p hp j]

theorem arakelovHorizontalNegativePointGreenDatum_partition_independent
    (q : ComplexRationalPoint C σ) :
    RR.horizontalNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p hp q =
      RR.horizontalNegativePointGreenDatum C hregular hdim σ hSmooth P' A hConnected p hp q := by
  have hs := arakelovSupportPointGreenDatum_partition_independent C hregular hdim σ hSmooth P P'
    A hConnected p hp
  have ha := arakelovAllGreenProduct_partition_independent C hregular hdim σ hSmooth P P' A
    hConnected p hp q
  unfold RR.horizontalSupportPointGreenDatum at hs
  unfold RR.horizontalAllGreenProduct at ha
  unfold RR.horizontalNegativePointGreenDatum
  rw [RR.horizontalNegativePointGreenDatum_eq_1, RR.horizontalNegativePointGreenDatum_eq_1]
  simp only [hs, ha]

end Horizontal

section Signed
variable (p : RR.Prime C)

theorem arakelovPrimeNegativePointGreenDatum_partition_independent
    (q : ComplexRationalPoint C σ) :
    RR.primeNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q =
      RR.primeNegativePointGreenDatum C hregular hdim σ hSmooth P' A hConnected p q := by
  have hh := fun hp => arakelovHorizontalNegativePointGreenDatum_partition_independent C hregular
    hdim σ hSmooth P P' A hConnected p hp q
  unfold RR.horizontalNegativePointGreenDatum at hh
  unfold RR.primeNegativePointGreenDatum
  rw [RR.primeNegativePointGreenDatum_eq_1, RR.primeNegativePointGreenDatum_eq_1]
  simp only [hh]

theorem arakelovPrimePositivePointGreenDatum_partition_independent
    (q : ComplexRationalPoint C σ) :
    RR.primePositivePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q =
      RR.primePositivePointGreenDatum C hregular hdim σ hSmooth P' A hConnected p q := by
  have hn := arakelovPrimeNegativePointGreenDatum_partition_independent C hregular hdim σ hSmooth
    P P' A hConnected p q
  unfold RR.primeNegativePointGreenDatum at hn
  unfold RR.primePositivePointGreenDatum
  rw [RR.primePositivePointGreenDatum_eq_1, RR.primePositivePointGreenDatum_eq_1]
  simp only [hn]

theorem arakelovPrimePowerPointGreenDatum_partition_independent (positive : Bool) (n : ℕ)
    (q : ComplexRationalPoint C σ) :
    RR.primePowerPointGreenDatum C hregular hdim σ hSmooth P A hConnected p positive n q =
      RR.primePowerPointGreenDatum C hregular hdim σ hSmooth P' A hConnected p positive n q := by
  induction n generalizing q with
  | zero =>
    unfold RR.primePowerPointGreenDatum
    rw [RR.primePowerPointGreenDatum_eq_1, RR.primePowerPointGreenDatum_eq_1]
  | succ n ih =>
    have hn := fun q => arakelovPrimeNegativePointGreenDatum_partition_independent C hregular hdim
      σ hSmooth P P' A hConnected p q
    have hq := fun q => arakelovPrimePositivePointGreenDatum_partition_independent C hregular hdim
      σ hSmooth P P' A hConnected p q
    unfold RR.primeNegativePointGreenDatum at hn
    unfold RR.primePositivePointGreenDatum at hq
    unfold RR.primePowerPointGreenDatum at ih
    unfold RR.primePowerPointGreenDatum
    rw [RR.primePowerPointGreenDatum_eq_2, RR.primePowerPointGreenDatum_eq_2]
    simp only [ih, hn, hq]

theorem arakelovIntegerPrimePointGreenDatum_partition_independent (z : ℤ)
    (q : ComplexRationalPoint C σ) :
    RR.integerPrimePointGreenDatum C hregular hdim σ hSmooth P A hConnected p z q =
      RR.integerPrimePointGreenDatum C hregular hdim σ hSmooth P' A hConnected p z q := by
  cases z with
  | ofNat n =>
    have h := arakelovPrimePowerPointGreenDatum_partition_independent C hregular hdim σ hSmooth
      P P' A hConnected p true n q
    unfold RR.primePowerPointGreenDatum at h
    unfold RR.integerPrimePointGreenDatum
    rw [RR.integerPrimePointGreenDatum_eq_1, RR.integerPrimePointGreenDatum_eq_1]
    exact h
  | negSucc n =>
    have h := arakelovPrimePowerPointGreenDatum_partition_independent C hregular hdim σ hSmooth
      P P' A hConnected p false (n + 1) q
    unfold RR.primePowerPointGreenDatum at h
    unfold RR.integerPrimePointGreenDatum
    rw [RR.integerPrimePointGreenDatum_eq_2, RR.integerPrimePointGreenDatum_eq_2]
    exact h

end Signed

/-- **The point-fibre Green datum of `O(D)` does not depend on the partition.** -/
theorem arakelovFiniteSheafListPointGreenDatum_partition_independent (d : RR.Prime C →₀ ℤ)
    (ps : List (RR.Prime C)) (q : ComplexRationalPoint C σ) :
    RR.finiteSheafListPointGreenDatum C hregular hdim σ hSmooth P A hConnected d ps q =
      RR.finiteSheafListPointGreenDatum C hregular hdim σ hSmooth P' A hConnected d ps q := by
  induction ps with
  | nil =>
    unfold RR.finiteSheafListPointGreenDatum
    rw [RR.finiteSheafListPointGreenDatum_eq_1, RR.finiteSheafListPointGreenDatum_eq_1]
  | cons p ps ih =>
    have h := arakelovIntegerPrimePointGreenDatum_partition_independent C hregular hdim σ hSmooth
      P P' A hConnected p (d p) q
    unfold RR.integerPrimePointGreenDatum at h
    unfold RR.finiteSheafListPointGreenDatum at ih
    unfold RR.finiteSheafListPointGreenDatum
    rw [RR.finiteSheafListPointGreenDatum_eq_2, RR.finiteSheafListPointGreenDatum_eq_2, h, ih]

end OnePlace

/-! ## The two residual hypotheses hold -/
section Places
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance arakelovFullPlaceTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P P' : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- `hcore` holds: the point-fibre Green core is `P`-independent. -/
theorem arakelovPointCorePartitionIndependent_holds :
    ArakelovPointCorePartitionIndependent C hregular hdim hSmooth P P' A hConnected := by
  intro w d ps q
  have h := arakelovFiniteSheafListPointGreenDatum_partition_independent C hregular hdim
    w.embedding hSmooth (P w) (P' w) (A w) (hConnected w) d ps q
  unfold RR.finiteSheafListPointGreenDatum at h
  unfold actualRRFiniteSheafListPointCore
  rw [h]

/-- **The Arakelov intersection pairing does not depend on the partition.** -/
theorem arakelovIntersection_partition_independent_unconditional :
    actualRRIntersection C hregular hdim hSmooth P A hConnected =
      actualRRIntersection C hregular hdim hSmooth P' A hConnected :=
  arakelovIntersection_partition_independent
    (arakelovPointCorePartitionIndependent_holds C hregular hdim hSmooth P P' A hConnected)

end Places

section Canonical
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance arakelovFullLCITopology (w : InfinitePlace K) :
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

/-- `hlog` holds: the ω-defect log ratio is `P`-independent. -/
theorem arakelovOmegaLogRatioPartitionIndependent_holds :
    ArakelovOmegaLogRatioPartitionIndependent C hregular hdim hSmooth P P' A hConnected
      omega_rel eOmega := by
  intro p hp w j
  haveI : IsIntegral (RR.horizontalCartier C.toProjectiveFlatRelativeCurve hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C.toProjectiveFlatRelativeCurve hregular hdim p hp
  have h := fun q => arakelovFiniteSheafListPointGreenDatum_partition_independent
    C.toProjectiveFlatRelativeCurve hregular hdim w.embedding hSmooth (P w) (P' w) (A w)
    (hConnected w) omega_rel.1 omega_rel.1.support.toList q
  unfold RR.finiteSheafListPointGreenDatum at h
  unfold actualRROmegaGreenResidueLogRatio
  simp only [h, arakelovOriginalOmegaPointCore_partition_independent C
    (RR.horizontalCartier C.toProjectiveFlatRelativeCurve hregular hdim p hp) w.embedding hSmooth j
    (P w) (P' w) (A w) (hConnected w)]

/-- **κ_ω does not depend on the partition.** -/
theorem arakelovLineBundleCanonicalPairing_partition_independent_unconditional
    (D : RR.Divisor C.toProjectiveFlatRelativeCurve) :
    actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hConnected
        omega_rel eOmega D =
      actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P' A hConnected
        omega_rel eOmega D :=
  arakelovLineBundleCanonicalPairing_partition_independent
    (arakelovPointCorePartitionIndependent_holds C.toProjectiveFlatRelativeCurve hregular hdim
      hSmooth P P' A hConnected)
    (arakelovOmegaLogRatioPartitionIndependent_holds C hregular hdim hSmooth P P' A hConnected
      omega_rel eOmega) D

variable (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding
      (complexLine C.toProjectiveFlatRelativeCurve w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))

include hGI omega_rel eOmega in
/-- **χ(D) does not depend on the partition.** -/
theorem arakelovGreenHaarChi_partition_independent_unconditional
    (D : RR.Divisor C.toProjectiveFlatRelativeCurve) :
    actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
        P A hConnected ν0 hν0Hom hν0Pos D =
      actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
        P' A hConnected ν0 hν0Hom hν0Pos D :=
  arakelovGreenHaarChi_partition_independent ν0 hν0Hom hν0Pos hGI
    (arakelovPointCorePartitionIndependent_holds C.toProjectiveFlatRelativeCurve hregular hdim
      hSmooth P P' A hConnected)
    (arakelovOmegaLogRatioPartitionIndependent_holds C hregular hdim hSmooth P P' A hConnected
      omega_rel eOmega) D

end Canonical
end ArithCoh.Faltings.RiemannRochConstruction
