import FaltingsRRActualFiniteSignedNorm
import FaltingsRRActualHorizontalExteriorSquare
import FaltingsRRActualRestrictionGreenFrame
import RequestProject.Faltings.OriginalInsertionHaarChiNormLineFinite
import RequestProject.Faltings.OriginalInsertionRowDeterminantCoordinates
import RequestProject.Faltings.OriginalInsertionWeightedDeterminant
import RequestProject.Faltings.OriginalHaarPointFrames
import Mathlib.Tactic.Linarith

/-! SOURCE-ONLY APPLICATION CANDIDATE; NOT COMPILED OR ACCEPTED.
The functions below are the literal signed-power/head terms of finite-norm06,
not new norm inputs. Their raw arithmetic chi readback is a direct application
of the retained original theorem, with both torsion cardinalities unchanged.

`actualRRHorizontalHeadScalarProduct` names the precise remaining local
application proposition. It is deliberately a proposition, NOT a theorem or
an axiom: the source does not pretend the original quotient-exterior / finite
Gram norm comparison has already been composed. Its common unit insertion is
essential because the suffix metrics contain reciprocal off-diagonal Green
factors. No bare direct-sum isometry is asserted. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration ArithCoh.SerreLambda
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "headLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headFiniteReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (headLines% actualRRPrime) C
local notation "Tail[" d "," ps "]" =>
  (headLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "Pow[" p "," s "," n "]" =>
  (headLines% actualRRPrimePower) C hregular hdim p s n

/-- The upper member of one actual signed-power insertion row. For a positive
step it is Q tensor M; for a negative step it is M. -/
def actualRRHorizontalHeadUpperLine (p : Prime) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) : C.X.Modules :=
  let M := sheafTensor (Pow[p,positive,n]) (Tail[d,ps])
  match positive with
  | false => M
  | true => sheafTensor ((headLines% actualRRPrimePositive) C hregular hdim p) M

theorem actualRRHorizontalHeadUpperLine_rank (p : Prime) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    LocallyRankOne (actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n) := by
  have hM := sheafTensor_locallyRankOne _ _
    ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n)
    ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)
  cases positive with
  | false => exact hM
  | true =>
    exact sheafTensor_locallyRankOne _ _
      ((headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hM

section Pointwise
variable (σ : K →+* ℂ)
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))
local instance : EnoughInjectives (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives (TopCat.of (Spec (CommRingCat.of ℂ)))
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "φ" => baseHom (complexFibreMap C σ)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (ν0 : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ (c : ℂ) x, ν0 (c • x) = ‖c‖ * ν0 x)
  (hν0Pos : ∀ x, x ≠ 0 → 0 < ν0 x)

/-- Exact packet at the fixed power/tail stage. There is no norm parameter on M. -/
def actualRRHorizontalPowerTailPacket (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (positive : Bool) (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :=
  (headNorm% actualRRHorizontalPowerTailNorm) C σ hSmooth P A hConnected hregular hdim
    p hp positive d ps
    ((headNorm% actualRRFiniteSignedNormList) C σ hSmooth P A hConnected hregular hdim
      ν0 hν0Hom hν0Pos d ps) n

/-- The original Green core on the actual head upper line, with the SAME
associator used in the signed determinant norm construction. -/
def actualRRHorizontalHeadUpperCore (p : Prime) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ)
    (q : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre
      (complexLine C σ (actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n))
      q.val) := by
  cases positive with
  | false =>
    exact actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected
      p false n d ps q
  | true =>
      let Q := (headLines% actualRRPrimePositive) C hregular hdim p
      let R := Pow[p,true,n]
      let hQ := (headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
      let hR := (headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n
      let hT := (headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
      let J := tensorAssocLineIso Q R (Tail[d,ps]) hQ hR hT
      exact coreWeightedHermitian
        (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
          ((Scheme.Modules.pullback q.val).mapIso ((PB).mapIso J.symm))).toLinearEquiv)
        (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected
          p true (n + 1) d ps q) 1 zero_lt_one

/-- The positive branch of the actual computed norm above the insertion row. -/
def actualRRHorizontalHeadUpperPacketTrue (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    (headNorm% actualRRNormPacket) C σ (complexLine C σ
      (actualRRHorizontalHeadUpperLine C hregular hdim p true d ps n)) :=
  (headNorm% actualRRHorizontalPositiveNorm) C σ hSmooth P A hConnected
    hregular hdim p hp (sheafTensor (Pow[p,true,n]) (Tail[d,ps]))
    (sheafTensor_locallyRankOne _ _
      ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
      ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))
    (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected p true d ps n)
    (actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp true d ps n)

/-- The actual computed norm above the original insertion row. -/
def actualRRHorizontalHeadUpperPacket (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (positive : Bool) (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    (headNorm% actualRRNormPacket) C σ (complexLine C σ
      (actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n)) :=
  match positive with
  | false => actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp false d ps n
  | true => actualRRHorizontalHeadUpperPacketTrue C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp d ps n

/-- The negative branch of the actual lower norm (actual κ-derived λ map). -/
def actualRRHorizontalHeadLowerPacketFalse (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    (headNorm% actualRRNormPacket) C σ (complexLine C σ
      (twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι
        (actualRRHorizontalHeadUpperLine C hregular hdim p false d ps n))) :=
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  (headNorm% actualRRPullNorm) C σ
    (arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E
      (sheafTensor (Pow[p,false,n]) (Tail[d,ps]))
      (sheafTensor_locallyRankOne _ _
        ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
        ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)))
    ((headNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected
      (complexLine C σ (sheafTensor (Pow[p,false,n]) (Tail[d,ps])))
      (complexLine_locallyRankOne C σ (sheafTensor (Pow[p,false,n]) (Tail[d,ps]))
        (sheafTensor_locallyRankOne _ _
          ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
          ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)))
      (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected
        p false d ps n)
      (actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
        ν0 hν0Hom hν0Pos p hp false d ps n)
      (primeHorizontalOrderedPoints C E σ)
      ((headOrdered% primeHorizontalOrderedPoints_nodup) C E σ))

/-- The positive branch of the actual lower norm (original cancellation). -/
def actualRRHorizontalHeadLowerPacketTrue (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    (headNorm% actualRRNormPacket) C σ (complexLine C σ
      (twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι
        (actualRRHorizontalHeadUpperLine C hregular hdim p true d ps n))) :=
  (headNorm% actualRRPullNorm) C σ
    (determinantEquiv (φ) ((PB).mapIso
      ((headCancel% actualRRPositiveCancellation) C hregular hdim p
        (sheafTensor (Pow[p,true,n]) (Tail[d,ps]))
        (sheafTensor_locallyRankOne _ _
          ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
          ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)))))
    (actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp true d ps n)

/-- The actual lower norm, on the ORIGINAL twistDown member of the same row.
Positive uses original cancellation; negative uses the actual κ-derived λ map.
No norm equality between independently chosen data is assumed. -/
def actualRRHorizontalHeadLowerPacket (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (positive : Bool) (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    (headNorm% actualRRNormPacket) C σ (complexLine C σ
      (twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι
        (actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n))) :=
  match positive with
  | false => actualRRHorizontalHeadLowerPacketFalse C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp d ps n
  | true => actualRRHorizontalHeadLowerPacketTrue C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp d ps n

/-- The one common unit insertion. Its suffix metric is retained rather than
replacing it with the bare unit direct-sum fibre norm. -/
def actualRRHorizontalUnitLowerPacket (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) :
    (headNorm% actualRRNormPacket) C σ (complexLine C σ
      (twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι
        (SheafOfModules.unit C.X.ringCatSheaf))) :=
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  (headNorm% actualRRPullNorm) C σ
    (arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E
      (SheafOfModules.unit C.X.ringCatSheaf) ((headLines% actualRRUnit_locallyRankOne) C))
    ((headNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected
      (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))
      (complexLine_locallyRankOne C σ (SheafOfModules.unit C.X.ringCatSheaf)
        ((headLines% actualRRUnit_locallyRankOne) C))
      (actualRRUnitGreenCore C σ)
      (⟨ν0, hν0Hom, hν0Pos⟩ : (headNorm% actualRRNormPacket) C σ
        (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)))
      (primeHorizontalOrderedPoints C E σ)
      ((headOrdered% primeHorizontalOrderedPoints_nodup) C E σ))

/-- The canonical numerator frame on the exact intermediate head carrier.
This is the same original evaluation/Gram recipe as the actual-D restriction
metric, specialized to the already computed head core. -/
def actualRRHorizontalHeadRestrictionFrameNorm
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) : ℝ := by
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
  letI : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) := Fintype.ofFinite _
  let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
  let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
  let b := originalSupportedCanonicalPointBasis C E N hN σ
  let G : Matrix (Fin (originalSupportedCanonicalDetData C E N hN).rank)
      (Fin (originalSupportedCanonicalDetData C E N hN).rank) ℂ := fun k l => ∑ j,
    (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected
      p positive d ps n (primeHorizontalOriginalPoint C E σ j)).inner
      (actualRRRestrictionPointEvaluation C E σ N j (b k))
      (actualRRRestrictionPointEvaluation C E σ N j (b l))
  exact Real.sqrt (Matrix.det G).re

set_option cleanup.letToHave false in
/-- EXACT OPEN APPLICATION, not a supplied premise and not a proved theorem.
The exterior square, scalar-extension row coordinates, ordered norm telescope,
and canonical Q frame change must prove this equality on the actual data.
The unit cross-multiplication cancels the same reciprocal Green factors. -/
def actualRRHorizontalHeadScalarProduct
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) : Prop :=
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
  let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
  let U := SheafOfModules.unit C.X.ringCatSheaf
  let hU := (headLines% actualRRUnit_locallyRankOne) C
  let ηA := actualRRHorizontalHeadLowerPacket C hregular hdim σ hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp positive d ps n
  let ηB := actualRRHorizontalHeadUpperPacket C hregular hdim σ hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp positive d ps n
  let ηAU := actualRRHorizontalUnitLowerPacket C hregular hdim σ hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp
  let volB := (headHaar% originalPointVolumeElement) C N hN σ
  let volA := (headHaar% originalPointVolumeElement) C (twistDown E.ι N)
    (locallyRankOne_twistDown E.ι N E.cartier hN) σ
  let volBU := (headHaar% originalPointVolumeElement) C U hU σ
  let volAU := (headHaar% originalPointVolumeElement) C (twistDown E.ι U)
    (locallyRankOne_twistDown E.ι U E.cartier hU) σ
  ‖σ (originalInsertionGenericRowScalar C E N hN)‖ * ηB.val volB * ηAU.val volAU *
      ‖σ (originalSupportedUnitBasisChangeScalar C E)‖ *
      actualRRRestrictionUnitFrameNorm C E σ =
    ‖σ (originalInsertionGenericRowScalar C E U hU)‖ * ν0 volBU * ηA.val volA *
      ‖σ (originalSupportedBasisChangeScalar C E N hN)‖ *
      actualRRHorizontalHeadRestrictionFrameNorm C hregular hdim σ hSmooth P A hConnected
        p hp positive d ps n
end Pointwise

section AllPlaces
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding
    (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)

/-- Literal original torsion-bearing chi readback on the computed signed head.
No arbitrary νA, νB or isometry premise is accepted by this declaration. -/
def actualRRHorizontalHeadHaar_readback
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :=
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
  let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
  let ηA := fun w : InfinitePlace K => actualRRHorizontalHeadLowerPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
  let ηB := fun w : InfinitePlace K => actualRRHorizontalHeadUpperPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
  originalPointNormHaarChi_insertion_normLine_finite C E N hN
    (fun w => (ηA w).val) (fun w => (ηB w).val)
    (fun w => (ηA w).property.2) (fun w => (ηB w).property.2)

/-- The common unit row is read back with exactly its computed down norm,
not a discarded unit determinant frame. This is the finiteE constant row. -/
def actualRRHorizontalUnitHaar_readback
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) :=
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  let U := SheafOfModules.unit C.X.ringCatSheaf
  let hU := (headLines% actualRRUnit_locallyRankOne) C
  let ηAU := fun w : InfinitePlace K => actualRRHorizontalUnitLowerPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp
  originalPointNormHaarChi_insertion_normLine_finite C E U hU
    (fun w => (ηAU w).val) ν0 (fun w => (ηAU w).property.2) hν0Pos

set_option maxHeartbeats 1000000 in
/-- Exact relative head/unit readback after replacing BOTH retained Haar
multipliers by the weighted norms of their own original three-row scalars.
This is already a consequence of the existing arithmetic formulas. The
remaining scalar-product proposition above cancels precisely the last five
terms into the canonical numerator/unit norm-line logarithmic scale. -/
def actualRRHorizontalHeadHaar_relative_readback
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :=
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
  let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
  let U := SheafOfModules.unit C.X.ringCatSheaf
  let hU := (headLines% actualRRUnit_locallyRankOne) C
  let hAN := locallyRankOne_twistDown E.ι N E.cartier hN
  let hAU := locallyRankOne_twistDown E.ι U E.cartier hU
  let ηA := fun w : InfinitePlace K => actualRRHorizontalHeadLowerPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
  let ηB := fun w : InfinitePlace K => actualRRHorizontalHeadUpperPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
  let ηAU := fun w : InfinitePlace K => actualRRHorizontalUnitLowerPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp
  let νA := fun w => (ηA w).val
  let νB := fun w => (ηB w).val
  let νAU := fun w => (ηAU w).val
  let SN : ℝ := ∏ w : InfinitePlace K,
    ‖w.embedding (originalInsertionGenericRowScalar C E N hN)‖ ^ w.mult
  let SU : ℝ := ∏ w : InfinitePlace K,
    ‖w.embedding (originalInsertionGenericRowScalar C E U hU)‖ ^ w.mult
  let cNorm : ℝ := ∏ w : InfinitePlace K,
    (w (originalSupportedNormLineBasisChangeScalar C E N hN)) ^ w.mult
  let dN := (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
      (νB w ((headHaar% originalPointVolumeElement) C N hN w.embedding))) -
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
      (νA w ((headHaar% originalPointVolumeElement) C (twistDown E.ι N) hAN w.embedding))
  let dU := (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
      (ν0 w ((headHaar% originalPointVolumeElement) C U hU w.embedding))) -
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
      (νAU w ((headHaar% originalPointVolumeElement) C (twistDown E.ι U) hAU w.embedding))
  have hNread := originalPointNormHaarChi_insertion_normLine_finite C E N hN νA νB
    (fun w => (ηA w).property.2) (fun w => (ηB w).property.2)
  have hUread := originalPointNormHaarChi_insertion_finite C E U hU νAU ν0
    (fun w => (ηAU w).property.2) hν0Pos
  have hsN : SN = (headFiniteReadback% originalInsertionHaarFactor) C E N hN :=
    originalInsertionGenericRowScalar_weightedNorm C E N hN
  have hsU : SU = (headFiniteReadback% originalInsertionHaarFactor) C E U hU :=
    originalInsertionGenericRowScalar_weightedNorm C E U hU
  show
    ((headHaar% originalPointNormHaarChi) C N hN νB -
      (headHaar% originalPointNormHaarChi) C (twistDown E.ι N) hAN νA) -
    ((headHaar% originalPointNormHaarChi) C U hU ν0 -
      (headHaar% originalPointNormHaarChi) C (twistDown E.ι U) hAU νAU) =
      -Real.log (FractionalIdeal.absNorm
        (ActualRR.fractionalCoordinates (originalSupportedNormLineCanonicalLattice C E N hN) :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ) +
        Real.log cNorm - Real.log SN + Real.log SU - dN + dU from by
    rw [← hsN] at hNread
    rw [← hsU] at hUread
    change _ = -Real.log SU - Real.log (FractionalIdeal.absNorm
      (ActualRR.fractionalCoordinates (originalSupportedUnitQDetData C E).lattice :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) - dU at hUread
    change _ = -Real.log (FractionalIdeal.absNorm
      (ActualRR.fractionalCoordinates (originalSupportedNormLineCanonicalLattice C E N hN) :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) -
      Real.log (FractionalIdeal.absNorm
        (ActualRR.fractionalCoordinates (originalSupportedUnitQDetData C E).lattice :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ) + Real.log cNorm - Real.log SN - dN at hNread
    linarith only [hNread, hUread]

end AllPlaces
end ArithCoh.Faltings.RiemannRochConstruction
