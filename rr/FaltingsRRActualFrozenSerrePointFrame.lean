import FaltingsRRActualFrozenCorrectionCoefficient
import FaltingsRRActualCanonicalGreenResidueVector
import RequestProject.Archimedean.OriginalAdjunctionTensorCover
import RequestProject.Archimedean.OriginalTensorPullbackNormalization

/-! SOURCE ONLY / UNCOMPILED. The geometric point receiver for the actual
corrected common Ext class. Its frame is the original atlas-k normal frame,
the original omegaPN point-chart frame, and the SAME evaluation-normalized
inverse Green ideal frame. It is not defined through a residue trace or the
raw point-wedge vector. Auxiliary scalar coordinates occur only inside the
existing coordinate-independent Gamma tensor comparison. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "greenResidueLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedSupportCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResiduePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalLocalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
local macro "frozenConeData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "rowCoordinateCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (greenResidueLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (greenResidueLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (greenResidueLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "I" => (greenResidueLines% actualRRPrimeNegative) C₀ p
local notation "Pp" => (greenResidueLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (greenResidueLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "dI[" q "]" => (greenResidueDatum% actualRRPrimeNegativePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "dP[" q "]" => (greenResidueDatum% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "q[" j "]" => (greenResidueOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j


variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((greenResidueLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "dG" => (greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
  (hConnected := hConnected)
local notation "UG" => (complexFibre C₀ w.embedding).basicOpen (dG).1
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local instance frozenGreenEmbeddingClosed : IsClosedImmersion iσ :=
  complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
local notation "xj" => (q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
variable (k : C.regularImmersion.ι)
  (hk : complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) ((q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
variable (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected))).1))
  (hqW : Set.range (q[j]).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))


local notation "B" => (Pσ).presheaf.stalk (iσ xj)
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "t" => actualRRFrozenGreenAmbientStalkLift
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW
local notation "tG" => actualRRFrozenGreenEquationGerm
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW


local notation "F" => actualRRFrozenAppendedStalkEquationsAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW
local notation "l" => actualRRFrozenPointLinearFamily C hregular hdim w p hp j


open CategoryTheory.Abelian ArithCoh.Faltings.RRExtraEquation
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "m" => IsLocalRing.maximalIdeal B
local notation "hl" => actualRRFrozenPointLinearFamily_regular C hregular hdim w p hp j
local notation "hlI" => actualRRFrozenPointLinearFamily_ideal C hregular hdim w p hp j
local notation "hF[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_regular
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "hFI[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_ideal
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "A[" hW "]" => actualRRFrozenPointEquationMatrixAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW


open CategoryTheory.Limits
local notation "R" => (Xσ).presheaf.stalk xj
local notation "ρ" => ((iσ).stalkMap xj).hom
local instance : Algebra B R := (ρ).toAlgebra
local notation "Res" => ModuleCat.restrictScalars ρ
local notation "J" => RingHom.ker ρ
local notation "hf" => actualRRFrozenOriginalStalkEquationsAt_regular
  C hregular hdim w p hp j k hk
local notation "hfJ" => actualRRFrozenOriginalStalkEquationsAt_ideal
  C hregular hdim w p hp j k hk
local notation "S" => actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j
local notation "hS" => actualRRFrozenCorrectionCartierRow_shortExact C hregular hdim w p hp j
variable (hW : IsAffineOpen W)
local notation "T" => cartierRow F
local notation "hT" => cartierRow_shortExact F hF[hW]


open ArithCoh.Geom ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.OriginalAdjunctionTensorCover
local notation "i₀" => (frozenConeData% originalPointChart) C E w.embedding j₀
local notation "V" => originalTensorCover C (k,i₀)
local notation "qπ" => (q[j]).val ≫ complexFibreι C₀ w.embedding
local notation "N" => arithmeticNormalDeterminant C
local notation "O" => arithmeticAmbientCanonical C
local notation "ω" => omegaAdj C
local notation "Iinv" => lineInverse (immersionIdealSheaf (E).ι) (E).cartier
local notation "SI" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "Fibre[" M "]" => GeometricComplexPointFibre (complexLine C₀ w.embedding M) (q[j]).val

/-- Both retained arithmetic frames are defined at the SAME point. The
normal-chart membership is the supplied original atlas witness, whereas the
projective membership is the original point-augmentation witness. -/
theorem actualRRFrozenSerreOriginalFrame_mem : ⊤ ≤ qπ ⁻¹ᵁ V := by
  intro x hx
  constructor
  · have hx' : x = IsLocalRing.closedPoint (CommRingCat.of ℂ) := Subsingleton.elim _ _
    rw [hx']
    change C.embedding (complexFibreι C₀ w.embedding xj) ∈ C.regularImmersion.U k
    have hs := congrArg (fun g => g xj)
      (complexFibreProjectiveEmbedding_projection C₀ w.embedding)
    simpa only [Scheme.Hom.comp_apply] using hs ▸ hk
  · have hm := (frozenConeData% originalPointArithmetic_mem) C E w.embedding j₀ x hx
    simpa only [frozenConeData% originalPointArithmetic,
      frozenConeData% originalPoint,
      actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j] using hm

/-- The actual original normal/ambient tensor section on the literal common
frame open. In particular the ambient factor is PNTwist_restrict at i₀. -/
def actualRRFrozenSerreOriginalOmegaSection : Γ(ω,V) :=
  sheafTensorSection N O V
    (((normalCoordinates C (k,i₀)).e V le_rfl).symm 1 ⊗ₜ[Γ(C.X,V)]
      ((ambientCoordinates C (k,i₀)).e V le_rfl).symm 1)

/-- The same section on the actual double pullback point fibre. -/
def actualRRFrozenSerreOriginalOmegaPoint : Fibre[ω] :=
  (((Scheme.Modules.pullbackComp (q[j]).val (complexFibreι C₀ w.embedding)).inv.app ω).app ⊤)
    (canonicalPullbackSection qπ ω V
      (actualRRFrozenSerreOriginalFrame_mem C hregular hdim w p hp j k hk)
      (actualRRFrozenSerreOriginalOmegaSection C hregular hdim w p hp j k))

/-- The actual inverse-I point, returned from the fixed positive line by
its existing evaluation-normalized sheaf isomorphism. No scalar is selected. -/
def actualRRFrozenSerreInverseIdealPoint : Fibre[Iinv] :=
  (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback (q[j]).val).mapIso
      ((PB).mapIso (actualRRHorizontalInverseFixedPositiveIso
        C hregular hdim p hp)))).toLinearEquiv).symm
    (actualRRCanonicalGreenInverseVector
      C hregular hdim hSmooth w P A hConnected p (q[j]))

private def frozenSerreOmegaAuxiliaryCoordinate : Fibre[ω] ≃ₗ[ℂ] ℂ :=
  Classical.choice (geometricFibre_nonempty_linearEquiv ((PB).obj ω)
    (pullback_locallyRankOne (complexFibreι C₀ w.embedding) ω
      (omegaAdj_locallyRankOne C)) (q[j]).val)
private def frozenSerreInverseAuxiliaryCoordinate : Fibre[Iinv] ≃ₗ[ℂ] ℂ :=
  Classical.choice (geometricFibre_nonempty_linearEquiv ((PB).obj Iinv)
    (pullback_locallyRankOne (complexFibreι C₀ w.embedding) Iinv
      (lineInverse_locallyRankOne (immersionIdealSheaf (E).ι) (E).cartier)) (q[j]).val)

/-- The exact three-factor point frame on the ORIGINAL S6 target. The tensor
map is the existing pi-then-point pullback followed by the canonical Gamma
comparison; its auxiliary coordinates cancel by specGammaTensorIso_independent. -/
def actualRRFrozenSerreOriginalPointFrame : Fibre[SI] :=
  ((greenResidueTensor% actualRRArithmeticTensorFibreEquiv)
    C₀ w.embedding (q[j]) ω Iinv (omegaAdj_locallyRankOne C)
    (lineInverse_locallyRankOne (immersionIdealSheaf (E).ι) (E).cartier)
    (frozenSerreOmegaAuxiliaryCoordinate C hregular hdim w p hp j)
    (frozenSerreInverseAuxiliaryCoordinate C hregular hdim w p hp j)).symm
      (actualRRFrozenSerreOriginalOmegaPoint C hregular hdim w p hp j k hk ⊗ₜ[ℂ]
        actualRRFrozenSerreInverseIdealPoint
          C hregular hdim hSmooth w P A hConnected p hp j)

/-- Original local S6 framed Ext coordinate, evaluated at the SAME point,
with its actual normal/ambient/inverse target frame. The reversal sign is
already inside actualRRFrozenFramePointEvaluation and is NOT inserted again. -/
def actualRRFrozenSerreExtPoint
    (ξ : Ext (S).X₁ (ModuleCat.of B B) C.codimension) : Fibre[SI] :=
  actualRRFrozenFramePointEvaluation
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW ξ •
  actualRRFrozenSerreOriginalPointFrame
    C hregular hdim hSmooth w P A hConnected p hp j k hk

/-- This readback exposes the original frame, not a trace-normalized frame. -/
theorem actualRRFrozenSerreExtPoint_frame
    (ξ : Ext (S).X₁ (ModuleCat.of B B) C.codimension) :
    actualRRFrozenSerreExtPoint
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW ξ =
    actualRRFrozenFramePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW ξ •
      actualRRFrozenSerreOriginalPointFrame
        C hregular hdim hSmooth w P A hConnected p hp j k hk := rfl

end ArithCoh.Faltings.RiemannRochConstruction
