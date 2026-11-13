import FaltingsRRActualFrozenPointEquationChange
import FaltingsRRActualFrozenAppendedStalkFamilyAt

/-! SOURCE ONLY / UNCOMPILED. SAME equation-change calculation, now using
the actual original atlas k supplied by the genuine η packet, not a fresh
atlas chart. The only extra input is its genuine chart membership. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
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

/-- The original ideal equality constructs the coefficient matrix; its
entries are not selected to impose a determinant or trace value. -/
theorem actualRRFrozenPointEquationMatrixAt_exists (hW : IsAffineOpen W) :
    ∃ a : Matrix (Fin (C.codimension+1)) (Fin (C.codimension+1)) B,
      ∀ b, F b = ∑ d, a b d * l d := by
  have hm (b : Fin (C.codimension+1)) : F b ∈ familyIdeal l := by
    rw [actualRRFrozenPointLinearFamily_ideal,
      ← actualRRFrozenAppendedStalkEquationsAt_ideal
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW]
    exact Ideal.subset_span ⟨b,rfl⟩
  have hx (b : Fin (C.codimension+1)) :
      ∃ a : Fin (C.codimension+1) → B, ∑ d, a d * l d = F b := by
    simpa only [smul_eq_mul] using
      (Submodule.mem_span_range_iff_exists_fun B).mp (hm b)
  choose a ha using hx
  exact ⟨a,fun b => (ha b).symm⟩

def actualRRFrozenPointEquationMatrixAt (hW : IsAffineOpen W) :
    Matrix (Fin (C.codimension+1)) (Fin (C.codimension+1)) B :=
  (actualRRFrozenPointEquationMatrixAt_exists
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).choose

theorem actualRRFrozenPointEquationMatrixAt_spec (hW : IsAffineOpen W)
    (b : Fin (C.codimension+1)) :
    F b = ∑ d, actualRRFrozenPointEquationMatrixAt
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW b d * l d :=
  (actualRRFrozenPointEquationMatrixAt_exists
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).choose_spec b

local notation "m" => IsLocalRing.maximalIdeal B
local notation "hl" => actualRRFrozenPointLinearFamily_regular C hregular hdim w p hp j
local notation "hlI" => actualRRFrozenPointLinearFamily_ideal C hregular hdim w p hp j
local notation "hF[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_regular
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "hFI[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_ideal
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "A[" hW "]" => actualRRFrozenPointEquationMatrixAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW

/-- Literal actual Ext-coordinate change, including the actual determinant. -/
theorem actualRRFrozenPointExtCoordinate_changeAt (hW : IsAffineOpen W)
    (e : CategoryTheory.Abelian.Ext (ModuleCat.of B (B ⧸ m))
      (ModuleCat.of B B) (C.codimension+1)) :
    equationExtQuotientAtIdeal F hF[hW] m hFI[hW] e =
      Ideal.Quotient.mk m (A[hW]).det *
        equationExtQuotientAtIdeal l hl m hlI e :=
  equationExtQuotientAtIdeal_matrix l F hl hF[hW] m hlI hFI[hW] A[hW]
    (actualRRFrozenPointEquationMatrixAt_spec
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW) e

/-- The point class becomes the actual determinant times the appended-family
class. This is the existing normalized equation-generator theorem, not an
arbitrary resolution or homotopy scalar. -/
theorem actualRRFrozenPointExtGenerator_changeAt (hW : IsAffineOpen W) :
    letI : Module (B ⧸ m)
        (CategoryTheory.Abelian.Ext (ModuleCat.of B (B ⧸ m)) (ModuleCat.of B B)
          (C.codimension+1)) := quotientExtModule m (ModuleCat.of B B) _
    equationExtGeneratorAtIdeal l hl m hlI =
      Ideal.Quotient.mk m (A[hW]).det • equationExtGeneratorAtIdeal F hF[hW] m hFI[hW] :=
  equationExtGeneratorAtIdeal_matrix l F hl hF[hW] m hlI hFI[hW] A[hW]
    (actualRRFrozenPointEquationMatrixAt_spec
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW)

/-- The already proved exterior-adapter sign remains visible on the actual
point class in the appended conormal frame. -/
theorem actualRRFrozenPointExtConormal_coordinateAt (hW : IsAffineOpen W) :
    dualDeterminantFrame (ExtEquationChange.regularConormalBasisOfIdeal F hF[hW] m hFI[hW])
      (equationExtConormalAtIdeal F hF[hW] m hFI[hW]
        (equationExtGeneratorAtIdeal l hl m hlI)) =
      (-1 : B ⧸ m)^((C.codimension+1)*C.codimension/2) *
        Ideal.Quotient.mk m (A[hW]).det := by
  rw [equationExtConormalAtIdeal_coordinate,
    actualRRFrozenPointExtCoordinate_changeAt,equationExtQuotientAtIdeal_generator,mul_one]
  simp only [Nat.add_sub_cancel]

end ArithCoh.Faltings.RiemannRochConstruction
