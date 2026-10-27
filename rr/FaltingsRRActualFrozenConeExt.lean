import FaltingsRRPointOriginalData34
import FaltingsRRActualFrozenPointEquationChangeAt
import FaltingsRRAddedEquationZeroExtBoundary
import FaltingsRRAddedEquationTopExtBoundary

/-! SOURCE ONLY / UNCOMPILED. The original localized κ/H cone class and the
SAME appended Cartier boundary. The augmentation is the original Cartier
quotient-to-point map followed only by canonical equation-quotient maps.
The actual determinant and all retained recursive signs remain explicit. -/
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
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData34
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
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

/-- The SAME localized original Cartier quotient. The displayed transport
only rewrites the already proved equality of the two point enumerations. -/
def actualRRFrozenOriginalCartierStalkModule : ModuleCat B := by
  simpa only [frozenConeData% originalPointAmbientStalk,
    frozenConeData% originalAmbientPoint,frozenConeData% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply] using
    ((ModuleCat.extendScalars ((frozenConeData% originalPointStalkScalar) C E w.embedding j₀)).obj
      ((frozenConeData% originalPointAffineCartierQuotient) C E w.embedding j₀))

local notation "M" => actualRRFrozenOriginalCartierStalkModule C hregular hdim w p hp j

/-- The original quotient-to-point map. No isomorphism, unit, or abstract
identification of a finite module is selected. -/
def actualRRFrozenOriginalCartierPointMap : M ⟶ ModuleCat.of B (B ⧸ m) := by
  simpa only [actualRRFrozenOriginalCartierStalkModule,
    frozenConeData% originalPointAmbientStalk,
    frozenConeData% originalAmbientPoint,frozenConeData% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply] using
    ((frozenConeData% originalPointStalkCartierPointAugmentation) C E w.embedding j₀)

local notation "β" => actualRRFrozenOriginalCartierPointMap C hregular hdim w p hp j

/-- The actual local point class, on the original Cartier quotient carrier. -/
def actualRRFrozenOriginalPointExtClass : Ext M (ModuleCat.of B B) (C.codimension+1) :=
  (Ext.mk₀ β).comp (equationExtGeneratorAtIdeal l hl m hlI) (zero_add _)

/-- The appended point class on that identical original quotient carrier. -/
def actualRRFrozenOriginalAppendedExtClass (hW : IsAffineOpen W) :
    Ext M (ModuleCat.of B B) (C.codimension+1) :=
  (Ext.mk₀ β).comp (equationExtGeneratorAtIdeal F hF[hW] m hFI[hW]) (zero_add _)

/-- Actual augmentation plus the accepted determinant law, before taking
any trace or quotient section. -/
theorem actualRRFrozenOriginalConeExt_determinant (hW : IsAffineOpen W) :
    actualRRFrozenOriginalPointExtClass C hregular hdim w p hp j =
      (A[hW]).det • actualRRFrozenOriginalAppendedExtClass
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW := by
  dsimp only [actualRRFrozenOriginalPointExtClass,actualRRFrozenOriginalAppendedExtClass]
  rw [equationExtGeneratorAtIdeal_matrix l F hl hF[hW] m hlI hFI[hW] A[hW]
    (actualRRFrozenPointEquationMatrixAt_spec
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW),
    Ext.comp_smul]

/-- Only the retained c=0 and positive-c cases are joined. These are
source-only boundary continuations, not newly claimed accepted imports. -/
private theorem actualAppendedOrderedBoundary {D : Type} [CommRing D] {n : ℕ}
    (g : Fin (n+1) → D) (hg : RegularEquationFamily (n+1) g) :
    (cartierRow_shortExact g hg).extClass.comp
      ((-1 : D)^(Nat.choose n 2) • equationExtTopGenerator (oldEquations g) hg.1)
      (Nat.add_comm 1 n) =
    (-1 : D)^(Nat.choose (n+1) 2) • equationExtTopGenerator g hg := by
  cases n with
  | zero => simpa only [Nat.choose_zero_succ,pow_zero,one_smul,equationExtTopGenerator]
      using cartierTopExtGenerator_boundary_zero g hg
  | succ n => exact cartierOrderedTopExtGenerator_boundary g hg

/-- The actual appended Cartier-row class pulled back by the original
Cartier-to-point augmentation. The coefficient here is its ORDERED old
conormal class, not a class chosen to have residue one. -/
def actualRRFrozenOriginalOrderedCartierBoundary (hW : IsAffineOpen W) :
    Ext M (ModuleCat.of B B) (C.codimension+1) :=
  (Ext.mk₀ (β ≫ (equationQuotientIdealIso F m hFI[hW]).inv)).comp
    ((cartierRow_shortExact F hF[hW]).extClass.comp
      ((-1 : B)^(Nat.choose C.codimension 2) •
        equationExtTopGenerator (oldEquations F) hF[hW].1)
      (Nat.add_comm 1 C.codimension)) (zero_add _)

/-- This uses the actual retained Cartier-row Yoneda identity, including
its exterior-ordering factor, on precisely the SAME appended family. -/
theorem actualRRFrozenOriginalOrderedCartierBoundary_eq (hW : IsAffineOpen W) :
    actualRRFrozenOriginalOrderedCartierBoundary
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW =
      (-1 : B)^(Nat.choose (C.codimension+1) 2) •
        actualRRFrozenOriginalAppendedExtClass
          C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW := by
  rw [actualRRFrozenOriginalOrderedCartierBoundary,actualAppendedOrderedBoundary,Ext.comp_smul]
  congr 1
  dsimp only [actualRRFrozenOriginalAppendedExtClass,equationExtGeneratorAtIdeal]
  rw [← Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀]

/-- Hence the determinant multiplying the actual point class is exactly the
one multiplying the actual ordered old-generator Cartier boundary. The
point order sign remains displayed and is not silently normalized away. -/
theorem actualRRFrozenOriginalPointExtClass_cartier (hW : IsAffineOpen W) :
    actualRRFrozenOriginalPointExtClass C hregular hdim w p hp j =
      (A[hW]).det • ((-1 : B)^(Nat.choose (C.codimension+1) 2) •
        actualRRFrozenOriginalOrderedCartierBoundary
          C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW) := by
  rw [actualRRFrozenOriginalOrderedCartierBoundary_eq,smul_smul,
    ← pow_add,← two_mul,neg_one_pow_two_mul,one_smul,
    actualRRFrozenOriginalConeExt_determinant]


/-! The original raw Hom class is now brought all the way into the same
Cartier Yoneda receiver above. Only the already recorded c+1=N equality is
used; no point theorem is specialized at curve codimension. -/
private def originalLocalExtDegree {D : Type} [CommRing D]
    {M N : ModuleCat D} {r s : ℕ} (h : r = s) (x : Ext M N r) : Ext M N s :=
  h ▸ x

private theorem originalLocalExtDegree_smul {D : Type} [CommRing D]
    {M N : ModuleCat D} {r s : ℕ} (h : r = s) (a : D) (x : Ext M N r) :
    originalLocalExtDegree h (a • x) = a • originalLocalExtDegree h x := by
  subst s
  rfl

private theorem originalLocalExtDegree_mk0_comp {D : Type} [CommRing D]
    {M N P : ModuleCat D} {r s : ℕ} (h : r = s)
    (g : M ⟶ N) (x : Ext N P r) :
    originalLocalExtDegree h ((Ext.mk₀ g).comp x (zero_add r)) =
      (Ext.mk₀ g).comp (originalLocalExtDegree h x) (zero_add s) := by
  subst s
  rfl

private theorem originalLocalExtGenerator_finCast {D : Type} [CommRing D]
    {r s : ℕ} (h : r = s) (g : Fin s → D)
    (hg : RegularEquationFamily s g) (J : Ideal D) (hJ : familyIdeal g = J)
    (hg' : RegularEquationFamily r (fun v => g (Fin.cast h v)))
    (hJ' : familyIdeal (fun v => g (Fin.cast h v)) = J) :
    originalLocalExtDegree h.symm (equationExtGeneratorAtIdeal g hg J hJ) =
      equationExtGeneratorAtIdeal (fun v => g (Fin.cast h v)) hg' J hJ' := by
  subst s
  simp only [originalLocalExtDegree, Fin.cast_refl]

/-- The actual local κ/H cone cochain class, before the recorded degree cast. -/
def actualRRFrozenOriginalRawConeClassN : Ext M (ModuleCat.of B B) C.dimension := by
  simpa only [actualRRFrozenOriginalCartierStalkModule,
    frozenConeData% originalPointAmbientStalk,
    frozenConeData% originalAmbientPoint,frozenConeData% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply] using
    (((frozenConeData% originalPointStalkConeResolution) C E w.embedding j₀).extMk
      ((frozenConeData% originalPointStalkConeTopHom) C E w.embedding j₀)
      (C.dimension+1) rfl
      ((frozenConeData% originalPointStalkConeTopHom_closed) C E w.embedding j₀))

/-- The same raw class at the degree of the actual appended family. -/
def actualRRFrozenOriginalRawConeClass : Ext M (ModuleCat.of B B) (C.codimension+1) :=
  originalLocalExtDegree C.codimension_add_one.symm
    (actualRRFrozenOriginalRawConeClassN C hregular hdim w p hp j)

/-- All signs here are calculated by the original Laurent cochain and the
retained recursive derived-category comparison. None is a scalar input. -/
def actualRRFrozenOriginalRawConeExponent : ℕ :=
  Nat.choose (C.dimension+1) 2 +
    (frozenConeData% originalPointLaurentTopExponent) C E w.embedding j₀

/-- Literal κ/H extMk readback, after only its actual point and degree casts. -/
theorem actualRRFrozenOriginalRawConeClass_point :
    actualRRFrozenOriginalRawConeClass C hregular hdim w p hp j =
      (-1 : B)^(actualRRFrozenOriginalRawConeExponent C hregular hdim w p hp j) •
        actualRRFrozenOriginalPointExtClass C hregular hdim w p hp j := by
  have hraw := (frozenConeData% originalPointStalkConeTopExt_readback)
    C E w.embedding j₀
  have hraw' : actualRRFrozenOriginalRawConeClassN C hregular hdim w p hp j =
      (-1 : B)^(Nat.choose (C.dimension+1) 2 +
        (frozenConeData% originalPointLaurentTopExponent) C E w.embedding j₀) •
      (Ext.mk₀ β).comp
        (equationExtGeneratorAtIdeal
          (actualRRFrozenPointLinearFamilyN C hregular hdim w p hp j)
          (by simpa only [actualRRFrozenPointLinearFamilyN] using
            (frozenConeData% originalPointStalkLinearEquations_regular) C E w.embedding j₀)
          m (by simpa only [actualRRFrozenPointLinearFamilyN] using
            (frozenConeData% originalPointStalkLinearEquations_ideal) C E w.embedding j₀))
        (zero_add _) := by
    simpa only [actualRRFrozenOriginalRawConeClassN,
      actualRRFrozenOriginalCartierStalkModule,actualRRFrozenOriginalCartierPointMap,
      actualRRFrozenPointLinearFamilyN,
      frozenConeData% originalPointStalkCartierPointClass,
      frozenConeData% originalPointAmbientStalk,
      frozenConeData% originalAmbientPoint,frozenConeData% originalPoint,
      ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
      Scheme.Hom.comp_apply,Int.negOnePow_natCast,Units.smul_def,
      smul_smul,← pow_add] using hraw
  rw [actualRRFrozenOriginalRawConeClass,hraw',originalLocalExtDegree_smul]
  congr 1
  rw [originalLocalExtDegree_mk0_comp]
  dsimp only [actualRRFrozenOriginalPointExtClass]
  congr 1
  exact originalLocalExtGenerator_finCast C.codimension_add_one
    (actualRRFrozenPointLinearFamilyN C hregular hdim w p hp j) _ m _ hl hlI

/-- The raw original cone class equals the actual appended Cartier Yoneda
boundary, retaining both the equation-change determinant and every sign. -/
theorem actualRRFrozenOriginalRawConeClass_cartier (hW : IsAffineOpen W) :
    actualRRFrozenOriginalRawConeClass C hregular hdim w p hp j =
      (-1 : B)^(actualRRFrozenOriginalRawConeExponent C hregular hdim w p hp j +
        Nat.choose (C.codimension+1) 2) •
      ((A[hW]).det • actualRRFrozenOriginalOrderedCartierBoundary
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW) := by
  rw [actualRRFrozenOriginalRawConeClass_point,
    actualRRFrozenOriginalPointExtClass_cartier,
    smul_comm (A[hW]).det,smul_smul,← pow_add]

end ArithCoh.Faltings.RiemannRochConstruction
