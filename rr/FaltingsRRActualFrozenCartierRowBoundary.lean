import FaltingsRRActualFrozenCartierRowCoordinate
import FaltingsRRActualFrozenCartierUnitEvaluation

/-! SOURCE ONLY / UNCOMPILED. The actual forced quotient component is the
original β. The ordered class and its point coefficient are calculated using
that literal row isomorphism, retaining every recursive and exterior sign.
This file does not yet assert the corrected-class determinant coefficient. -/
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


local notation "eR" => actualRRFrozenCartierOldQuotientIso
  C hregular hdim w p hp j k hk
local notation "e₁" => actualRRFrozenCartierFirstEquationFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "e₂" => actualRRFrozenCartierMiddleEquationFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "e₃" => actualRRFrozenCartierQuotientEquationFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "qF" => actualRRFrozenCorrectionSourceFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "eF" => equationQuotientIdealIso F m hFI[hW]
local notation "β" => actualRRFrozenOriginalCartierPointMap C hregular hdim w p hp j
local notation "ε" => actualRRFrozenAmbientResiduePointMap C hregular hdim w p hp j
local notation "εR" => (Scheme.stalkClosedPointTo (q[j]).val).hom
local notation "εB" => (Scheme.stalkClosedPointTo ((q[j]).val ≫ iσ)).hom
local notation "ev" => actualRRFrozenFramePointEvaluation
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW

/-- The projection of the SAME appended equation quotient is the literal
residue evaluation. Both sides are calculated on the ambient ring quotient. -/
private theorem frozenCartierEquationProjection_point (a : (T).X₂) :
    ε ((eF).hom ((T).g a)) = εR ((eR).hom a) := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  change ε ((eF).hom (cartierProjection F (Ideal.Quotient.mk _ b))) = _
  change ε ((eF).hom (Ideal.Quotient.mk (familyIdeal F) b)) = _
  rw [equationQuotientIdealIso_hom_mk]
  change εB b = εR ((eR).hom (Ideal.Quotient.mk _ b))
  have he : (eR).hom (Ideal.Quotient.mk (familyIdeal f) b) = ρ b := by
    simp [actualRRFrozenCartierOldQuotientIso,
      rowCoordinateCorrection% frozenCorrectionOldQuotientIso]
  rw [he]
  exact congrArg (fun g => g b)
    (congrArg CommRingCat.Hom.hom (Scheme.stalkClosedPointTo_comp (q[j]).val iσ))

/-- The right quotient is NOT chosen by an Ext normalization. Its forced
cokernel map equals the pre-existing original β, using the actual unit frame. -/
theorem actualRRFrozenCartierQuotientEquationFrame_original :
    (e₃).hom ≫ (eF).hom = β := by
  letI := (hS).epi_g
  apply (cancel_epi (S).g).1
  rw [← Category.assoc, actualRRFrozenCartierQuotientEquationFrame_projection]
  apply ModuleCat.hom_ext
  ext z
  apply actualRRFrozenAmbientResiduePointMap_injective C hregular hdim w p hp j
  change ε ((eF).hom ((T).g ((e₂).hom z))) = ε (β ((S).g z))
  rw [frozenCartierEquationProjection_point,
    actualRRFrozenCartierUnitCoefficientFrame_point]
  simp only [actualRRFrozenCartierMiddleEquationFrame, Iso.trans_hom,
    Iso.symm_hom, ModuleCat.comp_apply, Iso.inv_hom_id_apply]

/-- The SAME forced map in the exact orientation of RawConeExt's
original Cartier boundary. -/
theorem actualRRFrozenCartierQuotientEquationFrame_original_inv :
    (e₃).hom = β ≫ (eF).inv := by
  rw [← actualRRFrozenCartierQuotientEquationFrame_original,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The original ordered old-conormal class transported through the genuine
source frame. Neither this class nor its frame is selected using a trace. -/
def actualRRFrozenOriginalOrderedOldClass : Ext (S).X₁ (ModuleCat.of B B) C.codimension :=
  (framedExtEquiv J qF (Iso.refl (ModuleCat.of B B)) C.codimension).symm
    ((-1 : B)^(Nat.choose C.codimension 2) • equationExtGeneratorAtIdeal f hf J hfJ)

/-- Its literal original-row representative. The inverse quotient frame in
the fixed-ideal generator cancels the same quotient frame in qF. -/
theorem actualRRFrozenOriginalOrderedOldClass_unframe :
    actualRRFrozenOriginalOrderedOldClass
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW =
      (Ext.mk₀ (e₁).hom).comp
        ((-1 : B)^(Nat.choose C.codimension 2) •
          equationExtTopGenerator (oldEquations F) hF[hW].1) (zero_add _) := by
  simp only [actualRRFrozenOriginalOrderedOldClass, framedExtEquiv_symm_apply,
    Iso.refl_inv, Ext.comp_mk₀_id, actualRRFrozenCorrectionSourceFrame,
    Iso.trans_hom, equationExtGeneratorAtIdeal, Ext.comp_smul,
    Ext.mk₀_comp_mk₀_assoc, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Ext.mk₀_id_comp,
    oldEquations, actualRRFrozenAppendedStalkEquationsAt, Fin.snoc_castSucc]

/-- Actual row naturality identifies this boundary with exactly the
original β/appended-family boundary used by the raw κ/H calculation. -/
theorem actualRRFrozenOriginalOrderedOldClass_boundary :
    (hS).extClass.comp
      (actualRRFrozenOriginalOrderedOldClass
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW)
      (Nat.add_comm 1 C.codimension) =
      actualRRFrozenOriginalOrderedCartierBoundary
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW := by
  rw [actualRRFrozenOriginalOrderedOldClass_unframe,
    ← Ext.comp_assoc_of_second_deg_zero,
    actualRRFrozenCartierEquationRow_extClass,
    Ext.comp_assoc _ _ _ (zero_add 1) (Nat.add_comm 1 C.codimension) (by omega),
    actualRRFrozenCartierQuotientEquationFrame_original_inv]
  rfl

/-- The ordered old-normal generator evaluates to one in the accepted
SIGNED equation/conormal coordinate. The two explicit reversal signs cancel;
this is a coordinate calculation and makes NO assertion about trace. -/
theorem actualRRFrozenOriginalOrderedOldClass_point :
    ev (actualRRFrozenOriginalOrderedOldClass
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW) = 1 := by
  letI := quotientExtModule J (ModuleCat.of B B) C.codimension
  have hcoord : framedEquationExtCoordinate f hf J hfJ qF
      (Iso.refl (ModuleCat.of B B))
      (actualRRFrozenOriginalOrderedOldClass
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW) = 1 := by
    rw [framedEquationExtCoordinate, actualRRFrozenOriginalOrderedOldClass,
      LinearEquiv.apply_symm_apply, equationExtModuleFrameAtIdeal_apply,
      ← quotientExt_mk_smul, map_smul, equationExtQuotientAtIdeal_generator]
    simp only [smul_eq_mul, map_pow, map_neg, map_one, mul_one,
      Nat.choose_two_right]
    rw [← pow_add, ← two_mul, neg_one_pow_two_mul]
  change εR ((eR).hom ((equationQuotientIdealIso f J hfJ).inv _)) = 1
  rw [hcoord]
  simp [actualRRFrozenCartierOldQuotientIso,
    rowCoordinateCorrection% frozenCorrectionOldQuotientIso,
    equationQuotientIdealIso]

/-- Scalar readback for this exact signed point coordinate. The quotient
Ext action is descended before the actual ring quotient is evaluated. -/
theorem actualRRFrozenFramePointEvaluation_smul
    (b : B) (ξ : Ext (S).X₁ (ModuleCat.of B B) C.codimension) :
    ev (b • ξ) = εB b * ev ξ := by
  letI := quotientExtModule J (ModuleCat.of B B) C.codimension
  dsimp only [actualRRFrozenFramePointEvaluation, framedEquationExtCoordinate]
  rw [map_smul, ← quotientExt_mk_smul, map_smul]
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective
    ((equationExtModuleFrameAtIdeal f hf J hfJ).hom
      (framedExtEquiv J qF (Iso.refl (ModuleCat.of B B)) C.codimension ξ))
  rw [← ha]
  change εR ((eR).hom ((equationQuotientIdealIso f J hfJ).inv
      ((Ideal.Quotient.mk J b) * (Ideal.Quotient.mk J a)))) = _
  rw [← map_mul]
  have hmap (z : B) : (eR).hom ((equationQuotientIdealIso f J hfJ).inv
      (Ideal.Quotient.mk J z)) = ρ z := by
    simp [actualRRFrozenCartierOldQuotientIso,
      rowCoordinateCorrection% frozenCorrectionOldQuotientIso,
      equationQuotientIdealIso]
  rw [hmap, hmap, map_mul, map_mul]
  congr 1
  exact (congrArg (fun g => g b)
    (congrArg CommRingCat.Hom.hom
      (Scheme.stalkClosedPointTo_comp (q[j]).val iσ))).symm

end ArithCoh.Faltings.RiemannRochConstruction
