import FaltingsRRActualFrozenCartierFrame
import FaltingsRRActualFrozenConeExt
import RequestProject.SerreLambda.FramedEquationExtCoordinates
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! SOURCE ONLY / UNCOMPILED. Particular original row→appended Cartier row
through the genuine frozen Green frame. The quotient component is the unique
actual cokernel map. Its equality to the pre-existing original point
augmentation is a SEPARATE normalization, not assumed here. The coordinate is
the existing signed framed-Ext coordinate on the actual corrected Q class. -/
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

/-- The original old-equation quotient map to the actual curve stalk.
It is the canonical quotient-kernel isomorphism, not a frame choice. -/
def actualRRFrozenCartierOldQuotientIso :
    equationSyzygy f 0 ≅ (Res).obj (ModuleCat.of R R) :=
  (rowCoordinateCorrection% frozenCorrectionOldQuotientIso)
    C hregular hdim w p hp j k hk
local notation "eR" => actualRRFrozenCartierOldQuotientIso C hregular hdim w p hp j k hk

/-- Original Q, in the actual frozen generator, followed by the canonical
old-equation quotient. -/
def actualRRFrozenCartierFirstEquationFrame : (S).X₁ ≅ (T).X₁ := by
  simpa only [cartierRow, ShortComplex.moduleCatMk_X₁, oldEquations,
    actualRRFrozenAppendedStalkEquationsAt, Fin.snoc_castSucc] using
    actualRRFrozenCartierIdealCoefficientFrame
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW ≪≫ (eR).symm

/-- Original P in its original unit frame, with the same old quotient. -/
def actualRRFrozenCartierMiddleEquationFrame : (S).X₂ ≅ (T).X₂ := by
  simpa only [cartierRow, ShortComplex.moduleCatMk_X₂, oldEquations,
    actualRRFrozenAppendedStalkEquationsAt, Fin.snoc_castSucc] using
    actualRRFrozenCartierUnitCoefficientFrame C hregular hdim w p hp j ≪≫ (eR).symm

local notation "e₁" => actualRRFrozenCartierFirstEquationFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "e₂" => actualRRFrozenCartierMiddleEquationFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW

/-- Exactly t, not an unspecified associated equation, acts in the
old quotient. Its image in R is the prescribed frozen tG germ. -/
private theorem frozenCartierRow_frame_first : (S).f ≫ (e₂).hom = (e₁).hom ≫ (T).f := by
  apply (cancel_mono (eR).hom).1
  simp only [actualRRFrozenCartierFirstEquationFrame,
    actualRRFrozenCartierMiddleEquationFrame, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [actualRRFrozenCartierCoefficientFrame_inclusion]
  congr 1
  apply ModuleCat.hom_ext
  ext a
  change tG * a = (eR).hom (t • (eR).inv a)
  rw [map_smul, Iso.inv_hom_id_apply]
  simp only [Algebra.smul_def, actualRRFrozenGreenAmbientStalkLift_image]

/-- The right component is forced by the actual two quotient projections.
This cokernel descent is fixed by the displayed unit map, not by Ext or trace. -/
private def frozenCartierRow_rightDesc :=
  CokernelCofork.IsColimit.desc' (hS).gIsCokernel ((e₂).hom ≫ (T).g) (by
    rw [← Category.assoc, frozenCartierRow_frame_first, Category.assoc, (T).zero,
      Limits.comp_zero])

private theorem frozenCartierRow_frame_first_inv : (T).f ≫ (e₂).inv = (e₁).inv ≫ (S).f := by
  rw [← cancel_epi (e₁).hom, ← Category.assoc, ← frozenCartierRow_frame_first]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

private def frozenCartierRow_rightInverse :=
  CokernelCofork.IsColimit.desc' (hT).gIsCokernel ((e₂).inv ≫ (S).g) (by
    rw [← Category.assoc, frozenCartierRow_frame_first_inv, Category.assoc, (S).zero,
      Limits.comp_zero])

/-- The actual quotient component is an isomorphism because both literal
Cartier rows are short exact and the first two maps are the genuine frames. -/
def actualRRFrozenCartierQuotientEquationFrame : (S).X₃ ≅ (T).X₃ where
  hom := (frozenCartierRow_rightDesc
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).1
  inv := (frozenCartierRow_rightInverse
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).1
  hom_inv_id := by
    letI := (hS).epi_g
    apply (cancel_epi (S).g).1
    rw [← Category.assoc, (frozenCartierRow_rightDesc
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).2]
    rw [Category.assoc, (frozenCartierRow_rightInverse
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).2]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    letI := (hT).epi_g
    apply (cancel_epi (T).g).1
    rw [← Category.assoc, (frozenCartierRow_rightInverse
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).2]
    rw [Category.assoc, (frozenCartierRow_rightDesc
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).2]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]
local notation "e₃" => actualRRFrozenCartierQuotientEquationFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW

theorem actualRRFrozenCartierQuotientEquationFrame_projection :
    (S).g ≫ (e₃).hom = (e₂).hom ≫ (T).g :=
  (frozenCartierRow_rightDesc
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).2

/-- The SAME original Cartier row and the SAME appended equation row. -/
def actualRRFrozenCartierEquationRowIso : S ≅ T :=
  ShortComplex.isoMk e₁ e₂ e₃
    (frozenCartierRow_frame_first
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).symm
    (actualRRFrozenCartierQuotientEquationFrame_projection
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).symm

/-- Literal Ext naturality of this particular row. -/
theorem actualRRFrozenCartierEquationRow_extClass :
    (hS).extClass.comp (Ext.mk₀ (e₁).hom) (add_zero 1) =
      (Ext.mk₀ (e₃).hom).comp (hT).extClass (zero_add 1) :=
  ArithCoh.SheafCoh.extClass_naturality hS hT
    (actualRRFrozenCartierEquationRowIso
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).hom

/-- Source frame for the existing S6 framed-Ext coordinate. It keeps the
actual old ideal and the actual frozen local generator. -/
def actualRRFrozenCorrectionSourceFrame : (S).X₁ ≅ ModuleCat.of B (B ⧸ J) :=
  e₁ ≪≫ equationQuotientIdealIso f J hfJ

/-- The corrected original common Ext class in that exact source frame.
The coefficient target B is still the original affine omegaPN coefficient. -/
def actualRRFrozenCorrectionEquationClass :
    Ext (ModuleCat.of B (B ⧸ J)) (ModuleCat.of B B) C.codimension :=
  (Ext.mk₀ (actualRRFrozenCorrectionSourceFrame
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW).inv).comp
      (actualRRFrozenCorrectionExtClass C hregular hdim w p hp j k hk) (zero_add _)

/-- Existing signed equation/conormal coordinate, not a new trace
functional. Both genuine source and target frames are displayed. -/
def actualRRFrozenCorrectionFramedCoefficient : B ⧸ J :=
  framedEquationExtCoordinate f hf J hfJ
    (actualRRFrozenCorrectionSourceFrame
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW)
    (Iso.refl (ModuleCat.of B B))
    (actualRRFrozenCorrectionExtClass C hregular hdim w p hp j k hk)

/-- Evaluation in the actual residue field, via the canonical old quotient
and the original geometric point. No value is imposed in this definition. -/
def actualRRFrozenCorrectionFramedPointCoefficient : ℂ :=
  Scheme.stalkClosedPointTo (q[j]).val
    ((eR).hom ((equationQuotientIdealIso f J hfJ).inv
      (actualRRFrozenCorrectionFramedCoefficient
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW)))


/-- The same signed frame evaluation for an arbitrary class in the fixed
original Q coefficient. Only the particular corrected class is used below. -/
def actualRRFrozenFramePointEvaluation
    (ξ : Ext (S).X₁ (ModuleCat.of B B) C.codimension) : ℂ :=
  Scheme.stalkClosedPointTo (q[j]).val
    ((eR).hom ((equationQuotientIdealIso f J hfJ).inv
      (framedEquationExtCoordinate f hf J hfJ
        (actualRRFrozenCorrectionSourceFrame
          C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW)
        (Iso.refl (ModuleCat.of B B)) ξ)))

theorem actualRRFrozenFramePointEvaluation_corrected :
    actualRRFrozenFramePointEvaluation
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
        (actualRRFrozenCorrectionExtClass C hregular hdim w p hp j k hk) =
      actualRRFrozenCorrectionFramedPointCoefficient
        C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW := rfl

private def frozenCartierMiddleSourceFrame : (S).X₂ ≅ ModuleCat.of B (B ⧸ J) :=
  e₂ ≪≫ equationQuotientIdealIso f J hfJ

local notation "qF" => actualRRFrozenCorrectionSourceFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "pF" => frozenCartierMiddleSourceFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW

private theorem frozenCartierSourceFrame_inclusion :
    (S).f ≫ (pF).hom = (qF).hom ≫ (t • 𝟙 (ModuleCat.of B (B ⧸ J))) := by
  dsimp only [frozenCartierMiddleSourceFrame, actualRRFrozenCorrectionSourceFrame,
    Iso.trans_hom]
  rw [← Category.assoc, frozenCartierRow_frame_first, Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  ext a
  exact map_smul (equationQuotientIdealIso f J hfJ).hom.hom t a

/-- Source multiplication by the actual Cartier parameter remains that
same scalar under the already accepted genuine framed-Ext equivalence. -/
private theorem frozenCartierFrame_precomp
    (ζ : Ext (S).X₂ (ModuleCat.of B B) C.codimension) :
    framedExtEquiv J qF (Iso.refl (ModuleCat.of B B)) C.codimension
        ((Ext.mk₀ (S).f).comp ζ (zero_add _)) =
      t • framedExtEquiv J pF (Iso.refl (ModuleCat.of B B)) C.codimension ζ := by
  have h := framedExtEquiv_naturality J pF qF
    (Iso.refl (ModuleCat.of B B)) (Iso.refl (ModuleCat.of B B))
    (S).f (𝟙 _) (t • 𝟙 (ModuleCat.of B (B ⧸ J))) (𝟙 _)
    (frozenCartierSourceFrame_inclusion
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW)
    (by simp) C.codimension ζ
  simpa only [Iso.refl_hom, Ext.comp_mk₀_id, Ext.mk₀_smul,
    Ext.smul_comp, Ext.mk₀_id_comp] using h

include hW in
private theorem frozenCartierParameter_point_zero :
    Scheme.stalkClosedPointTo (q[j]).val tG = 0 := by
  change tG ∈ RingHom.ker (Scheme.stalkClosedPointTo (q[j]).val).hom
  rw [actualRRFrozenGreenPointStalk_kernel,
    actualRRFrozenGreenEquationGerm_maximalIdeal
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The source quotient and its canonical kernel quotient use exactly the
same scalar evaluation. This exposes the ring map before using the quotient
scalar action on top Ext. -/
private theorem frozenCartierOldFrame_quotient (a : B ⧸ J) :
    (eR).hom ((equationQuotientIdealIso f J hfJ).inv a) =
      (ρ).quotientKerEquivOfSurjective ((iσ).stalkMap_surjective xj) a := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  simp [actualRRFrozenCartierOldQuotientIso,
    rowCoordinateCorrection% frozenCorrectionOldQuotientIso,
    equationQuotientIdealIso]

/-- The actual ambiguity left by the Cartier Ext boundary is killed only
AFTER the genuine supported-point evaluation. We do not claim that the
Ext boundary itself is injective. -/
theorem actualRRFrozenFramePointEvaluation_extBoundary_zero
    (ξ : Ext (S).X₁ (ModuleCat.of B B) C.codimension)
    (hξ : (hS).extClass.comp ξ (Nat.add_comm 1 C.codimension) = 0) :
    actualRRFrozenFramePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW ξ = 0 := by
  letI := quotientExtModule J (ModuleCat.of B B) C.codimension
  obtain ⟨ζ,hζ⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of B B)
    ξ (Nat.add_comm 1 C.codimension) hξ
  rw [← hζ]
  dsimp only [actualRRFrozenFramePointEvaluation, framedEquationExtCoordinate]
  rw [frozenCartierFrame_precomp]
  -- The equation/conormal frame is B/J-linear. Do not silently treat it
  -- as B-linear before descending the actual quotient scalar action.
  rw [← quotientExt_mk_smul, map_smul]
  change (Scheme.stalkClosedPointTo (q[j]).val).hom
    ((eR).hom ((equationQuotientIdealIso f J hfJ).inv
      ((Ideal.Quotient.mk J t) * _))) = 0
  rw [frozenCartierOldFrame_quotient, map_mul, map_mul,
    RingHom.quotientKerEquivOfSurjective_apply_mk,
    actualRRFrozenGreenAmbientStalkLift_image,
    frozenCartierParameter_point_zero, zero_mul]

/-- Equal actual Cartier boundaries give equal literal point coordinates.
This is the one finite-boundary application needed for the corrected cycle. -/
theorem actualRRFrozenFramePointEvaluation_eq_of_boundary_eq
    (ξ ζ : Ext (S).X₁ (ModuleCat.of B B) C.codimension)
    (hξζ : (hS).extClass.comp ξ (Nat.add_comm 1 C.codimension) =
      (hS).extClass.comp ζ (Nat.add_comm 1 C.codimension)) :
    actualRRFrozenFramePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW ξ =
    actualRRFrozenFramePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW ζ := by
  have h := actualRRFrozenFramePointEvaluation_extBoundary_zero
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW (ξ-ζ)
    (by rw [Ext.comp_sub,hξζ,sub_self])
  exact sub_eq_zero.mp (by
    simpa only [actualRRFrozenFramePointEvaluation, framedEquationExtCoordinate,
      map_sub] using h)

end ArithCoh.Faltings.RiemannRochConstruction
