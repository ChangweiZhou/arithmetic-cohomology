import FaltingsRRActualFrozenSerrePointFrame
import FaltingsRRFrozenOriginalSerreBaseChange
import FaltingsRRFrozenOriginalSerreAffinePoint
import RequestProject.SerreLambda.FramedEquationExtBaseChange
import RequestProject.SerreLambda.FramedExtSourceNaturality
import FaltingsRRActualCanonicalGreenResidueVector
import RequestProject.Archimedean.OriginalAdjunctionTensorCover
import RequestProject.Archimedean.OriginalTensorPullbackNormalization

/-! PRIVATE SOURCE ONLY, UNCOMPILED. Literal specialization of accepted
framed Ext base change to the fixed adapted arithmetic affine and original
Q coefficient. The arithmetic frame is transported by the independently
constructed source map, then compared with the fixed Green frame using the
actual source endomorphism scalar. No frame square is assumed. -/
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



open ArithCoh.Projective ArithCoh.RelativeCanonical.ExtEquationChange
local macro "frozenRow%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenCartierRowCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "V" => actualRRFrozenOriginalSerreAffineOpen C hregular hdim w p hp j k hk
local notation "d" => actualRRFrozenOriginalSerreAffineFrame C hregular hdim w p hp j k hk
local notation "hVK" => actualRRFrozenOriginalSerreAffineOpen_le_originalAtlas C hregular hdim w p hp j k hk
local notation "ψ" => actualRRFrozenOriginalSerreAffineStalkMap C hregular hdim w p hp j k hk
local notation "hψ" => actualRRFrozenOriginalSerreAffineStalkMap_flat C hregular hdim w p hp j k hk
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "JV" => RingHom.ker (C.embedding.app V).hom
local notation "fV" => atlasEquationFamilyOn C.regularImmersion k hVK
local notation "hfV" => atlasEquationFamilyOn_regular C.regularImmersion k (d).affine hVK
local notation "hfVI" => atlasEquationFamilyOn_ideal C.regularImmersion k (d).affine hVK
local notation "hfVB" => actualRRFrozenOriginalSerreAffineStalkMap_equations_ideal
  C hregular hdim w p hp j k hk
local notation "hIJ" => actualRRFrozenOriginalSerreAffineStalkMap_ideal_le_comap
  C hregular hdim w p hp j k hk
local notation "FB" => ModuleCat.extendScalars ψ
local notation "δM" => actualRRFrozenOriginalSerreSourceBaseChange C hregular hdim w p hp j k hk
local notation "δW" => actualRRFrozenOriginalSerreOmegaBaseChange C hregular hdim w p hp j k hk
local notation "eM" => sourceLineCoefficientFrame C.embedding (immersionIdealSheaf (E).ι)
  (lineInverseOriginalFrame (immersionIdealSheaf (E).ι) (E).cartier (d).index.2.2)
  V (d).affine (d).line
local notation "eW" => omegaCoefficientFrame (𝓞 K) C.dimension V (d).index.2.1 (d).omega
local notation "eQ" => equationQuotientBaseChangeAtIdeal ψ JV J hψ fV hfVI hfVB
local notation "eG" => actualRRFrozenCorrectionSourceFrame
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "ExtV" => Ext
  (ModuleCat.of Γ(P₀,V) Γ((Scheme.Modules.pushforward C.embedding).obj
    (immersionIdealSheaf (E).ι),V))
  (ModuleCat.of Γ(P₀,V) Γ(omegaPN (𝓞 K) C.dimension,V)) C.codimension

/-- The original arithmetic source frame transported along the actual δM.
Its tensor square follows by cancellation; it is not identified with Green. -/
def actualRRFrozenTransportedArithmeticSourceFrame : (S).X₁ ≅ ModuleCat.of B (B ⧸ J) :=
  (δM).symm ≪≫ (FB).mapIso eM ≪≫ eQ
local notation "eA" => actualRRFrozenTransportedArithmeticSourceFrame C hregular hdim w p hp j k hk

private theorem frozenArithmeticSourceFrame_square :
    (FB).map (eM).hom ≫ (eQ).hom = (δM).hom ≫ (eA).hom := by
  simp only [actualRRFrozenTransportedArithmeticSourceFrame,Iso.trans_hom,Iso.symm_hom,
    Functor.mapIso_hom,Category.assoc,Iso.hom_inv_id_assoc]

private theorem frozenArithmeticOmegaFrame_square :
    (FB).map (eW).hom ≫ (equationTermExtendScalarsIso ψ 0 0).hom =
      (δW).hom ≫ (Iso.refl (ModuleCat.of B B)).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro v
  simp only [ModuleCat.comp_apply,ModuleCat.ExtendScalars.map_tmul,
    equationScalarExtendScalarsIso_one_tmul,Iso.refl_hom,ModuleCat.id_apply]
  rw [actualRRFrozenOriginalSerreOmegaBaseChange_tmul,one_mul]
  congr 2
  rw [actualRRFrozenOriginalSerreAffineFrame_pointChart]

/-- Exactly the accepted signed Ext base-change theorem on the genuine
source/omega maps of this point. Every tensor square is now a body. -/
theorem actualRRFrozenArithmeticExtCoordinate_basechange (x : ExtV) :
    framedEquationExtCoordinate f hf J hfJ eA (Iso.refl (ModuleCat.of B B))
      (extOfBaseChangeIsos ψ hψ δM δW C.codimension x) =
    affineQuotientCoeffMap ψ JV J hIJ
      (atlasLineTopExtCoordinate C.embedding (immersionIdealSheaf (E).ι)
        C.regularImmersion (d).index.1
        (lineInverseOriginalFrame (immersionIdealSheaf (E).ι) (E).cartier (d).index.2.2)
        (d).affine (d).equations (d).line (d).index.2.1 (d).omega x) := by
  have H := framedEquationExtCoordinate_basechange ψ hψ fV hfV JV J hfVI hfVB hIJ
    δM δW eM eA eW (Iso.refl (ModuleCat.of B B))
    (frozenArithmeticSourceFrame_square C hregular hdim w p hp j k hk)
    (frozenArithmeticOmegaFrame_square C hregular hdim w p hp j k hk) x
  simpa only [actualRRFrozenOriginalSerreAffineStalkMap_equations,
    atlasLineTopExtCoordinate,actualRRFrozenOriginalSerreAffineFrame_normalIndex] using H

/-- The frame discrepancy is the actual identity source map in its two
fixed coordinates. In particular it is not a freely supplied scalar. -/
def actualRRFrozenArithmeticToGreenSourceScalar : B ⧸ J :=
  framedSourceScalar J eA eG (𝟙 (S).X₁)

/-- The actual Green coefficient follows from the existing source-map
naturality applied to id. No new adjunction normalization is asserted. -/
theorem actualRRFrozenArithmeticExtCoordinate_green (x : ExtV) :
    framedEquationExtCoordinate f hf J hfJ eG (Iso.refl (ModuleCat.of B B))
      (extOfBaseChangeIsos ψ hψ δM δW C.codimension x) =
    actualRRFrozenArithmeticToGreenSourceScalar
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW *
      affineQuotientCoeffMap ψ JV J hIJ
        (atlasLineTopExtCoordinate C.embedding (immersionIdealSheaf (E).ι)
          C.regularImmersion (d).index.1
          (lineInverseOriginalFrame (immersionIdealSheaf (E).ι) (E).cartier (d).index.2.2)
          (d).affine (d).equations (d).line (d).index.2.1 (d).omega x) := by
  have H := framedEquationExtCoordinate_precomp J f hf hfJ eA eG
    (Iso.refl (ModuleCat.of B B)) (𝟙 (S).X₁)
    (extOfBaseChangeIsos ψ hψ δM δW C.codimension x)
  rw [Ext.mk₀_id_comp,actualRRFrozenArithmeticExtCoordinate_basechange] at H
  exact H

end ArithCoh.Faltings.RiemannRochConstruction
