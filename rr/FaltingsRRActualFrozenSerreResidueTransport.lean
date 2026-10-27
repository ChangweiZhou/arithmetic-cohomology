import FaltingsRRActualFrozenSerreTensorTransport
import FaltingsRRActualFrozenSerreOmegaTransport
import FaltingsRRActualNormalizedFrozenWedge

/-! SOURCE ONLY / UNCOMPILED. Final actual point-frame and corrected-class
composition. The named OmegaTransport owner is a genuine cross-chart proof
being supplied separately; this file must not be reported source-closed until
that owner has its body. No trace, adjoint, scalar determinant, or metric
consumer is imported. -/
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

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections
variable (i : Fin (C.dimension + 1)) (a : chartRing (C.toProjectiveFlatRelativeCurve) w.embedding i)
  (r : principalRing C w.embedding i a) (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
      complexFibreι (C.toProjectiveFlatRelativeCurve) w.embedding = b ≫ (conormalCover C k).ι)
  (qB : Module.Basis (Fin 1) (localizedRing C w.embedding i a r)
    (nestedKaehlerModule C w.embedding i (principalRestriction C w.embedding i a)
      (localizationMap C w.embedding i a r)))
  (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hW : IsAffineOpen W) (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected))).1))
  (hRange : W ≤ (refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r)).opensRange)
  (hqW : Set.range (q[j]).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))
local notation "T" => localizedRing C w.embedding i a r
local notation "U" => Γ(Xσ,W)
local notation "R" => (Xσ).presheaf.stalk xj
local notation "f" => principalRestriction C w.embedding i a
local notation "g" => localizationMap C w.embedding i a r
local notation "u" => refinedChartMap C₀ w.embedding i (f ≫ g)
local notation "α" => commonRefinementRingMap u W hW hRange
local notation "γ" => (Xσ).presheaf.germ W xj (hqW ⟨_,rfl⟩)
local notation "L" => complexLine C₀ w.embedding (omegaAdj C)
local notation "tW" => (Xσ).presheaf.map (homOfLE hWG).op (dG).2.2.1
local instance : Algebra ℂ U := affineSectionAlgebra (complexFibreMap C₀ w.embedding) W
local instance : Algebra U R := (γ).hom.toAlgebra
local instance : Algebra T U := (α).hom.toAlgebra
local instance : Algebra T R := ((γ).hom.comp (α).hom).toAlgebra
local instance : IsScalarTower T U R := IsScalarTower.of_algebraMap_eq' rfl
local notation "xt" => actualRRFrozenPacketAmbientDerivativeInput
  C hregular hdim hSmooth w P A hConnected p hp j i a r W hW hWG hRange hqW
local notation "Ψ" => actualSectionDifferentialEquiv
  C w.embedding i a r k b h hSmooth qB W hW hRange


local notation "B" => (Pσ).presheaf.stalk (iσ xj)
local notation "εR" => Scheme.stalkClosedPointTo (q[j]).val
local notation "εB" => Scheme.stalkClosedPointTo ((q[j]).val ≫ iσ)
local notation "β" => ((iσ).stalkMap xj).hom
local instance : Algebra B R := (β).toAlgebra
local instance : Algebra R ℂ := (εR).hom.toAlgebra
local instance : Algebra B ℂ := (εB).hom.toAlgebra
local instance : Algebra U ℂ := ((εR).hom.comp (γ).hom).toAlgebra
local instance : Algebra T ℂ := ((εR).hom.comp ((γ).hom.comp (α).hom)).toAlgebra
local instance : IsScalarTower T R ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : IsScalarTower U R ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : IsScalarTower T U ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : IsScalarTower B R ℂ := by
  apply IsScalarTower.of_algebraMap_eq
  intro z
  exact ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (q[j]).val iσ) z
local instance : Algebra ℂ B :=
  actualRRFrozenAmbientComplexAlgebra C hregular hdim w p hp j
local notation "Ω" => KaehlerDifferential ℂ B
local notation "NM" => nestedAmbientModule C w.embedding i f g
local notation "NC" => nestedConormalModule C w.embedding i f g
local notation "NJ" => nestedAdjunctionModule C w.embedding i f g
local notation "hk" => actualRRFrozenPacketAtlas_mem
  C hregular hdim w p hp j i a r k b h W hRange hqW
local notation "fv" => actualRRFrozenOriginalStalkEquationsAt
  C hregular hdim w p hp j k hk
local notation "tv" => actualRRFrozenGreenAmbientStalkLift
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW
local notation "lv" => actualRRFrozenPointLinearFamily C hregular hdim w p hp j
local notation "Mdet" => actualRRFrozenPointEquationMatrixAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "dc" => actualRRFrozenComplexAmbientDifferential C hregular hdim w p hp j


local macro "frozenFrameData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "i₀" => (frozenFrameData% originalPointChart) C E w.embedding j₀
local notation "SI" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "Srow" => actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j
variable (omega_rel : (greenResidueLines% actualRRDivisor) C₀)
  (eCanonical : (greenResidueLines% actualRRDivisorSheaf)
    C₀ hregular hdim omega_rel ≅ omegaAdj C)
local notation "Nω" => (greenResidueLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "rawPoint" => actualRRNormalizedFrozenPointChartResiduePoint
  C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
    W hW hRange hqW omega_rel eCanonical
local notation "ηG" => actualRRHorizontalFrozenEquationResidueVector
  C hregular hdim hSmooth w P A hConnected p hp omega_rel eCanonical
    j i a r k b h qB W hW hWG hRange hqW

/-- The original omegaPN-i₀ frame is the SIGNED raw point-linear top wedge,
tensored with the same inverse ideal vector. The packet's chart remains i;
the coordinate transition is proved by OmegaTransport, not suppressed. -/
theorem actualRRFrozenSerreOriginalPointFrame_eq_pointChart :
    actualRRFrozenSerreOriginalPointFrame
      C hregular hdim hSmooth w P A hConnected p hp j k hk =
      (-1 : ℂ)^(i₀).val • rawPoint := by
  rw [actualRRFrozenSerreOriginalPointFrame_presentation
    C hregular hdim hSmooth w P A hConnected p hp j k hk omega_rel eCanonical]
  rw [actualRRFrozenSerreOriginalOmegaPoint_eq_pointChart
    C hregular hdim w p hp j i a r k b h W hW hRange hqW]
  simp only [actualRRNormalizedFrozenPointChartResiduePoint,
    actualRRHorizontalDirectGreenResidueVector,actualRRCanonicalGreenTensorVector,
    map_smul,TensorProduct.smul_tmul']

/-- The actual framed coordinate is interpreted in the original signed
ambient chart frame. Its existing recursive Ext adapter is not counted twice. -/
theorem actualRRFrozenSerreExtPoint_eq_pointChart
    (ξ : Ext (Srow).X₁ (ModuleCat.of B B) C.codimension) :
    actualRRFrozenSerreExtPoint C hregular hdim hSmooth w P A hConnected
      p hp j k hk W hWG hqW hW ξ =
    ((-1 : ℂ)^(i₀).val * actualRRFrozenFramePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW ξ) •
      rawPoint := by
  rw [actualRRFrozenSerreExtPoint,actualRRFrozenSerreOriginalPointFrame_eq_pointChart,
    smul_smul,mul_comm]

/-- The concrete corrected common Ext cycle is the SAME genuine dfG/fG
point vector up to its computed recursive/cone/chart sign. The actual detA
has not been normalized away: both displayed determinants cancel by the
already proved equality ηG=εB(detA)·rawPoint. -/
theorem actualRRFrozenSerreExtPoint_corrected :
    actualRRFrozenSerreExtPoint C hregular hdim hSmooth w P A hConnected
      p hp j k hk W hWG hqW hW
      (actualRRFrozenCorrectionExtClass C hregular hdim w p hp j k hk) =
    (-1 : ℂ)^(actualRRFrozenCorrectionLocalExponent C hregular hdim w p hp j + (i₀).val) •
      ηG := by
  rw [actualRRFrozenSerreExtPoint_eq_pointChart,
    actualRRFrozenFramePointEvaluation_corrected,
    actualRRFrozenCorrectionFramedPointCoefficient_determinant,
    actualRRHorizontalFrozenEquationResidueVector_eq_det_pointChart,
    pow_add,smul_smul]
  congr 1
  ring

end ArithCoh.Faltings.RiemannRochConstruction
