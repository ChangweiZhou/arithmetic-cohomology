import FaltingsRRActualFrozenSerrePointFrame
import FaltingsRRActualNormalizedFrozenWedge
import FaltingsRRActualFrozenProjectiveDifferentials
import FaltingsRRActualFrozenPacketOmegaUnit
import FaltingsRROriginalPresentedSectionUnit
import FaltingsRROriginalOmegaPointTransition
import RequestProject.Archimedean.ActualAmbientCanonicalDifferentialSquare

/-! SOURCE ONLY / UNCOMPILED. The original omegaAdj point frame in the
SAME eta-packet receiver. Both projective chart labels are retained. The
source scalar is the actual original negative-twist transition and is
cancelled against the identical signed differential transition. -/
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


local macro "omegaPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "i₀" => (omegaPoint% originalPointChart) C E w.embedding j₀
local notation "DN" => Module.Dual T (⋀[T]^C.codimension NC)
local notation "ng" => originalRRNormalGenerator C w.embedding i f g k b h
local notation "Jpoint" => actualRRNormalizedFrozenTensorCoordinate
  C hregular hdim w p hp j i a r W hW hRange hqW
local notation "sectionPoint" => originalRRAdjunctionPointSectionEquiv
  C w.embedding i a r k b h W hW hRange (q[j]).val hqW
local notation "sectionNested" => originalRRSectionScalarNestedReceiver
  C w.embedding i a r k b h W hW hRange ℂ
local notation "omegaPoint" => actualRRFrozenSerreOriginalOmegaPoint
  C hregular hdim w p hp j k hk


open ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
local notation "π" => complexFibreι C₀ w.embedding
local notation "Vpacket" => OriginalAdjunctionTensorCover.originalTensorCover C (k,i)
local notation "sPacket" => actualRRFrozenPacketOmegaUnitSection C w.embedding i f g k b h
local notation "mPacket" => ng ⊗ₜ[T]
  ((-1:T)^i.val • exteriorPower.ιMulti T C.dimension (nestedAmbientBasis C w.embedding i f g))
local notation "pointPacket" => actualRRFrozenSerrePacketOmegaPoint
  C hregular hdim w p hp j i a r k b h W hRange hqW
local notation "ρi" => actualRRFrozenPacketAmbientPolynomialScalar
  C hregular hdim w p hp j i a r W hRange hqW
local notation "ep" => actualRRNormalizedFrozenAmbientPointEquiv
  C hregular hdim w p hp j i a r W hW hRange hqW
local notation "τ" => actualRRFrozenProjectiveTransitionScalar
  C hregular hdim w p hp j i a r W hRange hqW

private theorem packetOriginalPoint_nested :
    sectionNested (sectionPoint pointPacket) = (1:ℂ) ⊗ₜ[T] mPacket := by
  have hu := actualRRFrozenPacketOmegaUnit_mem C w.embedding i f g k b h
  have hWV : W ≤ π ⁻¹ᵁ Vpacket := by
    intro x hx
    obtain ⟨z,hz⟩ := hRange hx
    simpa only [← hz,Scheme.Hom.comp_apply] using hu z trivial
  have hs : geometricComplexPointSection L (q[j]).val W hqW
      (originalRRPresentedSection L u W hRange sPacket) = pointPacket := by
    rw [actualRRFrozenPacketOmegaUnitSection_original]
    simpa only [refinedLinePullbackIso,Iso.trans_inv,
      Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,
      actualRRFrozenSerrePacketOmegaPoint,actualRRFrozenSerrePacketOmegaSection,
      canonicalPullbackSection,
      geometricComplexPointSection] using
      originalRRPresentedSection_arithmetic_point π (omegaAdj C) u Vpacket hu
        W hRange hWV
        (sheafTensorSection (arithmeticNormalDeterminant C)
          (arithmeticAmbientCanonical C) Vpacket
          (((OriginalAdjunctionTensorCover.normalCoordinates C (k,i)).e Vpacket le_rfl).symm 1
            ⊗ₜ[Γ(C.X,Vpacket)]
           ((OriginalAdjunctionTensorCover.ambientCoordinates C (k,i)).e Vpacket le_rfl).symm 1))
        (q[j]).val hqW
  rw [← hs,originalRRAdjunctionPointSectionEquiv_section_tmul]
  simp only [originalRRSectionScalarNestedReceiver,LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul]
  have hunit := originalRRPresentedSection_extension L u NJ
    (omegaAdjNestedIso C w.embedding i f g k b h) W hW hRange α
    (commonRefinementRingMap_spec_comp u W hW hRange) sPacket mPacket
    (actualRRFrozenPacketOmegaUnitSection_nested C w.embedding i f g k b h)
  change originalRRSectionNestedReceiver C w.embedding i a r k b h W hW hRange
    (originalRRPresentedSection L u W hRange sPacket) = (1:U) ⊗ₜ[T] mPacket at hunit
  rw [hunit,TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,one_smul]

/-- The fixed packet ambient basis maps to the derivative of the SAME
original packet polynomial coordinate. This is the existing universal-D
receiver, followed by the original curve-stalk-to-point scalar map. -/
private theorem packetAmbientPoint_basis (v : Fin C.dimension) :
    ep ((1:ℂ) ⊗ₜ[T] nestedAmbientBasis C w.embedding i f g v) = dc (ρi (MvPolynomial.X v)) := by
  have hv : nestedAmbientBasis C w.embedding i f g v =
      (1:T) ⊗ₜ[principalRing C w.embedding i a]
        ((1:principalRing C w.embedding i a) ⊗ₜ[chartRing C₀ w.embedding i]
          ((1:chartRing C₀ w.embedding i) ⊗ₜ[MvPolynomial (Fin C.dimension) ℂ]
            KaehlerDifferential.D ℂ (MvPolynomial (Fin C.dimension) ℂ) (MvPolynomial.X v))) := by
    simp only [nestedAmbientBasis,Module.Basis.map_apply,extendedAmbientBasis_apply,
      ambientAssociativity]
    exact ModuleCat.extendScalarsComp_hom_app_one_tmul (f).hom (g).hom _ _
  rw [hv]
  change ep (TensorProduct.AlgebraTensorModule.cancelBaseChange T R ℂ ℂ NM
    ((1:ℂ) ⊗ₜ[R] ((1:R) ⊗ₜ[T] _))) = _
  simp only [actualRRNormalizedFrozenAmbientPointEquiv,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.baseChange_tmul]
  have hd : actualRRNormalizedFrozenAmbientStalkEquiv
      C hregular hdim w p hp j i a r W hW hRange hqW
        ((1:R) ⊗ₜ[T] ((1:T) ⊗ₜ[principalRing C w.embedding i a]
          ((1:principalRing C w.embedding i a) ⊗ₜ[chartRing C₀ w.embedding i]
            ((1:chartRing C₀ w.embedding i) ⊗ₜ[MvPolynomial (Fin C.dimension) ℂ]
              KaehlerDifferential.D ℂ (MvPolynomial (Fin C.dimension) ℂ) (MvPolynomial.X v))))) =
      (1:R) ⊗ₜ[B] KaehlerDifferential.D ℂ B (ρi (MvPolynomial.X v)) := by
    rw [← actualRRFrozenPacketAmbientComplexAlgebra_eq_point
      C hregular hdim w p hp j i a r W hRange hqW]
    exact actualRRFrozenPacketNestedAmbientStalkEquiv_D
      C hregular hdim w p hp j i a r W hW hRange hqW (MvPolynomial.X v)
  rw [hd,TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,one_smul]
  rfl

private theorem originalExteriorDegree_symm
    {R₁ M₁ : Type*} [CommRing R₁] [AddCommGroup M₁] [Module R₁ M₁]
    {m n : ℕ} (heq : m=n) :
    (exteriorDegreeEquiv (R:=R₁) (M:=M₁) heq).symm = exteriorDegreeEquiv heq.symm := by
  subst n
  rfl

private theorem packetOriginalPoint_coordinate :
    Jpoint (sectionNested (sectionPoint pointPacket)) =
      ((1:ℂ) ⊗ₜ[T] ng) ⊗ₜ[ℂ]
        ((-1:ℂ)^i.val • exteriorPower.ιMulti ℂ (C.codimension+1)
          (fun v => dc (ρi (MvPolynomial.X (Fin.cast C.codimension_add_one v))))) := by
  rw [packetOriginalPoint_nested]
  change ((1:ℂ) ⊗ₜ[T] ng) ⊗ₜ[ℂ]
    (exteriorPower.map (C.codimension+1) (ep).toLinearMap
      ((exteriorDegreeEquiv (R:=ℂ) C.codimension_add_one).symm
        (topExteriorScalarExtension (S:=ℂ) (nestedAmbientBasis C w.embedding i f g)
          ((1:ℂ) ⊗ₜ[T] ((-1:T)^i.val •
            exteriorPower.ιMulti T C.dimension (nestedAmbientBasis C w.embedding i f g)))))) = _
  have ht : topExteriorScalarExtension (S:=ℂ) (nestedAmbientBasis C w.embedding i f g)
      ((1:ℂ) ⊗ₜ[T] ((-1:T)^i.val •
        exteriorPower.ιMulti T C.dimension (nestedAmbientBasis C w.embedding i f g))) =
      (-1:ℂ)^i.val • exteriorPower.ιMulti ℂ C.dimension
        (fun v => (1:ℂ) ⊗ₜ[T] nestedAmbientBasis C w.embedding i f g v) := by
    rw [← TensorProduct.smul_tmul]
    simp only [Algebra.smul_def,map_pow,map_neg,map_one,mul_one,
      topExteriorScalarExtension_tmul_wedge]
  rw [ht,map_smul,map_smul]
  have hdeg : (exteriorDegreeEquiv (R:=ℂ) C.codimension_add_one).symm
      (exteriorPower.ιMulti ℂ C.dimension
        (fun v => (1:ℂ) ⊗ₜ[T] nestedAmbientBasis C w.embedding i f g v)) =
      exteriorPower.ιMulti ℂ (C.codimension+1)
        (fun v => (1:ℂ) ⊗ₜ[T]
          nestedAmbientBasis C w.embedding i f g (Fin.cast C.codimension_add_one v)) := by
    rw [originalExteriorDegree_symm,exteriorDegreeEquiv_wedge]
  rw [hdeg]
  simp only [exteriorPower.map_apply_ιMulti,Function.comp_def,packetAmbientPoint_basis]

/-- Exact original cross-chart frame readback. The source chart i₀ and
eta-packet chart i remain distinct throughout both genuine transition laws. -/
theorem actualRRFrozenSerreOriginalOmegaPoint_coordinate :
    Jpoint (sectionNested (sectionPoint omegaPoint)) =
      ((1:ℂ) ⊗ₜ[T] ng) ⊗ₜ[ℂ]
        ((-1:ℂ)^(i₀).val • exteriorPower.ιMulti ℂ (C.codimension+1)
          (fun v => dc (lv v))) := by
  rw [actualRRFrozenSerreOriginalOmegaPoint_transition
    C hregular hdim w p hp j i a r k b h W hRange hqW]
  rw [map_smul,map_smul,map_smul,packetOriginalPoint_coordinate,
    ← TensorProduct.tmul_smul]
  apply congrArg (fun z => ((1:ℂ) ⊗ₜ[T] ng) ⊗ₜ[ℂ] z)
  have ht := congrArg ((exteriorDegreeEquiv (R:=ℂ) C.codimension_add_one).symm)
    (actualRRFrozenProjectivePointWedge_transition
      C hregular hdim w p hp j i a r W hRange hqW)
  simpa only [map_smul,originalExteriorDegree_symm,exteriorDegreeEquiv_wedge,
    actualRRFrozenPointLinearFamily] using ht.symm

/-- The original geometric omegaAdj point, in the SAME packet's raw
conormal-point coordinate. No independent frame or scalar is supplied. -/
theorem actualRRFrozenSerreOriginalOmegaPoint_eq_pointChart :
    actualRRFrozenSerreOriginalOmegaPoint C hregular hdim w p hp j k hk =
      (-1:ℂ)^(i₀).val • actualRRNormalizedFrozenPointChartConormalPoint
        C hregular hdim w p hp j i a r k b h W hW hRange hqW := by
  apply (sectionPoint).injective
  apply (sectionNested).injective
  apply (Jpoint).injective
  rw [actualRRFrozenSerreOriginalOmegaPoint_coordinate]
  simp only [actualRRNormalizedFrozenPointChartConormalPoint,
    actualRRNormalizedFrozenPointChartClass,map_smul,
    LinearEquiv.apply_symm_apply,TensorProduct.tmul_smul]

end ArithCoh.Faltings.RiemannRochConstruction
