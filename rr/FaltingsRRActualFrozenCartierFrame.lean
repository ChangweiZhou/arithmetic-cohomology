import FaltingsRRActualFrozenCartierBoundary
import FaltingsRRActualSelectedAmbientCoefficient
import FaltingsRRActualFrozenPointEquationChangeAt
import RequestProject.RelativeCanonical.PullbackUnitEndomorphism
import RequestProject.RelativeCanonical.SectionFrameRestrictionFormula
import RequestProject.SerreLambda.ExtPullbackUnitIsoCoherence

/-! SOURCE ONLY / UNCOMPILED. The particular frozen Green Cartier frame on
exactly the original localized Q and P coefficient modules. The frame is the
original regularEquationSection frame on SAME W. Its inclusion coefficient is
the prescribed germ tG, not a scalar chosen from Ext or trace. -/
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


local notation "R" => (Xσ).presheaf.stalk xj
local notation "ρ" => ((iσ).stalkMap xj).hom
local instance : Algebra B R := (ρ).toAlgebra
local notation "s" => (Xσ).fromSpecStalk xj
local notation "vW" => W.fromSpecStalkOfMem xj (hqW ⟨_,rfl⟩)
local notation "PBs" => Scheme.Modules.pullback s
local notation "PBW" => Scheme.Modules.pullback vW
local notation "Jp" => (q[j]).val.ker
local notation "tW" => (Xσ).presheaf.map (homOfLE hWG).op (dG).2.2.1
local notation "ΓR" => moduleSpecΓFunctor (R := R)
local notation "Res" => ModuleCat.restrictScalars ρ
local notation "S" => actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j

variable (hW : IsAffineOpen W)

/-- Canonical tilde/Gamma unit at the actual curve stalk. -/
private def frozenCartierSpecUnitIso :
    (ΓR).obj (SheafOfModules.unit (Spec R).ringCatSheaf) ≅ ModuleCat.of R R :=
  (ΓR).mapIso (tildeSelf (R := R)).symm ≪≫
    ((tilde.toTildeΓNatIso (R := R)).app (ModuleCat.of R R)).symm

private theorem frozenCartierSpecUnitIso_inv (a : R) :
    (frozenCartierSpecUnitIso C hregular hdim w p hp j).inv a =
      (StructureSheaf.globalSectionsIso R).hom a := rfl

/-- The SAME frozen equation frame, pulled back through the actual
Spec(stalk) factorization of W. Neither that factorization nor Spec(stalk)
is asserted to be an open immersion. -/
def actualRRFrozenCartierIdealPullbackFrame :
    (PBs).obj (Jp).toModules ≅ SheafOfModules.unit (Spec R).ringCatSheaf :=
  (Scheme.Modules.pullbackCongr (W.fromSpecStalkOfMem_ι xj (hqW ⟨_,rfl⟩)).symm).app _ ≪≫
    (Scheme.Modules.pullbackComp vW W.ι).symm.app _ ≪≫
    (PBW).mapIso ((Scheme.Modules.restrictFunctorIsoPullback W.ι).symm.app _ ≪≫
      cartierRestrictionUnitIso Jp ⟨W,hW⟩ tW
        (actualRRCanonicalFrozenGreenEquation_regular
          C hregular hdim hSmooth w P A hConnected p hp j W hW hWG)
        (actualRRCanonicalFrozenGreenEquation_ideal
          C hregular hdim hSmooth w P A hConnected p hp j W hW hWG)) ≪≫
    pullbackUnitIso vW

local notation "eG" => actualRRFrozenCartierIdealPullbackFrame
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW
local notation "eU" => frozenCartierSpecUnitIso C hregular hdim w p hp j

private def frozenCartierRestrictedInclusion :
    (Jp).toModules.restrict W.ι ⟶ SheafOfModules.unit W.toScheme.ringCatSheaf :=
  (Scheme.Modules.restrictFunctor W.ι).map (Jp).toModulesι ≫
    (Scheme.Modules.restrictUnitIso W.ι).hom

private def frozenCartierRestrictedScalar :
    SheafOfModules.unit W.toScheme.ringCatSheaf ⟶
      SheafOfModules.unit W.toScheme.ringCatSheaf :=
  (cartierRestrictionUnitIso Jp ⟨W,hW⟩ tW
    (actualRRCanonicalFrozenGreenEquation_regular
      C hregular hdim hSmooth w P A hConnected p hp j W hW hWG)
    (actualRRCanonicalFrozenGreenEquation_ideal
      C hregular hdim hSmooth w P A hConnected p hp j W hW hWG)).inv ≫
    frozenCartierRestrictedInclusion C hregular hdim w p hp j W

/-- Literal original section-frame coefficient, before any stalk or point
map: the inclusion of the regularEquationSection is exactly tW. -/
private theorem frozenCartierRestrictedScalar_one :
    (frozenCartierRestrictedScalar
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hW).val.app
        (Opposite.op ⊤) 1 = W.topIso.inv tW := by
  simp only [frozenCartierRestrictedScalar, frozenCartierRestrictedInclusion,
    cartierRestrictionUnitIso, ModuleCat.comp_apply]
  rw [sectionFrameRestrictionUnitIso_inv_apply]
  simp only [sectionFrameCoordinates, LinearEquiv.coe_ofBijective,
    LinearMap.toSpanSingleton_apply, map_one, one_smul]
  change (W.ι.appIso ⊤).hom
    ((Jp).toModulesι.app (W.ι ''ᵁ ⊤)
      ((Jp).toModules.presheaf.map (homOfLE (W.ι_image_le ⊤)).op
        ((Jp).regularEquationSection ⟨W,hW⟩ tW _))) = W.topIso.inv tW
  rw [Scheme.IdealSheafData.toModulesι_app_restrict,
    Scheme.IdealSheafData.toModulesι_regularEquationSection]
  simp only [Scheme.Opens.ι_appIso, Iso.refl_hom, Scheme.Opens.topIso_inv]

/-- The inclusion conjugated by the actual frozen frame is precisely the
pullback of that displayed original unit endomorphism. -/
private theorem frozenCartierPullbackScalar :
    (eG).inv ≫ (PBs).map (Jp).toModulesι ≫ (pullbackUnitIso s).hom =
      pullbackUnitEndomorphism vW
        (frozenCartierRestrictedScalar
          C hregular hdim hSmooth w P A hConnected p hp j W hWG hW) := by
  dsimp only [actualRRFrozenCartierIdealPullbackFrame,
    frozenCartierRestrictedScalar, frozenCartierRestrictedInclusion,
    pullbackUnitEndomorphism, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv]
  simp only [Functor.map_comp, Category.assoc]
  rw [← (Scheme.Modules.pullbackComp vW W.ι).inv.naturality (Jp).toModulesι]
  rw [← (Scheme.Modules.pullbackCongr
    (W.fromSpecStalkOfMem_ι xj (hqW ⟨_,rfl⟩)).symm).inv.naturality (Jp).toModulesι]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    NatTrans.naturality_assoc,
    pullbackUnitIso_comp, pullbackUnitIso_congr]

/-- At the actual stalk the SAME inclusion coefficient is the actual tG
germ. This proves the scalar; it is not a hypothesis in the row comparison. -/
theorem actualRRFrozenCartierIdealPullbackFrame_inclusion_one :
    (eU).hom ((ΓR).map ((PBs).map (Jp).toModulesι ≫ (pullbackUnitIso s).hom)
      ((ΓR).map (eG).inv ((eU).inv 1))) = tG := by
  change (eU).hom ((ΓR).map ((eG).inv ≫ (PBs).map (Jp).toModulesι ≫
    (pullbackUnitIso s).hom) ((eU).inv 1)) = tG
  rw [frozenCartierPullbackScalar, frozenCartierSpecUnitIso_inv, map_one]
  change (StructureSheaf.globalSectionsIso R).inv
    ((pullbackUnitEndomorphism vW _).val.app (Opposite.op ⊤) 1) = tG
  rw [pullbackUnitEndomorphism_apply_one, frozenCartierRestrictedScalar_one]
  have h := congrArg (fun z => (Scheme.ΓSpecIso Γ(Xσ,W)).inv ≫
      z.appTop ≫ (Scheme.ΓSpecIso R).hom)
    (W.fromSpecStalkOfMem_toSpecΓ xj (hqW ⟨_,rfl⟩))
  have hmap : W.topIso.inv ≫ (vW).appTop ≫ (Scheme.ΓSpecIso R).hom =
      (Xσ).presheaf.germ W xj (hqW ⟨_,rfl⟩) := by
    simpa only [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ,
      Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] using h
  have he := ConcreteCategory.congr_hom hmap tW
  simpa only [actualRRFrozenGreenEquationGerm, CommRingCat.comp_apply,
    Iso.hom_inv_id_apply, Iso.inv_hom_id_apply] using he

/-- Multiplication by the actual frozen germ as a B-linear map. -/
def actualRRFrozenCartierGermMul :
    (Res).obj (ModuleCat.of R R) ⟶ (Res).obj (ModuleCat.of R R) :=
  ModuleCat.ofHom
    { toFun := fun a => tG * a
      map_add' := by intro a b; exact mul_add _ _ _
      map_smul' := by intro b a; simp only [Algebra.smul_def]; ring }

/-- Pointwise coefficient equality on the actual module, not just on a
unit vector after taking a residue field. -/
theorem actualRRFrozenCartierIdealPullbackFrame_inclusion :
    (Res).map ((ΓR).map ((PBs).map (Jp).toModulesι ≫ (pullbackUnitIso s).hom)) ≫
      ((Res).mapIso eU).hom =
    ((Res).mapIso ((ΓR).mapIso eG ≪≫ eU)).hom ≫
      actualRRFrozenCartierGermMul C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW := by
  apply (cancel_epi ((Res).mapIso ((ΓR).mapIso eG ≪≫ eU)).inv).1
  apply ModuleCat.hom_ext
  ext a
  have h := actualRRFrozenCartierIdealPullbackFrame_inclusion_one
    C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW
  have ha := congrArg (fun x => a • x) h
  simpa only [Functor.mapIso_inv, Iso.trans_inv, Functor.map_comp,
    ModuleCat.comp_apply, map_smul, smul_eq_mul, mul_one,
    actualRRFrozenCartierGermMul, mul_comm] using ha

/-- SAME original localized ideal coefficient, in the genuine frozen
Cartier frame. The first two maps were fixed before choosing the frozen frame. -/
def actualRRFrozenCartierIdealCoefficientFrame :
    (S).X₁ ≅ (Res).obj (ModuleCat.of R R) := by
  have e₀ := (frozenConeData% originalPointStalkGeometricSectionsIso) C E w.embedding j₀
    (arithmeticSerrePushforward C₀ (immersionIdealSheaf (E).ι) (E).cartier)
  have e₁ := actualRRCanonicalSelectedAmbientIdealCoefficientIso
    C hregular hdim hSmooth w P A hConnected p hp j
  simpa only [frozenConeData% originalPointAmbientStalk,
    frozenConeData% originalAmbientPoint, frozenConeData% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply] using
    e₀ ≪≫ e₁ ≪≫ (Res).mapIso ((ΓR).mapIso eG ≪≫ eU)

/-- SAME original P coefficient in its canonical unit frame, retaining the
two original pullback-unit comparisons. -/
def actualRRFrozenCartierUnitCoefficientFrame :
    (S).X₂ ≅ (Res).obj (ModuleCat.of R R) := by
  have e₀ := (frozenConeData% originalPointStalkGeometricSectionsIso) C E w.embedding j₀
    (arithmeticSerrePushforward C₀ (SheafOfModules.unit C.X.ringCatSheaf)
      (locallyRankOne_unit C.X))
  have e₁ := actualRRCanonicalSelectedAmbientUnitCoefficientIso C hregular hdim w p hp j
  simpa only [frozenConeData% originalPointAmbientStalk,
    frozenConeData% originalAmbientPoint, frozenConeData% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply] using e₀ ≪≫ e₁ ≪≫ (Res).mapIso eU

/-- The original Q→P coefficient arrow, with its literal original
augmentations, is multiplication by the SAME frozen local parameter. -/
theorem actualRRFrozenCartierCoefficientFrame_inclusion :
    (S).f ≫ (actualRRFrozenCartierUnitCoefficientFrame C hregular hdim w p hp j).hom =
    (actualRRFrozenCartierIdealCoefficientFrame
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW).hom ≫
      actualRRFrozenCartierGermMul C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW := by
  dsimp only [actualRRFrozenCartierUnitCoefficientFrame,
    actualRRFrozenCartierIdealCoefficientFrame, Iso.trans_hom]
  rw [← Category.assoc, frozenConeData% originalPointStalkGeometricSections_inclusion,
    Category.assoc, actualRRCanonicalSelectedAmbientCoefficient_inclusion]
  simp only [Category.assoc]
  rw [actualRRFrozenCartierIdealPullbackFrame_inclusion]

end ArithCoh.Faltings.RiemannRochConstruction
