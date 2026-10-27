import FaltingsRROriginalCartierRawStalkRoof
import FaltingsRROriginalCartierRawPointConeStalk
import FaltingsRRActualCanonicalResidueConeData

/-! SOURCE ONLY / UNCOMPILED. Descent of the strict original roof and
singleton squares to the SAME actual cone homology. The raw point class
maps to the existing signed corrected common class, including its actual
boundary and column factor. No geometric normalization is imported. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex CochainComplex
open ArithCoh.PNSerre
open scoped TensorProduct
open scoped Classical

local macro "atlasStalkLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "atlasStalkOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "correction36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "signedCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedClass%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
  (p : (atlasStalkLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (atlasStalkLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (atlasStalkLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((atlasStalkLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (atlasStalkOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "πσ" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj

variable (k : C.regularImmersion.ι)
  (hk : (complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding) ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) (((atlasStalkOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
local notation "ac" => (⟨k,hk⟩ : {a : C.regularImmersion.ι // πσ yj ∈ C.regularImmersion.U a})

local notation "U" => C.regularImmersion.U ac.1
local notation "hU" => C.regularImmersion.affine ac.1
local notation "rs" => C.regularImmersion.equations ac.1


local notation "φ" => actualRRFrozenOriginalAtlasStalkMapAt C hregular hdim w p hp j k hk
local notation "f₀" => actualRRFrozenOriginalAtlasEquationsAt C hregular hdim w p hp j k hk
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "I₀" => C.regularImmersion.ideal k
local notation "J" => RingHom.ker ((iσ).stalkMap xj).hom

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "T" => (correction36% originalPointAffineRing) C
local notation "θ" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j
local notation "ρ" => ((iσ).stalkMap xj).hom
local notation "A" => (Xσ).presheaf.stalk xj
local instance : Algebra B A := (ρ).toAlgebra
local notation "ι₀" => (correction36% originalPointAffineScalar) C E w.embedding j₀
local notation "FS" => ModuleCat.extendScalars θ
local notation "Pₐ" => (correction36% originalPointAffineSourceResolution) C E w.embedding j₀
local notation "Qₐ" => (correction36% originalPointAffineCommonResolution) C E w.embedding j₀
local notation "Kₐ" => (correction36% originalPointAffineTargetResolution) C E w.embedding j₀
local notation "fₐ" => (correction36% originalPointAffineEquations) C E w.embedding j₀
local notation "R₀" => Γ(P₀,ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))
local notation "S₀" => Γ(C.X,C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))


open ArithCoh.Projective ArithCoh.PNSerre
local notation "i₀" => (correction36% originalPointChart) C E w.embedding j₀
local notation "V₀" => standardOpen (𝓞 K) C.dimension i₀
local notation "GI" => (Scheme.Modules.pushforward C.embedding).obj (immersionIdealSheaf (E).ι)
local notation "GO" => (Scheme.Modules.pushforward C.embedding).obj
  (SheafOfModules.unit C.X.ringCatSheaf)
local notation "ιI" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion (E).ι)
local instance : (GI).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (E).cartier
local instance : (GO).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (locallyRankOne_unit C.X)
local notation "QA" => commonTwistSectionResolution (𝓞 K) C.dimension GI GO ιI
  V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
local notation "Q" => actualRRFrozenCorrectionQ C hregular hdim w p hp j
local notation "DQ" => commonTwistDualSheafComplex (𝓞 K) C.dimension GI GO ιI
local notation "Ev" => SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V₀)
local notation "FT" => ModuleCat.extendScalars ι₀
local notation "EB" => ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).obj
  (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ)
local notation "HQ" => (Q).complex.linearYonedaObj B (ModuleCat.of B B)
local notation "ωFrame" => omegaCoefficientFrame (𝓞 K) C.dimension V₀ i₀ le_rfl

local instance : Algebra R₀ T := (ι₀).toAlgebra
local instance : Algebra T B := (θ).toAlgebra

local notation "PA" => s3bAffineSectionResolution (𝓞 K) C.dimension GO
  V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
local notation "P" => actualRRFrozenCorrectionP C hregular hdim w p hp j
local notation "DU" => s3bDualSheafComplex (𝓞 K) C.dimension GO
local notation "EP" => ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).obj
  (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DU)
local notation "HP" => (P).complex.linearYonedaObj B (ModuleCat.of B B)
local notation "rH" => actualRRFrozenCorrectionRightHom C hregular hdim w p hp j
local notation "r" => actualRRFrozenCorrectionRight C hregular hdim w p hp j
local notation "rA" => commonTwistSectionRight (𝓞 K) C.dimension GI GO ιI V₀
local notation "RH" => affineResolutionHomRowMap Q P rH (ModuleCat.of B B)

local notation "G" => Ev ⋙ FT ⋙ FS
local notation "GZ" => (G).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "GI0" => immersionIdealSheaf (E).ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "uI" => immersionIdealInclusion (E).ι
local notation "a" => originalCartierDualSheafTruncationArrow C (E).ι (E).cartier hO
local notation "J₀" => s3bSerreTruncation C O
local notation "J₁" => arithmeticCommonTwistSerreTruncation C GI0 O (E).cartier hO uI
local notation "j₀ι" => s3bSerreTruncationι C O
local notation "j₁ι" => arithmeticCommonTwistSerreTruncationι C GI0 O (E).cartier hO uI
local notation "DUZ" => (DU).extend ComplexShape.embeddingUpNat
local notation "DQZ" => (DQ).extend ComplexShape.embeddingUpNat
local notation "rSheaf" => commonTwistDualSheafRightZ (𝓞 K) C.dimension GI GO ιI
local notation "rB" => (GZ).map rSheaf
local notation "rHom" => originalCartierStalkDualRightZ C hregular hdim w p hp j
local notation "DC" => actualRRFrozenCorrectionDualCone C hregular hdim w p hp j
local notation "c" => (C.codimension : ℤ)
local notation "S" => originalCartierDualSingleRow C (E).ι (E).cartier hO
local notation "p₀" => s3bSerreTruncationToSingle C O hO
local notation "p₁" => arithmeticCommonTwistSerreToSingle C GI0 O (E).cartier hO uI

local macro "rawStalkCoverage%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientCoverage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "rawStalkCoefficient%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "rawStalkRoof%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierLocalizedDualRoof
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "R" => 𝓞 K
local notation "γ" => w.embedding.comp (algebraMap R K)
local notation "α₀" => standardChartScalar R C.dimension i₀
local notation "ρ₀" => ((θ).comp ι₀).comp α₀
local notation "β" => (θ).comp (MvPolynomial.C : ℂ →+* T)
local notation "Fℂ" => ModuleCat.extendScalars γ
local notation "FB" => ModuleCat.extendScalars ρ₀
local notation "BCℂ" => (Fℂ).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "BCB" => (FB).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "Res" => ModuleCat.restrictScalars β
local notation "ResZ" => (Res).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "DP" => actualRRFrozenCorrectionDualP C hregular hdim w p hp j
local notation "DQH" => actualRRFrozenCorrectionDualQ C hregular hdim w p hp j
local notation "dR" => actualRRFrozenCorrectionDualArrow C hregular hdim w p hp j
local notation "PR" => s3bPolyData R C.dimension GO C.dimension_pos
local notation "QR" => commonTwistPolyData R C.dimension GI GO ιI C.dimension_pos
local notation "GPR" => (totG R C.dimension PR (allSlots PR) (allSlots_ok PR)).complex
local notation "GQR" => (totG R C.dimension QR (allSlots QR) (allSlots_ok QR)).complex
local notation "Pℂ" => (correction36% originalPointPolyData) C w.embedding
local notation "Qℂ" => (correction36% originalPointCommonPolyData) C E w.embedding
local notation "GPℂ" => (totG ℂ C.dimension Pℂ (allSlots Pℂ) (allSlots_ok Pℂ)).complex
local notation "GQℂ" => (totG ℂ C.dimension Qℂ (allSlots Qℂ) (allSlots_ok Qℂ)).complex
local notation "CP" => originalCartierTotalDualCone C E w.embedding
local notation "rR" => originalCartierArithmeticDualArrow C E
local notation "rℂ" => originalCartierTotalDualArrow C E w.embedding
local notation "aP" => originalCartierUnitDualCoefficientMap C E w.embedding
local notation "aQ" => originalCartierCommonDualCoefficientMap C E w.embedding
local instance : Algebra R ℂ := (γ).toAlgebra
local instance : Algebra ℂ B := (β).toAlgebra
local instance : Algebra R B := (ρ₀).toAlgebra
local notation "aT" => originalCartierDualTotalTruncationArrow C (E).ι (E).cartier hO
local notation "AT" => originalCartierDualAmbientRow C (E).ι (E).cartier hO
local notation "TT" => originalCartierDualTranslatedRow C (E).ι (E).cartier hO
local notation "qT" => originalCartierDualTranslatedConeQuotient C (E).ι (E).cartier hO
local notation "rightT" => arithmeticCommonTwistSerreRoofRight C GI0 O (E).cartier hO uI
local notation "singleton" D => originalCartierSingletonStalkComplex C E w.embedding j₀ D

local macro "rawRoofComplex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierRawStalkComplex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "changeB" D => (rawRoofComplex% cartierStalkScalarChangeComplex)
  C hregular hdim w p hp j D
local notation "lP" => s3bSerreGeometricRoofLeft C O
local notation "lQ" => arithmeticCommonTwistSerreRoofLeft C GI0 O (E).cartier hO uI
local notation "eP" => (serreMapExtendIso G DU).hom ≫
  (originalCartierUnitStalkHomIsoZ C hregular hdim w p hp j).hom
local notation "eQ" => (serreMapExtendIso G DQ).hom ≫
  (originalCartierCommonStalkHomIsoZ C hregular hdim w p hp j).hom
local notation "localLeft" => originalCartierLocalizedDualLeftRoof C hregular hdim w p hp j
local notation "localCoord" => originalCartierLocalizedFullConeCoordinates C hregular hdim w p hp j
local notation "localTrunc" => originalCartierDualTruncatedConeStalk C E w.embedding j₀
local notation "coefCone" => originalCartierDualConeCoefficients C E w.embedding
local notation "rawCone" => originalCartierRawDualConeStalk C hregular hdim w p hp j

local notation "HRes" D => ((D.sc c).mapHomologyIso Res)
local notation "localQ" => originalCartierLocalizedHomConeQuotient C hregular hdim w p hp j
local notation "localRight" => originalCartierLocalizedDualRightQuotient C hregular hdim w p hp j
local notation "cxTrunc" => originalCartierComplexTruncationStalk C hregular hdim w p hp j
local notation "cxSupport" => originalCartierComplexSupportedSingleton C hregular hdim w p hp j

private theorem cartierRestrictionHomology_natural
    {D D' : CochainComplex (ModuleCat B) ℤ} (f : D ⟶ D') :
    homologyMap ((ResZ).map f) c ≫ (HRes D').hom =
    (HRes D).hom ≫ (Res).map (homologyMap f c) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor (ModuleCat B) (ComplexShape.up ℤ) c).map f) Res

/-- Localize the SAME original cone homology, retaining the genuine
restriction-of-scalars/homology comparison. -/
def originalCartierRawStalkHomology : (CP).homology c ⟶ (Res).obj ((DC).homology c) :=
  homologyMap rawCone c ≫ (HRes DC).hom

/-- The original translated supported H0 localized through its actual
single/q0/germ map, with the same homology comparison. -/
def originalCartierComplexSupportedHomology :
    ((BCℂ).obj (TT).X₃).homology c ⟶ (Res).obj (((GZ).obj (S).X₃).homology c) :=
  homologyMap cxSupport c ≫ (HRes ((GZ).obj (S).X₃)).hom

/-- Both independently defined original routes from the truncated total
cone to local supported H0 agree. -/
@[reassoc] theorem originalCartierRawStalkHomology_quotient_roof :
    homologyMap coefCone c ≫
      originalCartierRawStalkHomology C hregular hdim w p hp j ≫ (Res).map localQ =
    homologyMap ((BCℂ).map qT) c ≫
      originalCartierComplexSupportedHomology C hregular hdim w p hp j := by
  have hraw := congrArg (fun f => homologyMap f c)
    (originalCartierRawDualConeStalk_roof C hregular hdim w p hp j)
  have hq := congrArg (fun f => homologyMap f c)
    (originalCartierComplexSupportedSingleton_square C hregular hdim w p hp j)
  simp only [homologyMap_comp] at hraw hq
  unfold originalCartierRawStalkHomology originalCartierComplexSupportedHomology
  rw [← Category.assoc, ← Category.assoc, hraw]
  rw [Category.assoc, cartierRestrictionHomology_natural_assoc]
  rw [Category.assoc, ← (Res).map_comp, homologyMap_comp,
    originalCartierLocalizedHomConeQuotient_roof]
  rw [← cartierRestrictionHomology_natural, ← Category.assoc, ← hq, Category.assoc]

/-- Arbitrary original raw cone classes, not a presumed finite lift image.
The only inverse is the already proved original left-roof/coefficient map. -/
theorem originalCartierRawStalkHomology_quotient
    (x : (CP).homology c) :
    (Res).map localQ (originalCartierRawStalkHomology C hregular hdim w p hp j x) =
    originalCartierComplexSupportedHomology C hregular hdim w p hp j
      (homologyMap ((BCℂ).map qT) c
        (inv (homologyMap coefCone c) x)) := by
  letI := originalCartierDualConeCoefficients_Hc C E w.embedding
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap coefCone c)).1 inferInstance x
  have h := congrArg (fun f => f y)
    (originalCartierRawStalkHomology_quotient_roof C hregular hdim w p hp j)
  simp only [ModuleCat.comp_apply] at h
  rw [← ModuleCat.comp_apply, IsIso.hom_inv_id, ModuleCat.id_apply]
  exact h

/-- Restriction of scalars retains the literal cycle, not merely its rank
or an abstract isomorphic homology module. -/
private theorem cartierRestrictionHomology_cycle
    (D : CochainComplex (ModuleCat B) ℤ) (n : ℤ)
    (x : D.X n) (hx : D.d n (n+1) x = 0) :
    ((D.sc n).mapHomologyIso Res).hom
      (originalCartierTotalCycleClass ((ResZ).obj D) n x hx) =
    originalCartierTotalCycleClass D n x hx := by
  let h := (D.sc n).moduleCatLeftHomologyData
  let z : h.K := ⟨x,by simpa using hx⟩
  have h₁ := (signedClass% cartierTotalCycleClass_data) ((ResZ).obj D) n (h.map Res) z
  have h₂ := (signedClass% cartierTotalCycleClass_data) D n h z
  rw [h.mapHomologyIso_eq Res]
  change (Res).map h.homologyIso.inv ((h.map Res).homologyIso.hom
    (originalCartierTotalCycleClass ((ResZ).obj D) n x hx)) = _
  rw [show originalCartierTotalCycleClass ((ResZ).obj D) n x hx =
    (h.map Res).homologyIso.inv ((h.map Res).π z) from h₁]
  rw [← ModuleCat.comp_apply,Iso.inv_hom_id,ModuleCat.id_apply]
  exact h₂.symm

local macro "localPoint29%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local notation "zPoint" => originalCartierPointConeAtCodimension C hregular hdim w p hp j
local notation "zLocal" => actualRRFrozenCorrectionSignedConeTop C hregular hdim w p hp j
local notation "vSigned" => actualRRFrozenCorrectionSignedCommonCycle C hregular hdim w p hp j k hk

private theorem cartierCycleClosed_transport
    (D : CochainComplex (ModuleCat ℂ) ℤ) {a b : ℤ} (h : a=b)
    (x : D.X a) (hx : D.d a (a+1) x=0) :
    D.d b (b+1) ((eqToIso (congrArg D.X h)).hom x)=0 := by
  cases h
  simpa only [eqToIso_refl,Iso.refl_hom,ModuleCat.id_apply] using hx

private theorem cartierCycleClass_transport
    (D : CochainComplex (ModuleCat ℂ) ℤ) {a b : ℤ} (h : a=b)
    (x : D.X a) (hx : D.d a (a+1) x=0) :
    (eqToIso (congrArg (fun n => D.homology n) h)).hom
      (originalCartierTotalCycleClass D a x hx) =
    originalCartierTotalCycleClass D b ((eqToIso (congrArg D.X h)).hom x)
      (cartierCycleClosed_transport D h x hx) := by
  cases h
  rfl

private theorem cartierOriginalPointConeAtCodimension_closed : (CP).d c (c+1) zPoint = 0 := by
  let h : (C.dimension:ℤ)-1=c := by have h := C.codimension_add_one; omega
  exact cartierCycleClosed_transport CP h
    ((correction36% originalPointCartierConeTerm) C E w.embedding j₀)
    (by simpa only [show (C.dimension:ℤ)-1+1=C.dimension by omega] using
      (correction36% originalPointCartierConeTerm_closed) C E w.embedding j₀)

private theorem cartierOriginalPointConeClass_cast :
    actualRRCanonicalResiduePointConeClass C hregular hdim w p hp j₀ =
    originalCartierTotalCycleClass CP c zPoint
      (cartierOriginalPointConeAtCodimension_closed C hregular hdim w p hp j) := by
  let h : (C.dimension:ℤ)-1=c := by have h := C.codimension_add_one; omega
  exact cartierCycleClass_transport CP h
    ((localPoint29% originalPointCartierConeTerm) C E w.embedding j₀)
    (by simpa only [show (C.dimension:ℤ)-1+1=C.dimension by omega] using
      (localPoint29% originalPointCartierConeTerm_closed) C E w.embedding j₀)

/-- The original global point class goes to the actual signed corrected
common Ext cycle through the SAME q0/germ map. The explicit computed
local boundary, not an arbitrary choice of lift, supplies this equality. -/
theorem originalCartierRawStalkHomology_point :
    originalCartierRawStalkHomology C hregular hdim w p hp j
      (actualRRCanonicalResiduePointConeClass C hregular hdim w p hp j₀) =
    homologyMap (mappingCone.inr dR) c
      (originalCartierTotalCycleClass DQH c vSigned
        (actualRRFrozenCorrectionSignedCommonCycle_closed C hregular hdim w p hp j k hk)) := by
  rw [cartierOriginalPointConeClass_cast]
  unfold originalCartierRawStalkHomology
  rw [ModuleCat.comp_apply,originalCartierTotalCycleClass_map,
    originalCartierRawDualConeStalk_point]
  rw [cartierRestrictionHomology_cycle]
  exact actualRRFrozenCorrectionSignedConeTop_homology_inr C hregular hdim w p hp j k hk

end ArithCoh.Faltings.RiemannRochConstruction
