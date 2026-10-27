import FaltingsRROriginalCartierLocalizedQuotientSquare

/-! SOURCE ONLY / UNCOMPILED. The original arithmetic left roof and the
actual original coefficient map localize to the same full Hom cone. The
comparison below is a strict chain square, proved on both original cone
summands and pure coefficient tensors. -/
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

private theorem cartierUnitLeftRoof_stalk :
    (BCB).map lP ≫ originalCartierUnitArithmeticLaurentStalk C hregular hdim w p hp j =
    singleton J₀ ≫ (GZ).map j₀ι ≫ eP := by
  unfold s3bSerreGeometricRoofLeft originalCartierUnitArithmeticLaurentStalk
  simp only [Functor.map_comp,Category.assoc,Iso.map_inv_hom_id_assoc]
  rw [originalCartierSingletonStalkComplex_natural_assoc]

private theorem cartierCommonLeftRoof_stalk :
    (BCB).map lQ ≫ originalCartierCommonArithmeticLaurentStalk C hregular hdim w p hp j =
    singleton J₁ ≫ (GZ).map j₁ι ≫ eQ := by
  unfold arithmeticCommonTwistSerreRoofLeft originalCartierCommonArithmeticLaurentStalk
  simp only [Functor.map_comp,Category.assoc,Iso.map_inv_hom_id_assoc]
  rw [originalCartierSingletonStalkComplex_natural_assoc]

/-- The SAME original truncated total cone, coefficient-extended to C,
then localized at the actual original ambient stalk. -/
def originalCartierComplexTruncationStalk :
    (BCℂ).obj (mappingCone aT) ⟶ (ResZ).obj (mappingCone ((GZ).map a)) :=
  changeB (mappingCone aT) ≫ (ResZ).map localTrunc

/-- The SAME actual supported translated section after complex coefficient
extension and original point localization. -/
def originalCartierComplexSupportedSingleton :
    (BCℂ).obj (TT).X₃ ⟶ (ResZ).obj ((GZ).obj (S).X₃) :=
  changeB (TT).X₃ ≫
    (ResZ).map (originalCartierLocalizedSupportedSingleton C hregular hdim w p hp j)

private theorem cartierRawConeRoof_inl (n : ℤ)
    (v : (serreCechTotal R C.dimension J₀).X (n+1)) :
    (rawCone).f n ((coefCone).f n ((1:ℂ) ⊗ₜ[R]
      ((mappingCone.inl aT).v (n+1) n (by omega) v))) =
    ((ResZ).map (localLeft ≫ localCoord)).f n
      ((originalCartierComplexTruncationStalk C hregular hdim w p hp j).f n
        ((1:ℂ) ⊗ₜ[R] ((mappingCone.inl aT).v (n+1) n (by omega) v))) := by
  have hc := congrArg (fun f => (f).f (n+1) ((1:ℂ) ⊗ₜ[R] ((lP).f (n+1) v)))
    (originalCartierUnitRawLaurentStalk_coefficients C hregular hdim w p hp j)
  have hl := congrArg (fun f => (f).f (n+1) ((1:B) ⊗ₜ[R,ρ₀] v))
    (cartierUnitLeftRoof_stalk C hregular hdim w p hp j)
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply] at hc hl
  dsimp only [originalCartierDualConeCoefficients,originalCartierDualLaurentConeCoefficients,
    originalCartierDualCoefficientConeMap,originalCartierDualConeRoofLeft,
    originalCartierRawDualConeStalk,originalCartierComplexTruncationStalk,
    originalCartierDualTruncatedConeStalk,originalCartierLocalizedDualLeftRoof,
    originalCartierLocalizedFullConeCoordinates,originalCartierStalkHomConeCoordinates]
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,Functor.map_comp,
    ModuleCat.ExtendScalars.map_tmul,mappingCone.map,mappingCone.desc_f _ _ _ _ n (n+1) rfl,
    HomComplex.Cochain.zero_cochain_comp_v,HomComplex.Cochain.ofHom_v,
    mappingCone.mapHomologicalComplexIso,mappingCone.mapHomologicalComplexXIso,
    mappingCone.mapHomologicalComplexXIso'_hom,mappingCone.mapHomologicalComplexXIso'_inv,
    ModuleCat.add_apply,ModuleCat.comp_apply,mappingCone.inl_v_fst_v,
    mappingCone.inl_v_snd_v,ModuleCat.id_apply,ModuleCat.zero_apply,
    map_zero,TensorProduct.tmul_zero,zero_add,add_zero,
    rawRoofComplex% cartierStalkScalarChangeComplex,
    rawRoofComplex% cartierStalkScalarChange_tmul,map_one]
  rw [hc]
  change (mappingCone.inl dR).v (n+1) n (by omega)
      ((originalCartierUnitArithmeticLaurentStalk C hregular hdim w p hp j).f (n+1)
        ((1:B) ⊗ₜ[R,ρ₀] ((lP).f (n+1) v))) = _
  apply congrArg ((mappingCone.inl dR).v (n+1) n (by omega))
  simpa only [ModuleCat.ExtendScalars.map_tmul] using hl

private theorem cartierRawConeRoof_inr (n : ℤ)
    (v : (serreCechTotal R C.dimension J₁).X n) :
    (rawCone).f n ((coefCone).f n ((1:ℂ) ⊗ₜ[R] ((mappingCone.inr aT).f n v))) =
    ((ResZ).map (localLeft ≫ localCoord)).f n
      ((originalCartierComplexTruncationStalk C hregular hdim w p hp j).f n
        ((1:ℂ) ⊗ₜ[R] ((mappingCone.inr aT).f n v))) := by
  have hc := congrArg (fun f => (f).f n ((1:ℂ) ⊗ₜ[R] ((lQ).f n v)))
    (originalCartierCommonRawLaurentStalk_coefficients C hregular hdim w p hp j)
  have hl := congrArg (fun f => (f).f n ((1:B) ⊗ₜ[R,ρ₀] v))
    (cartierCommonLeftRoof_stalk C hregular hdim w p hp j)
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply] at hc hl
  dsimp only [originalCartierDualConeCoefficients,originalCartierDualLaurentConeCoefficients,
    originalCartierDualCoefficientConeMap,originalCartierDualConeRoofLeft,
    originalCartierRawDualConeStalk,originalCartierComplexTruncationStalk,
    originalCartierDualTruncatedConeStalk,originalCartierLocalizedDualLeftRoof,
    originalCartierLocalizedFullConeCoordinates,originalCartierStalkHomConeCoordinates]
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,Functor.map_comp,
    ModuleCat.ExtendScalars.map_tmul,mappingCone.map,mappingCone.desc_f _ _ _ _ n (n+1) rfl,
    HomComplex.Cochain.zero_cochain_comp_v,HomComplex.Cochain.ofHom_v,
    mappingCone.mapHomologicalComplexIso,mappingCone.mapHomologicalComplexXIso,
    mappingCone.mapHomologicalComplexXIso'_hom,mappingCone.mapHomologicalComplexXIso'_inv,
    ModuleCat.add_apply,ModuleCat.comp_apply,mappingCone.inr_f_fst_v,
    mappingCone.inr_f_snd_v,ModuleCat.id_apply,ModuleCat.zero_apply,
    map_zero,TensorProduct.tmul_zero,zero_add,add_zero,
    rawRoofComplex% cartierStalkScalarChangeComplex,
    rawRoofComplex% cartierStalkScalarChange_tmul,map_one]
  rw [hc]
  change (mappingCone.inr dR).f n
      ((originalCartierCommonArithmeticLaurentStalk C hregular hdim w p hp j).f n
        ((1:B) ⊗ₜ[R,ρ₀] ((lQ).f n v))) = _
  apply congrArg ((mappingCone.inr dR).f n)
  simpa only [ModuleCat.ExtendScalars.map_tmul] using hl

/-- Actual left-roof/coefficient/germ coherence on the ORIGINAL whole cone.
The proof uses both original insertions, not only the inr formula. -/
@[reassoc] theorem originalCartierRawDualConeStalk_roof :
    coefCone ≫ rawCone =
    originalCartierComplexTruncationStalk C hregular hdim w p hp j ≫
      (ResZ).map (localLeft ≫ localCoord) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro z v
  have hv : v =
      (mappingCone.inl aT).v (n+1) n (by omega)
        ((mappingCone.fst aT).1.v n (n+1) rfl v) +
      (mappingCone.inr aT).f n ((mappingCone.snd aT).v n n (by omega) v) := by
    have h := ConcreteCategory.congr_hom (mappingCone.id_X aT n (n+1) rfl) v
    simpa only [ModuleCat.add_apply,ModuleCat.comp_apply,ModuleCat.id_apply] using h.symm
  have hz : z ⊗ₜ[R] v = z • ((1:ℂ) ⊗ₜ[R] v) := by
    simp only [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [hz,map_smul,map_smul]
  apply congrArg (fun x => z • x)
  rw [hv,TensorProduct.tmul_add]
  simp only [map_add,HomologicalComplex.comp_f,ModuleCat.comp_apply]
  rw [cartierRawConeRoof_inl,cartierRawConeRoof_inr]

/-- The actual original translated quotient localizes through its exact
right roof, before any local frame or trace is read. -/
@[reassoc] theorem originalCartierComplexSupportedSingleton_square :
    (BCℂ).map qT ≫ originalCartierComplexSupportedSingleton C hregular hdim w p hp j =
    originalCartierComplexTruncationStalk C hregular hdim w p hp j ≫
      (ResZ).map (originalCartierLocalizedDualRightQuotient C hregular hdim w p hp j) := by
  unfold originalCartierComplexSupportedSingleton originalCartierComplexTruncationStalk
  rw [← Category.assoc,rawRoofComplex% cartierStalkScalarChangeComplex_natural,
    Category.assoc,← (ResZ).map_comp,originalCartierLocalizedQuotient_square,
    (ResZ).map_comp,Category.assoc]

end ArithCoh.Faltings.RiemannRochConstruction
