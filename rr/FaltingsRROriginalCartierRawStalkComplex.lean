import FaltingsRROriginalCartierLocalizedDualRoof
import FaltingsRROriginalCartierRawStalkTerm
import FaltingsRROriginalCartierSingletonOriginalHom
import FaltingsRROriginalCartierDualCoefficientCone
import RequestProject.SerreLambda.CommonTwistDualTotalNaturality

/-! SOURCE ONLY / UNCOMPILED. The SAME raw complex Laurent cone has a
canonical actual q=0 map into the SAME localized Hom cone. Only the existing
component inverses of the original coefficient map are used; no new total
tensor equivalence or finite-image restriction is postulated. -/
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
private theorem cartierStalkScalarTower (r : R) : ρ₀ r = β (γ r) := by
  change θ (ι₀ (standardChartScalar R C.dimension i₀ r)) = θ (MvPolynomial.C (γ r))
  apply congrArg θ
  exact originalToPolynomial_scalar C₀ w.embedding i₀ r
local instance : IsScalarTower R ℂ B :=
  IsScalarTower.of_algebraMap_eq (cartierStalkScalarTower C hregular hdim w p hp j)

/-- The actual R→C→B scalar map, termwise, retaining b⊗s rather than an
implicit tower identification. -/
private def cartierStalkScalarChange (V : ModuleCat R) :
    (Fℂ).obj V ⟶ (Res).obj ((FB).obj V) :=
  ModuleCat.ofHom ((rawStalkCoefficient% cartierExtendFinite) (S := ℂ)
    (TensorProduct.mk R B V (1 : B)))

private theorem cartierStalkScalarChange_tmul (V : ModuleCat R) (z : ℂ) (v : V) :
    cartierStalkScalarChange C hregular hdim w p hp j V (z ⊗ₜ[R] v) =
      (β z) ⊗ₜ[R,ρ₀] v := by
  change z • ((1 : B) ⊗ₜ[R,ρ₀] v) = _
  rw [← TensorProduct.smul_tmul']
  simp only [Algebra.smul_def,mul_one]

private theorem cartierStalkScalarChange_natural
    {V V' : ModuleCat R} (f : V ⟶ V') :
    (Fℂ).map f ≫ cartierStalkScalarChange C hregular hdim w p hp j V' =
    cartierStalkScalarChange C hregular hdim w p hp j V ≫ (Res).map ((FB).map f) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro z v
  simp only [ModuleCat.comp_apply,ModuleCat.ExtendScalars.map_tmul,
    cartierStalkScalarChange_tmul]
  rfl

private def cartierStalkScalarChangeComplex (D : CochainComplex (ModuleCat R) ℤ) :
    (BCℂ).obj D ⟶ (ResZ).obj ((BCB).obj D) where
  f n := cartierStalkScalarChange C hregular hdim w p hp j (D.X n)
  comm' n m h := cartierStalkScalarChange_natural C hregular hdim w p hp j (D.d n m)

private theorem cartierStalkScalarChangeComplex_natural
    {D D' : CochainComplex (ModuleCat R) ℤ} (f : D ⟶ D') :
    (BCℂ).map f ≫ cartierStalkScalarChangeComplex C hregular hdim w p hp j D' =
      cartierStalkScalarChangeComplex C hregular hdim w p hp j D ≫ (ResZ).map ((BCB).map f) := by
  ext n
  exact cartierStalkScalarChange_natural C hregular hdim w p hp j ((f).f n)

/-- Original unit raw arithmetic total → original unit local Hom complex. -/
def originalCartierUnitArithmeticLaurentStalk : (BCB).obj GPR ⟶ DP :=
  (BCB).map (s3bSerreDualTotalIso R C.dimension GO C.dimension_pos).hom ≫
    originalCartierSingletonStalkComplex C E w.embedding j₀ DUZ ≫
    (serreMapExtendIso G DU).hom ≫
      (originalCartierUnitStalkHomIsoZ C hregular hdim w p hp j).hom

/-- Original common raw arithmetic total → original common local Hom complex. -/
def originalCartierCommonArithmeticLaurentStalk : (BCB).obj GQR ⟶ DQH :=
  (BCB).map (commonTwistDualTotalIso R C.dimension GI GO ιI C.dimension_pos).hom ≫
    originalCartierSingletonStalkComplex C E w.embedding j₀ DQZ ≫
    (serreMapExtendIso G DQ).hom ≫
      (originalCartierCommonStalkHomIsoZ C hregular hdim w p hp j).hom

private theorem cartierArithmeticLaurentStalk_right :
    (BCB).map rR ≫ originalCartierCommonArithmeticLaurentStalk C hregular hdim w p hp j =
    originalCartierUnitArithmeticLaurentStalk C hregular hdim w p hp j ≫ dR := by
  unfold originalCartierCommonArithmeticLaurentStalk originalCartierUnitArithmeticLaurentStalk
  rw [← (BCB).map_comp_assoc,commonTwistDualTotalRight_naturality,(BCB).map_comp]
  rw [Category.assoc,originalCartierSingletonStalkComplex_natural_assoc]
  rw [Category.assoc,(rawStalkRoof% cartierLocalMapExtend_right),Category.assoc,
    originalCartierStalkHomIsoZ_right]
  simp only [Category.assoc]

private def cartierUnitExtendedArithmeticStalk : (BCℂ).obj GPR ⟶ (ResZ).obj DP :=
  cartierStalkScalarChangeComplex C hregular hdim w p hp j GPR ≫
    (ResZ).map (originalCartierUnitArithmeticLaurentStalk C hregular hdim w p hp j)
private def cartierCommonExtendedArithmeticStalk : (BCℂ).obj GQR ⟶ (ResZ).obj DQH :=
  cartierStalkScalarChangeComplex C hregular hdim w p hp j GQR ≫
    (ResZ).map (originalCartierCommonArithmeticLaurentStalk C hregular hdim w p hp j)

private instance cartierUnitCoefficientComponent (n : ℤ) : IsIso ((aP).f n) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ((rawStalkCoverage% cartierCoefficientDegreeMap_bijective) (S := ℂ) (PR).dual n)
private instance cartierCommonCoefficientComponent (n : ℤ) : IsIso ((aQ).f n) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ((rawStalkCoverage% cartierCoefficientDegreeMap_bijective) (S := ℂ) (QR).dual n)

/-- This map is the actual q=0 singleton and germ on arbitrary complex raw
cochains. Component inverses are of the existing ORIGINAL coefficient map. -/
def originalCartierUnitRawLaurentStalk : GPℂ ⟶ (ResZ).obj DP where
  f n := inv ((aP).f n) ≫ (cartierUnitExtendedArithmeticStalk C hregular hdim w p hp j).f n
  comm' n m hnm := by
    apply (cancel_epi ((aP).f n)).mp
    simp only [Category.assoc,IsIso.hom_inv_id_assoc]
    rw [← Category.assoc,← (aP).comm n m,Category.assoc,IsIso.hom_inv_id_assoc]
    exact (cartierUnitExtendedArithmeticStalk C hregular hdim w p hp j).comm n m

def originalCartierCommonRawLaurentStalk : GQℂ ⟶ (ResZ).obj DQH where
  f n := inv ((aQ).f n) ≫ (cartierCommonExtendedArithmeticStalk C hregular hdim w p hp j).f n
  comm' n m hnm := by
    apply (cancel_epi ((aQ).f n)).mp
    simp only [Category.assoc,IsIso.hom_inv_id_assoc]
    rw [← Category.assoc,← (aQ).comm n m,Category.assoc,IsIso.hom_inv_id_assoc]
    exact (cartierCommonExtendedArithmeticStalk C hregular hdim w p hp j).comm n m

@[reassoc] theorem originalCartierUnitRawLaurentStalk_coefficients :
    aP ≫ originalCartierUnitRawLaurentStalk C hregular hdim w p hp j =
      cartierUnitExtendedArithmeticStalk C hregular hdim w p hp j := by
  ext n
  simp only [HomologicalComplex.comp_f,originalCartierUnitRawLaurentStalk,
    IsIso.hom_inv_id_assoc]
@[reassoc] theorem originalCartierCommonRawLaurentStalk_coefficients :
    aQ ≫ originalCartierCommonRawLaurentStalk C hregular hdim w p hp j =
      cartierCommonExtendedArithmeticStalk C hregular hdim w p hp j := by
  ext n
  simp only [HomologicalComplex.comp_f,originalCartierCommonRawLaurentStalk,
    IsIso.hom_inv_id_assoc]

/-- Strict right square of the SAME complex coefficient maps and SAME
localized precomposition. No cohomology/naturality premise is supplied. -/
theorem originalCartierRawLaurentStalk_right :
    rℂ ≫ originalCartierCommonRawLaurentStalk C hregular hdim w p hp j =
      originalCartierUnitRawLaurentStalk C hregular hdim w p hp j ≫ (ResZ).map dR := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (cancel_epi ((aP).f n)).mp
  have hcoef := congrArg (fun f => (f).f n) (originalCartierDualCoefficientSquare C E w.embedding)
  have hscalar := congrArg (fun f => (f).f n)
    (cartierStalkScalarChangeComplex_natural C hregular hdim w p hp j rR)
  have hlocal := congrArg (fun f => (f).f n)
    (cartierArithmeticLaurentStalk_right C hregular hdim w p hp j)
  simp only [HomologicalComplex.comp_f] at hcoef hscalar hlocal
  simp only [HomologicalComplex.comp_f,originalCartierUnitRawLaurentStalk,
    originalCartierCommonRawLaurentStalk,Category.assoc,IsIso.hom_inv_id_assoc]
  rw [← Category.assoc,← hcoef,Category.assoc,IsIso.hom_inv_id_assoc]
  change ((BCℂ).map rR).f n ≫ (cartierStalkScalarChangeComplex C hregular hdim w p hp j GQR).f n ≫
    (Res).map ((originalCartierCommonArithmeticLaurentStalk C hregular hdim w p hp j).f n) = _
  rw [← Category.assoc,hscalar,Category.assoc,← (Res).map_comp,hlocal,(Res).map_comp]
  rfl

/-- The actual localized map of the original raw dual Cartier cone.
The canonical restriction-of-scalars/cone comparison is kept explicitly. -/
def originalCartierRawDualConeStalk : CP ⟶ (ResZ).obj DC :=
  mappingCone.map rℂ ((ResZ).map dR)
    (originalCartierUnitRawLaurentStalk C hregular hdim w p hp j)
    (originalCartierCommonRawLaurentStalk C hregular hdim w p hp j)
    (originalCartierRawLaurentStalk_right C hregular hdim w p hp j) ≫
      (mappingCone.mapHomologicalComplexIso dR Res).inv

end ArithCoh.Faltings.RiemannRochConstruction
