import FaltingsRROriginalCartierRawStalkReadback
import FaltingsRROriginalCartierUnitRawStalkReadback

/-! SOURCE ONLY / UNCOMPILED. The literal original κ/H Laurent point cone
maps to the literal signed local Hom-cone pair. All finite bases, the actual
equation scalar map, the original top exponent and extension coordinates
are retained. This file makes no global quotient or point-evaluation claim.
-/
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
private theorem rawReadbackStalkScalarTower (r : R) : ρ₀ r = β (γ r) := by
  change θ (ι₀ (standardChartScalar R C.dimension i₀ r)) = θ (MvPolynomial.C (γ r))
  apply congrArg θ
  exact originalToPolynomial_scalar C₀ w.embedding i₀ r
local instance : IsScalarTower R ℂ B :=
  IsScalarTower.of_algebraMap_eq (rawReadbackStalkScalarTower C hregular hdim w p hp j)

local macro "rawReadbackComplex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierRawStalkComplex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda.ExtEquationChange
local notation "pIns" => actualRRFrozenCorrectionDualPInsert C hregular hdim w p hp j
local notation "qIns" => actualRRFrozenCorrectionDualQInsert C hregular hdim w p hp j
local notation "s" m => (s3bDualColumnSign C.dimension m : ℤ)
local notation "κ" => (signedCorrection% frozenCorrectionKappa) C hregular hdim w p hp j
local notation "KP" => (signedCorrection% frozenCorrectionPointResolution) C hregular hdim w p hp j
local notation "topN" => (signedCorrection% frozenCorrectionTop) C hregular hdim w p hp j
local notation "top" => (signedCorrection% frozenCorrectionTopAtSucc) C hregular hdim w p hp j
local notation "H" => actualRRFrozenCorrectionH C hregular hdim w p hp j
local notation "eK" => (signedCorrection% frozenCorrectionEquationScalar) C hregular hdim w p hp j
local notation "κx" => (correction36% originalPointCurveTotalRepresentative) C E w.embedding j₀
local notation "Hx" => originalCartierCommonTotalPrimitiveAtCodimension C E w.embedding j₀
local notation "rawCone" => originalCartierRawDualConeStalk C hregular hdim w p hp j
local notation "rawP" => originalCartierUnitRawLaurentStalk C hregular hdim w p hp j
local notation "rawQ" => originalCartierCommonRawLaurentStalk C hregular hdim w p hp j

/-- The original top functional commutes with the actual equation-term
scalar map, including its retained Laurent top exponent. -/
private theorem cartierOriginalTop_scalar
    (x : EquationTerm T C.dimension C.dimension) :
    topN (equationTermScalarEquiv θ C.dimension C.dimension ((1:B) ⊗ₜ[T] x)) =
      θ ((correction36% originalPointAffineTopHom) C E w.embedding j₀ x) := by
  have ht (D : Type) [CommRing D] :
      (equationTopHomEquiv D C.dimension).symm 1 =
        (equationTopEquiv D C.dimension).toLinearMap := by
    apply (equationTopHomEquiv D C.dimension).injective
    rw [LinearEquiv.apply_symm_apply,equationTopHomEquiv_apply]
    exact (equationTopEquiv_generator D C.dimension).symm
  change (((-1:B)^((correction36% originalPointLaurentTopExponent) C E w.embedding j₀)) •
      (equationTopHomEquiv B C.dimension).symm 1)
      (equationTermScalarEquiv θ C.dimension C.dimension ((1:B) ⊗ₜ[T] x)) =
    θ ((((-1:T)^((correction36% originalPointLaurentTopExponent) C E w.embedding j₀)) •
      (equationTopHomEquiv T C.dimension).symm 1) x)
  rw [ht B,ht T,LinearMap.smul_apply,LinearMap.smul_apply,
    equationTermScalarEquiv_tmul,one_smul]
  change (-1:B)^((correction36% originalPointLaurentTopExponent) C E w.embedding j₀) *
      equationTopEquiv B C.dimension (equationTermScalarMap θ C.dimension C.dimension x) =
    θ ((-1:T)^((correction36% originalPointLaurentTopExponent) C E w.embedding j₀) *
      equationTopEquiv T C.dimension x)
  rw [equationTermScalarMap_topCoordinate,map_mul,map_pow,map_neg,map_one]

/-- The only degree transport is the original equality c+1=N. -/
private theorem cartierOriginalTop_scalar_at (n : ℕ) (hn : n = C.dimension)
    (x : EquationTerm T C.dimension n) :
    (eqToHom (congrArg (KP).complex.X hn) ≫ topN)
      (equationTermScalarEquiv θ C.dimension n ((1:B) ⊗ₜ[T] x)) =
    θ ((show EquationHomTerm T C.dimension n from by
      rw [hn]
      exact (correction36% originalPointAffineTopHom) C E w.embedding j₀) x) := by
  subst n
  simpa only [eqToHom_refl,Category.id_comp] using
    cartierOriginalTop_scalar C hregular hdim w p hp j x

/-- Raw κ is the actual basechanged κ, not a class chosen by its trace. -/
theorem originalCartierUnitRawStalkFunctional_kappa :
    originalCartierUnitRawStalkFunctional C hregular hdim w p hp j C.dimension κx =
      s C.dimension • ((κ).hom.f C.dimension ≫ topN) := by
  apply ModuleCat.hom_ext
  apply (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j C.dimension).ext
  intro a
  rw [originalCartierUnitRawStalkFunctional_basis,
    originalCartierUnitDualSingletonCoefficient_kappa]
  change s C.dimension • θ ((correction36% originalPointAffineTopHom) C E w.embedding j₀
      ((correction36% originalPointAffineKappaTerm) C E w.embedding j₀ C.dimension
        ((correction36% originalPointAffineBaseChangedBasis) C E w.embedding j₀ C.dimension a))) =
    s C.dimension • topN ((κ).hom.f C.dimension
      ((1:B) ⊗ₜ[T]
        ((correction36% originalPointAffineBaseChangedBasis) C E w.embedding j₀ C.dimension a)))
  simp only [signedCorrection% frozenCorrectionKappa,HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f,ModuleCat.comp_apply,
    ModuleCat.ExtendScalars.map_tmul]
  change s C.dimension • θ ((correction36% originalPointAffineTopHom) C E w.embedding j₀
      ((correction36% originalPointAffineKappaTerm) C E w.embedding j₀ C.dimension
        ((correction36% originalPointAffineBaseChangedBasis) C E w.embedding j₀ C.dimension a))) =
    s C.dimension • topN (equationTermScalarEquiv θ C.dimension C.dimension
      ((1:B) ⊗ₜ[T] ((correction36% originalPointAffineKappaTerm) C E w.embedding j₀ C.dimension
        ((correction36% originalPointAffineBaseChangedBasis) C E w.embedding j₀ C.dimension a))))
  exact congrArg (fun z => s C.dimension • z)
    (cartierOriginalTop_scalar C hregular hdim w p hp j _).symm

/-- Raw H is the actual basechanged H, with its original c+1=N transport. -/
theorem originalCartierCommonRawStalkFunctional_primitive :
    originalCartierCommonRawStalkFunctional C hregular hdim w p hp j C.codimension Hx =
      s C.codimension • (H C.codimension ≫ top) := by
  apply ModuleCat.hom_ext
  apply (originalCartierCommonStalkSourceBasis C hregular hdim w p hp j C.codimension).ext
  intro a
  rw [originalCartierCommonRawStalkFunctional_basis,
    originalCartierCommonDualSingletonCoefficient_primitive]
  change s C.codimension • θ ((correction36% originalPointAffineTopHomAtCodimension)
      C E w.embedding j₀
      ((correction36% originalPointAffineH) C E w.embedding j₀ C.codimension
        ((correction36% originalPointAffineCommonBaseChangedBasis) C E w.embedding j₀ C.codimension a))) =
    s C.codimension • top (H C.codimension
      ((1:B) ⊗ₜ[T] ((correction36% originalPointAffineCommonBaseChangedBasis)
        C E w.embedding j₀ C.codimension a)))
  rw [actualRRFrozenCorrectionH,ModuleCat.comp_apply,ModuleCat.ExtendScalars.map_tmul]
  apply congrArg (fun z => s C.codimension • z)
  exact (cartierOriginalTop_scalar_at C hregular hdim w p hp j
    (C.codimension+1) C.codimension_add_one
    ((correction36% originalPointAffineH) C E w.embedding j₀ C.codimension
      ((correction36% originalPointAffineCommonBaseChangedBasis)
        C E w.embedding j₀ C.codimension a))).symm

/-- The actual raw cone map preserves the original first summand. The
restriction-of-scalars cone isomorphism is computed rather than suppressed. -/
@[reassoc] theorem originalCartierRawDualConeStalk_inl (n m : ℤ)
    (hnm : n + (-1) = m) :
    (mappingCone.inl rℂ).v n m hnm ≫ (rawCone).f m =
      (rawP).f n ≫ (Res).map ((mappingCone.inl dR).v n m hnm) := by
  dsimp only [originalCartierRawDualConeStalk,HomologicalComplex.comp_f,mappingCone.map]
  rw [mappingCone.inl_v_desc_f_assoc]
  simp only [Cochain.zero_cochain_comp_v,Cochain.ofHom_v,Category.assoc]
  dsimp only [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq dR Res m n (by omega)]
  simp only [mappingCone.mapHomologicalComplexXIso'_inv,Preadditive.comp_add,
    Category.assoc,mappingCone.inl_v_fst_v_assoc,mappingCone.inl_v_snd_v_assoc,
    Category.id_comp,Category.zero_comp,add_zero]

/-- The same computation on the unchanged second summand. -/
@[reassoc] theorem originalCartierRawDualConeStalk_inr (n : ℤ) :
    (mappingCone.inr rℂ).f n ≫ (rawCone).f n =
      (rawQ).f n ≫ (Res).map ((mappingCone.inr dR).f n) := by
  dsimp only [originalCartierRawDualConeStalk,HomologicalComplex.comp_f,mappingCone.map]
  rw [mappingCone.inr_f_desc_f_assoc]
  simp only [HomologicalComplex.comp_f,Category.assoc]
  dsimp only [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq dR Res n (n+1) rfl]
  simp only [mappingCone.mapHomologicalComplexXIso'_inv,Preadditive.comp_add,
    Category.assoc,mappingCone.inr_f_fst_v_assoc,mappingCone.inr_f_snd_v_assoc,
    Category.id_comp,Category.zero_comp,zero_add]

private theorem cartierPointConeDegree : (C.dimension:ℤ)-1 = c := by
  have h := C.codimension_add_one
  omega

/-- No new point class: only the original cochain's displayed degree cast. -/
def originalCartierPointConeAtCodimension : (CP).X c :=
  (eqToIso (congrArg (CP).X (cartierPointConeDegree C))).hom
    ((correction36% originalPointCartierConeTerm) C E w.embedding j₀)

private theorem cartierOriginalPointCone_cast (n : ℤ)
    (hn : (C.dimension:ℤ)-1 = n) :
    (eqToIso (congrArg (CP).X hn)).hom
      ((correction36% originalPointCartierConeTerm) C E w.embedding j₀) =
    (mappingCone.inl rℂ).v (C.dimension:ℤ) n (by omega) κx +
      (mappingCone.inr rℂ).f n
        (show (GQℂ).X n from
          ⟨(correction36% originalPointCartierTotalPrimitive) C E w.embedding j₀,by
            simpa only [← hn] using
              (correction36% originalPointCartierTotalPrimitive_mem) C E w.embedding j₀⟩) := by
  subst n
  rfl

/-- The SAME literal original point cone goes to the SAME signed local top
pair. Both component equations hold before taking a homology class. -/
theorem originalCartierRawDualConeStalk_point :
    (rawCone).f c (originalCartierPointConeAtCodimension C hregular hdim w p hp j) =
      actualRRFrozenCorrectionSignedConeTop C hregular hdim w p hp j := by
  rw [originalCartierPointConeAtCodimension,cartierOriginalPointCone_cast]
  rw [map_add]
  simp only [← ModuleCat.comp_apply,originalCartierRawDualConeStalk_inl,
    originalCartierRawDualConeStalk_inr,ModuleCat.comp_apply]
  change (mappingCone.inl dR).v (C.dimension:ℤ) c (by
      have h := C.codimension_add_one; omega) ((rawP).f (C.dimension:ℤ) κx) +
    (mappingCone.inr dR).f c ((rawQ).f c Hx) = _
  rw [originalCartierUnitRawLaurentStalk_readback,
    originalCartierCommonRawLaurentStalk_readback,
    originalCartierUnitRawStalkFunctional_kappa,
    originalCartierCommonRawStalkFunctional_primitive,map_zsmul,map_zsmul]
  unfold actualRRFrozenCorrectionSignedConeTop
  congr 1
  simp only [signedCorrection% frozenCorrectionTopAtSucc,C.codimension_add_one,
    eqToHom_refl,Category.id_comp]

local macro "rawPoint29%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))

/-- Data36 retains the same original Data29 κ/H cone definition. This
comparison is literal reduction, not an additional comparison hypothesis. -/
private theorem cartierOriginalPointCone_retained :
    (correction36% originalPointCartierConeTerm) C E w.embedding j₀ =
      (rawPoint29% originalPointCartierConeTerm) C E w.embedding j₀ := rfl

/-- The endpoint on the originally published Data29 cochain, with its exact
N-1 to c transport displayed. -/
theorem originalCartierRawDualConeStalk_originalPoint :
    (rawCone).f c
      ((eqToIso (congrArg (CP).X (cartierPointConeDegree C))).hom
        ((rawPoint29% originalPointCartierConeTerm) C E w.embedding j₀)) =
      actualRRFrozenCorrectionSignedConeTop C hregular hdim w p hp j := by
  rw [← cartierOriginalPointCone_retained]
  exact originalCartierRawDualConeStalk_point C hregular hdim w p hp j

end ArithCoh.Faltings.RiemannRochConstruction
