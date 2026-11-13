import FaltingsRROriginalCartierRawStalkComplex
import FaltingsRROriginalCartierUnitRawStalkTerm
import FaltingsRROriginalCartierSingletonOriginalHom

/-! SOURCE ONLY / UNCOMPILED. The unit raw q=0 coefficient formula for
arbitrary complex cochains. Surjectivity is the existing original coefficient
component bijectivity, not an assumed finite-image property. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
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
local notation "pIns" => actualRRFrozenCorrectionDualPInsert C hregular hdim w p hp j
local notation "s" m => (s3bDualColumnSign C.dimension m : ℤ)
local notation "rankP" m => (correction36% originalRank) C m
local notation "rawP" m x => originalCartierUnitRawStalkFunctional C hregular hdim w p hp j m x

private theorem cartierUnitRawFunctional_zero (m : ℕ) : rawP m 0 = 0 := by
  apply ModuleCat.hom_ext
  apply (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j m).ext
  intro a
  change rawP m 0 (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j m a) = 0
  rw [originalCartierUnitRawStalkFunctional_basis]
  have hz : originalCartierUnitDualSingletonCoefficient C E w.embedding j₀ m 0 a = 0 := by
    have h := originalCartierUnitDualSingletonCoefficient_smul C E w.embedding j₀ m
      (0:ℂ) 0 a
    simpa only [zero_smul,map_zero,zero_mul] using h
  rw [hz,map_zero,zsmul_zero]

private theorem cartierUnitRawFunctional_add (m : ℕ) (x y : (GPℂ).X (m:ℤ)) :
    rawP m (x+y) = rawP m x + rawP m y := by
  apply ModuleCat.hom_ext
  apply (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j m).ext
  intro a
  change rawP m (x+y) (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j m a) =
    rawP m x (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j m a) +
    rawP m y (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j m a)
  simp only [originalCartierUnitRawStalkFunctional_basis,
    originalCartierUnitDualSingletonCoefficient_add,map_add,zsmul_add]

private theorem cartierUnitRawFunctional_smul (m : ℕ) (z : ℂ) (x : (GPℂ).X (m:ℤ)) :
    rawP m (z • x) = (β z) • rawP m x := by
  apply ModuleCat.hom_ext
  apply (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j m).ext
  intro a
  rw [originalCartierUnitRawStalkFunctional_basis,
    originalCartierUnitDualSingletonCoefficient_smul,map_mul]
  change s m • (β z * θ (originalCartierUnitDualSingletonCoefficient C E w.embedding j₀ m x a)) =
    β z * (s m • θ (originalCartierUnitDualSingletonCoefficient C E w.embedding j₀ m x a))
  exact (mul_zsmul _ _ _).symm

/-- Before complex coefficient extension, both independently defined maps
have exactly the same original extension coordinates. -/
private theorem cartierUnitArithmeticStalk_one_tmul (m : ℕ) (x : (GPR).X (m:ℤ)) :
    (originalCartierUnitArithmeticLaurentStalk C hregular hdim w p hp j).f (m:ℤ)
      ((1:B) ⊗ₜ[R,ρ₀] x) =
    pIns m (originalCartierUnitArithmeticStalkTerm C hregular hdim w p hp j m
      ((1:B) ⊗ₜ[R,ρ₀] x)) := by
  simp only [originalCartierUnitArithmeticLaurentStalk,HomologicalComplex.comp_f,
    ModuleCat.comp_apply,Functor.mapHomologicalComplex_map_f,
    originalCartierUnitStalkHomIsoZ_hom_f,serreMapExtendIso_hom_f]
  simp only [← ModuleCat.comp_apply,Category.assoc,Iso.inv_hom_id_assoc]
  rfl

/-- Actual raw Laurent q=0 readback, for every complex cochain. -/
theorem originalCartierUnitRawLaurentStalk_readback (m : ℕ)
    (x : (GPℂ).X (m:ℤ)) :
    (originalCartierUnitRawLaurentStalk C hregular hdim w p hp j).f (m:ℤ) x =
      pIns m (rawP m x) := by
  obtain ⟨t,ht⟩ :=
    ((rawStalkCoverage% cartierCoefficientDegreeMap_bijective) (S := ℂ) (PR).dual (m:ℤ)).2 x
  subst x
  change (originalCartierUnitRawLaurentStalk C hregular hdim w p hp j).f (m:ℤ)
    ((aP).f (m:ℤ) t) = _
  have hc := congrArg (fun f => (f).f (m:ℤ))
    (originalCartierUnitRawLaurentStalk_coefficients C hregular hdim w p hp j)
  have he := congrArg (fun f => f t) hc
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply] at he
  rw [he]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero,cartierUnitRawFunctional_zero]
  | add t t' ht ht' =>
      simp only [map_add,cartierUnitRawFunctional_add,ht,ht']
  | tmul z x =>
      change (originalCartierUnitArithmeticLaurentStalk C hregular hdim w p hp j).f (m:ℤ)
        ((rawReadbackComplex% cartierStalkScalarChange) C hregular hdim w p hp j
          ((GPR).X (m:ℤ)) (z ⊗ₜ[R] x)) =
        pIns m (rawP m ((rawStalkCoverage% cartierCoefficientDegreeMap) (PR).dual (m:ℤ) (z ⊗ₜ[R] x)))
      rw [(rawReadbackComplex% cartierStalkScalarChange_tmul)]
      change (originalCartierUnitArithmeticLaurentStalk C hregular hdim w p hp j).f (m:ℤ)
        ((β z) • ((1:B) ⊗ₜ[R,ρ₀] x)) =
        pIns m (rawP m (z • ((rawStalkCoefficient% cartierCoefficientTerm)
          (S := ℂ) (PR).dual (m:ℤ) x)))
      rw [map_smul,cartierUnitArithmeticStalk_one_tmul,
        originalCartierUnitRawStalkFunctional_original,cartierUnitRawFunctional_smul,map_smul]

end ArithCoh.Faltings.RiemannRochConstruction
