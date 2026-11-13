import FaltingsRROriginalCartierRawPointConeStalk
import FaltingsRROriginalCartierCrossSingletonHom

/-! SOURCE ONLY / UNCOMPILED. Off-diagonal vanishing of the SAME raw
original point cone under the actual target singleton/germ/Hom map.
The source point and target chart are independent. The original point-K
unit produces an actual primitive, which is pulled through original κ/H.
-/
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
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda.ExtEquationChange
local macro "crossRawAffine%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalPointCrossChartCone
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "crossRawTop%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalPointCrossStalkTop
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "crossRawSigned%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenSignedHomCone
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "crossRaw29%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local notation "N" => C.dimension
local notation "cn" => C.codimension
local notation "pIns" => actualRRFrozenCorrectionDualPInsert C hregular hdim w p hp j
local notation "qIns" => actualRRFrozenCorrectionDualQInsert C hregular hdim w p hp j
local notation "s" n => (s3bDualColumnSign N n : ℤ)
local notation "W" => ModuleCat.of B B
local notation "rawCone" => originalCartierRawDualConeStalk C hregular hdim w p hp j
local notation "rawP" => originalCartierUnitRawLaurentStalk C hregular hdim w p hp j
local notation "rawQ" => originalCartierCommonRawLaurentStalk C hregular hdim w p hp j
variable (l : primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E))
local notation "fA" => originalPointCrossAffineEquations C E w.embedding l j₀
local notation "KA" => equationChainComplex fA
local notation "fB" => fun v => θ (fA v)
local notation "KB" => equationChainComplex fB
local notation "λ" => originalCartierCrossSingletonTopCoefficient C E w.embedding l j₀

/-- Canonical scalar distribution on the SAME cross-chart point-K complex. -/
private def crossRawEquationScalar :
    ((FS).mapHomologicalComplex (ComplexShape.down ℕ)).obj KA ⟶ KB :=
  (equationChainScalarIso θ fA).hom
local notation "eK" => crossRawEquationScalar C hregular hdim w p hp j l

private def crossRawKappa (n : ℕ) : (P).complex.X n ⟶ (KB).X n :=
  (FS).map (originalPointCrossAffineKappaTerm C E w.embedding l j₀ n) ≫ (eK).f n
private def crossRawH (n : ℕ) : (Q).complex.X n ⟶ (KB).X (n+1) :=
  (FS).map (originalPointCrossAffineH C E w.embedding l j₀ n) ≫ (eK).f (n+1)
local notation "κ" n => crossRawKappa C hregular hdim w p hp j l n
local notation "H" n => crossRawH C hregular hdim w p hp j l n

private theorem crossRawKappa_chain (n : ℕ) :
    κ (n+1) ≫ (KB).d (n+1) n = (P).complex.d (n+1) n ≫ κ n := by
  have h := congrArg (FS).map
    ((crossRawAffine% crossKappaTerm_chain) C E w.embedding l j₀ n)
  rw [Functor.map_comp,Functor.map_comp] at h
  rw [crossRawKappa,Category.assoc,← (eK).comm]
  rw [← Category.assoc,h,Category.assoc]
  rfl

private theorem crossRawH_zero : H 0 ≫ (KB).d 1 0 = (r).f 0 ≫ κ 0 := by
  have h := congrArg (FS).map ((crossRawAffine% crossH_zero) C E w.embedding l j₀)
  rw [Functor.map_comp,Functor.map_comp] at h
  rw [crossRawH,Category.assoc,← (eK).comm]
  rw [← Category.assoc,h,Category.assoc]
  rfl

private theorem crossRawH_succ (n : ℕ) :
    H (n+1) ≫ (KB).d (n+2) (n+1) =
      (r).f (n+1) ≫ κ (n+1) - (Q).complex.d (n+1) n ≫ H n := by
  have h := congrArg (FS).map ((crossRawAffine% crossH_succ) C E w.embedding l j₀ n)
  rw [Functor.map_sub,Functor.map_comp,Functor.map_comp,Functor.map_comp] at h
  rw [crossRawH,Category.assoc,← (eK).comm]
  rw [← Category.assoc,h,Preadditive.sub_comp]
  rfl

/-- The literal cross-singleton top coefficient after the TARGET germ. -/
def originalCartierCrossStalkTop : (KB).X N ⟶ W :=
  ModuleCat.ofHom ((θ (MvPolynomial.C λ)) • (equationTopHomEquiv B N).symm 1)
local notation "topN" => originalCartierCrossStalkTop C hregular hdim w p hp j l
private def crossRawTopAtSucc : (KB).X (cn+1) ⟶ W :=
  eqToHom (congrArg (KB).X C.codimension_add_one) ≫ topN
local notation "top" => crossRawTopAtSucc C hregular hdim w p hp j l

private theorem crossRawTop_scalar (x : EquationTerm T N N) :
    topN (equationTermScalarEquiv θ N N ((1:B) ⊗ₜ[T] x)) =
      θ (originalCartierCrossAffineTopHom C E w.embedding l j₀ x) := by
  have ht (D : Type) [CommRing D] :
      (equationTopHomEquiv D N).symm 1 = (equationTopEquiv D N).toLinearMap := by
    apply (equationTopHomEquiv D N).injective
    rw [LinearEquiv.apply_symm_apply,equationTopHomEquiv_apply]
    exact (equationTopEquiv_generator D N).symm
  change ((θ (MvPolynomial.C λ)) • (equationTopHomEquiv B N).symm 1)
      (equationTermScalarEquiv θ N N ((1:B) ⊗ₜ[T] x)) =
    θ (((MvPolynomial.C λ) • (equationTopHomEquiv T N).symm 1) x)
  rw [ht B,ht T,LinearMap.smul_apply,LinearMap.smul_apply,
    equationTermScalarEquiv_tmul,one_smul]
  change θ (MvPolynomial.C λ) * equationTopEquiv B N (equationTermScalarMap θ N N x) =
    θ (MvPolynomial.C λ * equationTopEquiv T N x)
  rw [equationTermScalarMap_topCoordinate,map_mul]

private theorem crossRawTop_scalar_at (n : ℕ) (hn : n = N)
    (x : EquationTerm T N n) :
    (eqToHom (congrArg (KB).X hn) ≫ topN)
      (equationTermScalarEquiv θ N n ((1:B) ⊗ₜ[T] x)) =
    θ ((show EquationHomTerm T N n from by
      rw [hn]
      exact originalCartierCrossAffineTopHom C E w.embedding l j₀) x) := by
  subst n
  simpa only [eqToHom_refl,Category.id_comp] using
    crossRawTop_scalar C hregular hdim w p hp j l x

private theorem crossRawUnitFunctional :
    originalCartierUnitRawStalkFunctional C hregular hdim w p hp j N
      ((correction36% originalPointCurveTotalRepresentative) C E w.embedding l) =
      s N • (κ N ≫ topN) := by
  apply ModuleCat.hom_ext
  apply (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j N).ext
  intro a
  rw [originalCartierUnitRawStalkFunctional_basis,
    originalCartierUnitDualSingletonCoefficient_crossKappa]
  change s N • θ (originalCartierCrossAffineTopHom C E w.embedding l j₀
      (originalPointCrossAffineKappaTerm C E w.embedding l j₀ N
        ((correction36% originalPointAffineBaseChangedBasis) C E w.embedding j₀ N a))) =
    s N • topN (κ N ((1:B) ⊗ₜ[T]
      ((correction36% originalPointAffineBaseChangedBasis) C E w.embedding j₀ N a)))
  rw [crossRawKappa,ModuleCat.comp_apply,ModuleCat.ExtendScalars.map_tmul]
  exact congrArg (fun z => s N • z)
    (crossRawTop_scalar C hregular hdim w p hp j l _).symm

private theorem crossRawCommonFunctional :
    originalCartierCommonRawStalkFunctional C hregular hdim w p hp j cn
      (originalCartierCommonTotalPrimitiveAtCodimension C E w.embedding l) =
      s cn • (H cn ≫ top) := by
  apply ModuleCat.hom_ext
  apply (originalCartierCommonStalkSourceBasis C hregular hdim w p hp j cn).ext
  intro a
  rw [originalCartierCommonRawStalkFunctional_basis,
    originalCartierCommonDualSingletonCoefficient_crossPrimitive]
  change s cn • θ (originalCartierCrossAffineTopHomAtCodimension C E w.embedding l j₀
      (originalPointCrossAffineH C E w.embedding l j₀ cn
        ((correction36% originalPointAffineCommonBaseChangedBasis) C E w.embedding j₀ cn a))) =
    s cn • top (H cn ((1:B) ⊗ₜ[T]
      ((correction36% originalPointAffineCommonBaseChangedBasis) C E w.embedding j₀ cn a)))
  rw [crossRawH,ModuleCat.comp_apply,ModuleCat.ExtendScalars.map_tmul]
  exact congrArg (fun z => s cn • z)
    (crossRawTop_scalar_at C hregular hdim w p hp j l
      (cn+1) C.codimension_add_one _).symm

private theorem crossRawDegree : (N:ℤ)-1 = c := by
  have h := C.codimension_add_one
  omega

/-- The source point's ORIGINAL Data29 cone, with only its degree cast. -/
def originalCartierCrossPointConeAtCodimension : (CP).X c :=
  (eqToIso (congrArg (CP).X (crossRawDegree C))).hom
    ((crossRaw29% originalPointCartierConeTerm) C E w.embedding l)

private theorem crossRawPoint_cast (n : ℤ) (hn : (N:ℤ)-1 = n) :
    (eqToIso (congrArg (CP).X hn)).hom
      ((crossRaw29% originalPointCartierConeTerm) C E w.embedding l) =
    (mappingCone.inl rℂ).v (N:ℤ) n (by omega)
      ((correction36% originalPointCurveTotalRepresentative) C E w.embedding l) +
    (mappingCone.inr rℂ).f n
      (show (GQℂ).X n from
        ⟨(correction36% originalPointCartierTotalPrimitive) C E w.embedding l,by
          simpa only [← hn] using
            (correction36% originalPointCartierTotalPrimitive_mem) C E w.embedding l⟩) := by
  subst n
  rfl

private def crossRawSignedPair : (DC).X c :=
  (mappingCone.inl dR).v ((cn+1:ℕ):ℤ) c (by omega)
    (s (cn+1) • pIns (cn+1) (κ (cn+1) ≫ top)) +
  (mappingCone.inr dR).f c (s cn • qIns cn (H cn ≫ top))

/-- This is the actual target raw map applied to the unchanged source cone;
its two entries use the actual cross-chart κ/H, not abstract support. -/
theorem originalCartierRawDualConeStalk_crossPoint :
    (rawCone).f c (originalCartierCrossPointConeAtCodimension C hregular hdim w p hp j l) =
      crossRawSignedPair C hregular hdim w p hp j l := by
  rw [originalCartierCrossPointConeAtCodimension,crossRawPoint_cast,map_add]
  simp only [← ModuleCat.comp_apply,originalCartierRawDualConeStalk_inl,
    originalCartierRawDualConeStalk_inr,ModuleCat.comp_apply]
  change (mappingCone.inl dR).v (N:ℤ) c (by have h := C.codimension_add_one; omega)
      ((rawP).f (N:ℤ) ((correction36% originalPointCurveTotalRepresentative) C E w.embedding l)) +
    (mappingCone.inr dR).f c ((rawQ).f c
      (originalCartierCommonTotalPrimitiveAtCodimension C E w.embedding l)) = _
  rw [originalCartierUnitRawLaurentStalk_readback,
    originalCartierCommonRawLaurentStalk_readback,crossRawUnitFunctional,
    crossRawCommonFunctional,map_zsmul,map_zsmul]
  unfold crossRawSignedPair
  congr 1
  simp only [crossRawTopAtSucc,C.codimension_add_one,eqToHom_refl,Category.id_comp]

/-- The separator is used in the TARGET stalk, not in the source chart. -/
private theorem crossRawOffDiagonal_unit (hl : l ≠ j₀) : ∃ v, IsUnit (fB v) := by
  simpa only [originalPointCrossStalkEquations,
    actualRRFrozenPointChartStalkMap,correction36% originalPointStalkScalar,
    correction36% originalPointAmbientStalk,correction36% originalAmbientPoint,
    correction36% originalPoint,← actualRRFrozenOriginalPointIndex_point
      C hregular hdim w p hp j,Scheme.Hom.comp_apply] using
    originalPointCrossStalkEquations_offDiagonal_unit C E w.embedding l j₀ hl

/-- The very same primitive producer underlying the retained off-diagonal
Ext-zero theorem, now exposed before passage to Ext. -/
private theorem crossRawOffDiagonal_primitive (hl : l ≠ j₀) :
    ∃ u : (KB).X cn ⟶ W, (KB).d (cn+1) cn ≫ u = top := by
  have hN : 1 ≤ N := C.dimension_pos
  have hc : cn = N-1 := by have h := C.codimension_add_one; omega
  have h := (crossRawTop% crossTopPrimitive) N C.dimension_pos fB
    (crossRawOffDiagonal_unit C hregular hdim w p hp j l hl) (topN).hom
  simpa only [crossRawTopAtSucc,hc,Nat.sub_add_cancel hN,
    eqToHom_refl,Category.id_comp] using h

/-- Only the original first-summand cone differential is used. -/
private theorem crossRawInl_d (n : ℕ) (a : (P).complex.X n ⟶ W) :
    (DC).d ((n:ℤ)-1) (n:ℤ)
      ((mappingCone.inl dR).v (n:ℤ) ((n:ℤ)-1) (by omega) (pIns n a)) =
    (mappingCone.inr dR).f (n:ℤ) (qIns n ((r).f n ≫ a)) -
      (mappingCone.inl dR).v ((n+1:ℕ):ℤ) (n:ℤ) (by omega)
        (pIns (n+1) ((P).complex.d (n+1) n ≫ a)) := by
  have h := congrArg (fun f => (f).hom (pIns n a))
    (mappingCone.inl_v_d dR (n:ℤ) ((n:ℤ)-1) ((n+1:ℕ):ℤ) (by omega) (by omega))
  simpa only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_sub,
    LinearMap.sub_apply,actualRRFrozenCorrectionDualArrow_apply,
    crossRawSigned% frozenSignedDualP_d] using h

private theorem crossRawInr_d (n : ℕ) (a : (Q).complex.X n ⟶ W) :
    (DC).d (n:ℤ) ((n+1:ℕ):ℤ) ((mappingCone.inr dR).f (n:ℤ) (qIns n a)) =
      (mappingCone.inr dR).f ((n+1:ℕ):ℤ)
        (qIns (n+1) ((Q).complex.d (n+1) n ≫ a)) := by
  rw [← ModuleCat.comp_apply,(mappingCone.inr dR).comm,ModuleCat.comp_apply,
    crossRawSigned% frozenSignedDualQ_d]

/-- A finite calculation on THIS actual cross κ/H. A point-K top primitive
pulls back to a boundary of the SAME Hom cone. The zero-codimension case
has only its first summand; no fictitious negative Q term is introduced. -/
private theorem crossRawSignedPair_boundary (n : ℕ)
    (u : (KB).X n ⟶ W) (ψ : (KB).X (n+1) ⟶ W)
    (hu : (KB).d (n+1) n ≫ u = ψ) (hs : s (n+1) = -s n) :
    ∃ b : (DC).X ((n:ℤ)-1), (DC).d ((n:ℤ)-1) (n:ℤ) b =
      (mappingCone.inl dR).v ((n+1:ℕ):ℤ) (n:ℤ) (by omega)
        (s (n+1) • pIns (n+1) (κ (n+1) ≫ ψ)) +
      (mappingCone.inr dR).f (n:ℤ) (s n • qIns n (H n ≫ ψ)) := by
  cases n with
  | zero =>
    have hκ : (P).complex.d 1 0 ≫ (κ 0 ≫ u) = κ 1 ≫ ψ := by
      rw [← Category.assoc,← crossRawKappa_chain,Category.assoc,hu]
    have hH : H 0 ≫ ψ = (r).f 0 ≫ (κ 0 ≫ u) := by
      rw [← hu,← Category.assoc,crossRawH_zero,Category.assoc]
    refine ⟨(mappingCone.inl dR).v 0 (-1) (by omega)
      (s 0 • pIns 0 (κ 0 ≫ u)), ?_⟩
    simp only [map_zsmul]
    rw [crossRawInl_d,hκ]
    simp only [smul_sub,hs,neg_smul,hH]
    abel
  | succ n =>
    have heq : ((n+1:ℕ):ℤ)-1 = (n:ℤ) := by omega
    rw [heq]
    have hκ : (P).complex.d (n+2) (n+1) ≫ (κ (n+1) ≫ u) = κ (n+2) ≫ ψ := by
      rw [← Category.assoc,← crossRawKappa_chain,Category.assoc,hu]
    have hH : H (n+1) ≫ ψ =
        (r).f (n+1) ≫ (κ (n+1) ≫ u) - (Q).complex.d (n+1) n ≫ (H n ≫ u) := by
      rw [← hu,← Category.assoc,crossRawH_succ,Preadditive.sub_comp]
      simp only [Category.assoc]
    have hdL : (DC).d (n:ℤ) ((n+1:ℕ):ℤ)
        ((mappingCone.inl dR).v ((n+1:ℕ):ℤ) (n:ℤ) (by omega)
          (pIns (n+1) (κ (n+1) ≫ u))) =
      (mappingCone.inr dR).f ((n+1:ℕ):ℤ)
          (qIns (n+1) ((r).f (n+1) ≫ (κ (n+1) ≫ u))) -
        (mappingCone.inl dR).v ((n+2:ℕ):ℤ) ((n+1:ℕ):ℤ) (by omega)
          (pIns (n+2) ((P).complex.d (n+2) (n+1) ≫ (κ (n+1) ≫ u))) := by
      simpa only [heq] using
        crossRawInl_d C hregular hdim w p hp j (n+1) (κ (n+1) ≫ u)
    refine ⟨(mappingCone.inl dR).v ((n+1:ℕ):ℤ) (n:ℤ) (by omega)
        (s (n+1) • pIns (n+1) (κ (n+1) ≫ u)) -
      (mappingCone.inr dR).f (n:ℤ) (s (n+1) • qIns n (H n ≫ u)), ?_⟩
    simp only [map_sub,map_zsmul]
    rw [hdL,crossRawInr_d,hκ]
    simp only [hs,neg_smul,hH,map_sub,smul_sub]
    abel

/-- OFF-DIAGONAL: the actual image of the ORIGINAL Data29 source point cone
under the TARGET raw singleton/germ map is an actual Hom-cone boundary.
The point-K primitive is the one already produced by the unit equation. -/
theorem originalCartierRawDualConeStalk_offDiagonal_boundary (hl : l ≠ j₀) :
    ∃ b : (DC).X (c-1), (DC).d (c-1) c b =
      (rawCone).f c (originalCartierCrossPointConeAtCodimension C hregular hdim w p hp j l) := by
  obtain ⟨u,hu⟩ := crossRawOffDiagonal_primitive C hregular hdim w p hp j l hl
  obtain ⟨b,hb⟩ := crossRawSignedPair_boundary C hregular hdim w p hp j l
    cn u top hu (actualRRFrozenCorrectionDualColumnSign_succ C hregular hdim w p hp j)
  refine ⟨b, ?_⟩
  rw [originalCartierRawDualConeStalk_crossPoint]
  exact hb

theorem originalCartierRawDualConeStalk_offDiagonal_closed (hl : l ≠ j₀) :
    (DC).d c (c+1)
      ((rawCone).f c (originalCartierCrossPointConeAtCodimension C hregular hdim w p hp j l)) = 0 := by
  obtain ⟨b,hb⟩ := originalCartierRawDualConeStalk_offDiagonal_boundary
    C hregular hdim w p hp j l hl
  rw [← hb,← ModuleCat.comp_apply,(DC).d_comp_d]
  rfl

/-- The canonical Hom-cone Hc class of that SAME actual raw-map image
vanishes. No diagonal normalization, target residue, or supplied
cross-localization equality is used. -/
theorem originalCartierRawDualConeStalk_offDiagonal (hl : l ≠ j₀) :
    originalCartierTotalCycleClass DC c
      ((rawCone).f c (originalCartierCrossPointConeAtCodimension C hregular hdim w p hp j l))
      (originalCartierRawDualConeStalk_offDiagonal_closed C hregular hdim w p hp j l hl) = 0 := by
  obtain ⟨b,hb⟩ := originalCartierRawDualConeStalk_offDiagonal_boundary
    C hregular hdim w p hp j l hl
  rw [← hb]
  have h := (signedClass% cartierTotalCycleClass_add_boundary) DC c
    (0 : (DC).X c) (by simp) b
  simpa [originalCartierTotalCycleClass] using h

end ArithCoh.Faltings.RiemannRochConstruction
