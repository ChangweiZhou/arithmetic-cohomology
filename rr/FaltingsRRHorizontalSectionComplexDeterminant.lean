import FaltingsRRHorizontalSectionDeterminant
import FaltingsOriginalRestrictionCanonicalPointFrames
import FaltingsImageRowBaseChange
import FaltingsRRActualRestrictionMapNaturality
import FaltingsRRActualFiniteSignedPointGreenNorm

/-! SOURCE ONLY / UNCOMPILED. The original restricted canonical-section map
through the original unit/numerator scalar extensions. Its determinant is the
embedding of the SAME arithmetic scalar. Neither complex frame is replaced. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.Faltings.Calculus ArithCoh.TwistGeneration
open scoped Classical TensorProduct
local macro "sectionComplexLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionComplexDet%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRHorizontalSectionDeterminant
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionComplexOriginal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionComplexGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p q : (sectionComplexLines% actualRRPrime) C)
  (hp : (C.f p.1).asIdeal = ⊥) (hpq : p ≠ q)
  (σ : K →+* ℂ)
local notation "E" => (sectionComplexLines% actualRRHorizontalCartier) C hregular hdim p hp
local notation "One" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Nq" => (sectionComplexLines% actualRRDivisorSheaf) C hregular hdim
  (finitePrime ((sectionComplexLines% actualRRPrime) C) (InfinitePlace K) q)
local notation "hNq" => (sectionComplexLines% actualRRDivisorSheaf_locallyRankOne)
  C hregular hdim (finitePrime ((sectionComplexLines% actualRRPrime) C) (InfinitePlace K) q)
local notation "pU" => originalSupportedUnitDetData C E
local notation "pN" => originalSupportedCanonicalDetData C E Nq hNq
local instance : IsIntegral (E).D := (sectionComplexLines% actualRRPrimeClosure_isIntegral) C p

/-- This is the actual arithmetic section map, transported through the
original supported-H0 comparisons. There is no chosen complex equivalence. -/
def actualRRHorizontalPrimeSectionComplexEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ One)) 0 ≃ₗ[ℂ]
    HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ Nq)) 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  (originalSupportedUnitPointScalarExtension C E σ).symm.trans
    ((LinearEquiv.baseChange K ℂ _ _
      (actualRRHorizontalPrimeSectionGenericEquiv C hregular hdim p q hp hpq)).trans
      (originalSupportedCanonicalPointScalarExtension C E Nq hNq σ))

include hpq in
/-- Only the rank equality already proved from the actual generic section. -/
theorem actualRRHorizontalPrimeSectionRank : (pU).rank = (pN).rank :=
  (sectionComplexDet% actualRRHorizontalPrimeSection_rank) C hregular hdim p q hp hpq

/-- The original unit frame is merely reindexed by its proved rank equality;
the column vectors and their arithmetic scalar extensions remain unchanged. -/
def actualRRHorizontalPrimeSectionUnitBasis :
    Basis (Fin (pN).rank) ℂ
      (HR (baseHom (complexFibreMap C σ))
        (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ One)) 0) :=
  (originalSupportedUnitPointBasis C E σ).reindex
    (finCongr (actualRRHorizontalPrimeSectionRank C hregular hdim p q hp hpq))

/-- Generic determinant of a scalar-extended map in scalar-extended frames. -/
private theorem actualRRDeterminantScalar_baseChange_generic [Algebra K ℂ]
    {V₀ W₀ X Y : Type*} [AddCommGroup V₀] [Module K V₀] [AddCommGroup W₀] [Module K W₀]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    (bU : Basis ι' K V₀) (bN : Basis ι K W₀) (e : ι' ≃ ι) (g : V₀ ≃ₗ[K] W₀)
    (eU : (ℂ ⊗[K] V₀) ≃ₗ[ℂ] X) (eN : (ℂ ⊗[K] W₀) ≃ₗ[ℂ] Y) :
    determinantScalar (((bU.baseChange ℂ).map eU).reindex e) ((bN.baseChange ℂ).map eN)
      (eU.symm.trans ((LinearEquiv.baseChange K ℂ _ _ g).trans eN)) =
    algebraMap K ℂ (determinantScalar (bU.reindex e) bN g) := by
  unfold determinantScalar
  rw [← imageDensity_det_baseChange_map bN eN]
  congr 1
  funext i
  simp only [Basis.reindex_apply, Basis.map_apply, Basis.baseChange_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul]

/-- Exact coordinate determinant of the original complex section map. This
is the arithmetic determinant embedded by σ, not a scalar fixed to one. -/
theorem actualRRHorizontalPrimeSectionComplexEquiv_determinant :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    determinantScalar
      (actualRRHorizontalPrimeSectionUnitBasis C hregular hdim p q hp hpq σ)
      (originalSupportedCanonicalPointBasis C E Nq hNq σ)
      (actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ) =
    σ (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hU : actualRRHorizontalPrimeSectionUnitBasis C hregular hdim p q hp hpq σ =
      (((pU).basis.baseChange ℂ).map (originalSupportedUnitPointScalarExtension C E σ)).reindex
        (finCongr (actualRRHorizontalPrimeSectionRank C hregular hdim p q hp hpq)) := rfl
  have hN : originalSupportedCanonicalPointBasis C E Nq hNq σ =
      ((pN).basis.baseChange ℂ).map (originalSupportedCanonicalPointScalarExtension C E Nq hNq σ) :=
    rfl
  have hE : actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ =
      (originalSupportedUnitPointScalarExtension C E σ).symm.trans
        ((LinearEquiv.baseChange K ℂ _ _
          (actualRRHorizontalPrimeSectionGenericEquiv C hregular hdim p q hp hpq)).trans
          (originalSupportedCanonicalPointScalarExtension C E Nq hNq σ)) := rfl
  have hD : σ (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq) =
      algebraMap K ℂ (determinantScalar
        ((pU).basis.reindex (finCongr (actualRRHorizontalPrimeSectionRank C hregular hdim p q hp hpq)))
        (pN).basis (actualRRHorizontalPrimeSectionGenericEquiv C hregular hdim p q hp hpq)) := rfl
  rw [hU, hN, hE, hD]
  exact actualRRDeterminantScalar_baseChange_generic _ _ _ _ _ _

local notation "s" => (sectionComplexOriginal% actualRRPrimeSingletonCanonicalSection)
  C hregular hdim q
local notation "a" => (Scheme.Modules.pullback (E).ι).map s
local notation "φ" => baseHom ((E).ι ≫ C.f)
local notation "β" => cohomologyLinearMap φ (pullbackUnitIso (E).ι).inv 0

/-- Generic scalar-extension naturality: nothing concrete is unfolded. -/
private theorem actualRRScalarExtension_natural_generic
    {R₀ R₁ : Type} [CommRing R₀] [Field R₁] [Algebra R₀ R₁]
    [Algebra R₁ ℂ] [Algebra R₀ ℂ] [IsScalarTower R₀ R₁ ℂ]
    {V W Q T : Type*} [AddCommGroup V] [Module R₀ V] [AddCommGroup W] [Module R₀ W]
    [AddCommGroup Q] [Module R₀ Q] [AddCommGroup T] [Module ℂ T]
    (g : V →ₗ[R₀] W) (u : V ≃ₗ[R₀] Q) (u' : W ≃ₗ[R₀] Q) (hu : ∀ v, u v = u' (g v))
    (H : ℂ ⊗[R₀] Q ≃ₗ[ℂ] T) (x : ℂ ⊗[R₁] (R₁ ⊗[R₀] V)) :
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ R₁ ℂ ℂ V).trans
      ((LinearEquiv.baseChange R₀ ℂ _ _ u).trans H)) x =
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ R₁ ℂ ℂ W).trans
      ((LinearEquiv.baseChange R₀ ℂ _ _ u').trans H)) ((g.baseChange R₁).baseChange ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z x =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul k x =>
          simp only [LinearEquiv.trans_apply, LinearMap.baseChange_tmul,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            LinearEquiv.baseChange_tmul, hu]

/-- Generic base change of a composite on pure tensors. -/
private theorem actualRRBaseChange_comp_generic
    {R₀ R₁ : Type} [CommRing R₀] [Field R₁] [Algebra R₀ R₁] [Algebra R₁ ℂ]
    {V₀ V₁ W₀ : Type*} [AddCommGroup V₀] [Module R₀ V₀] [AddCommGroup V₁] [Module R₀ V₁]
    [AddCommGroup W₀] [Module R₀ W₀]
    (g : (R₁ ⊗[R₀] V₀) ≃ₗ[R₁] (R₁ ⊗[R₀] W₀)) (f₁ : V₀ →ₗ[R₀] V₁) (f₂ : V₁ →ₗ[R₀] W₀)
    (hg : ∀ (k : R₁) (v : V₀), g (k ⊗ₜ v) = k ⊗ₜ f₂ (f₁ v))
    (y : ℂ ⊗[R₁] (R₁ ⊗[R₀] V₀)) :
    (LinearEquiv.baseChange R₁ ℂ _ _ g) y =
      ((f₂.baseChange R₁).baseChange ℂ) (((f₁.baseChange R₁).baseChange ℂ) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z x =>
      simp only [LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
      congr 1
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul k v => simp only [hg, LinearMap.baseChange_tmul]

/-- The actual unit comparison is the canonical coefficient comparison
preceded by the original pullback-unit inverse, at both scalar extensions. -/
theorem actualRRHorizontalPrimeSectionUnitScalarExtension :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ x : ℂ ⊗[K] (K ⊗[𝓞 K] HR φ (SheafOfModules.unit (E).D.ringCatSheaf) 0),
    originalSupportedUnitPointScalarExtension C E σ x =
      originalSupportedCanonicalPointScalarExtension C E One
        (locallyRankOne_unit C.X) σ (((β).baseChange K).baseChange ℂ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  exact actualRRScalarExtension_natural_generic (β) _ _ (fun _ => rfl) _ x

set_option maxHeartbeats 1000000 in
/-- The complex generic equivalence is the SAME support-map cohomology map.
The source O_E and PB(O_X) are connected by their actual unit comparison. -/
theorem actualRRHorizontalPrimeSectionComplexEquiv_eq_map
    (x : HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ One)) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ x =
      actualRRRestrictionComplexH0Map C E σ One Nq a x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let y := (originalSupportedUnitPointScalarExtension C E σ).symm x
  have hx : x = originalSupportedUnitPointScalarExtension C E σ y :=
    (LinearEquiv.apply_symm_apply _ x).symm
  have hdef : actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ =
      (originalSupportedUnitPointScalarExtension C E σ).symm.trans
        ((LinearEquiv.baseChange K ℂ _ _
          (actualRRHorizontalPrimeSectionGenericEquiv C hregular hdim p q hp hpq)).trans
          (originalSupportedCanonicalPointScalarExtension C E Nq hNq σ)) := rfl
  rw [hx, hdef, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rw [actualRRHorizontalPrimeSectionUnitScalarExtension C hregular hdim p hp σ]
  rw [actualRRRestrictionCanonicalScalarExtension_natural C E σ One Nq
    (locallyRankOne_unit C.X) hNq a]
  congr 1
  refine actualRRBaseChange_comp_generic _ _ _ (fun k x => ?_) y
  change k ⊗ₜ[𝓞 K]
      (cohomologyLinearMap φ ((pullbackUnitIso (E).ι).inv ≫ a) 0 x) =
    k ⊗ₜ[𝓞 K] (cohomologyLinearMap φ a 0 (β x))
  congr 1
  change H'map ((moduleSheafToAb (E).D).map ((pullbackUnitIso (E).ι).inv ≫ a)) 0 ⊤ x =
    H'map ((moduleSheafToAb (E).D).map a) 0 ⊤
      (H'map ((moduleSheafToAb (E).D).map (pullbackUnitIso (E).ι).inv) 0 ⊤ x)
  rw [Functor.map_comp, H'map_comp]

attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local notation "x[" j "]" => primeHorizontalOriginalPoint C E σ j

/-- Naturality on the literal original support, with the actual E-map. -/
theorem actualRRHorizontalPrimeSectionComplexEquiv_point
    (j : J) (x : HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ One)) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointEvaluation C E σ Nq j
      (actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ x) =
    actualRRRestrictionPointMap C E σ One Nq a j
      (actualRRRestrictionPointEvaluation C E σ One j x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [actualRRHorizontalPrimeSectionComplexEquiv_eq_map]
  exact actualRRRestrictionPointEvaluation_natural C E σ One Nq a j x

/-- The original arithmetic section on the original geometric point fibre. -/
def actualRRHorizontalPrimeSectionFibreMap (j : J) :
    GeometricComplexPointFibre (complexLine C σ One) x[j].val →ₗ[ℂ]
      GeometricComplexPointFibre (complexLine C σ Nq) x[j].val :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
    ((Scheme.Modules.pullback x[j].val).map
      ((Scheme.Modules.pullback (complexFibreι C σ)).map s))).hom

/-- Its value on the original arithmetic unit coordinate-one vector. -/
def actualRRHorizontalPrimeSectionFibreVector (j : J) :
    GeometricComplexPointFibre (complexLine C σ Nq) x[j].val :=
  actualRRHorizontalPrimeSectionFibreMap C hregular hdim p q hp σ j
    (((sectionComplexGreen% ActualRRPointGreenDatum.coordinate) ((sectionComplexGreen% actualRRUnitPointGreenDatum) C σ x[j])).symm 1)


/-- The point square is the actual AMBIENT section pullback, not merely an
unidentified map on a split support component. -/
theorem actualRRHorizontalPrimeSectionComplexEquiv_fibre
    (j : J) (x : HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ One)) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointEvaluation C E σ Nq j
      (actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ x) =
    actualRRHorizontalPrimeSectionFibreMap C hregular hdim p q hp σ j
      (actualRRRestrictionPointEvaluation C E σ One j x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [actualRRHorizontalPrimeSectionComplexEquiv_point,
    actualRRRestrictionPointMap_ambient]
  rfl

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
local notation "Dq" => finitePrime ((sectionComplexLines% actualRRPrime) C) (InfinitePlace K) q
local notation "dN[" j "]" => (sectionComplexGreen% actualRRFiniteSheafListPointGreenDatum)
  C hregular hdim σ hSmooth P A hConnected Dq.1 Dq.1.support.toList x[j]
local notation "dU[" j "]" => (sectionComplexGreen% actualRRUnitPointGreenDatum) C σ x[j]

/-- The scalar of the actual section in the already stored weighted Green
coordinate. This is not an independently supplied fibre norm. -/
def actualRRHorizontalPrimeSectionMetricScalar (j : J) : ℂ :=
  ((sectionComplexGreen% ActualRRPointGreenDatum.coordinate) dN[j]) (actualRRHorizontalPrimeSectionFibreVector
    C hregular hdim p q hp σ j) / ((sectionComplexGreen% ActualRRPointGreenDatum.coefficient) dN[j] : ℂ)

/-- Linearity at the original unit coordinate-one vector gives the actual
point scalar on every vector, with exactly the stored coefficient. -/
theorem actualRRHorizontalPrimeSectionMetricScalar_apply
    (j : J) (v : GeometricComplexPointFibre (complexLine C σ One) x[j].val) :
    ((sectionComplexGreen% ActualRRPointGreenDatum.coordinate) dN[j]) (actualRRHorizontalPrimeSectionFibreMap
      C hregular hdim p q hp σ j v) / ((sectionComplexGreen% ActualRRPointGreenDatum.coefficient) dN[j] : ℂ) =
      actualRRHorizontalPrimeSectionMetricScalar C hregular hdim p q hp σ
        hSmooth P A hConnected j * ((sectionComplexGreen% ActualRRPointGreenDatum.coordinate) dU[j]) v := by
  have hv : v = ((sectionComplexGreen% ActualRRPointGreenDatum.coordinate) dU[j]) v • ((sectionComplexGreen% ActualRRPointGreenDatum.coordinate) dU[j]).symm 1 := by
    apply ((sectionComplexGreen% ActualRRPointGreenDatum.coordinate) dU[j]).injective
    simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hf := congrArg (fun u => ((sectionComplexGreen% ActualRRPointGreenDatum.coordinate) dN[j])
    (actualRRHorizontalPrimeSectionFibreMap C hregular hdim p q hp σ j u)) hv
  simp only [map_smul, smul_eq_mul] at hf
  rw [hf]
  dsimp only [actualRRHorizontalPrimeSectionMetricScalar,
    actualRRHorizontalPrimeSectionFibreVector]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
