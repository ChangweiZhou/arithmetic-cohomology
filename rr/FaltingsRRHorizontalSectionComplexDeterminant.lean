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
open ArithCoh.Faltings.Calculus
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
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- This is the actual arithmetic section map, transported through the
original supported-H0 comparisons. There is no chosen complex equivalence. -/
def actualRRHorizontalPrimeSectionComplexEquiv :
    HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ One)) 0 ≃ₗ[ℂ]
    HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ Nq)) 0 :=
  (originalSupportedUnitPointScalarExtension C E σ).symm.trans
    ((LinearEquiv.baseChange K ℂ _ _
      (actualRRHorizontalPrimeSectionGenericEquiv C hregular hdim p q hp hpq)).trans
      (originalSupportedCanonicalPointScalarExtension C E Nq hNq σ))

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

/-- Exact coordinate determinant of the original complex section map. This
is the arithmetic determinant embedded by σ, not a scalar fixed to one. -/
theorem actualRRHorizontalPrimeSectionComplexEquiv_determinant :
    determinantScalar
      (actualRRHorizontalPrimeSectionUnitBasis C hregular hdim p q hp hpq σ)
      (originalSupportedCanonicalPointBasis C E Nq hNq σ)
      (actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ) =
    σ (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq) := by
  let e := actualRRHorizontalPrimeSectionGenericEquiv C hregular hdim p q hp hpq
  let b := (pU).basis.reindex
    (finCongr (actualRRHorizontalPrimeSectionRank C hregular hdim p q hp hpq))
  have h := imageDensity_det_baseChange_map (pN).basis
    (originalSupportedCanonicalPointScalarExtension C E Nq hNq σ) (fun i => e (b i))
  change (originalSupportedCanonicalPointBasis C E Nq hNq σ).det
    (fun i => actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ
      (actualRRHorizontalPrimeSectionUnitBasis C hregular hdim p q hp hpq σ i)) = _
  have hv (i : Fin (pN).rank) :
      actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ
        (actualRRHorizontalPrimeSectionUnitBasis C hregular hdim p q hp hpq σ i) =
      originalSupportedCanonicalPointScalarExtension C E Nq hNq σ
        ((1 : ℂ) ⊗ₜ[K] e (b i)) := by
    simp only [actualRRHorizontalPrimeSectionComplexEquiv,
      actualRRHorizontalPrimeSectionUnitBasis, originalSupportedUnitPointBasis,
      Basis.reindex_apply, Basis.map_apply, Basis.baseChange_apply,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.baseChange_tmul, b, e]
  simp_rw [hv]
  change (((pN).basis.baseChange ℂ).map
    (originalSupportedCanonicalPointScalarExtension C E Nq hNq σ)).det
      (fun i => originalSupportedCanonicalPointScalarExtension C E Nq hNq σ
        ((1 : ℂ) ⊗ₜ[K] e (b i))) = _
  rw [h]
  rfl


local notation "s" => (sectionComplexOriginal% actualRRPrimeSingletonCanonicalSection)
  C hregular hdim q
local notation "a" => (Scheme.Modules.pullback (E).ι).map s
local notation "φ" => baseHom ((E).ι ≫ C.f)
local notation "β" => cohomologyLinearMap φ (pullbackUnitIso (E).ι).inv 0

/-- The actual unit comparison is the canonical coefficient comparison
preceded by the original pullback-unit inverse, at both scalar extensions. -/
theorem actualRRHorizontalPrimeSectionUnitScalarExtension
    (x : ℂ ⊗[K] (K ⊗[𝓞 K]
      HR φ (SheafOfModules.unit (E).D.ringCatSheaf) 0)) :
    originalSupportedUnitPointScalarExtension C E σ x =
      originalSupportedCanonicalPointScalarExtension C E One
        (locallyRankOne_unit C.X) σ (((β).baseChange K).baseChange ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul z x =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add x y hx hy =>
          simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy
      | tmul k x =>
          simp only [originalSupportedUnitPointScalarExtension,
            originalSupportedCanonicalPointScalarExtension, LinearEquiv.trans_apply,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
          rfl

/-- The complex generic equivalence is the SAME support-map cohomology map.
The source O_E and PB(O_X) are connected by their actual unit comparison. -/
theorem actualRRHorizontalPrimeSectionComplexEquiv_eq_map
    (x : HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ One)) 0) :
    actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ x =
      actualRRRestrictionComplexH0Map C E σ One Nq a x := by
  let y := (originalSupportedUnitPointScalarExtension C E σ).symm x
  have hx : x = originalSupportedUnitPointScalarExtension C E σ y :=
    (LinearEquiv.apply_symm_apply _ x).symm
  rw [hx]
  change originalSupportedCanonicalPointScalarExtension C E Nq hNq σ
      ((LinearEquiv.baseChange K ℂ _ _
        (actualRRHorizontalPrimeSectionGenericEquiv C hregular hdim p q hp hpq))
          ((originalSupportedUnitPointScalarExtension C E σ).symm
            (originalSupportedUnitPointScalarExtension C E σ y))) = _
  rw [LinearEquiv.symm_apply_apply]
  rw [actualRRHorizontalPrimeSectionUnitScalarExtension C hregular hdim p hp σ]
  rw [actualRRRestrictionCanonicalScalarExtension_natural C E σ One Nq
    (locallyRankOne_unit C.X) hNq a]
  congr 1
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul z x =>
      simp only [LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
      congr 1
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
      | tmul k x =>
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
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C E)
local notation "x[" j "]" => primeHorizontalOriginalPoint C E σ j

/-- Naturality on the literal original support, with the actual E-map. -/
theorem actualRRHorizontalPrimeSectionComplexEquiv_point
    (j : J) (x : HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ One)) 0) :
    actualRRRestrictionPointEvaluation C E σ Nq j
      (actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ x) =
    actualRRRestrictionPointMap C E σ One Nq a j
      (actualRRRestrictionPointEvaluation C E σ One j x) := by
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
    (((sectionComplexGreen% actualRRUnitPointGreenDatum) C σ x[j]).coordinate.symm 1)


/-- The point square is the actual AMBIENT section pullback, not merely an
unidentified map on a split support component. -/
theorem actualRRHorizontalPrimeSectionComplexEquiv_fibre
    (j : J) (x : HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ One)) 0) :
    actualRRRestrictionPointEvaluation C E σ Nq j
      (actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ x) =
    actualRRHorizontalPrimeSectionFibreMap C hregular hdim p q hp σ j
      (actualRRRestrictionPointEvaluation C E σ One j x) := by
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
  dN[j].coordinate (actualRRHorizontalPrimeSectionFibreVector
    C hregular hdim p q hp σ j) / (dN[j].coefficient : ℂ)

/-- Linearity at the original unit coordinate-one vector gives the actual
point scalar on every vector, with exactly the stored coefficient. -/
theorem actualRRHorizontalPrimeSectionMetricScalar_apply
    (j : J) (v : GeometricComplexPointFibre (complexLine C σ One) x[j].val) :
    dN[j].coordinate (actualRRHorizontalPrimeSectionFibreMap
      C hregular hdim p q hp σ j v) / (dN[j].coefficient : ℂ) =
      actualRRHorizontalPrimeSectionMetricScalar C hregular hdim p q hp σ
        hSmooth P A hConnected j * dU[j].coordinate v := by
  have hv : v = dU[j].coordinate v • dU[j].coordinate.symm 1 := by
    apply dU[j].coordinate.injective
    simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hf := congrArg (fun u => dN[j].coordinate
    (actualRRHorizontalPrimeSectionFibreMap C hregular hdim p q hp σ j u)) hv
  simp only [map_smul, smul_eq_mul] at hf
  rw [hf]
  dsimp only [actualRRHorizontalPrimeSectionMetricScalar,
    actualRRHorizontalPrimeSectionFibreVector]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
