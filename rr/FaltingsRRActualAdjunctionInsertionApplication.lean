import FaltingsRRActualAdjunctionPointComposite
import FaltingsRROriginalArithmeticIsoMapPoint
import FaltingsRROriginalArithmeticInsertionPoint03

/-! SOURCE ONLY / UNCOMPILED. The two actual arithmetic insertion formulas
are applied to the ORIGINAL integral adjunction generators. In particular
this keeps the scalar-kernel unit and the evaluation-normalized dual-kernel
isomorphism, the actual quotient coordinates, and both explicit Koszul signs. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open ArithCoh.FiniteHermitian ArithCoh.TwistGeneration
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ σ)
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "q" => arithmeticComplexSupportInclusion C₀ σ E
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => immersionIdealSheaf E.ι
local notation "SO" => arithmeticSerreTarget C O hO
local notation "SI" => arithmeticSerreTarget C I E.cartier
local notation "hSO" => arithmeticSerreTarget_locallyRankOne C O hO
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I E.cartier
local notation "B" => (originalSupportedUnitDetData C₀ E).lattice
local notation "W" => originalAdjunctionDualQuotientDet C E
local notation "eI" => originalArithmeticPointLambdaEquiv C I E.cartier σ
local notation "eO" => originalArithmeticPointLambdaEquiv C O hO σ
local notation "eSO" => originalArithmeticPointLambdaEquiv C SO hSO σ
local notation "eSI" => originalArithmeticPointLambdaEquiv C SI hSI σ
local notation "S0" => insertionSequence q (complexLine C₀ σ O)
local notation "S1" => insertionSequence q (complexLine C₀ σ SI)
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
    (complexLine C₀ σ O)) := closedImmersion_unit_epi q _
      (complexLine_locallyRankOne C₀ σ O hO)
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
    (complexLine C₀ σ SI)) := closedImmersion_unit_epi q _
      (complexLine_locallyRankOne C₀ σ SI hSI)
local notation "hS0" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app (complexLine C₀ σ O))
local notation "hS1" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app (complexLine C₀ σ SI))

local instance (j : ℕ) : FiniteDimensional ℂ (pointH C₀ σ (complexLine C₀ σ I) j) :=
  complexFibre_line_cohomology_finite C₀ σ _ (complexLine_locallyRankOne C₀ σ I E.cartier) j
local instance (j : ℕ) : FiniteDimensional ℂ (pointH C₀ σ (complexLine C₀ σ O) j) :=
  complexFibre_line_cohomology_finite C₀ σ _ (complexLine_locallyRankOne C₀ σ O hO) j
local instance (j : ℕ) : FiniteDimensional ℂ (pointH C₀ σ (complexLine C₀ σ SO) j) :=
  complexFibre_line_cohomology_finite C₀ σ _ (complexLine_locallyRankOne C₀ σ SO hSO) j
local instance (j : ℕ) : FiniteDimensional ℂ (pointH C₀ σ (complexLine C₀ σ SI) j) :=
  complexFibre_line_cohomology_finite C₀ σ _ (complexLine_locallyRankOne C₀ σ SI hSI) j
local instance (j : ℕ) : FiniteDimensional ℂ (pointH C₀ σ (complexLine C₀ σ (twistDown E.ι O)) j) :=
  complexFibre_line_cohomology_finite C₀ σ _ (complexLine_locallyRankOne C₀ σ (twistDown E.ι O) (locallyRankOne_twistDown E.ι O E.cartier hO)) j
local instance (j : ℕ) : FiniteDimensional ℂ (pointH C₀ σ (complexLine C₀ σ (twistDown E.ι SI)) j) :=
  complexFibre_line_cohomology_finite C₀ σ _ (complexLine_locallyRankOne C₀ σ (twistDown E.ι SI) (locallyRankOne_twistDown E.ι SI E.cartier hSI)) j
local instance : FiniteDimensional ℂ (HR φ (S0).X₁ 0) :=
  Module.Finite.equiv (LinearEquiv.ofBijective
    (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C₀ σ E O) 0)
    (arithmeticOriginalKernelCohomology_bijective C₀ σ E O hO).1)
local instance : FiniteDimensional ℂ (HR φ (S0).X₁ 1) :=
  Module.Finite.equiv (LinearEquiv.ofBijective
    (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C₀ σ E O) 1)
    (arithmeticOriginalKernelCohomology_bijective C₀ σ E O hO).2)
local instance : FiniteDimensional ℂ (HR φ (S0).X₃ 0) :=
  Module.Finite.equiv (originalArithmeticQuotientPointH0 C E O hO σ)
local instance : Subsingleton (HR φ (S0).X₃ 1) :=
  arithmeticComplexQuotientH1_subsingleton C₀ σ E O hO
local instance : FiniteDimensional ℂ (HR φ (S1).X₁ 0) :=
  Module.Finite.equiv (LinearEquiv.ofBijective
    (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C₀ σ E SI) 0)
    (arithmeticOriginalKernelCohomology_bijective C₀ σ E SI hSI).1)
local instance : FiniteDimensional ℂ (HR φ (S1).X₁ 1) :=
  Module.Finite.equiv (LinearEquiv.ofBijective
    (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C₀ σ E SI) 1)
    (arithmeticOriginalKernelCohomology_bijective C₀ σ E SI hSI).2)
local instance : FiniteDimensional ℂ (HR φ (S1).X₃ 0) :=
  Module.Finite.equiv (originalArithmeticQuotientPointH0 C E SI hSI σ)
local instance : Subsingleton (HR φ (S1).X₃ 1) :=
  arithmeticComplexQuotientH1_subsingleton C₀ σ E SI hSI

/-- Only the two existing scalar kernel maps, in their original order. -/
def originalAdjunctionScalarKernelPointLambda :
    pointLambda C₀ σ (complexLine C₀ σ I) ≃ₗ[ℂ] pointLambda C₀ σ (S0).X₁ :=
  (determinantEquiv φ ((PB).mapIso (originalAdjunctionScalarKernelIso C E hO).symm)).trans
    (arithmeticOriginalKernelPointLambdaEquiv C₀ σ E O hO)

/-- Only the two existing dual kernel maps, in their original order. -/
def originalAdjunctionDualKernelPointLambda :
    pointLambda C₀ σ (complexLine C₀ σ SO) ≃ₗ[ℂ] pointLambda C₀ σ (S1).X₁ :=
  (determinantEquiv φ ((PB).mapIso (originalAdjunctionDualKernelIso C E hO))).trans
    (arithmeticOriginalKernelPointLambdaEquiv C₀ σ E SI hSI)

/-- Actual scalar insertion on the SAME genuine integral lambda element and
canonical O_E lattice element. No original unit frame scalar is dropped. -/
theorem originalAdjunctionScalarInsertion_point_integral
    (x : originalAdjunctionIdealLambda C E) (b : B) :
    eO ((1 : ℂ) ⊗ₜ[R] originalAdjunctionScalarInsertion C E hO
      (x ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm b)) =
    (-1 : ℂ)^(originalArithmeticInsertionKoszulExponent C E O hO σ) •
      sequenceImageInsertion φ S0 hS0
        (originalAdjunctionScalarKernelPointLambda C E hO σ (eI (1 ⊗ₜ[R] x)) ⊗ₜ[ℂ]
          (σ (b : K) • topDetVector (originalSupportedUnitPointBasis C₀ E σ))) := by
  let a := arithmeticLambdaIsoMap C E.cartier
    (locallyRankOne_twistDown E.ι O E.cartier hO)
    (originalAdjunctionScalarKernelIso C E hO).symm
  have hi := originalArithmeticInsertion_point C E O hO σ hSmooth
    ((1 : ℂ) ⊗ₜ[R] (a x ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm b))
  have he := LinearEquiv.congr_fun
    (originalArithmeticLambdaIsoMap_point C E.cartier
      (locallyRankOne_twistDown E.ι O E.cartier hO)
      (originalAdjunctionScalarKernelIso C E hO).symm σ) ((1 : ℂ) ⊗ₜ[R] x)
  simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul] at he
  rw [LinearEquiv.baseChange_tmul] at hi
  rw [originalArithmeticInsertionPointInput, LinearEquiv.trans_apply] at hi
  change eO (1 ⊗ₜ[R] arithmeticInsertion C E O hO
    (a x ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm b)) =
      (-1 : ℂ)^_ • sequenceImageInsertion φ S0 hS0
        (arithmeticOriginalKernelPointLambdaEquiv C₀ σ E O hO
          (originalArithmeticPointLambdaEquiv C (twistDown E.ι O)
            (locallyRankOne_twistDown E.ι O E.cartier hO) σ (1 ⊗ₜ[R] a x)) ⊗ₜ[ℂ]
          originalArithmeticQuotientPointExterior C E O hO σ
            (1 ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm b)) at hi
  rw [he, originalAdjunctionCanonicalUnitExterior_tmul] at hi
  exact hi

/-- Actual dual insertion, retaining the original canonical SI numerator. -/
theorem originalAdjunctionDualInsertion_point_integral
    (x : originalAdjunctionDualUnitLambda C hO) (v : W) :
    eSI ((1 : ℂ) ⊗ₜ[R] originalAdjunctionDualInsertion C E hO (x ⊗ₜ[R] v)) =
    (-1 : ℂ)^(originalArithmeticInsertionKoszulExponent C E SI hSI σ) •
      sequenceImageInsertion φ S1 hS1
        (originalAdjunctionDualKernelPointLambda C E hO σ (eSO (1 ⊗ₜ[R] x)) ⊗ₜ[ℂ]
          (σ (v : K) • topDetVector (originalSupportedCanonicalPointBasis C₀ E SI hSI σ))) := by
  let a := arithmeticLambdaIsoMap C hSO
    (locallyRankOne_twistDown E.ι SI E.cartier hSI)
    (originalAdjunctionDualKernelIso C E hO)
  have hi := originalArithmeticInsertion_point C E SI hSI σ hSmooth
    ((1 : ℂ) ⊗ₜ[R] (a x ⊗ₜ[R] v))
  have he := LinearEquiv.congr_fun
    (originalArithmeticLambdaIsoMap_point C hSO
      (locallyRankOne_twistDown E.ι SI E.cartier hSI)
      (originalAdjunctionDualKernelIso C E hO) σ) ((1 : ℂ) ⊗ₜ[R] x)
  simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul] at he
  rw [LinearEquiv.baseChange_tmul] at hi
  rw [originalArithmeticInsertionPointInput, LinearEquiv.trans_apply] at hi
  change eSI (1 ⊗ₜ[R] arithmeticInsertion C E SI hSI (a x ⊗ₜ[R] v)) =
      (-1 : ℂ)^_ • sequenceImageInsertion φ S1 hS1
        (arithmeticOriginalKernelPointLambdaEquiv C₀ σ E SI hSI
          (originalArithmeticPointLambdaEquiv C (twistDown E.ι SI)
            (locallyRankOne_twistDown E.ι SI E.cartier hSI) σ (1 ⊗ₜ[R] a x)) ⊗ₜ[ℂ]
          originalArithmeticQuotientPointExterior C E SI hSI σ (1 ⊗ₜ[R] v)) at hi
  rw [he, originalArithmeticQuotientPointExterior_tmul, one_mul] at hi
  exact hi


private theorem adjunction_distrib_unit_tmul
    {X Y : Type*} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (x : X) (y : Y) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange R ℂ X Y).symm
      (((1 : ℂ) ⊗ₜ[R] x) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[R] y)) =
      (1 : ℂ) ⊗ₜ[R] (x ⊗ₜ[R] y) := by
  change ((1 : ℂ) • (1 : ℂ)) ⊗ₜ[R] (x ⊗ₜ[R] y) = _
  rw [one_smul]

/-- The same scalar insertion equality on arbitrary original complex
vectors. The proof extends the genuine integral-generator equation, not a
chosen complex frame normalization. -/
theorem originalAdjunctionPointScalarInsertion_apply
    (z : pointLambda C₀ σ (complexLine C₀ σ I))
    (u : TopExterior (HR φ (S0).X₃ 0)) :
    originalAdjunctionPointScalarInsertion C E hO σ (z ⊗ₜ[ℂ] u) =
      (-1 : ℂ)^(originalArithmeticInsertionKoszulExponent C E O hO σ) •
        sequenceImageInsertion φ S0 hS0
          (originalAdjunctionScalarKernelPointLambda C E hO σ z ⊗ₜ[ℂ] u) := by
  obtain ⟨z, rfl⟩ := (eI).surjective z
  obtain ⟨u, rfl⟩ := (originalAdjunctionCanonicalUnitPointExterior C E hO σ).surjective u
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, smul_zero]
  | add z z' hz hz' =>
      simp only [map_add, TensorProduct.add_tmul, hz, hz', smul_add]
  | tmul c x =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, smul_zero]
    | add u u' hu hu' =>
        simp only [map_add, TensorProduct.tmul_add, hu, hu', smul_add]
    | tmul d b =>
      have hc : c ⊗ₜ[R] x = c • ((1 : ℂ) ⊗ₜ[R] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hd : d ⊗ₜ[R] b = d • ((1 : ℂ) ⊗ₜ[R] b) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, hd]
      simp only [map_smul, TensorProduct.smul_tmul_smul]
      rw [smul_comm ((-1 : ℂ)^_) (c*d)]
      congr 1
      have hi := originalAdjunctionScalarInsertion_point_integral C E hO σ hSmooth x b
      simpa only [originalAdjunctionPointScalarInsertion, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
        adjunction_distrib_unit_tmul,
        LinearEquiv.baseChange_tmul, LinearEquiv.refl_apply, one_smul,
        originalAdjunctionCanonicalUnitPointExterior_tmul] using hi

/-- The actual dual insertion on arbitrary original complex vectors. -/
theorem originalAdjunctionPointDualInsertion_apply
    (z : pointLambda C₀ σ (complexLine C₀ σ SO))
    (v : TopExterior (HR φ (S1).X₃ 0)) :
    originalAdjunctionPointDualInsertion C E hO σ (z ⊗ₜ[ℂ] v) =
      (-1 : ℂ)^(originalArithmeticInsertionKoszulExponent C E SI hSI σ) •
        sequenceImageInsertion φ S1 hS1
          (originalAdjunctionDualKernelPointLambda C E hO σ z ⊗ₜ[ℂ] v) := by
  obtain ⟨z, rfl⟩ := (eSO).surjective z
  obtain ⟨v, rfl⟩ := (originalArithmeticQuotientPointExterior C E SI hSI σ).surjective v
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, smul_zero]
  | add z z' hz hz' =>
      simp only [map_add, TensorProduct.add_tmul, hz, hz', smul_add]
  | tmul c x =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, smul_zero]
    | add v v' hv hv' =>
        simp only [map_add, TensorProduct.tmul_add, hv, hv', smul_add]
    | tmul d b =>
      have hc : c ⊗ₜ[R] x = c • ((1 : ℂ) ⊗ₜ[R] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hd : d ⊗ₜ[R] b = d • ((1 : ℂ) ⊗ₜ[R] b) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, hd]
      simp only [map_smul, TensorProduct.smul_tmul_smul]
      rw [smul_comm ((-1 : ℂ)^_) (c*d)]
      congr 1
      have hi := originalAdjunctionDualInsertion_point_integral C E hO σ hSmooth x b
      simpa only [originalAdjunctionPointDualInsertion, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
        adjunction_distrib_unit_tmul,
        LinearEquiv.baseChange_tmul, one_smul,
        originalArithmeticQuotientPointExterior_tmul, one_mul] using hi

end ArithCoh.Faltings.RiemannRochConstruction
