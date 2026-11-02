import FaltingsChiInsertion.FaltingsRRActualCompatibleProductL2
import FaltingsChiInsertion.FaltingsRRActualCompatibleScalarFrames
import FaltingsChiInsertion.CompatibleExteriorTransport
import RequestProject.DRR.InsertionMaps.ExtensionKernelCoordinates

/-! CHECKED COMPONENT SOURCE. Actual compatibleInsertion, not a chosen
complex map, is attached to the cochain insertion already calculated.
The middle and quotient determinant frames are independently retained. -/
noncomputable section
set_option autoImplicit false
universe u v
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.ComplexComparison ArithCoh.DRR.InsertionMaps
open ArithCoh.DRR ArithCoh.DRR.AcyclicModel
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
open ExtensionModel
variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]

section TermCoordinate
variable {P0 P1 : Type*} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1]
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)

/- Only degree casts surround the fixed integral exterior coordinate. -/
def originalCompatibleLeftExterior :
    (ℂ ⊗[R] LambdaLine p0.lattice p1.lattice) ≃ₗ[ℂ]
      CohomologyLine (complexTerm (R := R) (K := K) P0)
        (complexTerm (R := R) (K := K) P1) :=
  (integralExteriorCoordinate p0 p1).trans
    (lineDegree (complexTermBasis p0) (complexTermBasis p1))

@[simp] theorem originalCompatibleLeftExterior_tmul
    (z : ℂ) (x : LambdaLine p0.lattice p1.lattice) :
    originalCompatibleLeftExterior p0 p1 (z ⊗ₜ[R] x) =
      (z * algebraMap K ℂ (lambdaLatticeEquiv p0.lattice p1.lattice x : K)) •
        topLineVector (complexTermBasis p0) (complexTermBasis p1) := by
  apply (topLineCoordinate (complexTermBasis p0) (complexTermBasis p1)).injective
  rw [LinearEquiv.map_smul
    (topLineCoordinate (complexTermBasis p0) (complexTermBasis p1))
    (z * algebraMap K ℂ (lambdaLatticeEquiv p0.lattice p1.lattice x : K))
    (topLineVector (complexTermBasis p0) (complexTermBasis p1))]
  simp only [originalCompatibleLeftExterior, integralExteriorCoordinate,
    topLineCoordinate, topLineVector, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
    extensionCoordinateIso_apply, extensionCoordinate_tmul,
    detLineCoordinate_detLineVector, smul_eq_mul, mul_one]

end TermCoordinate

variable
  {A0 A1 B0 B1 C0 C1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (E : ExactTwoTerm dA dB dC) (M : FiniteProjectiveModel R dA)
  [Module.Projective R (TwoTermH0 dC)]
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (b0 : IntegralDeterminantData R K (M.P0 × TwoTermH0 dC))
  (c0 : IntegralDeterminantData R K (TwoTermH0 dC))

def originalCompatibleMiddleExterior :
    (ℂ ⊗[R] LambdaLine b0.lattice p1.lattice) ≃ₗ[ℂ]
      CohomologyLine
        (complexTerm (R := R) (K := K) M.P0 × complexTerm (R := R) (K := K) (TwoTermH0 dC))
        (complexTerm (R := R) (K := K) M.P1) :=
  (originalCompatibleLeftExterior b0 p1).trans
    (cohomologyExteriorTransport originalComplexProduct (LinearEquiv.refl ℂ _))

def originalCompatibleInputExterior :
    (ℂ ⊗[R] (LambdaLine p0.lattice p1.lattice ⊗[R] (c0.lattice : Submodule R K))) ≃ₗ[ℂ]
      (CohomologyLine (complexTerm (R := R) (K := K) M.P0)
        (complexTerm (R := R) (K := K) M.P1) ⊗[ℂ]
          TopExterior (complexTerm (R := R) (K := K) (TwoTermH0 dC))) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R ℂ _ _).trans
    (TensorProduct.congr (originalCompatibleLeftExterior p0 p1)
      (originalCompatibleQuotientExterior c0))

/- This is the existing compatibleInsertion_coordinate (equivalently the
specialization of extensionInsertion_square) with its two ACTUAL term rows.
Only section independence and the existing empty-row determinant one are used. -/
omit [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ] in
theorem originalCompatibleInsertion_coordinate
    (x : LambdaLine p0.lattice p1.lattice) (y : (c0.lattice : Submodule R K)) :
    (lambdaLatticeEquiv b0.lattice p1.lattice
      (compatibleInsertion E M p0 p1 b0 c0 (x ⊗ₜ[R] y)) : K) =
      (rowScalar p0 b0 c0 (finiteRow0 (dC := dC) M) (KernelComparison.productSection M) *
        (-1 : K)^(p1.rank*c0.rank)) *
        ((lambdaLatticeEquiv p0.lattice p1.lattice x : K) * (y : K)) := by
  rw [compatibleInsertion_coordinate]
  unfold insertionScalar
  dsimp only [finiteSequence]
  rw [rowScalar_section_independent p0 b0 c0 _ (KernelComparison.productSection M),
    rowScalar_section_independent p1 p1 _ _ (KernelComparison.emptySection M),
    KernelComparison.emptyRowScalar_one, inv_one, mul_one]

omit [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K] [Module.Projective R (TwoTermH0 dC)] in
theorem originalCompatibleProduct_frame :
    topLineVector (orderedSumBasis (complexTermBasis p0) (complexTermBasis c0))
        (complexTermBasis p1) =
      algebraMap K ℂ (rowScalar p0 b0 c0 (finiteRow0 (dC := dC) M)
        (KernelComparison.productSection M)) •
      topLineVector ((complexTermBasis b0).map originalComplexProduct) (complexTermBasis p1) := by
  rw [topLineVector_change ((complexTermBasis b0).map originalComplexProduct)
    (complexTermBasis p1) (orderedSumBasis (complexTermBasis p0) (complexTermBasis c0))
    (complexTermBasis p1)
    (rowRankEquality p0 b0 c0 _ (KernelComparison.productSection M)) rfl]
  simp only [finCongr_refl, Module.Basis.reindex_refl, Module.Basis.det_self, mul_one]
  congr 1
  rw [originalComplexProduct_frame]
  unfold rowScalar
  rw [KernelComparison.genericProductSplit]

/- Actual compatible integral insertion on its pure generator; staged
independently of tensor induction so no large proof is unfolded. -/
private theorem originalCompatibleInsertion_exterior_left
    (z : ℂ) (a : LambdaLine p0.lattice p1.lattice) (q : (c0.lattice : Submodule R K)) :
    originalCompatibleMiddleExterior M p1 b0
      ((compatibleInsertion E M p0 p1 b0 c0).baseChange R ℂ _ _ (z ⊗ₜ[R] (a ⊗ₜ[R] q))) =
    (z * algebraMap K ℂ
      ((rowScalar p0 b0 c0 (finiteRow0 (dC := dC) M) (KernelComparison.productSection M) *
        (-1 : K)^(p1.rank*c0.rank)) *
          ((lambdaLatticeEquiv p0.lattice p1.lattice a : K) * (q : K)))) •
      topLineVector ((complexTermBasis b0).map originalComplexProduct) (complexTermBasis p1) := by
  rw [LinearEquiv.baseChange_tmul]
  simp only [originalCompatibleMiddleExterior, LinearEquiv.trans_apply,
    originalCompatibleLeftExterior_tmul, LinearEquiv.map_smul, topLineVector_transport]
  have hp1 : (complexTermBasis p1).map (LinearEquiv.refl ℂ _) =
      complexTermBasis p1 := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    rfl
  simp only [hp1]
  have hc := originalCompatibleInsertion_coordinate E M p0 p1 b0 c0 a q
  have hcoord := congrArg (fun t : K =>
    (z * algebraMap K ℂ t) •
      topLineVector ((complexTermBasis b0).map originalComplexProduct)
        (complexTermBasis p1)) hc
  exact hcoord

/- The same actual cochain generator in the SAME retained target frame. -/
omit [Module.Projective R ↥(TwoTermH0 dC)] in
private theorem originalCompatibleInsertion_exterior_right
    [FiniteDimensional ℂ (complexTerm (R := R) (K := K) M.P0)]
    [FiniteDimensional ℂ (complexTerm (R := R) (K := K) M.P1)]
    [FiniteDimensional ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC))]
    (z : ℂ) (a : LambdaLine p0.lattice p1.lattice) (q : (c0.lattice : Submodule R K)) :
    cochainInsertion (originalCompatibleInputExterior M p0 p1 c0 (z ⊗ₜ[R] (a ⊗ₜ[R] q))) =
    (z * algebraMap K ℂ
      ((rowScalar p0 b0 c0 (finiteRow0 (dC := dC) M) (KernelComparison.productSection M) *
        (-1 : K)^(p1.rank*c0.rank)) *
          ((lambdaLatticeEquiv p0.lattice p1.lattice a : K) * (q : K)))) •
      topLineVector ((complexTermBasis b0).map originalComplexProduct) (complexTermBasis p1) := by
  change cochainInsertion
    (originalCompatibleLeftExterior p0 p1 (z ⊗ₜ[R] a) ⊗ₜ[ℂ]
      originalCompatibleQuotientExterior c0 (1 ⊗ₜ[R] q)) = _
  have hl := originalCompatibleLeftExterior_tmul p0 p1 z a
  have hq := originalCompatibleQuotientExterior_tmul c0 (1 : ℂ) q
  have ht := (congrArg₂ (fun u v => u ⊗ₜ[ℂ] v) hl hq).trans
    (TensorProduct.smul_tmul_smul _ _ _ _)
  have hgen := cochainInsertion_generator (complexTermBasis p0)
    (complexTermBasis p1) (complexTermBasis c0)
  have hframe := originalCompatibleProduct_frame M p0 p1 b0 c0
  have hg := hgen.trans (congrArg (fun t => (-1 : ℂ)^(p1.rank*c0.rank) • t) hframe)
  have hr := (congrArg (cochainInsertion (V := complexTerm (R := R) (K := K) M.P0)
    (W := complexTerm (R := R) (K := K) M.P1)
    (Q := complexTerm (R := R) (K := K) (TwoTermH0 dC))) ht).trans
    ((cochainInsertion.map_smul _ _).trans
      (congrArg (fun t =>
        ((z * algebraMap K ℂ (lambdaLatticeEquiv p0.lattice p1.lattice a : K)) *
          (1 * algebraMap K ℂ (q : K))) • t) hg))
  let alpha : ℂ := (z * algebraMap K ℂ (lambdaLatticeEquiv p0.lattice p1.lattice a : K)) *
    (1 * algebraMap K ℂ (q : K))
  let sign : ℂ := (-1 : ℂ)^(p1.rank*c0.rank)
  let fscalar : ℂ := algebraMap K ℂ
    (rowScalar p0 b0 c0 (finiteRow0 (dC := dC) M) (KernelComparison.productSection M))
  let beta := topLineVector ((complexTermBasis b0).map originalComplexProduct)
    (complexTermBasis p1)
  have hrflat := hr.trans
    ((smul_smul alpha sign (fscalar • beta)).trans
      (smul_smul (alpha*sign) fscalar beta))
  have hs :
      z * algebraMap K ℂ
        ((rowScalar p0 b0 c0 (finiteRow0 (dC := dC) M) (KernelComparison.productSection M) *
          (-1 : K)^(p1.rank*c0.rank)) *
            ((lambdaLatticeEquiv p0.lattice p1.lattice a : K) * (q : K))) =
      (((z * algebraMap K ℂ (lambdaLatticeEquiv p0.lattice p1.lattice a : K)) *
        (1 * algebraMap K ℂ (q : K))) * (-1 : ℂ)^(p1.rank*c0.rank)) *
          algebraMap K ℂ (rowScalar p0 b0 c0 (finiteRow0 (dC := dC) M)
            (KernelComparison.productSection M)) := by
    simp only [map_mul,map_pow,map_neg,map_one,one_mul]
    ring
  exact hrflat.trans (congrArg (fun c : ℂ => c •
    topLineVector ((complexTermBasis b0).map originalComplexProduct)
      (complexTermBasis p1)) hs.symm)



/- The literal scalar extension of the original compatible insertion is
its actual graded cochain map in the actual canonical tensor/product terms. -/
theorem originalCompatibleInsertion_exterior
    [FiniteDimensional ℂ (complexTerm (R := R) (K := K) M.P0)]
    [FiniteDimensional ℂ (complexTerm (R := R) (K := K) M.P1)]
    [FiniteDimensional ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC))]
    (x : ℂ ⊗[R] (LambdaLine p0.lattice p1.lattice ⊗[R] (c0.lattice : Submodule R K))) :
    originalCompatibleMiddleExterior M p1 b0
      ((compatibleInsertion E M p0 p1 b0 c0).baseChange R ℂ _ _ x) =
      cochainInsertion (originalCompatibleInputExterior M p0 p1 c0 x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.map_zero]
  | add x y hx hy => simp only [LinearEquiv.map_add,hx,hy]
  | tmul z w =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,LinearEquiv.map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,LinearEquiv.map_add,hx,hy]
    | tmul a q =>
      exact (originalCompatibleInsertion_exterior_left E M p0 p1 b0 c0 z a q).trans
        (originalCompatibleInsertion_exterior_right M p0 p1 b0 c0 z a q).symm

/- The SAME retained finite extension block under the canonical product map. -/
omit [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K] in
theorem originalCompatibleDifferential_product :
    (complexDifferential (K := K) (differential E M)).comp originalComplexProduct.symm.toLinearMap =
      (complexDifferential (K := K) M.d).coprod
        (complexDifferential (K := K) (finiteExtension E M)) := by
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro z x
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,LinearMap.map_zero]
    | add x y hx hy => simpa only [TensorProduct.tmul_add,LinearMap.map_add] using congrArg₂ (·+·) hx hy
    | tmul a x =>
      have hp : (originalComplexProduct (R := R) (K := K)
          (P := M.P0) (Q := TwoTermH0 dC)).symm
            (z ⊗ₜ[K] (a ⊗ₜ[R] x), 0) =
          z ⊗ₜ[K] (a ⊗ₜ[R] (x, 0)) := by
        apply (originalComplexProduct (R := R) (K := K)
          (P := M.P0) (Q := TwoTermH0 dC)).injective
        simp only [LinearEquiv.apply_symm_apply, originalComplexProduct_tmul,
          TensorProduct.tmul_zero]
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_coe,
        hp, LinearMap.coprod_apply, complexDifferential, LinearMap.baseChange_tmul,
        differential_apply, LinearMap.map_zero, add_zero]
  · apply TensorProduct.AlgebraTensorModule.ext
    intro z x
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,LinearMap.map_zero]
    | add x y hx hy => simpa only [TensorProduct.tmul_add,LinearMap.map_add] using congrArg₂ (·+·) hx hy
    | tmul a x =>
      have hp : (originalComplexProduct (R := R) (K := K)
          (P := M.P0) (Q := TwoTermH0 dC)).symm
            (0, z ⊗ₜ[K] (a ⊗ₜ[R] x)) =
          z ⊗ₜ[K] (a ⊗ₜ[R] (0, x)) := by
        apply (originalComplexProduct (R := R) (K := K)
          (P := M.P0) (Q := TwoTermH0 dC)).injective
        simp only [LinearEquiv.apply_symm_apply, originalComplexProduct_tmul,
          TensorProduct.tmul_zero]
      simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearEquiv.coe_coe,
        hp, LinearMap.coprod_apply, complexDifferential, LinearMap.baseChange_tmul,
        differential_apply, LinearMap.map_zero, zero_add]

open scoped ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleProductL2

section OriginalCohomology

-- These are the caller's existing auxiliary cores on the fixed tensor modules.
-- Deriving the norm and inner product from them retains that exact algebra.
variable
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P0)]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P1)]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC))]

local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) M.P0) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := complexTerm (R := R) (K := K) M.P0)
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) M.P1) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := complexTerm (R := R) (K := K) M.P1)
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) (TwoTermH0 dC)) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := complexTerm (R := R) (K := K) (TwoTermH0 dC))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) M.P0) :=
  InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P0))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) M.P1) :=
  InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P1))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC)) :=
  InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ
      (complexTerm (R := R) (K := K) (TwoTermH0 dC)))

/- Full compatible-extension cohomology receiver on the original tensor
modules with the caller's existing auxiliary cores. Both full H1 quotients
and the explicit Koszul sign remain; no geometric square is a premise. -/
theorem originalCompatibleInsertion_cohomology
    [FiniteDimensional ℂ (complexTerm (R := R) (K := K) M.P0)]
    [FiniteDimensional ℂ (complexTerm (R := R) (K := K) M.P1)]
    [FiniteDimensional ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC))]
    (x : ℂ ⊗[R] (LambdaLine p0.lattice p1.lattice ⊗[R] (c0.lattice : Submodule R K))) :
    let d : complexTerm (R := R) (K := K) M.P0 →ₗ[ℂ]
        complexTerm (R := R) (K := K) M.P1 := complexDifferential (K := K) M.d
    let e : complexTerm (R := R) (K := K) (TwoTermH0 dC) →ₗ[ℂ]
        complexTerm (R := R) (K := K) M.P1 :=
      complexDifferential (K := K) (finiteExtension E M)
    (cohomologyContraction
      (V := complexTerm (R := R) (K := K) M.P0 ×
        complexTerm (R := R) (K := K) (TwoTermH0 dC))
      (W := complexTerm (R := R) (K := K) M.P1)
      (middleDifferential
        (V := complexTerm (R := R) (K := K) M.P0)
        (W := complexTerm (R := R) (K := K) M.P1)
        (Q := complexTerm (R := R) (K := K) (TwoTermH0 dC)) d e)).toFun
      (originalCompatibleMiddleExterior M p1 b0
        ((compatibleInsertion E M p0 p1 b0 c0).baseChange R ℂ _ _ x)) =
      (-1 : ℂ)^(Module.finrank ℂ (U d e) * Module.finrank ℂ (leftH1 d) +
        Module.finrank ℂ (J d e)) •
      (insertion
        (V := complexTerm (R := R) (K := K) M.P0)
        (W := complexTerm (R := R) (K := K) M.P1)
        (Q := complexTerm (R := R) (K := K) (TwoTermH0 dC)) d e).toFun
          ((TensorProduct.congr
            (cohomologyContraction
              (V := complexTerm (R := R) (K := K) M.P0)
              (W := complexTerm (R := R) (K := K) M.P1) d)
            (LinearEquiv.refl ℂ
              (TopExterior (complexTerm (R := R) (K := K) (TwoTermH0 dC))))).toFun
              (originalCompatibleInputExterior M p0 p1 c0 x)) := by
  dsimp only
  have hExterior := originalCompatibleInsertion_exterior
    (R := R) (K := K) (dA := dA) (dB := dB) (dC := dC)
    E M p0 p1 b0 c0 x
  have hCohomology := originalCompatibleExtension_cohomology
    (V := complexTerm (R := R) (K := K) M.P0)
    (W := complexTerm (R := R) (K := K) M.P1)
    (Q := complexTerm (R := R) (K := K) (TwoTermH0 dC))
    (complexDifferential (K := K) M.d)
    (complexDifferential (K := K) (finiteExtension E M))
    (originalCompatibleInputExterior M p0 p1 c0 x)
  exact (congrArg
    (cohomologyContraction
      (V := complexTerm (R := R) (K := K) M.P0 ×
        complexTerm (R := R) (K := K) (TwoTermH0 dC))
      (W := complexTerm (R := R) (K := K) M.P1)
      (middleDifferential
        (V := complexTerm (R := R) (K := K) M.P0)
        (W := complexTerm (R := R) (K := K) M.P1)
        (Q := complexTerm (R := R) (K := K) (TwoTermH0 dC))
        (complexDifferential (K := K) M.d)
        (complexDifferential (K := K) (finiteExtension E M)))).toFun
    hExterior).trans hCohomology

end OriginalCohomology

end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
