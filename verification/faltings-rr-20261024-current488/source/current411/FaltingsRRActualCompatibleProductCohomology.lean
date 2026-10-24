import FaltingsRRActualCompatibleScalarExtension
import FaltingsRRActualIntegralConeExterior

/-! CHECKED COMPONENT SOURCE. The canonical tensor/product cochain isomorphism.
Its H1 map is the identity on the actual quotient representatives. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps
open ArithCoh.DRR.ComplexComparison
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]
  {A0 A1 B0 B1 C0 C1 : Type}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (E : ExactTwoTerm dA dB dC) (M : FiniteProjectiveModel R dA)
  [Module.Projective R (TwoTermH0 dC)]
local notation "d" => complexDifferential (K := K) M.d
local notation "e" => complexDifferential (K := K) (ExtensionModel.finiteExtension E M)
local notation "D" => complexDifferential (K := K) (ExtensionModel.differential E M)

#eval IO.eprintln "HORIZONTAL_PRODUCT before originalCompatibleProductHom"

/-- From the product cochains used by the explicit determinant calculation
TO the original finite middle model's double scalar extension. -/
def originalCompatibleProductHom : TwoTermHom ((complexDifferential (K := K) M.d).coprod
    (complexDifferential (K := K) (ExtensionModel.finiteExtension E M))) D where
  f0 := originalComplexProduct.symm.toLinearMap
  f1 := LinearMap.id
  comm := by simpa only [LinearMap.id_comp] using originalCompatibleDifferential_product E M

#eval IO.eprintln "HORIZONTAL_PRODUCT before originalCompatibleProductInv"

def originalCompatibleProductInv : TwoTermHom D ((complexDifferential (K := K) M.d).coprod
    (complexDifferential (K := K) (ExtensionModel.finiteExtension E M))) where
  f0 := originalComplexProduct.toLinearMap
  f1 := LinearMap.id
  comm := by
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun (originalCompatibleDifferential_product E M)
      (originalComplexProduct x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.id_apply] using hx.symm

#eval IO.eprintln "HORIZONTAL_PRODUCT before originalCompatibleProductCochainEquiv"

def originalCompatibleProductCochainEquiv : TwoTermHomotopyEquiv ((complexDifferential (K := K) M.d).coprod
    (complexDifferential (K := K) (ExtensionModel.finiteExtension E M))) D where
  hom := originalCompatibleProductHom E M
  inv := originalCompatibleProductInv E M
  homInvId := by
    have hh : (originalCompatibleProductInv E M).comp (originalCompatibleProductHom E M) =
        TwoTermHom.id ((complexDifferential (K := K) M.d).coprod
    (complexDifferential (K := K) (ExtensionModel.finiteExtension E M))) := by
      apply TwoTermHom.ext'
      · apply LinearMap.ext
        intro x
        exact originalComplexProduct.apply_symm_apply x
      · rfl
    rw [hh]
    exact TwoTermHomotopy.refl _
  invHomId := by
    have hh : (originalCompatibleProductHom E M).comp (originalCompatibleProductInv E M) =
        TwoTermHom.id D := by
      apply TwoTermHom.ext'
      · apply LinearMap.ext
        intro x
        exact originalComplexProduct.symm_apply_apply x
      · rfl
    rw [hh]
    exact TwoTermHomotopy.refl _

#eval IO.eprintln "HORIZONTAL_PRODUCT before originalCompatibleProductH0"

def originalCompatibleProductH0 : TwoTermH0 ((complexDifferential (K := K) M.d).coprod
    (complexDifferential (K := K) (ExtensionModel.finiteExtension E M))) ≃ₗ[ℂ] TwoTermH0 D :=
  LinearEquiv.ofBijective (originalCompatibleProductHom E M).H0map
    (originalCompatibleProductCochainEquiv E M).isQuasiIso.1

#eval IO.eprintln "HORIZONTAL_PRODUCT before originalCompatibleProductH1"

def originalCompatibleProductH1 : TwoTermH1 ((complexDifferential (K := K) M.d).coprod
    (complexDifferential (K := K) (ExtensionModel.finiteExtension E M))) ≃ₗ[ℂ] TwoTermH1 D :=
  LinearEquiv.ofBijective (originalCompatibleProductHom E M).H1map
    (originalCompatibleProductCochainEquiv E M).isQuasiIso.2

#eval IO.eprintln "HORIZONTAL_PRODUCT before originalCompatibleProductH0_val"

@[simp] theorem originalCompatibleProductH0_val (x : TwoTermH0 ((complexDifferential (K := K) M.d).coprod
    (complexDifferential (K := K) (ExtensionModel.finiteExtension E M)))) :
    (originalCompatibleProductH0 E M x).val = originalComplexProduct.symm x.val := rfl

#eval IO.eprintln "HORIZONTAL_PRODUCT before originalCompatibleProductH1_mk"

@[simp] theorem originalCompatibleProductH1_mk
    (x : complexTerm (R := R) (K := K) M.P1) :
    originalCompatibleProductH1 E M (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

#eval IO.eprintln "HORIZONTAL_PRODUCT before originalCompatibleProduct_inl"

/-- The original finite injection becomes the literal inl, not a conjugate
selected after constructing cohomology. -/
theorem originalCompatibleProduct_inl (x : complexTerm (R := R) (K := K) M.P0) :
    originalComplexProduct.symm (x,0) =
      (originalComplexConeHom (K := K) (ExtensionModel.finiteInjection E M)).f0 x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,Prod.mk_zero_zero]
  | add x y hx hy =>
    have hadd := (originalComplexProduct (R := R) (K := K)
      (P := M.P0) (Q := TwoTermH0 dC)).symm.map_add (x, 0) (y, 0)
    simp only [Prod.mk_add_mk, add_zero] at hadd
    rw [hadd, map_add, hx, hy]
  | tmul z x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero,Prod.mk_zero_zero]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add]
      have hadd := (originalComplexProduct (R := R) (K := K)
        (P := M.P0) (Q := TwoTermH0 dC)).symm.map_add
          (z ⊗ₜ[K] x, 0) (z ⊗ₜ[K] y, 0)
      simp only [Prod.mk_add_mk, add_zero] at hadd
      rw [hadd, map_add, hx, hy]
    | tmul a x =>
      apply (originalComplexProduct (R := R) (K := K)
        (P := M.P0) (Q := TwoTermH0 dC)).injective
      simp only [LinearEquiv.apply_symm_apply, originalComplexConeHom,
        originalConeScalarExtensionHom, ExtensionModel.finiteInjection,
        ExtensionModel.finiteSequence, ExtensionModel.finiteRow0,
        LinearMap.baseChange_tmul, LinearMap.inl_apply,
        originalComplexProduct_tmul, TensorProduct.tmul_zero]

#eval IO.eprintln "HORIZONTAL_PRODUCT before originalCompatibleProduct_snd"

include E in
/-- Projection to the retained quotient cycles is the actual second factor. -/
theorem originalCompatibleProduct_snd (x : complexTerm (R := R) (K := K)
    (M.P0 × TwoTermH0 dC)) :
    (originalComplexProduct x).2 =
      complexDifferential (K := K) (ExtensionModel.finiteRow0 (dC := dC) M).q x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,Prod.snd_zero]
  | add x y hx hy => simp only [map_add,Prod.snd_add,hx,hy]
  | tmul z x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero,Prod.snd_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,Prod.snd_add,hx,hy]
    | tmul a x =>
      rcases x with ⟨x, y⟩
      simp only [originalComplexProduct_tmul, complexDifferential,
        LinearMap.baseChange_tmul, ExtensionModel.finiteRow0, LinearMap.snd_apply]

#eval IO.eprintln "HORIZONTAL_PRODUCT all declarations complete"

#print axioms originalCompatibleProductCochainEquiv
#print axioms originalCompatibleProductH0
#print axioms originalCompatibleProductH1
#print axioms originalCompatibleProduct_inl
#print axioms originalCompatibleProduct_snd

end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
