import FaltingsRRActualConeScalarExtension
import FaltingsRRActualConeFrameCohomology

/-! PRIVATE SOURCE ASSEMBLY. The accepted finiteConeScalar is
the determinant of the literal twice-extended original ordered cone. This
is the attachment to existing integral_transport_to_exterior, not a new
determinant convention. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.ComplexComparison
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Projective R P0] [Module.Projective R P1]
  [Module.Projective R Q0] [Module.Projective R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)
  (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)

def originalComplexConeHom : TwoTermHom (complexDifferential (K := K) dP)
    (complexDifferential (K := K) dQ) :=
  originalConeScalarExtensionHom (F := ℂ) (originalConeScalarExtensionHom (F := K) f)

include hf in
theorem originalComplexConeHom_isQuasiIso : IsQuasiIso (originalComplexConeHom (K := K) f) :=
  originalConeScalarExtension_isQuasiIso (F := ℂ) _
    (originalConeScalarExtension_isQuasiIso (F := K) f hf)

def originalComplexConeSection (coneSection : IntegralConeSection f) :
    IntegralConeSection (originalComplexConeHom (K := K) f) :=
  originalConeScalarExtensionSection (F := ℂ) _
    (originalConeScalarExtensionSection (F := K) f coneSection)

theorem originalComplexOrderedCone (coneSection : IntegralConeSection f) :
    orderedIntegralConeSplit (originalComplexConeHom (K := K) f)
      (originalComplexConeHom_isQuasiIso f hf) (originalComplexConeSection f coneSection) =
    genericProdEquiv (K := ℂ)
      (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf coneSection)) := by
  rw [originalConeScalarExtensionSplit f hf coneSection]
  exact (originalConeScalarExtensionSplit _
    (originalConeScalarExtension_isQuasiIso (F := K) f hf)
    (originalConeScalarExtensionSection f coneSection)).symm

private theorem originalComplexProductBasis_apply
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {n m : ℕ} (a : Module.Basis (Fin n) K A) (b : Module.Basis (Fin m) K B)
    (i : Fin (n+m)) :
    finProdBasis (a.baseChange ℂ) (b.baseChange ℂ) i =
      (1 ⊗ₜ[K] (finProdBasis a b i).1, 1 ⊗ₜ[K] (finProdBasis a b i).2) := by
  cases h : finSumFinEquiv.symm i <;>
    simp only [finProdBasis, Module.Basis.reindex_apply, Module.Basis.prod_apply,
      h, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Module.Basis.baseChange_apply,
      TensorProduct.tmul_zero, LinearMap.inl_apply, LinearMap.inr_apply]

private theorem originalComplexProductBasis_repr
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {n m : ℕ} (a : Module.Basis (Fin n) K A) (b : Module.Basis (Fin m) K B)
    (x : A) (y : B) (i : Fin (n+m)) :
    (finProdBasis (a.baseChange ℂ) (b.baseChange ℂ)).repr
      (1 ⊗ₜ[K] x,1 ⊗ₜ[K] y) i =
      algebraMap K ℂ ((finProdBasis a b).repr (x,y) i) := by
  cases h : finSumFinEquiv.symm i <;>
    simp only [finProdBasis, Module.Basis.repr_reindex_apply, h,
      Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr,
      Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

/-- The literal matrix of the original double scalar extension is the
already accepted entrywise embedded integral cone matrix. -/
theorem originalComplexConeMatrix (coneSection : IntegralConeSection f) :
    (finProdBasis (complexTermBasis q0) (complexTermBasis p1)).toMatrix
      (fun i => orderedIntegralConeSplit (originalComplexConeHom (K := K) f)
        (originalComplexConeHom_isQuasiIso f hf) (originalComplexConeSection f coneSection)
        (((finProdBasis (complexTermBasis p0) (complexTermBasis q1)).reindex
          (finCongr (coneRankEquality p0 p1 q0 q1 f hf coneSection))) i)) =
      extensionConeMatrix (F := ℂ) p0 p1 q0 q1 f hf coneSection := by
  rw [originalComplexOrderedCone]
  ext i j
  simp only [Module.Basis.toMatrix_apply, Module.Basis.reindex_apply,
    extensionConeMatrix, Matrix.map_apply, complexTermBasis]
  rw [originalComplexProductBasis_apply, genericProdEquiv_tmul,
    originalComplexProductBasis_repr]

theorem originalComplexConeScalar (coneSection : IntegralConeSection f) :
    originalConeFrameScalar (originalComplexConeHom (K := K) f)
      (originalComplexConeHom_isQuasiIso f hf) (originalComplexConeSection f coneSection)
      (coneRankEquality p0 p1 q0 q1 f hf coneSection)
      (complexTermBasis p0) (complexTermBasis p1)
      (complexTermBasis q0) (complexTermBasis q1) =
    finiteConeScalar (F := ℂ) p0 p1 q0 q1 f hf coneSection := by
  unfold originalConeFrameScalar finiteConeScalar determinantScalar
  rw [Module.Basis.det_apply]
  change (-1 : ℂ) ^ (p1.rank*(q1.rank+1)) *
    ((finProdBasis (complexTermBasis q0) (complexTermBasis p1)).toMatrix _).det = _
  have hBasis : orderedSumBasis (complexTermBasis p0) (complexTermBasis q1) =
      finProdBasis (complexTermBasis p0) (complexTermBasis q1) := rfl
  rw [hBasis, originalComplexConeMatrix p0 p1 q0 q1 f hf coneSection]

/-- Exact identification of the accepted exterior map with the literal
original complex cone, BEFORE cohomology contraction and before norms. -/
theorem originalIntegralExteriorConeTransport (coneSection : IntegralConeSection f) :
    exteriorConeTransport p0 p1 q0 q1 f hf coneSection =
    originalConeFrameTransport (originalComplexConeHom (K := K) f)
      (originalComplexConeHom_isQuasiIso f hf) (originalComplexConeSection f coneSection)
      (coneRankEquality p0 p1 q0 q1 f hf coneSection)
      (complexTermBasis p0) (complexTermBasis p1)
      (complexTermBasis q0) (complexTermBasis q1) := by
  unfold exteriorConeTransport originalConeFrameTransport
  congr 1
  apply Units.ext
  exact (originalComplexConeScalar p0 p1 q0 q1 f hf coneSection).symm

/-- The original integral transport, with its actual scalar extension and
its actual finite exterior coordinate, is the normalized original cone. -/
theorem originalIntegralTransport_exterior_square (coneSection : IntegralConeSection f) :
    ((integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf coneSection).baseChange R ℂ _ _).trans
      (integralExteriorCoordinate q0 q1) =
    (integralExteriorCoordinate p0 p1).trans
      (originalConeFrameTransport (originalComplexConeHom (K := K) f)
        (originalComplexConeHom_isQuasiIso f hf) (originalComplexConeSection f coneSection)
        (coneRankEquality p0 p1 q0 q1 f hf coneSection)
        (complexTermBasis p0) (complexTermBasis p1)
        (complexTermBasis q0) (complexTermBasis q1)) := by
  rw [integral_transport_to_exterior, originalIntegralExteriorConeTransport]

end ArithCoh.Faltings.RiemannRochConstruction
