import FaltingsImageInsertionDensity
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiltration
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The exact image-row scalar after the original cohomology base change.
The only compatibility hypotheses are the two original linear-arrow squares.
The resulting exterior coordinate is proved from the actual injection and
quotient lifts, not assumed as a determinant or metric comparison. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh.FiniteHermitian ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction

section Coordinates
variable {K V W : Type*} [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coordinate determinant is literally mapped by the selected embedding. -/
theorem imageDensity_det_baseChange (b : Module.Basis ι K V) (v : ι → V) :
    (b.baseChange ℂ).det (fun i => (1 : ℂ) ⊗ₜ[K] v i) =
      algebraMap K ℂ (b.det v) := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp only [Module.Basis.toMatrix_apply, Module.Basis.baseChange_repr_tmul,
    RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.smul_def, mul_one]

/-- The same statement in the actual target cohomology carrier. -/
theorem imageDensity_det_baseChange_map (b : Module.Basis ι K V)
    (e : (ℂ ⊗[K] V) ≃ₗ[ℂ] W) (v : ι → V) :
    ((b.baseChange ℂ).map e).det (fun i => e ((1 : ℂ) ⊗ₜ[K] v i)) =
      algebraMap K ℂ (b.det v) := by
  rw [Module.Basis.det_map]
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    imageDensity_det_baseChange b v
end Coordinates

private theorem imageDensity_topDetVector_change
    {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (a b : Module.Basis (Fin n) ℂ V) :
    topDetVector a = b.det a • topDetVector b := by
  unfold topDetVector
  rw [detVector_change b a, LinearEquiv.map_smul]

/-- Reindexing a mapped generic frame only inserts its proved length equality. -/
def imageDensityBaseChangedBasis
    {K V W : Type*} [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
    {n : ℕ} (b : Module.Basis (Fin n) K V) (e : (ℂ ⊗[K] V) ≃ₗ[ℂ] W) :
    Module.Basis (Fin (Module.finrank ℂ W)) ℂ W :=
  ((b.baseChange ℂ).map e).reindex
    (finCongr (basisLength_eq_finrank ((b.baseChange ℂ).map e)))

@[simp] theorem imageDensityBaseChangedBasis_topDetVector
    {K V W : Type*} [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
    {n : ℕ} (b : Module.Basis (Fin n) K V) (e : (ℂ ⊗[K] V) ≃ₗ[ℂ] W) :
    detVector (imageDensityBaseChangedBasis b e) =
      topDetVector ((b.baseChange ℂ).map e) := by
  change topDetVector (((b.baseChange ℂ).map e).reindex
    (finCongr (basisLength_eq_finrank ((b.baseChange ℂ).map e)))) = _
  exact topDetVector_reindex_finCongr ((b.baseChange ℂ).map e) _

section OriginalRow
variable {K A B C A' B' C' : Type*} [Field K] [Algebra K ℂ]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]
  [AddCommGroup A'] [Module ℂ A'] [FiniteDimensional ℂ A']
  [AddCommGroup B'] [Module ℂ B'] [FiniteDimensional ℂ B']
  [AddCommGroup C'] [Module ℂ C'] [FiniteDimensional ℂ C']
  (P : ExactRow K A B C) (s : P.Section) (Q : ExactRow ℂ A' B' C')
  (eA : (ℂ ⊗[K] A) ≃ₗ[ℂ] A')
  (eB : (ℂ ⊗[K] B) ≃ₗ[ℂ] B')
  (eC : (ℂ ⊗[K] C) ≃ₗ[ℂ] C')
  (hi : Q.i.comp eA.toLinearMap = eB.toLinearMap.comp (P.i.baseChange ℂ))
  (hq : Q.q.comp eB.toLinearMap = eC.toLinearMap.comp (P.q.baseChange ℂ))

/-- The quotient lift is base changed through the actual original comparison. -/
def imageDensityRowSection : Q.Section :=
  ⟨eB.toLinearMap.comp ((s.1.baseChange ℂ).comp eC.symm.toLinearMap), by
    apply LinearMap.ext
    intro x
    change Q.q (eB ((s.1.baseChange ℂ) (eC.symm x))) = x
    have h := LinearMap.congr_fun hq ((s.1.baseChange ℂ) (eC.symm x))
    change Q.q (eB ((s.1.baseChange ℂ) (eC.symm x))) =
      eC ((P.q.baseChange ℂ) ((s.1.baseChange ℂ) (eC.symm x))) at h
    rw [h]
    have hs : (P.q.baseChange ℂ).comp (s.1.baseChange ℂ) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, s.2, LinearMap.baseChange_id]
    change eC (((P.q.baseChange ℂ).comp (s.1.baseChange ℂ)) (eC.symm x)) = x
    rw [hs, LinearMap.id_apply, LinearEquiv.apply_symm_apply]⟩

@[simp] theorem imageDensityRowSection_tmul (c : C) :
    (imageDensityRowSection P s Q eB eC hq).1 (eC ((1 : ℂ) ⊗ₜ[K] c)) =
      eB ((1 : ℂ) ⊗ₜ[K] s.1 c) := by
  simp only [imageDensityRowSection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]

include hi hq

/-- The adapted complex basis is the base change of the original generic
injection/lift basis, in precisely the same block order. -/
theorem imageDensityRow_adaptedBasis {n m : ℕ}
    (a : Module.Basis (Fin n) K A) (c : Module.Basis (Fin m) K C) :
    (orderedSumBasis ((a.baseChange ℂ).map eA) ((c.baseChange ℂ).map eC)).map
        (Q.split (imageDensityRowSection P s Q eB eC hq)) =
      (((finProdBasis a c).map (P.split s)).baseChange ℂ).map eB := by
  apply DFunLike.ext
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [rowAdaptedBasis_left]
    simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    have h := LinearMap.congr_fun hi ((1 : ℂ) ⊗ₜ[K] a i)
    change Q.i (eA ((1 : ℂ) ⊗ₜ[K] a i)) = eB ((1 : ℂ) ⊗ₜ[K] P.i (a i)) at h
    rw [h]
    congr 2
    simp [finProdBasis, Module.Basis.reindex_apply, Module.Basis.prod_apply,
      ExactRow.split_apply]
  | right i =>
    rw [rowAdaptedBasis_right]
    simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      imageDensityRowSection_tmul]
    congr 2
    simp [finProdBasis, Module.Basis.reindex_apply, Module.Basis.prod_apply,
      ExactRow.split_apply]

/-- The actual rowExterior coordinate equals the embedded generic splitting
determinant. No IntegralDeterminantData or determinant compatibility is an input. -/
theorem imageDensity_rowExterior_baseChange {n m r : ℕ}
    (a : Module.Basis (Fin n) K A) (b : Module.Basis (Fin r) K B)
    (c : Module.Basis (Fin m) K C) (hr : n + m = r) :
    rowExterior Q
        (topDetVector ((a.baseChange ℂ).map eA) ⊗ₜ[ℂ]
          topDetVector ((c.baseChange ℂ).map eC)) =
      algebraMap K ℂ
        (determinantScalar ((finProdBasis a c).reindex (finCongr hr)) b (P.split s)) •
        topDetVector ((b.baseChange ℂ).map eB) := by
  subst r
  rw [rowExterior_topDetVector Q _ _ (imageDensityRowSection P s Q eB eC hq),
    imageDensityRow_adaptedBasis P s Q eA eB eC hi hq]
  rw [imageDensity_topDetVector_change _ ((b.baseChange ℂ).map eB)]
  congr 1
  have hv :
      ⇑((((finProdBasis a c).map (P.split s)).baseChange ℂ).map eB) =
        (fun i => eB ((1 : ℂ) ⊗ₜ[K] P.split s (finProdBasis a c i))) := by
    funext i
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, Module.Basis.map_apply]
  rw [hv]
  rw [imageDensity_det_baseChange_map]
  simp [determinantScalar]
/-- Scalar form used by the three original image rows. -/
theorem imageDensity_rowScalar_baseChange {n m r : ℕ}
    (a : Module.Basis (Fin n) K A) (b : Module.Basis (Fin r) K B)
    (c : Module.Basis (Fin m) K C) (hr : n + m = r) :
    imageRowDeterminantScalar Q
        (imageDensityBaseChangedBasis a eA) (imageDensityBaseChangedBasis b eB)
        (imageDensityBaseChangedBasis c eC) =
      algebraMap K ℂ
        (determinantScalar ((finProdBasis a c).reindex (finCongr hr)) b (P.split s)) := by
  unfold imageRowDeterminantScalar
  rw [imageDensityBaseChangedBasis_topDetVector,
    imageDensityBaseChangedBasis_topDetVector,
    imageDensity_rowExterior_baseChange P s Q eA eB eC hi hq a b c hr,
    ← imageDensityBaseChangedBasis_topDetVector b eB,
    LinearEquiv.map_smul, detCoordinate_detVector, smul_eq_mul, mul_one]

end OriginalRow

#print axioms imageDensity_rowExterior_baseChange
#print axioms imageDensity_rowScalar_baseChange
end ArithCoh.Faltings.RiemannRochConstruction
