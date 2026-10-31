module

public import RequestProject.DRR.SteinitzDualCore
public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Exact original finite-projective integral dual and its evaluation-normalized determinant lattice. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.SerreLambda
open DRR

section ActualDual

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  (M : Type*) [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- Extend an actual integral form to the generic fibre. -/
def integralDualChart : Module.Dual R M →ₗ[R] Module.Dual K (K ⊗[R] M) :=
  dualChart (TensorProduct.mk R K M 1) (TensorProduct.isBaseChange R M K)

omit [Module.Finite R M] [Module.Projective R M] in
@[simp] theorem integralDualChart_apply (f : Module.Dual R M) (x : M) :
    integralDualChart (K := K) M f (1 ⊗ₜ[R] x) = algebraMap R K (f x) :=
  dualChart_apply _ _ f x

/-- The generic fibre of the actual finite projective dual is the generic
vector-space dual. Its construction uses the integral dual family, including
for a nonfree projective module. -/
def integralDualBaseChange :
    (K ⊗[R] Module.Dual R M) ≃ₗ[K] Module.Dual K (K ⊗[R] M) :=
  (isBaseChange_of_chart (integralDualChart (K := K) M)
    (dualChart_injective _ _) (dualChart_span_eq_top _ _)).equiv

@[simp] theorem integralDualBaseChange_tmul (a : K) (f : Module.Dual R M) :
    integralDualBaseChange (R := R) (K := K) M (a ⊗ₜ[R] f) =
      a • integralDualChart (K := K) M f := by
  exact IsBaseChange.equiv_tmul _ a f

/-- This is an equality of the actual integral lattices in the generic dual. -/
theorem canLattice_map_integralDualBaseChange :
    (canLattice R K (Module.Dual R M)).map
      ((integralDualBaseChange (R := R) (K := K) M).toLinearMap.restrictScalars R) =
        LinearMap.range (integralDualChart (K := K) M) := by
  ext x
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨f, by simp⟩
  · rintro ⟨f, rfl⟩
    exact ⟨_, ⟨f, rfl⟩, by simp⟩

/-- The inverse chart carries extended integral forms back to the canonical
lattice of the actual integral dual. -/
theorem integralDualChart_map_symm :
    (LinearMap.range (integralDualChart (K := K) M)).map
      ((integralDualBaseChange (R := R) (K := K) M).symm.toLinearMap.restrictScalars R) =
        canLattice R K (Module.Dual R M) := by
  rw [← canLattice_map_integralDualBaseChange (R := R) (K := K) M, ← Submodule.map_comp]
  have h :
      ((integralDualBaseChange (R := R) (K := K) M).symm.toLinearMap.restrictScalars R).comp
        ((integralDualBaseChange (R := R) (K := K) M).toLinearMap.restrictScalars R) =
          LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact (integralDualBaseChange (R := R) (K := K) M).symm_apply_apply x
  rw [h, Submodule.map_id]

variable {M}

/-- The basis of the actual dual's generic fibre obtained from the dual basis
by the evaluation-normalized generic-fibre comparison. -/
def integralDualBasis {n : ℕ} (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    Module.Basis (Fin n) K (K ⊗[R] Module.Dual R M) :=
  b.dualBasis.map (integralDualBaseChange (R := R) (K := K) M).symm

/-- Evaluation against the original basis gives the Kronecker pairing. Thus
the generic-fibre dual basis has no unfixed scalar normalization. -/
@[simp] theorem integralDualBasis_evaluation {n : ℕ}
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) (i j : Fin n) :
    integralDualBaseChange (R := R) (K := K) M (integralDualBasis b i) (b j) =
      if i = j then 1 else 0 := by
  rw [integralDualBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.dualBasis_apply_self]
  simp only [eq_comm]

/-- The determinant-ideal pairing identity for the actual canonical lattice
of the finite projective dual, without quotienting by principal ideals. -/
theorem integralDualBasis_detIdeal_mul {n : ℕ}
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    detIdeal (integralDualBasis b) (canLattice R K (Module.Dual R M)) *
      detIdeal b (canLattice R K M) = 1 := by
  classical
  have htransport :
      detIdeal (integralDualBasis b) (canLattice R K (Module.Dual R M)) =
        detIdeal b.dualBasis (LinearMap.range (integralDualChart (K := K) M)) := by
    rw [← integralDualChart_map_symm (K := K) M]
    exact detIdeal_map_basis b.dualBasis (integralDualBaseChange (R := R) (K := K) M).symm _
  rw [htransport]
  obtain ⟨m, x, f, h⟩ := exists_dual_family (R := R) M
  let j := TensorProduct.mk R K M 1
  have hV : IsBaseChange K j := TensorProduct.isBaseChange R M K
  apply detIdeal_dual_mul b (canLattice R K M)
    (LinearMap.range (integralDualChart (K := K) M))
    (x := fun k => j (x k)) (f := fun k => integralDualChart (K := K) M (f k))
  · rintro _ ⟨φ, rfl⟩ _ ⟨a, rfl⟩
    exact ⟨φ a, (integralDualChart_apply M φ a).symm⟩
  · intro k
    exact LinearMap.mem_range_self j (x k)
  · intro k
    exact LinearMap.mem_range_self _ (f k)
  · exact dualChart_reconstruction j hV x f h

/-- The inverse lattice is the determinant lattice of the actual integral
dual, with the transported dual basis. -/
def IntegralDeterminantData.dual (p : IntegralDeterminantData R K M) :
    IntegralDeterminantData R K (Module.Dual R M) where
  rank := p.rank
  basis := integralDualBasis p.basis
  lattice := p.lattice⁻¹
  lattice_eq := by
    have h : detIdeal (integralDualBasis p.basis)
        (canLattice R K (Module.Dual R M)) * (p.lattice : Submodule R K) = 1 := by
      rw [p.lattice_eq]
      exact integralDualBasis_detIdeal_mul p.basis
    calc
      ((p.lattice⁻¹ : (Submodule R K)ˣ) : Submodule R K) =
          1 * ((p.lattice⁻¹ : (Submodule R K)ˣ) : Submodule R K) := (one_mul _).symm
      _ = (detIdeal (integralDualBasis p.basis)
          (canLattice R K (Module.Dual R M)) * (p.lattice : Submodule R K)) *
            ((p.lattice⁻¹ : (Submodule R K)ˣ) : Submodule R K) := by rw [h]
      _ = detIdeal (integralDualBasis p.basis)
          (canLattice R K (Module.Dual R M)) := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

@[simp] theorem IntegralDeterminantData.dual_lattice
    (p : IntegralDeterminantData R K M) : p.dual.lattice = p.lattice⁻¹ := rfl

/-- The dual determinant lattice is identified with the actual linear dual
of the determinant lattice by multiplication/evaluation. -/
def IntegralDeterminantData.dualEquiv (p : IntegralDeterminantData R K M) :
    p.dual.lattice ≃ₗ[R] Module.Dual R p.lattice :=
  inverseLatticeDual p.lattice

/-- The dual determinant comparison is exactly the canonical integral
multiplication pairing, with no unspecified unit factor. -/
@[simp] theorem IntegralDeterminantData.dualEquiv_evaluation
    (p : IntegralDeterminantData R K M) (y : ↥(p.dual.lattice : Submodule R K)) (x : ↥(p.lattice : Submodule R K)) :
    p.dualEquiv y x = Submodule.tensorInvEquiv p.lattice (x ⊗ₜ[R] y) := rfl

end ActualDual

end ArithCoh.SerreLambda
