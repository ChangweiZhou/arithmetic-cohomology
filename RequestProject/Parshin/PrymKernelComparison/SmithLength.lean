import RequestProject.Parshin.PrymKernelComparison.Scalar
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Basis

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymKernelComparison

section DVR
variable {R M ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

theorem valuation_product (f : ι → R) :
    IsDiscreteValuationRing.addVal R (∏ i, f i) = ∑ i, IsDiscreteValuationRing.addVal R (f i) := by
  have h : ∀ s : Finset ι, IsDiscreteValuationRing.addVal R (∏ i ∈ s, f i) =
      ∑ i ∈ s, IsDiscreteValuationRing.addVal R (f i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [ha,ih]
  exact h Finset.univ

omit [DecidableEq ι] in
/-- Length is computed from the actual PID quotient decomposition. No
Smith length equality is assumed. -/
theorem quotient_length_smith (N : Submodule R M) (b : Module.Basis ι R M)
    (h : Module.finrank R N = Module.finrank R M) :
    Module.length R (M ⧸ N) =
      ∑ i, IsDiscreteValuationRing.addVal R (N.smithNormalFormCoeffs b h i) := by
  rw [(N.quotientEquivPiSpan b h).length_eq,Module.length_pi_of_fintype]
  apply Finset.sum_congr rfl
  intro i _
  exact ArithCoh.Parshin.PrymBoundary.quotient_length _
    (N.smithNormalFormCoeffs_ne_zero b h i)

theorem smith_inclusion_matrix (N : Submodule R M) (b : Module.Basis ι R M)
    (h : Module.finrank R N = Module.finrank R M) :
    LinearMap.toMatrix (N.smithNormalFormBotBasis b h) (N.smithNormalFormTopBasis b h) N.subtype =
      Matrix.diagonal (N.smithNormalFormCoeffs b h) := by
  ext i j
  by_cases hij : i = j
  · subst j; simp [LinearMap.toMatrix_apply,Submodule.smithNormalFormBotBasis_def]
  · simp [LinearMap.toMatrix_apply,Submodule.smithNormalFormBotBasis_def,hij]

/-- The actual full-rank inclusion determinant in its Smith bases computes
its quotient length. This is a determinant-length theorem, not a numerical ledger. -/
theorem quotient_length_inclusion_det (N : Submodule R M) (b : Module.Basis ι R M)
    (h : Module.finrank R N = Module.finrank R M) :
    Module.length R (M ⧸ N) = IsDiscreteValuationRing.addVal R
      (LinearMap.toMatrix (N.smithNormalFormBotBasis b h) (N.smithNormalFormTopBasis b h) N.subtype).det := by
  rw [smith_inclusion_matrix N b h,Matrix.det_diagonal]
  exact (quotient_length_smith N b h).trans (valuation_product _).symm

theorem valuation_unit (x : R) (hx : IsUnit x) : IsDiscreteValuationRing.addVal R x = 0 := by
  obtain ⟨u,rfl⟩ := hx
  exact IsDiscreteValuationRing.addVal_eq_zero_of_unit u

/-- Integral changes of source and target bases preserve determinant order. -/
theorem determinant_order_basis_independent {D : Type*} [AddCommGroup D] [Module R D]
    (f : D →ₗ[R] M) (b b' : Module.Basis ι R D) (c c' : Module.Basis ι R M) :
    IsDiscreteValuationRing.addVal R (LinearMap.toMatrix b c f).det =
      IsDiscreteValuationRing.addVal R (LinearMap.toMatrix b' c' f).det := by
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b' c c' f
  have hc : IsUnit (c.toMatrix c').det := by
    letI := Module.Basis.invertibleToMatrix c c'
    exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_invertible _)
  have hb : IsUnit (b'.toMatrix b).det := by
    letI := Module.Basis.invertibleToMatrix b' b
    exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_invertible _)
  rw [←h,Matrix.det_mul,Matrix.det_mul,IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_mul,valuation_unit _ hc,valuation_unit _ hb,zero_add,add_zero]

theorem quotient_length_inclusion_det_any_basis (N : Submodule R M)
    (b : Module.Basis ι R M) (h : Module.finrank R N = Module.finrank R M)
    (bN : Module.Basis ι R N) (bM : Module.Basis ι R M) :
    Module.length R (M ⧸ N) =
      IsDiscreteValuationRing.addVal R (LinearMap.toMatrix bN bM N.subtype).det := by
  rw [quotient_length_inclusion_det N b h]
  exact determinant_order_basis_independent N.subtype
    (N.smithNormalFormBotBasis b h) bN (N.smithNormalFormTopBasis b h) bM

/-- The determinant-length theorem for an actual injective square map, in
arbitrary integral bases, follows from its image inclusion and Smith decomposition. -/
theorem cokernel_length_eq_det_order {D : Type*} [AddCommGroup D] [Module R D]
    (f : D →ₗ[R] M) (hf : Function.Injective f)
    (bD : Module.Basis ι R D) (bM : Module.Basis ι R M) :
    Module.length R (M ⧸ LinearMap.range f) =
      IsDiscreteValuationRing.addVal R (LinearMap.toMatrix bD bM f).det := by
  let e := LinearEquiv.ofInjective f hf
  let bN := bD.map e
  have h : Module.finrank R (LinearMap.range f) = Module.finrank R M := by
    rw [LinearMap.finrank_range_of_inj hf,Module.finrank_eq_card_basis bD,
      Module.finrank_eq_card_basis bM]
  have hm : LinearMap.toMatrix bN bM (LinearMap.range f).subtype =
      LinearMap.toMatrix bD bM f := by
    ext i j
    simp [LinearMap.toMatrix_apply,bN,e]
  rw [quotient_length_inclusion_det_any_basis (LinearMap.range f) bM h bN bM,hm]

/-- In a full-rank projection image, the index savings equal the determinant
order of that image's actual inclusion. -/
theorem detector_length_eq_packet_add_projection_det
    {P W F : Type*} [AddCommGroup P] [Module R P] [AddCommGroup W] [Module R W]
    [AddCommGroup F] [Module R F] (B : P →ₗ[R] F) (C : W →ₗ[R] F)
    (b : Module.Basis ι R W)
    (h : Module.finrank R (LinearMap.range (kernelProjection B C)) = Module.finrank R W) :
    Module.length R (F ⧸ LinearMap.range B) =
      Module.length R (F ⧸ LinearMap.range (packetMap B C)) +
        IsDiscreteValuationRing.addVal R
          (LinearMap.toMatrix ((LinearMap.range (kernelProjection B C)).smithNormalFormBotBasis b h)
            ((LinearMap.range (kernelProjection B C)).smithNormalFormTopBasis b h)
            (LinearMap.range (kernelProjection B C)).subtype).det := by
  rw [detector_length_eq_packet_add_projection B C]
  congr 1
  exact quotient_length_inclusion_det (LinearMap.range (kernelProjection B C)) b h

/-- The finite kernel comparison, with determinants of the actual maps in
arbitrary chosen integral bases. No saturation of the packet image occurs. -/
theorem finite_kernel_determinant_comparison
    {P W F κ : Type*} [AddCommGroup P] [Module R P] [AddCommGroup W] [Module R W]
    [AddCommGroup F] [Module R F] [Fintype κ] [DecidableEq κ]
    (B : P →ₗ[R] F) (C : W →ₗ[R] F) (hB : Function.Injective B)
    (bP : Module.Basis ι R P) (bF : Module.Basis ι R F)
    (bK : Module.Basis κ R (LinearMap.ker (packetMap B C))) (bW : Module.Basis κ R W) :
    IsDiscreteValuationRing.addVal R (LinearMap.toMatrix bP bF B).det =
      Module.length R (F ⧸ LinearMap.range (packetMap B C)) +
        IsDiscreteValuationRing.addVal R
          (LinearMap.toMatrix bK bW (kernelProjection B C)).det := by
  rw [←cokernel_length_eq_det_order B hB bP bF,detector_length_eq_packet_add_projection B C,
    cokernel_length_eq_det_order (kernelProjection B C) (kernelProjection_injective B C hB) bK bW]

end DVR
end ArithCoh.Parshin.PrymKernelComparison
