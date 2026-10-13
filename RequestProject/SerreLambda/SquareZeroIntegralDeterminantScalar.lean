module

public import RequestProject.SerreLambda.SquareZeroDeterminantCore
public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# DRR R31 — square-zero integral shear has scalar ONE in actual determinant coordinates

The full original total quotient H0 module is finite projective over O_K,
not necessarily free. Its actual `IntegralDeterminantData` records a chosen
basis of the finite-dimensional generic fibre K ⊗[O_K] H0 and the genuinely
invertible integral determinant lattice, not merely its Picard class.

This module lifts `squareZero_det_one_add` from the FIELD to those
EXACT generic-fibre determinant coordinates.

For any finite R-module M over an integral Dedekind base R and
`s : M →ₗ[R] M` satisfying `s ∘ s = 0`, and any integral equivalence
`e : M ≃ₗ[R] M` with `e = id+s` on the underlying linear map,
the true Steinitz/DRR `baseChangeEquiv` has field-linear map
`id+(s.baseChange K)`. The field square-zero lemma and Mathlib
`LinearMap.baseChange_comp` then yield

  determinantScalar p.basis p.basis (baseChangeEquiv e) = 1

for the SAME `IntegralDeterminantData.basis` p used elsewhere in DRR.

No auxiliary arbitrary field basis, assumed scalar from a class identity,
global integral free basis, or rational-only identity is introduced.
The original determinant lattice correspondence follows through the
repository's already constructed `integralDeterminantEquiv` in the
next source endpoint.

All new Lean declarations are source candidates, NOT compiled or certified.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct

namespace ArithCoh.SerreLambda

open ArithCoh.DRR

variable {R K M : Type*}
  [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The ACTUAL generic-fibre square-zero property, obtained from
the ORIGINAL integral equation by faithful tensor extension.
No assertion that the integral module is free. -/
theorem baseChange_squareZero (s : M →ₗ[R] M)
    (hs : s.comp s = 0) :
    (s.baseChange K).comp (s.baseChange K) = 0 := by
  rw [← LinearMap.baseChange_comp, hs, LinearMap.baseChange_zero]

/-- The DRR Steinitz generic-fibre equivalence of an integral
`id+s` shear has the EXACT field-linear map `id+s_K`.
This is equality of maps on all pure tensors, then of all
generic-fibre tensors by the existing tensor extensionality. -/
theorem baseChangeEquiv_one_add_shear
    (s : M →ₗ[R] M) (e : M ≃ₗ[R] M)
    (he : e.toLinearMap = LinearMap.id + s) :
    (baseChangeEquiv (K := K) e).toLinearMap =
      LinearMap.id + s.baseChange K := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro k m
  have hm : e m = m + s m := by
    have h := LinearMap.congr_fun he m
    simpa only [LinearMap.add_apply, LinearMap.id_apply] using h
  change k ⊗ₜ[R] e m =
    k ⊗ₜ[R] m + k ⊗ₜ[R] s m
  rw [hm, TensorProduct.tmul_add]

/-- The TRUE generic-fibre determinant of the original
integral square-zero shear is one. The basis used in the
matrix proof is *exactly* the basis retained by p, not
an independently selected generic-fibre normalization. -/
theorem determinantScalar_one_add_squareZero
    (p : IntegralDeterminantData R K M)
    (s : M →ₗ[R] M) (hs : s.comp s = 0)
    (e : M ≃ₗ[R] M)
    (he : e.toLinearMap = LinearMap.id + s) :
    determinantScalar p.basis p.basis
      (baseChangeEquiv (K := K) e) = 1 := by
  letI : FiniteDimensional K (K ⊗[R] M) :=
    Module.Finite.of_basis p.basis
  let es := baseChangeEquiv (K := K) e
  have hsK := baseChange_squareZero (K := K) s hs
  have heK : es.toLinearMap = LinearMap.id + s.baseChange K :=
    baseChangeEquiv_one_add_shear (K := K) s e he
  have hcoord :
      determinantScalar p.basis p.basis es =
        LinearMap.det es.toLinearMap := by
    calc
      determinantScalar p.basis p.basis es =
          (LinearMap.toMatrix p.basis p.basis es.toLinearMap).det := by
            unfold determinantScalar
            rw [Module.Basis.det_apply]
            apply congrArg Matrix.det
            ext i j
            simp only [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply,
              LinearEquiv.coe_coe]
      _ = LinearMap.det es.toLinearMap :=
        LinearMap.det_toMatrix p.basis es.toLinearMap
  calc
    determinantScalar p.basis p.basis es =
        LinearMap.det es.toLinearMap := hcoord
    _ = (LinearMap.id + s.baseChange K).det := by rw [heK]
    _ = 1 := squareZero_det_one_add (s.baseChange K) hsK

end ArithCoh.SerreLambda
