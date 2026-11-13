import RequestProject.Archimedean.TopExteriorBasisCoordinate
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
Canonical scalar extension of a top exterior power. The map is constructed
from the universal alternating map and sends every extended ordered wedge
to the wedge of the extended vectors. A basis proves bijectivity only; it
does not define the underlying map.
-/

noncomputable section
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

local instance scalarExteriorModule (n : ℕ) :
    Module R (ExteriorAlgebra.exteriorPower S n (S ⊗[R] M)) :=
  Module.compHom _ (algebraMap R S)

local instance scalarExteriorTower (n : ℕ) :
    IsScalarTower R S (ExteriorAlgebra.exteriorPower S n (S ⊗[R] M)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

private def scalarExtensionWedge (n : ℕ) :
    M [⋀^Fin n]→ₗ[R] (ExteriorAlgebra.exteriorPower S n (S ⊗[R] M)) := by
  let w : (S ⊗[R] M) [⋀^Fin n]→ₗ[R]
      (ExteriorAlgebra.exteriorPower S n (S ⊗[R] M)) :=
    { (exteriorPower.ιMulti (M := S ⊗[R] M) S n).toMultilinearMap.restrictScalars R with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti (M := S ⊗[R] M) S n).map_eq_zero_of_eq v h hij }
  exact w.compLinearMap ((TensorProduct.mk R S M) 1)

private def scalarExtensionExteriorUnit (n : ℕ) :
    (ExteriorAlgebra.exteriorPower R n M) →ₗ[R]
      (ExteriorAlgebra.exteriorPower S n (S ⊗[R] M)) :=
  exteriorPower.alternatingMapLinearEquiv (scalarExtensionWedge (R := R) (S := S) n)

private theorem scalarExtensionExteriorUnit_wedge (n : ℕ) (v : Fin n → M) :
    scalarExtensionExteriorUnit (R := R) (S := S) n (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti S n (fun j => (1 : S) ⊗ₜ[R] v j) := by
  rw [scalarExtensionExteriorUnit, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Canonical extension of the universal exterior map. -/
def scalarExtensionExteriorMap (n : ℕ) :
    (S ⊗[R] ExteriorAlgebra.exteriorPower R n M) →ₗ[S]
      ExteriorAlgebra.exteriorPower S n (S ⊗[R] M) :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : S →ₗ[S] S).smulRight
      (scalarExtensionExteriorUnit (R := R) (S := S) (M := M) n))

theorem scalarExtensionExteriorMap_tmul_wedge (n : ℕ) (s : S) (v : Fin n → M) :
    scalarExtensionExteriorMap (R := R) (S := S) n
      (s ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      s • exteriorPower.ιMulti S n (fun j => (1 : S) ⊗ₜ[R] v j) := by
  change s • scalarExtensionExteriorUnit (R := R) (S := S) n
    (exteriorPower.ιMulti R n v) = _
  rw [scalarExtensionExteriorUnit_wedge]

private def topExteriorScalarCoordinateEquiv {n : ℕ}
    (b : Module.Basis (Fin n) R M) :
    (S ⊗[R] ExteriorAlgebra.exteriorPower R n M) ≃ₗ[S]
      ExteriorAlgebra.exteriorPower S n (S ⊗[R] M) :=
  ((topExteriorBasisCoordinate b).baseChange R S _ _).trans
    ((TensorProduct.AlgebraTensorModule.rid R S S).trans
      (topExteriorBasisCoordinate (b.baseChange S)).symm)

private theorem scalarExtensionExteriorMap_eq_coordinate {n : ℕ}
    (b : Module.Basis (Fin n) R M) :
    scalarExtensionExteriorMap (R := R) (S := S) n =
      (topExteriorScalarCoordinateEquiv (S := S) b).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s w
  have hw : w = topExteriorBasisCoordinate b w • exteriorPower.ιMulti R n b := by
    apply (topExteriorBasisCoordinate b).injective
    rw [map_smul, topExteriorBasisCoordinate_wedge, smul_eq_mul, mul_one]
  rw [hw, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [scalarExtensionExteriorMap_tmul_wedge (R := R) (S := S) (M := M) n
    ((topExteriorBasisCoordinate b) w • s) b]
  simp only [topExteriorScalarCoordinateEquiv, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    topExteriorBasisCoordinate_wedge, TensorProduct.AlgebraTensorModule.rid_tmul,
    one_smul]
  have hcoord (t : S) :
      (topExteriorBasisCoordinate (b.baseChange S)).symm t =
        t • exteriorPower.ιMulti S n (b.baseChange S) := by
    calc
      (topExteriorBasisCoordinate (b.baseChange S)).symm t =
          (topExteriorBasisCoordinate (b.baseChange S)).symm (t • (1 : S)) := by
            rw [smul_eq_mul, mul_one]
      _ = t • (topExteriorBasisCoordinate (b.baseChange S)).symm 1 := map_smul _ _ _
      _ = _ := by rw [topExteriorBasisCoordinate_symm_one]
  rw [hcoord]
  congr 1
  congr 1
  funext j
  exact (Module.Basis.baseChange_apply S b j).symm

/-- The canonical exterior scalar-extension map is an isomorphism on a top
exterior power of a finite free module. The supplied basis proves this fact. -/
def topExteriorScalarExtension {n : ℕ} (b : Module.Basis (Fin n) R M) :
    (S ⊗[R] ExteriorAlgebra.exteriorPower R n M) ≃ₗ[S]
      ExteriorAlgebra.exteriorPower S n (S ⊗[R] M) :=
  LinearEquiv.ofBijective (scalarExtensionExteriorMap (R := R) (S := S) n)
    (by
      rw [scalarExtensionExteriorMap_eq_coordinate b]
      exact (topExteriorScalarCoordinateEquiv (S := S) b).bijective)

theorem topExteriorScalarExtension_tmul_wedge {n : ℕ}
    (b : Module.Basis (Fin n) R M) (s : S) (v : Fin n → M) :
    topExteriorScalarExtension (S := S) b (s ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      s • exteriorPower.ιMulti S n (fun j => (1 : S) ⊗ₜ[R] v j) :=
  scalarExtensionExteriorMap_tmul_wedge n s v

theorem topExteriorScalarExtension_basis_independent {n : ℕ}
    (b b' : Module.Basis (Fin n) R M) :
    topExteriorScalarExtension (S := S) b = topExteriorScalarExtension (S := S) b' := by
  apply LinearEquiv.toLinearMap_injective
  rfl

end ArithCoh.Archimedean
