module

public import RequestProject.SerreLambda.ExtEquationChangeLowDegrees

/-!
# Exterior operations needed by the last-coordinate equation adapter

This restricts the existing Clifford left contraction to the actual homogeneous
exterior powers of the finite coordinate modules. These are the operations
needed to construct and invert the concrete last-coordinate splitting.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda.ExtEquationChange

variable {B : Type*} [CommRing B]

/-- Mathlib's left contraction, specialized to the exterior algebra of the
finite coordinate module. -/
abbrev exteriorContract {n : ℕ} (d : (Fin n → B) →ₗ[B] B) :
    ExteriorAlgebra B (Fin n → B) →ₗ[B] ExteriorAlgebra B (Fin n → B) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B (Fin n → B))) d

/-- The exterior-power functor is the restriction of the actual exterior
algebra map, as can be checked on its alternating generators. -/
theorem exteriorMap_coe {m n : ℕ} (q : ℕ) (a : (Fin m → B) →ₗ[B] (Fin n → B))
    (x : ⋀[B]^q (Fin m → B)) :
    (exteriorPower.map q a x : ExteriorAlgebra B (Fin n → B)) =
      ExteriorAlgebra.map a x := by
  have h : (⋀[B]^q (Fin n → B)).subtype.comp (exteriorPower.map q a) =
      (ExteriorAlgebra.map a).toLinearMap.comp (⋀[B]^q (Fin m → B)).subtype := by
    apply exteriorPower.linearMap_ext
    ext v
    simp
  exact LinearMap.congr_fun h x

/-- Contraction is natural for the actual exterior algebra map. -/
theorem exteriorContract_map {m n : ℕ} (a : (Fin m → B) →ₗ[B] (Fin n → B))
    (d : (Fin n → B) →ₗ[B] B) (x : ExteriorAlgebra B (Fin m → B)) :
    exteriorContract d (ExteriorAlgebra.map a x) =
      ExteriorAlgebra.map a (exteriorContract (d.comp a) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
      simp only [map_mul, ExteriorAlgebra.map_apply_ι,
        CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, hx,
        LinearMap.comp_apply]

/-- Left contraction lowers the actual homogeneous degree by one and kills
degree zero; the proof follows products of actual degree-one generators. -/
theorem exteriorContract_homogeneous {n k : ℕ} (d : (Fin n → B) →ₗ[B] B)
    {x : ExteriorAlgebra B (Fin n → B)} (hx : x ∈ ⋀[B]^k (Fin n → B)) :
    match k with
    | 0 => exteriorContract d x = 0
    | q + 1 => exteriorContract d x ∈ ⋀[B]^q (Fin n → B) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => exact CliffordAlgebra.contractLeft_algebraMap _ _ _
  | add x y k hx hy ihx ihy =>
      cases k with
      | zero => simpa only [map_add, ihx, ihy, add_zero]
      | succ k =>
          change exteriorContract d (x + y) ∈ ⋀[B]^k (Fin n → B)
          rw [map_add]
          exact Submodule.add_mem _ ihx ihy
  | mem_mul m hm k x hx ih =>
      obtain ⟨v, rfl⟩ := hm
      cases k with
      | zero =>
          change exteriorContract d (ExteriorAlgebra.ι B v * x) ∈
            ⋀[B]^0 (Fin n → B)
          rw [CliffordAlgebra.contractLeft_ι_mul, ih, mul_zero, sub_zero]
          exact Submodule.smul_mem _ _ hx
      | succ k =>
          change exteriorContract d (ExteriorAlgebra.ι B v * x) ∈
            ⋀[B]^(k + 1) (Fin n → B)
          rw [CliffordAlgebra.contractLeft_ι_mul]
          apply Submodule.sub_mem _ (Submodule.smul_mem _ _ hx)
          rw [pow_succ']
          exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) ih

/-- Actual left contraction between successive exterior powers. -/
def exteriorContraction {n : ℕ} (q : ℕ) (d : (Fin n → B) →ₗ[B] B) :
    (⋀[B]^(q + 1) (Fin n → B)) →ₗ[B] (⋀[B]^q (Fin n → B)) :=
  ((exteriorContract d).comp (⋀[B]^(q + 1) (Fin n → B)).subtype).codRestrict _
    (fun x => exteriorContract_homogeneous d x.property)

@[simp] theorem exteriorContraction_coe {n : ℕ} (q : ℕ)
    (d : (Fin n → B) →ₗ[B] B) (x : ⋀[B]^(q + 1) (Fin n → B)) :
    (exteriorContraction q d x : ExteriorAlgebra B (Fin n → B)) =
      exteriorContract d x := rfl

/-- Left exterior multiplication by one actual coordinate vector. -/
def exteriorLeftWedge {n : ℕ} (q : ℕ) (v : Fin n → B) :
    (⋀[B]^q (Fin n → B)) →ₗ[B] (⋀[B]^(q + 1) (Fin n → B)) :=
  ((LinearMap.mulLeft B (ExteriorAlgebra.ι B v)).comp
    (⋀[B]^q (Fin n → B)).subtype).codRestrict _ (fun x => by
      rw [ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) x.property)

@[simp] theorem exteriorLeftWedge_coe {n : ℕ} (q : ℕ) (v : Fin n → B)
    (x : ⋀[B]^q (Fin n → B)) :
    (exteriorLeftWedge q v x : ExteriorAlgebra B (Fin n → B)) =
      ExteriorAlgebra.ι B v * x := rfl

end ArithCoh.SerreLambda.ExtEquationChange
