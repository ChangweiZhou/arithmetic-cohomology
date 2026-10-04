module

public import RequestProject.SerreLambda.ExtEquationChangeContraction

/-!
# The concrete last-coordinate exterior splitting

The forward map inserts the last coordinate on the left. Its inverse is
explicit: project away that coordinate, and project after contraction by its
coordinate functional. This fixes the order required by `EquationTerm`.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda.ExtEquationChange

variable (B : Type*) [CommRing B]

def coordinateInclusion (n : ℕ) : (Fin n → B) →ₗ[B] (Fin (n + 1) → B) where
  toFun v := Fin.snoc v 0
  map_add' v w := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' r v := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def coordinateProjection (n : ℕ) : (Fin (n + 1) → B) →ₗ[B] (Fin n → B) :=
  LinearMap.pi (fun i => LinearMap.proj i.castSucc)

def lastCoordinate (n : ℕ) : (Fin (n + 1) → B) →ₗ[B] B :=
  LinearMap.proj (Fin.last n)

def lastVector (n : ℕ) : Fin (n + 1) → B := Pi.single (Fin.last n) 1

@[simp] theorem coordinateProjection_inclusion (n : ℕ) :
    (coordinateProjection B n).comp (coordinateInclusion B n) = LinearMap.id := by
  ext v i
  simp [coordinateProjection, coordinateInclusion]

@[simp] theorem lastCoordinate_inclusion (n : ℕ) :
    (lastCoordinate B n).comp (coordinateInclusion B n) = 0 := by
  ext v
  simp [lastCoordinate, coordinateInclusion]

@[simp] theorem coordinateProjection_lastVector (n : ℕ) :
    coordinateProjection B n (lastVector B n) = 0 := by
  ext i
  simp [coordinateProjection, lastVector, Fin.castSucc_ne_last]

@[simp] theorem lastCoordinate_lastVector (n : ℕ) :
    lastCoordinate B n (lastVector B n) = 1 := by
  simp [lastCoordinate, lastVector]

theorem coordinate_decomposition (n : ℕ) (v : Fin (n + 1) → B) :
    coordinateInclusion B n (coordinateProjection B n v) +
      lastCoordinate B n v • lastVector B n = v := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [coordinateInclusion, coordinateProjection, lastCoordinate,
      lastVector, Fin.castSucc_ne_last]

def exteriorRetraction (n : ℕ) :
    ExteriorAlgebra B (Fin (n + 1) → B) →ₐ[B] ExteriorAlgebra B (Fin (n + 1) → B) :=
  (ExteriorAlgebra.map (coordinateInclusion B n)).comp
    (ExteriorAlgebra.map (coordinateProjection B n))

@[simp] theorem exteriorProjection_inclusion (n : ℕ)
    (x : ExteriorAlgebra B (Fin n → B)) :
    ExteriorAlgebra.map (coordinateProjection B n)
      (ExteriorAlgebra.map (coordinateInclusion B n) x) = x := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    coordinateProjection_inclusion, ExteriorAlgebra.map_id]
  rfl

@[simp] theorem exteriorContract_inclusion (n : ℕ)
    (x : ExteriorAlgebra B (Fin n → B)) :
    exteriorContract (lastCoordinate B n)
      (ExteriorAlgebra.map (coordinateInclusion B n) x) = 0 := by
  rw [exteriorContract_map, lastCoordinate_inclusion]
  simp [exteriorContract]

@[simp] theorem exteriorRetraction_ι (n : ℕ) (v : Fin (n + 1) → B) :
    exteriorRetraction B n (ExteriorAlgebra.ι B v) =
      ExteriorAlgebra.ι B (coordinateInclusion B n (coordinateProjection B n v)) := by
  simp [exteriorRetraction]

/-- The actual decomposition in the exterior algebra, proved by its generator
induction rather than a dimension or rank comparison. -/
theorem exterior_last_decomposition (n : ℕ)
    (x : ExteriorAlgebra B (Fin (n + 1) → B)) :
    exteriorRetraction B n x + ExteriorAlgebra.ι B (lastVector B n) *
      exteriorRetraction B n (exteriorContract (lastCoordinate B n) x) = x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [exteriorContract]
  | add x y hx hy =>
      rw [map_add, map_add, map_add, mul_add, add_add_add_comm, hx, hy]
  | ι_mul x v hx =>
      let t := ExteriorAlgebra.ι B (lastVector B n)
      let u := ExteriorAlgebra.ι B (coordinateInclusion B n (coordinateProjection B n v))
      have ht : t * t = 0 := ExteriorAlgebra.ι_sq_zero _
      have hswap : t * u = -(u * t) := by
        exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      have hmove (w : ExteriorAlgebra B (Fin (n + 1) → B)) :
          t * (u * w) = -(u * (t * w)) := by
        rw [← mul_assoc, hswap, neg_mul, mul_assoc]
      have htx : t * x = t * exteriorRetraction B n x := by
        calc
          t * x = t * (exteriorRetraction B n x +
              t * exteriorRetraction B n (exteriorContract (lastCoordinate B n) x)) :=
            congrArg (fun z => t * z) hx.symm
          _ = _ := by rw [mul_add, ← mul_assoc, ht, zero_mul, add_zero]
      have hv : ExteriorAlgebra.ι B v = u + lastCoordinate B n v • t := by
        rw [← map_smul, ← map_add, coordinate_decomposition]
      change exteriorRetraction B n (ExteriorAlgebra.ι B v * x) +
        t * exteriorRetraction B n
          (exteriorContract (lastCoordinate B n) (ExteriorAlgebra.ι B v * x)) = _
      calc
        _ = u * exteriorRetraction B n x +
            t * (lastCoordinate B n v • exteriorRetraction B n x -
              u * exteriorRetraction B n (exteriorContract (lastCoordinate B n) x)) := by
          simp only [map_mul, exteriorRetraction_ι, CliffordAlgebra.contractLeft_ι_mul,
            map_sub, map_smul, u]
        _ = u * (exteriorRetraction B n x +
              t * exteriorRetraction B n (exteriorContract (lastCoordinate B n) x)) +
            lastCoordinate B n v • (t * exteriorRetraction B n x) := by
          rw [mul_sub, mul_smul_comm, hmove, sub_neg_eq_add, mul_add]
          abel
        _ = u * x + lastCoordinate B n v • (t * x) := by rw [hx, htx]
        _ = ExteriorAlgebra.ι B v * x := by rw [hv, add_mul, smul_mul_assoc]

def exteriorStepForward (n q : ℕ) :
    ((⋀[B]^(q + 1) (Fin n → B)) × (⋀[B]^q (Fin n → B))) →ₗ[B]
      (⋀[B]^(q + 1) (Fin (n + 1) → B)) :=
  (exteriorPower.map (q + 1) (coordinateInclusion B n)).comp (LinearMap.fst _ _ _) +
    (exteriorLeftWedge q (lastVector B n)).comp
      ((exteriorPower.map q (coordinateInclusion B n)).comp (LinearMap.snd _ _ _))

def exteriorStepInverse (n q : ℕ) :
    (⋀[B]^(q + 1) (Fin (n + 1) → B)) →ₗ[B]
      ((⋀[B]^(q + 1) (Fin n → B)) × (⋀[B]^q (Fin n → B))) :=
  (exteriorPower.map (q + 1) (coordinateProjection B n)).prod
    ((exteriorPower.map q (coordinateProjection B n)).comp
      (exteriorContraction q (lastCoordinate B n)))

@[simp] theorem exteriorStepForward_coe (n q : ℕ)
    (x : ⋀[B]^(q + 1) (Fin n → B)) (y : ⋀[B]^q (Fin n → B)) :
    (exteriorStepForward B n q (x, y) : ExteriorAlgebra B (Fin (n + 1) → B)) =
      ExteriorAlgebra.map (coordinateInclusion B n) x +
        ExteriorAlgebra.ι B (lastVector B n) *
          ExteriorAlgebra.map (coordinateInclusion B n) y := by
  simp [exteriorStepForward, exteriorMap_coe]

theorem exteriorStep_leftInverse (n q : ℕ) :
    Function.LeftInverse (exteriorStepInverse B n q) (exteriorStepForward B n q) := by
  rintro ⟨x, y⟩
  apply Prod.ext <;> apply Subtype.ext
  · simp [exteriorStepInverse, exteriorMap_coe, exteriorStepForward_coe]
  · simp [exteriorStepInverse, exteriorMap_coe, exteriorStepForward_coe,
      CliffordAlgebra.contractLeft_ι_mul]

theorem exteriorStep_rightInverse (n q : ℕ) :
    Function.RightInverse (exteriorStepInverse B n q) (exteriorStepForward B n q) := by
  intro x
  apply Subtype.ext
  change (exteriorStepForward B n q (_, _) : ExteriorAlgebra B (Fin (n + 1) → B)) = _
  rw [exteriorStepForward_coe, exteriorMap_coe, LinearMap.comp_apply, exteriorMap_coe,
    exteriorContraction_coe]
  exact exterior_last_decomposition B n x

/-- The concrete splitting with the new last basis vector inserted on the
left, matching the existing signed recursive equation differential. -/
def exteriorStep (n q : ℕ) :
    ((⋀[B]^(q + 1) (Fin n → B)) × (⋀[B]^q (Fin n → B))) ≃ₗ[B]
      (⋀[B]^(q + 1) (Fin (n + 1) → B)) :=
  LinearEquiv.ofLinear (exteriorStepForward B n q) (exteriorStepInverse B n q)
    (LinearMap.ext (exteriorStep_rightInverse B n q))
    (LinearMap.ext (exteriorStep_leftInverse B n q))

/-- Contraction of the actual splitting gives precisely the two cone terms
and the minus sign on the old lower summand. -/
theorem exteriorStep_contract (n q : ℕ) (d : (Fin (n + 1) → B) →ₗ[B] B)
    (x : ⋀[B]^(q + 1) (Fin n → B)) (y : ⋀[B]^q (Fin n → B)) :
    exteriorContract d (exteriorStep B n q (x, y)) =
      ExteriorAlgebra.map (coordinateInclusion B n)
        (exteriorContract (d.comp (coordinateInclusion B n)) x) +
      (d (lastVector B n) • ExteriorAlgebra.map (coordinateInclusion B n) y -
        ExteriorAlgebra.ι B (lastVector B n) *
          ExteriorAlgebra.map (coordinateInclusion B n)
            (exteriorContract (d.comp (coordinateInclusion B n)) y)) := by
  change exteriorContract d (exteriorStepForward B n q (x, y)) = _
  rw [exteriorStepForward_coe, map_add, exteriorContract_map,
    CliffordAlgebra.contractLeft_ι_mul, exteriorContract_map]

end ArithCoh.SerreLambda.ExtEquationChange
