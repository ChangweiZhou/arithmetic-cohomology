import ActualOriginalQDeterminantStructure

/-! Actual O-tensor-q-ideal multiplication realizes the structure lattice twist.
The tensor product is of the original selected completion's q ideal and the
FULL genuine packet maximal order; no independent line shell is substituted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalQDeterminantTensorTwist
open NumberField Module Iut.LocalConstruct
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaWeightedDeterminant ActualSelectedFactorStructure
open ActualOriginalQDeterminantStructure
open scoped TensorProduct nonZeroDivisors Pointwise

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (w : ModFiber D p) (t : Tail D p i)

local notation "c" => places D p i (tuple D p i w t)
local notation "j" => ActualInitialThetaGaussianHull.zeroLabel D i
local notation "O" => integralClosure ℤ_[p] (NativeField D p w)
local notation "T" => Block D p i w t
local notation "F" => NativeField D p w

local instance : Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩
local instance : Algebra ℚ_[p] F := padicAlgebra (inferInstance :
  Fact (residueChar (D.V.sectFin w.val) = p)).out
local instance : Algebra ℤ_[p] F :=
  ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
local instance : IsScalarTower ℤ_[p] ℚ_[p] F :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Finite ℚ_[p] F :=
  finite_padicAlgebra (inferInstance : Fact (residueChar (D.V.sectFin w.val) = p)).out
local instance : IsFractionRing O F := integralClosure.isFractionRing_of_finite_extension ℚ_[p] F
local instance : Algebra F T := selectedAlgebra p c j
local instance : Algebra O T := selectedIntegerAlgebra p c j
local instance structureModule : Module O (structureLattice D p i w t) :=
  Submodule.module (structureLattice D p i w t)

/-- ORIGINAL actual principal q ideal in the selected integer field. -/
def qLine (z : rootFiber D htwo (D.V.sectFin w.val)) : Submodule O F :=
  (FractionalIdeal.spanSingleton O⁰ (z.val.val : F)).val

/-- The genuine selected completion map as an O-algebra map. -/
def selectedIntegerAlgHom : F →ₐ[O] T where
  toRingHom := selectedEmbedding p c j
  commutes' _ := rfl

set_option synthInstance.maxHeartbeats 100000 in
-- Native scalar towers reduce through the original completion tensor-factor embedding.
set_option maxHeartbeats 800000 in
-- The tensor map keeps those exact native module instances.
/-- Actual multiplication through the native selected0 scalar tower. -/
def twistMap (z : rootFiber D htwo (D.V.sectFin w.val)) :
    qLine D p htwo w z ⊗[O] structureLattice D p i w t →ₗ[O] T :=
  (LinearMap.mul' O T).comp
    (TensorProduct.map
      ((selectedIntegerAlgHom D p i w t).toLinearMap.comp (qLine D p htwo w z).subtype)
      (structureLattice D p i w t).subtype)

@[simp] theorem twistMap_tmul (z : rootFiber D htwo (D.V.sectFin w.val))
    (a : qLine D p htwo w z) (b : structureLattice D p i w t) :
    twistMap D p htwo i w t z (a ⊗ₜ[O] b) = selectedEmbedding p c j a.val * b.val := rfl

set_option synthInstance.maxHeartbeats 100000 in
-- Native scalar towers reduce through the original completion tensor-factor embedding.
set_option maxHeartbeats 800000 in
-- The tensor map keeps those exact native module instances.
/-- The actual qO-tensor-O vector bundle IS the structure-lattice twist used above. -/
theorem twistMap_range (z : rootFiber D htwo (D.V.sectFin w.val)) :
    LinearMap.range (twistMap D p htwo i w t z) = qTensorLattice D p htwo i w t z := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul a b =>
      have haMem : a.val ∈ FractionalIdeal.spanSingleton O⁰ (z.val.val : F) := a.property
      obtain ⟨r,hr⟩ := (FractionalIdeal.mem_spanSingleton O⁰).mp haMem
      have ha : a.val = (r : F) * (z.val.val : F) := hr.symm
      rw [twistMap_tmul]
      change selectedEmbedding p c j a.val * b.val ∈
        (qTensorLattice D p htwo i w t z : Set T)
      rw [qTensorLattice_carrier]
      refine ⟨selectedEmbedding p c j r.val * b.val, ?_, ?_⟩
      · exact (structureLattice D p i w t).smul_mem r b.property
      · change selectedEmbedding p c j z.val.val * (selectedEmbedding p c j r.val * b.val) = _
        rw [ha,map_mul]
        ring
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro x hx
    change x ∈ (qTensorLattice D p htwo i w t z : Set T) at hx
    rw [qTensorLattice_carrier] at hx
    obtain ⟨y,hy,hxy⟩ := hx
    let a : qLine D p htwo w z :=
      ⟨z.val.val,by
        change z.val.val ∈ FractionalIdeal.spanSingleton O⁰ (z.val.val : F)
        exact FractionalIdeal.mem_spanSingleton_self O⁰ _⟩
    let b : structureLattice D p i w t := ⟨y,hy⟩
    refine ⟨a ⊗ₜ[O] b, ?_⟩
    exact hxy

end Iut.SourceFaithful.ActualOriginalQDeterminantTensorTwist
