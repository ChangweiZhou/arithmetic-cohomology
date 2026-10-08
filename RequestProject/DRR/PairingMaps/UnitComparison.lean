module

public import RequestProject.DRR.PairingMaps.Normalization
public import RequestProject.DRR.PairingMaps.BaseChange

/-!
# Actual integral comparison units

An automorphism of an invertible module over a commutative ring is uniquely
scalar multiplication by an integral unit. The scalar and its inverse are
constructed from the actual endomorphisms. This removes a unit hypothesis
when both integral isomorphisms have already been constructed. It does not
construct a geometric Mumford isomorphism or establish integrality of an
arbitrary generic comparison.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.PairingMaps

variable {R : Type*} [CommRing R]

section Units
variable {A B M : Type*}
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
  [AddCommMonoid M] [Module R M]

/-- The actual scalar of an endomorphism of a possibly nonfree integral line. -/
def endScalar [Module.Invertible R M] (f : Module.End R M) : R :=
  Classical.choose ((Module.Invertible.toModuleEnd_bijective R M).surjective f)

theorem endScalar_spec [Module.Invertible R M] (f : Module.End R M) :
    Module.toModuleEnd R (S := R) M (endScalar f) = f :=
  Classical.choose_spec ((Module.Invertible.toModuleEnd_bijective R M).surjective f)

theorem endScalar_apply [Module.Invertible R M] (f : Module.End R M) (x : M) :
    endScalar f • x = f x :=
  DFunLike.congr_fun (endScalar_spec f) x

/-- The inverse scalar is obtained from the inverse actual map. -/
def automorphismUnit [Module.Invertible R M] (e : M ≃ₗ[R] M) : Rˣ where
  val := endScalar e.toLinearMap
  inv := endScalar e.symm.toLinearMap
  val_inv := by
    apply (Module.Invertible.toModuleEnd_bijective R M).injective
    rw [map_mul, endScalar_spec, endScalar_spec, map_one]
    exact LinearMap.ext fun x => e.apply_symm_apply x
  inv_val := by
    apply (Module.Invertible.toModuleEnd_bijective R M).injective
    rw [map_mul, endScalar_spec, endScalar_spec, map_one]
    exact LinearMap.ext fun x => e.symm_apply_apply x

theorem automorphismUnit_spec [Module.Invertible R M] (e : M ≃ₗ[R] M) :
    (LinearEquiv.smulOfUnit (automorphismUnit e) : M ≃ₗ[R] M) = e := by
  apply LinearEquiv.ext
  intro x
  exact endScalar_apply e.toLinearMap x

theorem unit_smulOfUnit_injective [Module.Invertible R M] :
    Function.Injective (fun u : Rˣ => (LinearEquiv.smulOfUnit u : M ≃ₗ[R] M)) := by
  intro u v h
  apply Units.ext
  apply (Module.Invertible.toModuleEnd_bijective R M).injective
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun h x

/-- Comparison on the common target line, rather than on a chosen generator. -/
def comparisonUnit [Module.Invertible R B] (i j : A ≃ₗ[R] B) : Rˣ :=
  automorphismUnit (i.symm.trans j)

theorem comparisonUnit_spec [Module.Invertible R B] (i j : A ≃ₗ[R] B) :
    i.trans (LinearEquiv.smulOfUnit (comparisonUnit i j)) = j := by
  rw [comparisonUnit, automorphismUnit_spec]
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem comparisonUnit_apply [Module.Invertible R B] (i j : A ≃ₗ[R] B) (x : A) :
    (comparisonUnit i j : R) • i x = j x :=
  DFunLike.congr_fun (comparisonUnit_spec i j) x

theorem comparisonUnit_unique [Module.Invertible R B] (i j : A ≃ₗ[R] B)
    (u : Rˣ) (h : i.trans (LinearEquiv.smulOfUnit u) = j) : u = comparisonUnit i j := by
  apply unit_smulOfUnit_injective (M := B)
  apply LinearEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := i.surjective y
  exact (DFunLike.congr_fun h x).trans (comparisonUnit_apply i j x).symm

theorem existsUnique_comparisonUnit [Module.Invertible R B] (i j : A ≃ₗ[R] B) :
    ∃! u : Rˣ, i.trans (LinearEquiv.smulOfUnit u) = j :=
  ⟨comparisonUnit i j, comparisonUnit_spec i j, fun u h => comparisonUnit_unique i j u h⟩

@[simp] theorem comparisonUnit_self [Module.Invertible R B] (i : A ≃ₗ[R] B) :
    comparisonUnit i i = 1 := by
  apply (comparisonUnit_unique i i 1 ?_).symm
  apply LinearEquiv.ext
  intro x
  exact one_smul R (i x)

theorem comparisonUnit_cocycle [Module.Invertible R B] (i j k : A ≃ₗ[R] B) :
    comparisonUnit i k = comparisonUnit i j * comparisonUnit j k := by
  apply (comparisonUnit_unique i k _ ?_).symm
  apply LinearEquiv.ext
  intro x
  change ((comparisonUnit i j * comparisonUnit j k : Rˣ) : R) • i x = k x
  rw [Units.val_mul, mul_comm, mul_smul, comparisonUnit_apply, comparisonUnit_apply]

theorem comparisonUnit_inverse [Module.Invertible R B] (i j : A ≃ₗ[R] B) :
    comparisonUnit i j = (comparisonUnit j i)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  simpa only [comparisonUnit_self] using (comparisonUnit_cocycle i j i).symm

theorem comparisonUnit_eq_one_iff [Module.Invertible R B] (i j : A ≃ₗ[R] B) :
    comparisonUnit i j = 1 ↔ i = j := by
  constructor
  · intro h
    apply LinearEquiv.ext
    intro x
    have hx := comparisonUnit_apply i j x
    simpa only [h, Units.val_one, one_smul] using hx
  · rintro rfl
    exact comparisonUnit_self i

/-- The unit transported to a new coefficient ring is the actual new
comparison unit. Neither flatness nor a global integral generator is used. -/
theorem comparisonUnit_baseChange [Module.Invertible R B]
    (S : Type*) [CommRing S] [Algebra R S] (i j : A ≃ₗ[R] B) :
    comparisonUnit (LinearEquiv.baseChange R S _ _ i) (LinearEquiv.baseChange R S _ _ j) =
      Units.map (algebraMap R S).toMonoidHom (comparisonUnit i j) := by
  apply (comparisonUnit_unique _ _ _ ?_).symm
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  change algebraMap R S (comparisonUnit i j : R) • (s ⊗ₜ[R] i x) = s ⊗ₜ[R] j x
  rw [← comparisonUnit_apply i j x, TensorProduct.smul_tmul', smul_eq_mul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]

end Units

section CrossEffects
variable {A B C D E F : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- The relative normalization is derived from the two pairs of actual
integral insertion maps; the units are outputs, not assumptions. -/
theorem crossEffect_comparisonUnit
    [Module.Invertible R B] [Module.Invertible R D] [Module.Invertible R E]
    (i i' : A ⊗[R] C ≃ₗ[R] B) (j j' : D ⊗[R] F ≃ₗ[R] E) :
    crossEffect i' j' = (crossEffect i j).trans
      (LinearEquiv.smulOfUnit (comparisonUnit i i' * (comparisonUnit j j')⁻¹)) := by
  have hi : scaleInsertion i (comparisonUnit i i') = i' := comparisonUnit_spec i i'
  have hj : scaleInsertion j (comparisonUnit j j') = j' := comparisonUnit_spec j j'
  calc
    crossEffect i' j' =
        crossEffect (scaleInsertion i (comparisonUnit i i'))
          (scaleInsertion j (comparisonUnit j j')) := congrArg₂ crossEffect hi.symm hj.symm
    _ = _ := crossEffect_scale i j _ _

/-- Exact equality of cross-effects when the derived relative units agree. -/
theorem crossEffect_equal_of_comparisonUnit_eq
    [Module.Invertible R B] [Module.Invertible R D] [Module.Invertible R E]
    (i i' : A ⊗[R] C ≃ₗ[R] B) (j j' : D ⊗[R] F ≃ₗ[R] E)
    (h : comparisonUnit i i' = comparisonUnit j j') :
    crossEffect i' j' = crossEffect i j := by
  rw [crossEffect_comparisonUnit, h, mul_inv_cancel]
  apply LinearEquiv.ext
  intro x
  exact one_smul R (crossEffect i j x)

/-- The normalization unit of the full map is exactly the relative unit
of the two insertion comparisons. -/
theorem comparisonUnit_crossEffect
    [Module.Invertible R B] [Module.Invertible R C] [Module.Invertible R D]
    [Module.Invertible R E] [Module.Invertible R F]
    (i i' : A ⊗[R] C ≃ₗ[R] B) (j j' : D ⊗[R] F ≃ₗ[R] E) :
    comparisonUnit (crossEffect i j) (crossEffect i' j') =
      comparisonUnit i i' * (comparisonUnit j j')⁻¹ :=
  (comparisonUnit_unique (crossEffect i j) (crossEffect i' j') _
    (crossEffect_comparisonUnit i i' j j').symm).symm

/-- An exact criterion, so a relative unit cannot silently disappear in
the cross-effect when its target is an invertible line. -/
theorem crossEffect_eq_iff_comparisonUnit_eq
    [Module.Invertible R B] [Module.Invertible R C] [Module.Invertible R D]
    [Module.Invertible R E] [Module.Invertible R F]
    (i i' : A ⊗[R] C ≃ₗ[R] B) (j j' : D ⊗[R] F ≃ₗ[R] E) :
    crossEffect i j = crossEffect i' j' ↔ comparisonUnit i i' = comparisonUnit j j' := by
  rw [← comparisonUnit_eq_one_iff, comparisonUnit_crossEffect, mul_inv_eq_one]

end CrossEffects

end ArithCoh.DRR.PairingMaps
