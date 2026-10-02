module
public import RequestProject.RelativeCanonical.DeterminantLocalFrame
public import Mathlib.LinearAlgebra.Determinant

/-! The transition on the actual top exterior power is the determinant of the
transition on a local free frame. -/

@[expose] public section
noncomputable section

namespace ArithCoh.RelativeCanonical

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A local determinant coordinate intertwines the genuine exterior-power map
with multiplication by the determinant of its matrix in that local frame. -/
theorem determinantFrame_map {n : ℕ} (b : Module.Basis (Fin n) R M)
    (f : M →ₗ[R] M) (v : ⋀[R]^n M) :
    determinantFrame b (exteriorPower.map n f v) =
      (LinearMap.toMatrix b b f).det * determinantFrame b v := by
  let a : M [⋀^Fin n]→ₗ[R] R :=
    (determinantFrame b).toLinearMap.compAlternatingMap (exteriorPower.ιMulti R n)
  have ha (m : Fin n → M) : a m = a b * b.det m := by
    simpa only [AlternatingMap.smul_apply, smul_eq_mul] using
      DFunLike.congr_fun (a.eq_smul_basis_det b) m
  have h : (determinantFrame b).toLinearMap.comp (exteriorPower.map n f) =
      (LinearMap.toMatrix b b f).det • (determinantFrame b).toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro m
    change determinantFrame b (exteriorPower.map n f (exteriorPower.ιMulti R n m)) =
      (LinearMap.toMatrix b b f).det * determinantFrame b (exteriorPower.ιMulti R n m)
    rw [exteriorPower.map_apply_ιMulti]
    change a (f ∘ m) = (LinearMap.toMatrix b b f).det * a m
    rw [ha (f ∘ m), ha m, Module.Basis.det_comp, LinearMap.det_toMatrix]
    exact mul_left_comm _ _ _
  exact LinearMap.congr_fun h v

/-- The ordered enumeration of the unique full-cardinality subset of `Fin n`
is the identity. In particular, the top exterior generator has no permutation
sign hidden in its definition. -/
theorem topExteriorIndex_orderEmbedding (n : ℕ) :
    Set.powersetCard.ofFinEmbEquiv.symm (topExteriorIndex n) =
      (OrderIso.refl (Fin n)).toOrderEmbedding := by
  letI := topExteriorIndexUnique n
  apply (Set.powersetCard.ofFinEmbEquiv (n := n) (I := Fin n)).injective
  exact Subsingleton.elim _ _

/-- The unique vector in the exterior basis is the wedge of the original
frame in its given `Fin n` order. -/
theorem topExteriorBasis_eq_ιMulti {n : ℕ} (b : Module.Basis (Fin n) R M) :
    (b.exteriorPower n) (topExteriorIndex n) = exteriorPower.ιMulti R n b := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    topExteriorIndex_orderEmbedding]
  rfl

@[simp]
theorem determinantFrame_ιMulti_self {n : ℕ} (b : Module.Basis (Fin n) R M) :
    determinantFrame b (exteriorPower.ιMulti R n b) = 1 := by
  rw [← topExteriorBasis_eq_ιMulti, determinantFrame_generator]

/-- The normalized coordinate of an actual wedge is the usual basis
determinant of its ordered family of vectors. -/
theorem determinantFrame_ιMulti {n : ℕ} (b : Module.Basis (Fin n) R M)
    (m : Fin n → M) :
    determinantFrame b (exteriorPower.ιMulti R n m) = b.det m := by
  let a : M [⋀^Fin n]→ₗ[R] R :=
    (determinantFrame b).toLinearMap.compAlternatingMap (exteriorPower.ιMulti R n)
  have h := DFunLike.congr_fun (a.eq_smul_basis_det b) m
  change determinantFrame b (exteriorPower.ιMulti R n m) =
    determinantFrame b (exteriorPower.ιMulti R n b) * b.det m at h
  simpa only [determinantFrame_ιMulti_self, one_mul] using h

/-- Actual top-exterior coordinates transform by the determinant of the
change-of-frame matrix. This is the local transition used to glue the
determinant line. -/
theorem determinantFrame_change_basis {n : ℕ}
    (b c : Module.Basis (Fin n) R M) (v : ⋀[R]^n M) :
    determinantFrame b v = (b.toMatrix c).det * determinantFrame c v := by
  have h : (determinantFrame b).toLinearMap =
      (b.toMatrix c).det • (determinantFrame c).toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro m
    change determinantFrame b (exteriorPower.ιMulti R n m) =
      (b.toMatrix c).det * determinantFrame c (exteriorPower.ιMulti R n m)
    rw [determinantFrame_ιMulti, determinantFrame_ιMulti]
    exact DFunLike.congr_fun (b.det.eq_smul_basis_det c) m
  exact LinearMap.congr_fun h v

end ArithCoh.RelativeCanonical
