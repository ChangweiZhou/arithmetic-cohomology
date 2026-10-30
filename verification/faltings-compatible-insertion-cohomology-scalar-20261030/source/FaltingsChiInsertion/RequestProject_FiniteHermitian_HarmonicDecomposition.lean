module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Actual finite Hermitian harmonic reduction

For a linear differential between finite-dimensional complex inner product spaces,
this file constructs the kernel/range orthogonal splittings, the induced acyclic
restriction, and its contracting homotopy. All spaces and maps are actual
submodules and restrictions of the supplied differential. No determinant
factorization, geometric complex, or infinite-dimensional assertion is made.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.FiniteHermitian

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/- Harmonic representatives in degree zero: the actual kernel. -/
abbrev H0 (d : V →ₗ[ℂ] W) : Submodule ℂ V := LinearMap.ker d

/- The acyclic degree-zero summand. -/
abbrev A (d : V →ₗ[ℂ] W) : Submodule ℂ V := (H0 d)ᗮ

/- The acyclic degree-one summand: the actual range. -/
abbrev B (d : V →ₗ[ℂ] W) : Submodule ℂ W := LinearMap.range d

/- Harmonic representatives in degree one. -/
abbrev H1 (d : V →ₗ[ℂ] W) : Submodule ℂ W := (B d)ᗮ

/- The orthogonal degree-zero cochain decomposition. -/
def sourceDecomposition (d : V →ₗ[ℂ] W) :
    V ≃ₗᵢ[ℂ] WithLp 2 (H0 d × A d) :=
  (H0 d).orthogonalDecomposition

/- The orthogonal degree-one cochain decomposition. -/
def targetDecomposition (d : V →ₗ[ℂ] W) :
    W ≃ₗᵢ[ℂ] WithLp 2 (B d × H1 d) :=
  (B d).orthogonalDecomposition

@[simp] theorem sourceDecomposition_symm_apply (d : V →ₗ[ℂ] W)
    (x : WithLp 2 (H0 d × A d)) :
    (sourceDecomposition d).symm x = (x.fst : V) + (x.snd : V) := rfl

@[simp] theorem targetDecomposition_symm_apply (d : V →ₗ[ℂ] W)
    (x : WithLp 2 (B d × H1 d)) :
    (targetDecomposition d).symm x = (x.fst : W) + (x.snd : W) := rfl

/- Reconstruction is obtained from the orthogonal decomposition itself. -/
theorem sourceDecomposition_reconstruct (d : V →ₗ[ℂ] W) (v : V) :
    ((sourceDecomposition d v).fst : V) +
      ((sourceDecomposition d v).snd : V) = v :=
  (sourceDecomposition d).symm_apply_apply v

/- Restrict the actual differential to the orthogonal kernel complement. -/
def restrictedDifferential (d : V →ₗ[ℂ] W) : A d →ₗ[ℂ] B d where
  toFun a := ⟨d (a : V), ⟨(a : V), rfl⟩⟩
  map_add' a b := Subtype.ext (d.map_add (a : V) (b : V))
  map_smul' c a := Subtype.ext (d.map_smul c (a : V))

omit [FiniteDimensional ℂ V] in
@[simp] theorem restrictedDifferential_coe (d : V →ₗ[ℂ] W) (a : A d) :
    (restrictedDifferential d a : W) = d (a : V) := rfl

/- Injectivity comes from the disjoint kernel and its orthogonal complement. -/
omit [FiniteDimensional ℂ V] in
theorem restrictedDifferential_injective (d : V →ₗ[ℂ] W) :
    Function.Injective (restrictedDifferential d) := by
  intro a b hab
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (Submodule.disjoint_def.mp (H0 d).orthogonal_disjoint)
  · change d ((a : V) - (b : V)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun z : B d => (z : W)) hab)
  · exact (A d).sub_mem a.property b.property

/- The differential depends only on the acyclic source coordinate. -/
theorem differential_sourceCoordinate (d : V →ₗ[ℂ] W) (v : V) :
    d ((sourceDecomposition d v).snd : V) = d v := by
  have hz : d ((sourceDecomposition d v).fst : V) = 0 :=
    (sourceDecomposition d v).fst.property
  have hs := congrArg d (sourceDecomposition_reconstruct d v)
  simpa only [map_add, hz, zero_add] using hs

/- Surjectivity is derived by removing the kernel coordinate of a preimage. -/
theorem restrictedDifferential_surjective (d : V →ₗ[ℂ] W) :
    Function.Surjective (restrictedDifferential d) := by
  intro b
  rcases b.property with ⟨v, hv⟩
  refine ⟨(sourceDecomposition d v).snd, ?_⟩
  apply Subtype.ext
  exact (differential_sourceCoordinate d v).trans hv

theorem restrictedDifferential_bijective (d : V →ₗ[ℂ] W) :
    Function.Bijective (restrictedDifferential d) :=
  ⟨restrictedDifferential_injective d, restrictedDifferential_surjective d⟩

/- The actual acyclic equivalence induced by the differential. -/
def dA (d : V →ₗ[ℂ] W) : A d ≃ₗ[ℂ] B d :=
  LinearEquiv.ofBijective (restrictedDifferential d) (restrictedDifferential_bijective d)

@[simp] theorem dA_coe (d : V →ₗ[ℂ] W) (a : A d) :
    (dA d a : W) = d (a : V) := rfl

/- Exact cochain-coordinate formula: `(h,a)` maps to `(dA a,0)`. -/
theorem differential_coordinates (d : V →ₗ[ℂ] W)
    (x : WithLp 2 (H0 d × A d)) :
    targetDecomposition d (d ((sourceDecomposition d).symm x)) =
      WithLp.toLp 2 (dA d x.snd, (0 : H1 d)) := by
  apply (targetDecomposition d).symm.injective
  rw [(targetDecomposition d).symm_apply_apply,
    sourceDecomposition_symm_apply, targetDecomposition_symm_apply]
  have hz : d (x.fst : V) = 0 := x.fst.property
  simp only [map_add, hz, zero_add, WithLp.toLp_fst, WithLp.toLp_snd,
    dA_coe, Submodule.coe_zero, add_zero]

/- The harmonic degree-zero projection as an actual endomorphism. -/
def harmonicProjection0 (d : V →ₗ[ℂ] W) : V →ₗ[ℂ] V :=
  (H0 d).starProjection.toLinearMap

/- The harmonic degree-one projection as an actual endomorphism. -/
def harmonicProjection1 (d : V →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  (H1 d).starProjection.toLinearMap

/- Project to the range, invert the actual acyclic restriction, and include. -/
def contractingHomotopy (d : V →ₗ[ℂ] W) : W →ₗ[ℂ] V :=
  (A d).subtype.comp ((dA d).symm.toLinearMap.comp
    (B d).orthogonalProjection.toLinearMap)

/- `d h` is exactly the orthogonal projection onto the range. -/
theorem differential_contractingHomotopy (d : V →ₗ[ℂ] W) (w : W) :
    d (contractingHomotopy d w) = (B d).starProjection w := by
  change d ((dA d).symm ((B d).orthogonalProjection w) : V) =
    ((B d).orthogonalProjection w : W)
  exact congrArg (fun b : B d => (b : W))
    ((dA d).apply_symm_apply ((B d).orthogonalProjection w))

/- `h d` is exactly the orthogonal projection onto the kernel complement. -/
theorem contractingHomotopy_differential (d : V →ₗ[ℂ] W) (v : V) :
    contractingHomotopy d (d v) = (A d).starProjection v := by
  have hb : (B d).orthogonalProjection (d v) =
      dA d ((sourceDecomposition d v).snd) := by
    have hv : (⟨d v, ⟨v, rfl⟩⟩ : B d) =
        dA d ((sourceDecomposition d v).snd) := by
      apply Subtype.ext
      exact (differential_sourceCoordinate d v).symm
    rw [← hv]
    exact (B d).orthogonalProjection_mem_subspace_eq_self ⟨d v, ⟨v, rfl⟩⟩
  change ((dA d).symm ((B d).orthogonalProjection (d v)) : V) =
    (A d).starProjection v
  rw [hb, (dA d).symm_apply_apply]
  change (((H0 d).orthogonalDecomposition v).snd : V) =
    ((A d).orthogonalProjection v : V)
  rw [Submodule.snd_orthogonalDecomposition_apply]

/- The degree-zero contraction identity with the actual harmonic projection. -/
theorem contractingHomotopy_differential_add_harmonic (d : V →ₗ[ℂ] W) (v : V) :
    contractingHomotopy d (d v) + harmonicProjection0 d v = v := by
  rw [contractingHomotopy_differential]
  change (H0 d)ᗮ.starProjection v + (H0 d).starProjection v = v
  rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]

/- The degree-one contraction identity with the actual harmonic projection. -/
theorem differential_contractingHomotopy_add_harmonic (d : V →ₗ[ℂ] W) (w : W) :
    d (contractingHomotopy d w) + harmonicProjection1 d w = w := by
  rw [differential_contractingHomotopy]
  change (B d).starProjection w + (B d)ᗮ.starProjection w = w
  rw [Submodule.starProjection_orthogonal_val, add_comm, sub_add_cancel]

end ArithCoh.FiniteHermitian
