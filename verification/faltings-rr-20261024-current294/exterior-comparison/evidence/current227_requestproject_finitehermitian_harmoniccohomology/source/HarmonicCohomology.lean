module

public import RequestProject.FiniteHermitian.HarmonicDecomposition
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.LinearAlgebra.Projection

/-!
# The actual finite cokernel and its harmonic representatives

For the supplied finite-dimensional complex Hermitian differential `d`, the
degree-one cohomology is the original quotient `W / range d`. Its equivalence
with the actual orthogonal complement is constructed from the orthogonal
splitting, rather than assumed. On quotient classes it is the orthogonal
projection, and its inverse is the original quotient map on harmonic vectors.
The equivalence preserves the standard quotient norm.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.FiniteHermitian

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- Degree-one cohomology, as the actual quotient by the range, is linearly
equivalent to its actual harmonic representatives. -/
def cokernelHarmonicEquiv (d : V →ₗ[ℂ] W) :
    (W ⧸ LinearMap.range d) ≃ₗ[ℂ] H1 d :=
  (B d).quotientEquivOfIsCompl (H1 d)
    (B d).isCompl_orthogonal_of_hasOrthogonalProjection

/-- A harmonic vector is sent back to its original quotient class. -/
@[simp] theorem cokernelHarmonicEquiv_symm_apply (d : V →ₗ[ℂ] W) (h : H1 d) :
    (cokernelHarmonicEquiv d).symm h =
      (Submodule.Quotient.mk (h : W) : W ⧸ LinearMap.range d) := rfl

/-- The harmonic representative of `[w]` is the actual orthogonal projection
of `w` onto the orthogonal complement of the range. -/
@[simp] theorem cokernelHarmonicEquiv_apply_mk (d : V →ₗ[ℂ] W) (w : W) :
    cokernelHarmonicEquiv d (Submodule.Quotient.mk w) =
      (H1 d).orthogonalProjection w := by
  apply (cokernelHarmonicEquiv d).symm.injective
  rw [(cokernelHarmonicEquiv d).symm_apply_apply,
    cokernelHarmonicEquiv_symm_apply]
  apply (Submodule.Quotient.eq (B d)).2
  change w - (B d)ᗮ.starProjection w ∈ B d
  rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
  exact (B d).starProjection_apply_mem w

/-- In the ambient target this is exactly the harmonic endomorphism already
defined by the finite Hermitian contraction. -/
@[simp] theorem coe_cokernelHarmonicEquiv_apply_mk (d : V →ₗ[ℂ] W) (w : W) :
    (cokernelHarmonicEquiv d (Submodule.Quotient.mk w) : W) =
      harmonicProjection1 d w := by
  rw [cokernelHarmonicEquiv_apply_mk]
  rfl

/-- Norm preservation uses the standard quotient norm: projection is
contractive, and the harmonic representative itself represents the class. -/
theorem norm_cokernelHarmonicEquiv (d : V →ₗ[ℂ] W)
    (q : W ⧸ LinearMap.range d) : ‖cokernelHarmonicEquiv d q‖ = ‖q‖ := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨w, hw, hwNorm⟩ := Submodule.Quotient.norm_mk_lt q hε
    calc
      ‖cokernelHarmonicEquiv d q‖ = ‖(H1 d).orthogonalProjection w‖ := by
        rw [← hw, cokernelHarmonicEquiv_apply_mk]
      _ ≤ ‖w‖ := (H1 d).norm_orthogonalProjection_apply_le w
      _ ≤ ‖q‖ + ε := hwNorm.le
  · have hq :
        (Submodule.Quotient.mk (cokernelHarmonicEquiv d q : W) :
          W ⧸ LinearMap.range d) = q :=
        (cokernelHarmonicEquiv d).symm_apply_apply q
    have hle := Submodule.Quotient.norm_mk_le (LinearMap.range d)
      (cokernelHarmonicEquiv d q : W)
    rw [hq] at hle
    exact hle

/-- The actual cokernel and harmonic subspace are isometrically equivalent
for the standard quotient norm. -/
def cokernelHarmonicIsometry (d : V →ₗ[ℂ] W) :
    (W ⧸ LinearMap.range d) ≃ₗᵢ[ℂ] H1 d :=
  { cokernelHarmonicEquiv d with
    norm_map' := norm_cokernelHarmonicEquiv d }

@[simp] theorem cokernelHarmonicIsometry_apply_mk (d : V →ₗ[ℂ] W) (w : W) :
    cokernelHarmonicIsometry d (Submodule.Quotient.mk w) =
      (H1 d).orthogonalProjection w :=
  cokernelHarmonicEquiv_apply_mk d w

@[simp] theorem cokernelHarmonicIsometry_symm_apply (d : V →ₗ[ℂ] W) (h : H1 d) :
    (cokernelHarmonicIsometry d).symm h =
      (Submodule.Quotient.mk (h : W) : W ⧸ LinearMap.range d) := rfl

end ArithCoh.FiniteHermitian

