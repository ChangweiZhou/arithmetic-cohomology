module

public import RequestProject.RelativeCanonical.ExteriorFrameTransition
public import RequestProject.RelativeCanonical.ListConormalBasis

/-!
# Equation-normalized dual conormal frames

These are identities in the actual dual of the top exterior power. They fix
the normalization and the inverse-determinant convention needed by the local
regular-immersion comparison. No Ext group or resolution comparison is assumed
or defined here.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The actual functional taking the ordered basis wedge to one. -/
def normalizedDualGenerator {n : ℕ} (b : Module.Basis (Fin n) R M) :
    Module.Dual R (⋀[R]^n M) :=
  (dualDeterminantFrame b).symm 1

@[simp] theorem dualDeterminantFrame_normalizedDualGenerator {n : ℕ}
    (b : Module.Basis (Fin n) R M) :
    dualDeterminantFrame b (normalizedDualGenerator b) = 1 :=
  (dualDeterminantFrame b).apply_symm_apply 1

/-- Evaluation of the normalized functional is precisely the determinant
coordinate already constructed in S5B. -/
@[simp] theorem normalizedDualGenerator_apply {n : ℕ}
    (b : Module.Basis (Fin n) R M) (v : ⋀[R]^n M) :
    normalizedDualGenerator b v = determinantFrame b v := by
  rw [determinantFrame_evaluation b, dualDeterminantFrame_normalizedDualGenerator, one_mul]

@[simp] theorem normalizedDualGenerator_ιMulti {n : ℕ}
    (b : Module.Basis (Fin n) R M) (m : Fin n → M) :
    normalizedDualGenerator b (exteriorPower.ιMulti R n m) = b.det m := by
  rw [normalizedDualGenerator_apply, determinantFrame_ιMulti]

@[simp] theorem normalizedDualGenerator_ιMulti_self {n : ℕ}
    (b : Module.Basis (Fin n) R M) :
    normalizedDualGenerator b (exteriorPower.ιMulti R n b) = 1 := by
  rw [normalizedDualGenerator_apply, determinantFrame_ιMulti_self]

/-- The top exterior generator has exactly the recorded equation order. -/
theorem determinantFrame_symm_one {n : ℕ} (b : Module.Basis (Fin n) R M) :
    (determinantFrame b).symm 1 = exteriorPower.ιMulti R n b := by
  apply (determinantFrame b).injective
  rw [LinearEquiv.apply_symm_apply, determinantFrame_ιMulti_self]

/-- A functional on the top exterior power is fixed by its value on the
ordered basis wedge; this is useful for normalizing a genuine top Ext map. -/
theorem dualDeterminant_ext {n : ℕ} (b : Module.Basis (Fin n) R M)
    {φ ψ : Module.Dual R (⋀[R]^n M)}
    (h : φ (exteriorPower.ιMulti R n b) = ψ (exteriorPower.ιMulti R n b)) : φ = ψ := by
  apply (dualDeterminantFrame b).injective
  simpa only [dualDeterminantFrame_apply, determinantFrame_symm_one] using h

theorem eq_normalizedDualGenerator_iff {n : ℕ}
    (b : Module.Basis (Fin n) R M) (φ : Module.Dual R (⋀[R]^n M)) :
    φ = normalizedDualGenerator b ↔ φ (exteriorPower.ιMulti R n b) = 1 := by
  constructor
  · intro h
    rw [h, normalizedDualGenerator_ιMulti_self]
  · intro h
    apply dualDeterminant_ext b
    rw [normalizedDualGenerator_ιMulti_self]
    exact h

/-- Dual coordinates use the reverse change-of-frame matrix. In the S5B
convention `b.toMatrix c` sends c-coordinates to b-coordinates. -/
theorem dualDeterminantFrame_change_basis {n : ℕ}
    (b c : Module.Basis (Fin n) R M) (φ : Module.Dual R (⋀[R]^n M)) :
    dualDeterminantFrame b φ = (c.toMatrix b).det * dualDeterminantFrame c φ := by
  calc
    dualDeterminantFrame b φ = φ ((determinantFrame b).symm 1) := rfl
    _ = dualDeterminantFrame c φ * determinantFrame c ((determinantFrame b).symm 1) :=
      determinantFrame_evaluation c φ _
    _ = _ := by
      rw [determinantFrame_change_basis c b, LinearEquiv.apply_symm_apply,
        mul_one, mul_comm]

/-- The normalized dual generators satisfy the matching inverse-determinant
law. This is an equality of actual linear functionals, not scalar symbols. -/
theorem normalizedDualGenerator_change_basis {n : ℕ}
    (b c : Module.Basis (Fin n) R M) :
    normalizedDualGenerator c = (c.toMatrix b).det • normalizedDualGenerator b := by
  apply LinearMap.ext
  intro v
  change normalizedDualGenerator c v = (c.toMatrix b).det * normalizedDualGenerator b v
  rw [normalizedDualGenerator_apply, normalizedDualGenerator_apply]
  exact determinantFrame_change_basis c b v

/-- Every actual top functional is its normalized coordinate times the
normalized generator. -/
theorem dual_eq_coordinate_smul_generator {n : ℕ}
    (b : Module.Basis (Fin n) R M) (φ : Module.Dual R (⋀[R]^n M)) :
    φ = dualDeterminantFrame b φ • normalizedDualGenerator b := by
  apply LinearMap.ext
  intro v
  change φ v = dualDeterminantFrame b φ * normalizedDualGenerator b v
  rw [normalizedDualGenerator_apply]
  exact determinantFrame_evaluation b φ v

/-- The top dual of an actual linear comparison map is multiplication by its
determinant. No invertibility of the comparison matrix is needed here, so this
also applies before passing a regular-equation comparison to the quotient. -/
theorem normalizedDualGenerator_comp_exteriorPower {n : ℕ}
    (b : Module.Basis (Fin n) R M) (f : M →ₗ[R] M) :
    (normalizedDualGenerator b).comp (exteriorPower.map n f) =
      (LinearMap.toMatrix b b f).det • normalizedDualGenerator b := by
  apply LinearMap.ext
  intro v
  change normalizedDualGenerator b (exteriorPower.map n f v) =
    (LinearMap.toMatrix b b f).det * normalizedDualGenerator b v
  rw [normalizedDualGenerator_apply, normalizedDualGenerator_apply]
  exact determinantFrame_map b f v

/-- The scalar coordinate of an arbitrary top functional under precomposition
by the genuine top-exterior comparison. -/
theorem dualDeterminantFrame_comp_exteriorPower {n : ℕ}
    (b : Module.Basis (Fin n) R M) (f : M →ₗ[R] M)
    (φ : Module.Dual R (⋀[R]^n M)) :
    dualDeterminantFrame b (φ.comp (exteriorPower.map n f)) =
      (LinearMap.toMatrix b b f).det * dualDeterminantFrame b φ := by
  change φ (exteriorPower.map n f ((determinantFrame b).symm 1)) = _
  rw [determinantFrame_evaluation b, determinantFrame_map,
    LinearEquiv.apply_symm_apply, mul_one, mul_comm]

section Equations

variable {B : Type*} [CommRing B]

/-- The regular equations give a canonical normalized functional on the
actual conormal determinant of their actual quotient. -/
def equationDualGenerator (rs : List B)
    (h : RingTheory.Sequence.IsWeaklyRegular B rs) :
    Module.Dual (B ⧸ Ideal.ofList rs)
      (⋀[B ⧸ Ideal.ofList rs]^rs.length (Ideal.ofList rs).Cotangent) :=
  normalizedDualGenerator (listConormalBasis rs h)

@[simp] theorem equationDualGenerator_normalization (rs : List B)
    (h : RingTheory.Sequence.IsWeaklyRegular B rs) :
    equationDualGenerator rs h
      (exteriorPower.ιMulti (B ⧸ Ideal.ofList rs) rs.length (listConormalBasis rs h)) = 1 :=
  normalizedDualGenerator_ιMulti_self _

/-- The target normalization uniquely determines the conormal functional.
An RI comparison must still construct its source and prove it has this value. -/
theorem eq_equationDualGenerator_iff (rs : List B)
    (h : RingTheory.Sequence.IsWeaklyRegular B rs)
    (φ : Module.Dual (B ⧸ Ideal.ofList rs)
      (⋀[B ⧸ Ideal.ofList rs]^rs.length (Ideal.ofList rs).Cotangent)) :
    φ = equationDualGenerator rs h ↔
      φ (exteriorPower.ιMulti (B ⧸ Ideal.ofList rs) rs.length (listConormalBasis rs h)) = 1 :=
  eq_normalizedDualGenerator_iff _ φ

end Equations

end ArithCoh.SerreLambda
