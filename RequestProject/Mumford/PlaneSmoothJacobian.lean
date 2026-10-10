module

public import RequestProject.Mumford.PlaneSmoothResidue
public import RequestProject.Mumford.PrincipalConormalFrame
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Actual Jacobian Bézout coefficients from formal smoothness

For the actual plane quotient `A = R[u,v]/(F)`, formal smoothness splits the
actual conormal-to-differentials map. The kernel ideal is identified with the
actual principal equation ideal, whose conormal frame is proved from regularity
of `F`. Composing the splitting with the inverse frame gives an actual
`A`-linear functional taking `dF` to one. Its values on the actual coordinate
differentials are Bézout coefficients for the two actual partial derivatives.

No partial derivative is assumed to be a unit and no Jacobian identity or
residue equivalence is supplied as an input.
-/

@[expose] public section
noncomputable section

open KaehlerDifferential

namespace ArithCoh.Mumford.PlaneSmoothJacobian

open PlaneSmoothResidue

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : MulAction (PlaneRing R F) (PlaneRing R F) := Monoid.toMulAction _

/-- The kernel is computed from the actual quotient map. -/
theorem quotientKernel :
    RingHom.ker (algebraMap (Ambient R) (PlaneRing R F)) = Ideal.span {F} := by
  rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]

/-- Equality of actual ideals transports their actual conormal modules. -/
def cotangentCongr {P : Type*} [CommRing P] {I J : Ideal P} (h : I = J) :
    I.Cotangent ≃ₗ[P] J.Cotangent := by
  subst J
  exact LinearEquiv.refl _ _

theorem cotangentCongr_toCotangent {P : Type*} [CommRing P] {I J : Ideal P}
    (h : I = J) (x : I) :
    cotangentCongr h (I.toCotangent x) =
      J.toCotangent ⟨x.1, h ▸ x.2⟩ := by
  subst J
  rfl

/-- The actual equation, as an element of the kernel of the actual algebra map. -/
def kernelEquationElement : RingHom.ker (algebraMap (Ambient R) (PlaneRing R F)) :=
  ⟨F, algebraMap_equation R F⟩

variable [Algebra.FormallySmooth R (PlaneRing R F)]

/-- Formal smoothness supplies a splitting of the actual conormal differential map. -/
theorem existsCotangentRetraction :
    ∃ l : Forms R F →ₗ[Ambient R]
      (RingHom.ker (algebraMap (Ambient R) (PlaneRing R F))).Cotangent,
      l ∘ₗ kerCotangentToTensor R (Ambient R) (PlaneRing R F) = LinearMap.id := by
  apply (Algebra.FormallySmooth.iff_split_injection
    (R := R) (P := Ambient R) (A := PlaneRing R F) ?_).mp inferInstance
  rw [Ideal.Quotient.algebraMap_eq]
  exact Ideal.Quotient.mk_surjective

def cotangentRetraction : Forms R F →ₗ[Ambient R]
    (RingHom.ker (algebraMap (Ambient R) (PlaneRing R F))).Cotangent :=
  Classical.choose (existsCotangentRetraction R F)

theorem cotangentRetraction_leftInverse :
    cotangentRetraction R F ∘ₗ kerCotangentToTensor R (Ambient R) (PlaneRing R F) =
      LinearMap.id := Classical.choose_spec (existsCotangentRetraction R F)

variable (hF : F ∈ nonZeroDivisors (Ambient R))

/-- The actual conormal coordinate composed with the formally smooth splitting. -/
def dfFunctionalAmbient : Forms R F →ₗ[Ambient R] PlaneRing R F :=
  ((PrincipalConormalFrame.conormalFrame F hF).symm.toLinearMap.restrictScalars (Ambient R)) ∘ₗ
    (cotangentCongr (quotientKernel R F)).toLinearMap ∘ₗ cotangentRetraction R F

/-- Surjectivity of the actual quotient map proves that the functional is quotient-linear. -/
def dfFunctional : Forms R F →ₗ[PlaneRing R F] PlaneRing R F :=
  (dfFunctionalAmbient R F hF).extendScalarsOfSurjective (by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective)

/-- The functional is normalized on the actual differential of the actual equation. -/
theorem dfFunctional_df : dfFunctional R F hF (df R F) = 1 := by
  let c := (RingHom.ker (algebraMap (Ambient R) (PlaneRing R F))).toCotangent
    (kernelEquationElement R F)
  have hc : kerCotangentToTensor R (Ambient R) (PlaneRing R F) c = df R F := rfl
  have hl := DFunLike.congr_fun (cotangentRetraction_leftInverse R F) c
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hl
  change dfFunctionalAmbient R F hF (df R F) = 1
  rw [← hc]
  change (PrincipalConormalFrame.conormalFrame F hF).symm
    (cotangentCongr (quotientKernel R F)
      (cotangentRetraction R F (kerCotangentToTensor R (Ambient R) (PlaneRing R F) c))) = 1
  rw [hl]
  dsimp only [c]
  rw [cotangentCongr_toCotangent]
  change (PrincipalConormalFrame.conormalFrame F hF).symm
    (PrincipalConormalFrame.equationClass F) = 1
  rw [← PrincipalConormalFrame.conormalFrame_one F hF, LinearEquiv.symm_apply_apply]

def jacobianU : PlaneRing R F := dfFunctional R F hF (PlaneSmoothResidue.formsBasis R F 0)
def jacobianV : PlaneRing R F := dfFunctional R F hF (PlaneSmoothResidue.formsBasis R F 1)

/-- Actual Bézout coefficients are extracted from the actual split conormal sequence. -/
theorem jacobianBezout :
    jacobianU R F hF * partialCoordinate R F 0 +
      jacobianV R F hF * partialCoordinate R F 1 = 1 := by
  have h := congrArg (dfFunctional R F hF)
    ((PlaneSmoothResidue.formsBasis R F).sum_repr (df R F))
  simp only [Fin.sum_univ_two, map_add, LinearMap.map_smul, formsBasis_repr_df,
    dfFunctional_df, smul_eq_mul] at h
  simpa only [jacobianU, jacobianV, mul_comm] using h

include hF in
/-- Formal smoothness and a regular actual equation supply the Jacobian identity. -/
theorem existsJacobianBezout :
    ∃ u v : PlaneRing R F,
      u * partialCoordinate R F 0 + v * partialCoordinate R F 1 = 1 :=
  ⟨jacobianU R F hF, jacobianV R F hF, jacobianBezout R F hF⟩

end ArithCoh.Mumford.PlaneSmoothJacobian
