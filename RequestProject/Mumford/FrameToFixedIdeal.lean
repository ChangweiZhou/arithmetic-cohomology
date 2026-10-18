module

public import RequestProject.Mumford.FrameTransitionScalarCore
public import Mathlib.LinearAlgebra.Span.Basic

/-! The literal frame/principal-span/fixed-submodule map used by the H4
transports, with its exact generator and full component-map naturality. -/

@[expose] public section
noncomputable section

namespace ArithCoh.Mumford.FiniteNormSquare

variable {R M X X' : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
  [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']

/-- The actual map into the fixed submodule, constructed from its genuine
frame and principal generator. The ideal equality only changes the subtype. -/
def frameToFixedIdeal (I : Submodule R M) (e : X ≃ₗ[R] R)
    (δ : M) (hδ : δ ≠ 0) (hI : I = Submodule.span R {δ}) : X ≃ₗ[R] I :=
  (e.trans (LinearEquiv.toSpanNonzeroSingleton R M δ hδ)).trans
    (LinearEquiv.ofEq I (Submodule.span R {δ}) hI).symm

@[simp] theorem frameToFixedIdeal_apply
    (I : Submodule R M) (e : X ≃ₗ[R] R)
    (δ : M) (hδ : δ ≠ 0) (hI : I = Submodule.span R {δ}) (x : X) :
    ((frameToFixedIdeal I e δ hδ hI x : I) : M) = e x • δ := by
  rfl

/-- The frame coefficient controls the original linear map on every vector. -/
theorem frameTransitionScalar_coordinate
    (e : X ≃ₗ[R] R) (e' : X' ≃ₗ[R] R) (u : X ≃ₗ[R] X') (x : X) :
    e' (u x) = e x * frameTransitionScalar e e' u := by
  have hx : x = e x • e.symm 1 := by
    apply e.injective
    simp
  conv_lhs => rw [hx]
  rw [map_smul, map_smul]
  rfl

/-- Full component-map naturality. Its scalar input is the genuine
reference-generator transition; no equality of transport maps is supplied. -/
theorem frameToFixedIdeal_naturality
    (I : Submodule R M) (e : X ≃ₗ[R] R) (e' : X' ≃ₗ[R] R)
    (u : X ≃ₗ[R] X') (δ δ' : M) (hδ : δ ≠ 0) (hδ' : δ' ≠ 0)
    (hI : I = Submodule.span R {δ}) (hI' : I = Submodule.span R {δ'})
    (hchange : δ = frameTransitionScalar e e' u • δ') :
    frameToFixedIdeal I e δ hδ hI =
      u.trans (frameToFixedIdeal I e' δ' hδ' hI') := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change e x • δ = e' (u x) • δ'
  rw [hchange, smul_smul, frameTransitionScalar_coordinate]

end ArithCoh.Mumford.FiniteNormSquare
