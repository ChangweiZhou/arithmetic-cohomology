module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Pull the usual complex Hermitian metric back along a genuine linear
coordinate equivalence. The original carrier, addition, and scalar action
are retained. These are constructors, not globally competing instances. -/

@[expose] public noncomputable section

namespace ArithCoh.FiniteHermitian

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The induced norm is literally the norm of the actual coordinate. -/
def complexCoordinateNormedAddCommGroup (e : V ≃ₗ[ℂ] ℂ) : NormedAddCommGroup V :=
  NormedAddCommGroup.induced V ℂ e.toLinearMap e.injective

/-- The coordinate inner product is compatible with that same induced norm. -/
def complexCoordinateInnerProductSpace (e : V ≃ₗ[ℂ] ℂ) :
    letI := complexCoordinateNormedAddCommGroup e
    InnerProductSpace ℂ V :=
  letI := complexCoordinateNormedAddCommGroup e
  { NormedSpace.induced ℂ V ℂ e.toLinearMap with
    inner x y := inner ℂ (e x) (e y)
    norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) (e x)
    conj_inner_symm x y :=
      (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).conj_inner_symm (e x) (e y)
    add_left x y z := by
      simpa only [map_add] using
        (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).add_left (e x) (e y) (e z)
    smul_left x y r := by
      simpa only [map_smul] using
        (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).smul_left (e x) (e y) r }

end ArithCoh.FiniteHermitian
