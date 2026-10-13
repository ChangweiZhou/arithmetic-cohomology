module

public import RequestProject.Archimedean.WentworthPlumbingHaarSewingIsometryCore
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Restrict

set_option autoImplicit false

/-!
# Finite rank-one determinant matrices under the actual plumbing sewing

This source-only candidate uses the original angleExchange Haar pullback,
not an assumed unitary or an arbitrary bounded correction. Its first lemma
establishes the full L2 involution directly from the actual A.E. pullback.
The adjoint then preserves every rank-one pairing matrix under sewing.
Consequently each finite determinant matrix used in a nuclear Fredholm
expansion is unchanged, including all finite principal subfamilies.

This does not define an infinite Fredholm determinant, prove convergence of
its expansion, or identify it with the original primed zeta determinant.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean.WentworthCircle MeasureTheory

private theorem compMeasurePreserving_twice
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (S : X → X) (hS : MeasurePreserving S mu mu)
    (hInv : Function.Involutive S) (g : X →ₘ[mu] ℂ) :
    (g.compMeasurePreserving S hS).compMeasurePreserving S hS = g := by
  induction g using AEEqFun.induction_on with
  | H g hg =>
    simp only [AEEqFun.compMeasurePreserving_mk]
    apply AEEqFun.mk_eq_mk.mpr
    exact Filter.Eventually.of_forall (fun x => congrArg g (hInv x))

/-- The actual measure-preserving plumbing pullback is an involution on
all original complex probability-Haar L2 data, including the zero mode. -/
theorem angleExchangeHaarIsometry_involutive (phi : Angle) (f : H) :
    angleExchangeHaarIsometry phi (angleExchangeHaarIsometry phi f) = f := by
  apply Subtype.ext
  change ((f.val.compMeasurePreserving (angleExchange phi)
      (angleExchange_measurePreserving phi)).compMeasurePreserving (angleExchange phi)
      (angleExchange_measurePreserving phi)) = f.val
  exact compMeasurePreserving_twice AddCircle.haarAddCircle
    (angleExchange phi) (angleExchange_measurePreserving phi)
    (angleExchange_involutive phi) f.val

/-- The original sewing adjoint preserves each literal rank-one pairing.
This is the entry used in finite nuclear/Fredholm determinant matrices. -/
theorem angleExchangeHaar_rankOne_pairing (phi : Angle) (u v : H) :
    inner ℂ ((angleExchangeHaarIsometry phi).toContinuousLinearMap.adjoint v)
      (angleExchangeHaarIsometry phi u) = inner ℂ v u := by
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ v
    (angleExchangeHaarIsometry phi (angleExchangeHaarIsometry phi u)) = _
  rw [angleExchangeHaarIsometry_involutive]

/-- All finite pairing determinants are invariant under actual physical
angular sewing. This also applies to any finite principal subfamily. -/
theorem angleExchangeHaar_finite_pairing_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (phi : Angle) (u v : ι → H) :
    Matrix.det (fun i j =>
      inner ℂ ((angleExchangeHaarIsometry phi).toContinuousLinearMap.adjoint (v i))
        (angleExchangeHaarIsometry phi (u j))) =
    Matrix.det (fun i j => inner ℂ (v i) (u j)) := by
  apply congrArg Matrix.det
  funext i j
  exact angleExchangeHaar_rankOne_pairing phi (u j) (v i)

/-- The identity-plus-finite-rank determinant matrix itself is unchanged.
This is a finite matrix statement; no infinite determinant is asserted. -/
theorem angleExchangeHaar_finite_fredholm_matrix_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (phi : Angle) (z : ℂ) (u v : ι → H) :
    Matrix.det (fun i j => (if i = j then (1 : ℂ) else 0) + z *
      inner ℂ ((angleExchangeHaarIsometry phi).toContinuousLinearMap.adjoint (v i))
        (angleExchangeHaarIsometry phi (u j))) =
    Matrix.det (fun i j => (if i = j then (1 : ℂ) else 0) + z *
      inner ℂ (v i) (u j)) := by
  apply congrArg Matrix.det
  funext i j
  rw [angleExchangeHaar_rankOne_pairing]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
