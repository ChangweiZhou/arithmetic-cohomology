module

public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore
public import RequestProject.RelativeCanonical.ProductChartCocycleCore

/-! Exact original actual-frame geometry, isolated from broad S6 imports. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalFrameSquare

variable {X : Scheme.{0}} {F : X.Modules} {ι : Type}
  (U : ι → X.Opens)
  (A B : ∀ i, ModuleTrivialOn F (U i))

/-- Scalar induced by two ORIGINAL local sheaf frames of the SAME
line bundle on the SAME open. It is forced by applying one frame to
the inverse image of 1 under the other. -/
noncomputable def frameGauge (i : ι) : Γ(X, U i) :=
  lineTransition (A i) (B i) (U i) le_rfl le_rfl

/-- On every overlap, the gauge between two true frame families
intertwines their actual line cocycles.  The proof compares the SAME
section B_j^{-1}(1) in the A_i coordinates in two ways, rather than
postulating compatible scalar transition data. -/
theorem frameGauge_cocycle (i j : ι) :
    (lineFrameCocycle U A).transition i j *
      resO inf_le_right (frameGauge U A B j) =
    resO inf_le_left (frameGauge U A B i) *
      (lineFrameCocycle U B).transition i j := by
  let W : X.Opens := U i ⊓ U j
  let z : Γ(F, W) := ((B j).e W inf_le_right).symm 1
  have hzj : (B j).e W inf_le_right z = 1 := by
    exact LinearEquiv.apply_symm_apply _ _
  have hj : (A j).e W inf_le_right z =
      resO inf_le_right (frameGauge U A B j) := by
    calc
      (A j).e W inf_le_right z =
          lineTransition (A j) (B j) W inf_le_right inf_le_right *
            (B j).e W inf_le_right z :=
        lineTransition_apply (A j) (B j) W inf_le_right inf_le_right z
      _ = lineTransition (A j) (B j) W inf_le_right inf_le_right := by
        rw [hzj, mul_one]
      _ = resO inf_le_right (frameGauge U A B j) := by
        exact (lineTransition_res (A j) (B j)
          (U j) W le_rfl le_rfl inf_le_right).symm
  have hleft : (A i).e W inf_le_left z =
      (lineFrameCocycle U A).transition i j *
        resO inf_le_right (frameGauge U A B j) := by
    calc
      (A i).e W inf_le_left z =
          lineTransition (A i) (A j) W inf_le_left inf_le_right *
            (A j).e W inf_le_right z :=
        lineTransition_apply (A i) (A j) W inf_le_left inf_le_right z
      _ = (lineFrameCocycle U A).transition i j *
          resO inf_le_right (frameGauge U A B j) := by
        rw [hj]
        rfl
  have hbj : (B i).e W inf_le_left z =
      (lineFrameCocycle U B).transition i j := by
    calc
      (B i).e W inf_le_left z =
          lineTransition (B i) (B j) W inf_le_left inf_le_right *
            (B j).e W inf_le_right z :=
        lineTransition_apply (B i) (B j) W inf_le_left inf_le_right z
      _ = (lineFrameCocycle U B).transition i j := by
        rw [hzj, mul_one]
        rfl
  have hright : (A i).e W inf_le_left z =
      resO inf_le_left (frameGauge U A B i) *
        (lineFrameCocycle U B).transition i j := by
    calc
      (A i).e W inf_le_left z =
          lineTransition (A i) (B i) W inf_le_left inf_le_left *
            (B i).e W inf_le_left z :=
        lineTransition_apply (A i) (B i) W inf_le_left inf_le_left z
      _ = resO inf_le_left (frameGauge U A B i) *
          (lineFrameCocycle U B).transition i j := by
        rw [hbj]
        exact congrArg (fun t => t * (lineFrameCocycle U B).transition i j)
          (lineTransition_res (A i) (B i)
            (U i) W le_rfl le_rfl inf_le_left).symm
  exact hleft.symm.trans hright

/-- The square of the ORIGINAL overlap frame relation is the
coherence law for the genuine tensor-square chart cocycle.
There is no independent squared-line isomorphism or determinant
scalar in the statement or proof. -/
theorem frameGauge_square_cocycle (i j : ι) :
    (productChartCocycle (lineFrameCocycle U A)
      (lineFrameCocycle U A)).transition i j *
        (resO inf_le_right (frameGauge U A B j)) ^ 2 =
    (resO inf_le_left (frameGauge U A B i)) ^ 2 *
      (productChartCocycle (lineFrameCocycle U B)
        (lineFrameCocycle U B)).transition i j := by
  let x := (lineFrameCocycle U A).transition i j
  let y := (lineFrameCocycle U B).transition i j
  let p : Γ(X, U i ⊓ U j) := resO inf_le_left (frameGauge U A B i)
  let q : Γ(X, U i ⊓ U j) := resO inf_le_right (frameGauge U A B j)
  have h : x * q = p * y := frameGauge_cocycle U A B i j
  change (x * x) * q ^ 2 = p ^ 2 * (y * y)
  calc
    (x * x) * q ^ 2 = (x * q) ^ 2 := by ring
    _ = (p * y) ^ 2 := congrArg (fun z => z ^ 2) h
    _ = p ^ 2 * (y * y) := by ring

/-- For TWO actual sections of the ORIGINAL line sheaf, multiplying
their scalar coordinates under frame A has exactly the SQUARE of the
forced scalar transition from B to A.  This is the local content of
multiplication naturality for omega|E and omega²|E, not a condition on
arbitrary chart determinants. -/
theorem frameGauge_section_product (i : ι)
    (s t : Γ(F, U i)) :
    (A i).e (U i) le_rfl s * (A i).e (U i) le_rfl t =
      (frameGauge U A B i) ^ 2 *
        ((B i).e (U i) le_rfl s *
          (B i).e (U i) le_rfl t) := by
  rw [lineTransition_apply (A i) (B i) (U i) le_rfl le_rfl s,
    lineTransition_apply (A i) (B i) (U i) le_rfl le_rfl t]
  dsimp [frameGauge]
  ring

end ArithCoh.Mumford.OriginalFrameSquare
