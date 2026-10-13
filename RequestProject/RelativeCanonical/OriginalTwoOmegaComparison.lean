module

public import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore
public import RequestProject.RelativeCanonical.OriginalArithmeticAdjunctionLine
public import RequestProject.RelativeCanonical.OriginalConormalIntrinsicAtlasCoherence
public import RequestProject.Mumford.OriginalFrameGaugeSheafCore
public import RequestProject.Mumford.OriginalS6NativeH0SheafIsoNaturalityCore

@[expose] public section

/-!
The actual original DRR omegaAdj and the checked intrinsic-conormal presentation
use the same immersion, cover and ambient pullback. This file compares their
real conormal frames. The normal determinant uses the inverse mixed-frame
multiplier, and the ambient tensor factor is the identity. No chart equality,
comparison scalar or isomorphism of the two omega sheaves is assumed.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Mumford.OriginalFrameSquare ArithCoh.Mumford.OriginalS6Divisor

namespace ArithCoh.Mumford.OriginalConormal.Comparison

section ActualNormalGauge
variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ} {ι : Type}
  (U : ι → X.Opens) (A B : ∀ i, ModuleRankFrameOn F (U i) n)

def joinedOpens : Bool × ι → X.Opens := fun k => U k.2
def joinedFrames : ∀ k, ModuleRankFrameOn F (joinedOpens U k) n :=
  fun k => if k.1 then B k.2 else A k.2

/-- The multiplier on the inverse-determinant line is forced by the two
actual frames of the same conormal sheaf, in the contravariant order. -/
def normalFrameGauge (i : ι) : Γ(X, U i) :=
  (frameTransitionMatrix (joinedOpens U) (joinedFrames U A B)
    (false, i) (true, i) (U i) le_rfl le_rfl).det

/-- The inverse determinant cocycles commute with the genuine mixed-frame
multiplier. This follows from composition of the actual frame matrices. -/
theorem normalFrameGauge_cocycle (i j : ι) :
    (normalDeterminantCocycle U B).transition i j *
        resO inf_le_right (normalFrameGauge U A B j) =
      resO inf_le_left (normalFrameGauge U A B i) *
        (normalDeterminantCocycle U A).transition i j := by
  let V := joinedOpens U
  let D := joinedFrames U A B
  let W := U i ⊓ U j
  change
    (frameTransitionMatrix V D (true,j) (true,i) W inf_le_right inf_le_left).det *
        resO inf_le_right
          (frameTransitionMatrix V D (false,j) (true,j) (U j) le_rfl le_rfl).det =
      resO inf_le_left
          (frameTransitionMatrix V D (false,i) (true,i) (U i) le_rfl le_rfl).det *
        (frameTransitionMatrix V D (false,j) (false,i) W inf_le_right inf_le_left).det
  rw [frameTransitionDet_res, frameTransitionDet_res]
  calc
    _ = (frameTransitionMatrix V D (false,j) (true,i) W inf_le_right inf_le_left).det := by
      rw [mul_comm, ← Matrix.det_mul, frameTransitionMatrix_comp]
    _ = _ := by
      rw [mul_comm, ← Matrix.det_mul, frameTransitionMatrix_comp]

/-- Reversing the two actual frames gives the literal inverse multiplier. -/
theorem normalFrameGauge_mul_reverse (i : ι) :
    normalFrameGauge U A B i * normalFrameGauge U B A i = 1 := by
  let V := joinedOpens U
  let D := joinedFrames U A B
  change
    (frameTransitionMatrix V D (false,i) (true,i) (U i) le_rfl le_rfl).det *
      (frameTransitionMatrix V D (true,i) (false,i) (U i) le_rfl le_rfl).det = 1
  rw [← Matrix.det_mul, frameTransitionMatrix_comp, frameTransitionMatrix_id,
    Matrix.det_one]

/-- A genuine isomorphism of the two inverse-determinant sheaves, built from
actual coordinate gauges on every open rather than equality of line classes. -/
def normalDeterminantSameCoverIso : normalDeterminantLine U A ≅ normalDeterminantLine U B where
  hom := chartGaugeSheafHom _ _ (normalFrameGauge U A B) (normalFrameGauge_cocycle U A B)
  inv := chartGaugeSheafHom _ _ (normalFrameGauge U B A) (normalFrameGauge_cocycle U B A)
  hom_inv_id := by
    ext W s
    apply ChartSec.ext'
    intro i
    change resO inf_le_right (normalFrameGauge U B A i) *
      (resO inf_le_right (normalFrameGauge U A B i) * s.1 i) = s.1 i
    rw [← mul_assoc, ← map_mul, normalFrameGauge_mul_reverse, map_one, one_mul]
  inv_hom_id := by
    ext W s
    apply ChartSec.ext'
    intro i
    change resO inf_le_right (normalFrameGauge U A B i) *
      (resO inf_le_right (normalFrameGauge U B A i) * s.1 i) = s.1 i
    rw [← mul_assoc, ← map_mul, normalFrameGauge_mul_reverse, map_one, one_mul]

/-- On the original chart unit, the actual normal-line comparison has precisely
its mixed-frame determinant coefficient. -/
theorem normalDeterminantSameCoverIso_chartUnit (i : ι) :
    (normalDeterminantSameCoverIso U A B).hom.app (U i)
      (chartUnitFrame (normalDeterminantCocycle U A) i) =
      normalFrameGauge U A B i • chartUnitFrame (normalDeterminantCocycle U B) i :=
  chartGaugeSheafHom_chartUnitFrame _ _ _ _ i

end ActualNormalGauge

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- Both determinant constructions are frames of the identical original
immersion conormal, and hence compare through its intrinsic exterior sheaf. -/
def originalConormalDeterminantIso :
    ArithCoh.Mumford.OriginalConormal.arithmeticConormalDeterminant C ≅
      ArithCoh.RelativeCanonical.arithmeticConormalDeterminant C :=
  arithmeticConormalChangeAtlas C
    (ArithCoh.RelativeCanonical.conormalCover C)
    (ArithCoh.RelativeCanonical.conormalCoordinates C) C.regularImmersion.cover

/-- The actual inverse-determinant comparison in the order required by omega. -/
def originalNormalDeterminantIso :
    ArithCoh.Mumford.OriginalConormal.arithmeticNormalDeterminant C ≅
      ArithCoh.RelativeCanonical.arithmeticNormalDeterminant C :=
  normalDeterminantSameCoverIso
    (ArithCoh.Mumford.OriginalConormal.conormalCover C)
    (ArithCoh.Mumford.OriginalConormal.conormalCoordinates C)
    (ArithCoh.RelativeCanonical.conormalCoordinates C)

/-- The missing actual two-omega attachment: the original DRR carrier is
reached by the real conormal-frame comparison and the identity ambient map. -/
def originalOmegaAdjIso :
    ArithCoh.Mumford.OriginalConormal.omegaAdj C ≅
      ArithCoh.RelativeCanonical.omegaAdj C :=
  sheafTensorIso (originalNormalDeterminantIso C)
    (Iso.refl (ArithCoh.Mumford.OriginalConormal.arithmeticAmbientCanonical C))

/-- The map on native degree-zero derived cohomology is exactly the map of
actual original sections induced by this same two-omega isomorphism. -/
theorem originalOmegaAdjIso_nativeH0
    (x : ArithCoh.Curves.HR (ArithCoh.Curves.baseHom C.f)
      (ArithCoh.Mumford.OriginalConormal.omegaAdj C) 0) :
    ArithCoh.DRR.Divisor.H0Sec (ArithCoh.Curves.baseHom C.f)
      (ArithCoh.RelativeCanonical.omegaAdj C)
      ((ArithCoh.PNCoh.HR_linearEquiv_of_iso (ArithCoh.Curves.baseHom C.f)
        (originalOmegaAdjIso C) 0) x) =
      (originalOmegaAdjIso C).hom.app ⊤
        (ArithCoh.DRR.Divisor.H0Sec (ArithCoh.Curves.baseHom C.f)
          (ArithCoh.Mumford.OriginalConormal.omegaAdj C) x) :=
  originalH0Sec_HRlinearIso_natural (ArithCoh.Curves.baseHom C.f)
    (originalOmegaAdjIso C) x

end ArithCoh.Mumford.OriginalConormal.Comparison
