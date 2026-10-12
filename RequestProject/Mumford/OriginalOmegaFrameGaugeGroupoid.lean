module

public import RequestProject.Mumford.OriginalOmegaFrameSectionTransport

/-!
# Original line-frame gauge groupoid: identity, composition, inverses

The original Mumford finite-divisor determinant/norm comparison must
remain invariant when a third affine trivialization is inserted.
This module proves that the normalization scalars are an actual
GROUPoid of changes of frames of ONE sheaf, not independent choices.

Given three real frame families A, B, D of the SAME original invertible
module sheaf F over a fixed cover U, the constructed coefficients
satisfy exactly

    u_AA = 1,
    u_AD = u_AB * u_BD,
    u_AB * u_BA = 1.

They therefore define genuine unit sections and their squares satisfy
the matching tensor-square composition. The identities are derived
solely from the original local linear equivalences and their
`lineTransition_apply` lemma.

This settles the *same-cover scalar groupoid* ingredient of norm
descent. It does not automatically prove multiplication coherence
between DIFFERENT affine covers, nor the original global Mumford
isomorphism or DRR metric comparison.

Source candidate; no Lean compilation or axiom audit was performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.Mumford.OriginalFrameSquare

variable {X : Scheme.{0}} {F : X.Modules} {ι : Type}
  (U : ι → X.Opens)

/-- The gauge from a true local frame to ITSELF is the unit section.
No generic-fibre rescaling or passage to the Picard group is involved. -/
@[simp] theorem frameGauge_self
    (A : ∀ i, ModuleTrivialOn F (U i)) (i : ι) :
    frameGauge U A A i = 1 := by
  unfold frameGauge lineTransition
  exact LinearEquiv.apply_symm_apply _ _

/-- Inserting an intermediate REAL local frame B multiplies gauge
coefficients, as an equality in the original structure-sheaf ring.
This is derived from `lineTransition_apply` on D_i^{-1}(1). -/
theorem frameGauge_trans
    (A B D : ∀ i, ModuleTrivialOn F (U i)) (i : ι) :
    frameGauge U A D i =
      frameGauge U A B i * frameGauge U B D i := by
  let W : X.Opens := U i
  let z : Γ(F, W) := ((D i).e W le_rfl).symm 1
  have hz : (D i).e W le_rfl z = 1 :=
    LinearEquiv.apply_symm_apply _ _
  have hb : (B i).e W le_rfl z = frameGauge U B D i := by
    calc
      (B i).e W le_rfl z =
          lineTransition (B i) (D i) W le_rfl le_rfl *
            (D i).e W le_rfl z :=
        lineTransition_apply (B i) (D i) W le_rfl le_rfl z
      _ = frameGauge U B D i := by
        rw [hz, mul_one]
        rfl
  have ha := lineTransition_apply (A i) (B i)
    W le_rfl le_rfl z
  rw [hb] at ha
  change (A i).e W le_rfl z =
    frameGauge U A B i * frameGauge U B D i at ha
  exact ha

/-- Reversing the original frame change gives its MULTIPLICATIVE
inverse. It follows from groupoid composition, not an additional
assumed unit or a chosen generic frame. -/
theorem frameGauge_mul_reverse
    (A B : ∀ i, ModuleTrivialOn F (U i)) (i : ι) :
    frameGauge U A B i * frameGauge U B A i = 1 := by
  calc
    frameGauge U A B i * frameGauge U B A i =
        frameGauge U A A i := (frameGauge_trans U A B A i).symm
    _ = 1 := frameGauge_self U A i

/-- The coefficient defined by two actual invertible SHEAF frames
is itself an honest unit in the original structure sheaf. -/
theorem frameGauge_isUnit
    (A B : ∀ i, ModuleTrivialOn F (U i)) (i : ι) :
    IsUnit (frameGauge U A B i) := by
  let u := frameGauge U A B i
  let v := frameGauge U B A i
  have huv : u * v = 1 := frameGauge_mul_reverse U A B i
  have hvu : v * u = 1 := by
    rw [mul_comm]
    exact huv
  exact ⟨Units.mk u v huv hvu, rfl⟩

/-- Exactly the same triple-frame composition holds with exponent TWO,
which is the geometric transition weight of omega-squared. -/
theorem frameGauge_squared_trans
    (A B D : ∀ i, ModuleTrivialOn F (U i)) (i : ι) :
    (frameGauge U A D i) ^ 2 =
      (frameGauge U A B i) ^ 2 *
        (frameGauge U B D i) ^ 2 := by
  rw [frameGauge_trans U A B D i, mul_pow]

end ArithCoh.Mumford.OriginalFrameSquare
