module

public import RequestProject.DRR.Divisor.CanonicalTensorSymmetry
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Original two-ideal multiplication: the exact coefficient tensor square

The original E/F kernel-inclusion exchange is ultimately the equality

    a * (b * n) = b * (a * n)

for actual sections a in the Cartier ideal I_E, b in the Cartier
ideal I_F, and n in the original line sheaf N.

We construct, for arbitrary ideals I,J of a commutative chart ring S
and ANY S-module P (in particular the original locally projective
line-coefficient module), the actual linear maps

  I ⊗_S (J ⊗_S P) → P,
  J ⊗_S (I ⊗_S P) → P.

The proved exchange is an equality of S-linear maps after the
CANONICAL `TensorProduct.leftComm`, not a Picard equality or a
chosen comparison scalar. The proof uses tensor extensionality and
commutativity of the original coefficient action. No global trivializing
generator of P is chosen.

The new `CanonicalTensorSymmetry` provides the original sheaf-level
swap with this same pure-tensor normalization. To conclude the actual
global `doubleTwistDownCommutes` injection square, still prove that
the ORIGINAL ideal-multiplication/sheafification charts identify
the full two-stage kernel inclusion with these sectionwise maps,
including their associator, and check that the previously
frame-defined double-twist iso equals the canonical one.
This source does not assert those missing geometric identifications.

Checked on 2026-10-14 by a focused `lake env lean` (no errors, no `sorry`)
after exposing the `leftComm` coercion in the final `simp only`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {S : Type*} [CommRing S]
  {P : Type*} [AddCommGroup P] [Module S P]

/-- The actual multiplication of a Cartier ideal section with an
arbitrary coefficient-module section, linearly extended from PURE
tensors. No choice of a free basis for P. -/
def idealCoefficientAction (I : Ideal S) : I ⊗[S] P →ₗ[S] P :=
  TensorProduct.lift
  { toFun := fun a =>
      { toFun := fun x => (a : S) • x
        map_add' := fun x y => smul_add _ _ _
        map_smul' := fun r x => by
          change (a : S) • (r • x) = r • ((a : S) • x)
          exact smul_comm _ _ _ }
    map_add' := fun a b => by
      ext x
      change (((a + b : I) : S) • x) = (a : S) • x + (b : S) • x
      simp only [Submodule.coe_add, add_smul]
    map_smul' := fun r a => by
      ext x
      change (((r • a : I) : S) • x) = r • ((a : S) • x)
      simpa only [Submodule.coe_smul, smul_eq_mul] using
        (mul_smul r (a : S) x) }

/-- Section-level normalization of the actual coefficient-ideal action. -/
@[simp] theorem idealCoefficientAction_tmul (I : Ideal S)
    (a : I) (x : P) :
    idealCoefficientAction (P := P) I (a ⊗ₜ[S] x) = (a : S) • x := rfl

/-- The ORIGINAL ordered two-ideal action by successive multiplication:
first J on P, then I. Both maps are the constructed module maps. -/
def orderedIdealCoefficientAction (I J : Ideal S) :
    I ⊗[S] (J ⊗[S] P) →ₗ[S] P :=
  (idealCoefficientAction (P := P) J).comp
    (idealCoefficientAction (P := J ⊗[S] P) I)

@[simp] theorem orderedIdealCoefficientAction_tmul
    (I J : Ideal S) (a : I) (b : J) (x : P) :
    orderedIdealCoefficientAction (P := P) I J
      (a ⊗ₜ[S] (b ⊗ₜ[S] x)) =
        (a : S) • ((b : S) • x) := by
  simp only [orderedIdealCoefficientAction, LinearMap.comp_apply,
    idealCoefficientAction_tmul, map_smul]

/-- Equality of both ORIGINAL coefficient-module multiplication paths,
after the actual tensor commutor. This is an equality of S-linear maps,
not an equality of determinant classes or of arbitrary chosen values. -/
theorem orderedIdealCoefficientAction_commutes
    (I J : Ideal S) :
    orderedIdealCoefficientAction (P := P) I J =
      (orderedIdealCoefficientAction (P := P) J I).comp
        (TensorProduct.leftComm S I J P).toLinearMap := by
  apply TensorProduct.ext_threefold'
  intro a b x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.leftComm_tmul,
    orderedIdealCoefficientAction_tmul]
  exact smul_comm (a : S) (b : S) x

end ArithCoh.DRR.Divisor
