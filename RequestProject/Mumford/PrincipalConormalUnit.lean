module

public import RequestProject.Mumford.PrincipalConormalFrame

/-!
# Equation-unit descent in the actual Cartier conormal

A local equation of a Cartier divisor is defined only up to a unit.
This proves, in the ORIGINAL ideal cotangent I/I^2, that replacing f by
u*f multiplies its actual equation class by u, and that two changes
compose strictly. There is no abstract Mumford map, normal line, or
hypothesized sheaf comparison here.

This source awaits a focused Lean kernel compilation.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Mumford.PrincipalConormalUnit

open PrincipalConormalFrame

variable {A : Type*} [CommRing A]

/-- The actual principal ideals coincide under a unit equation change. -/
theorem equationIdeal_unit (f : A) (u : Aˣ) :
    EquationIdeal ((u : A) * f) = EquationIdeal f := by
  change Ideal.span {(u : A) * f} = Ideal.span {f}
  exact Ideal.span_singleton_mul_left_unit (Units.isUnit u) f

/-- The rescaled generator, regarded as an element of the ORIGINAL
ideal I=(f), rather than a newly asserted rank-one module. -/
def unitEquationElement (f : A) (u : Aˣ) : EquationIdeal f :=
  (u : A) • equationElement f

@[simp] theorem unitEquationElement_val (f : A) (u : Aˣ) :
    (unitEquationElement f u : A) = (u : A) * f := by
  rfl

/-- In the ACTUAL I/I² of the Cartier equation,
[uf] equals u times the original equation class [f]. -/
theorem unitEquationClass (f : A) (u : Aˣ) :
    (EquationIdeal f).toCotangent (unitEquationElement f u) =
      (u : A) • equationClass f := by
  change (EquationIdeal f).toCotangent ((u : A) • equationElement f) =
    (u : A) • (EquationIdeal f).toCotangent (equationElement f)
  exact map_smul (EquationIdeal f).toCotangent (u : A) (equationElement f)

/-- The very same original cotangent class, now expressed using the
ACTUAL quotient-ring scalar from A/(f). This follows from the already
kernel-checked `PrincipalConormalFrame.generatorMap_mk`, not from a new
chosen module isomorphism. -/
theorem unitEquationClass_quotient (f : A) (u : Aˣ) :
    (EquationIdeal f).toCotangent (unitEquationElement f u) =
      (Ideal.Quotient.mk (EquationIdeal f) (u : A)) • equationClass f := by
  calc
    (EquationIdeal f).toCotangent (unitEquationElement f u) =
        generatorMap f (Ideal.Quotient.mk (EquationIdeal f) (u : A)) :=
      (generatorMap_mk f (u : A)).symm
    _ = _ := rfl

/-- The genuine unit-inverse action recovers the original conormal
generator; no choice of rational or generic frame is needed. -/
theorem unitEquationClass_cancel (f : A) (u : Aˣ) :
    ((u⁻¹ : Aˣ) : A) •
      (EquationIdeal f).toCotangent (unitEquationElement f u) =
        equationClass f := by
  rw [unitEquationClass, smul_smul]
  simp

/-- The conormal cocycle is the ORIGINAL multiplication law for units,
not a separately imposed transition function. -/
theorem unitEquationClass_cocycle (f : A) (u v : Aˣ) :
    (EquationIdeal f).toCotangent (unitEquationElement f (u * v)) =
      (u : A) • ((v : A) • equationClass f) := by
  rw [unitEquationClass]
  change ((u * v : Aˣ) : A) • equationClass f =
    (u : A) • ((v : A) • equationClass f)
  rw [Units.val_mul, mul_smul]

/-- For a regular Cartier equation, the original frame identifies
this unit rescaling with the same literal conormal module. -/
theorem conormalFrame_unit_generator (f : A)
    (hf : f ∈ nonZeroDivisors A) (u : Aˣ) :
    (conormalFrame f hf).symm
        ((EquationIdeal f).toCotangent (unitEquationElement f u)) =
      (Ideal.Quotient.mk (EquationIdeal f) (u : A)) := by
  apply (conormalFrame f hf).injective
  rw [LinearEquiv.apply_symm_apply]
  change (EquationIdeal f).toCotangent (unitEquationElement f u) =
    generatorMap f (Ideal.Quotient.mk (EquationIdeal f) (u : A))
  rw [generatorMap_mk]
  rfl

end ArithCoh.Mumford.PrincipalConormalUnit
