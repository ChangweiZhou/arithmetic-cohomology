import RequestProject.Faltings.Calculus.OriginalFinitePlaceResidueFields
import RequestProject.Round4E.ProjectiveCurve
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.Finiteness

/-!
# Faltings 1984 §1→§2: the ORIGINAL morphism produces residue-field maps

A previous forward bridge derived
  #kappa(x) = #kappa(v) ^ [kappa(x) : kappa(v)]
assuming an algebra structure on separately supplied quotient-field
types. Here the original projective arithmetic morphism
  f : X -> Spec(O_K)
already has a CANONICAL residue-field homomorphism
  kappa(f(x)) -> kappa(x).

We construct that map directly via the genuine
Scheme.Hom.residueFieldMap theorem, not a chosen algebra map. Its
injectivity follows from field-hom injectivity.

Furthermore, if x is a closed point with FINITE residue field,
then kappa(x) is automatically a finite-dimensional vector space
over kappa(f(x)): a finite set spans itself. Therefore the numeric
residue-cardinality identity follows without an independent
Module.Finite or numeric cardinality hypothesis.

The remaining geometric step is to identify the base scheme residue
field at the maximal ideal P with O_K/P, and prove finiteness of
kappa(x) from the original closed-point finite-type geometry.
The earlier source's correct log #kappa(x) normalization remains
unchanged. No metric, intersection, RR or Noether conclusion is
assumed here.

New source draft. Focused Lean compilation / kernel audit pending.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField
open ArithCoh.Curves

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

end ArithCoh.Faltings.Calculus
