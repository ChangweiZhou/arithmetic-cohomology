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

/-- Actual map of RESIDUE FIELDS induced by the arithmetic-surface
morphism. It is the already constructed Scheme.Hom.residueFieldMap,
not a free `RingHom` datum. -/
noncomputable def originalSurfaceResidueFieldMap
    (C : ProjectiveFlatRelativeCurve K) (x : C.X) :
    (Spec (CommRingCat.of (𝓞 K))).residueField (C.f x) →+*
      C.X.residueField x :=
  (C.f.residueFieldMap x).hom

/-- The map between the original base and surface residue fields is
injective, derived from the fact that both are fields. -/
theorem originalSurfaceResidueFieldMap_injective
    (C : ProjectiveFlatRelativeCurve K) (x : C.X) :
    Function.Injective (originalSurfaceResidueFieldMap C x) :=
  (originalSurfaceResidueFieldMap C x).injective

/-- Canonical field-extension algebra coming from the ACTUAL
scheme morphism; not a supplied Algebra typeclass. -/
noncomputable def originalSurfaceResidueFieldAlgebra
    (C : ProjectiveFlatRelativeCurve K) (x : C.X) :
    Algebra ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
      (C.X.residueField x) :=
  (originalSurfaceResidueFieldMap C x).toAlgebra

/-- Finite residue CARDINALITY of a closed surface point suffices
to produce the required finite-dimensional module over the
ACTUAL base residue field. No Module.Finite hypothesis is supplied.
The finite-spanning-set proof is independent of arithmetic RR. -/
theorem originalSurfaceResidueField_moduleFinite_of_finite
    (C : ProjectiveFlatRelativeCurve K) (x : C.X)
    (hFinite : Finite (C.X.residueField x)) :
    letI : Algebra
        ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
        (C.X.residueField x) :=
      originalSurfaceResidueFieldAlgebra C x
    Module.Finite
      ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
      (C.X.residueField x) := by
  letI : Algebra
      ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
      (C.X.residueField x) :=
    originalSurfaceResidueFieldAlgebra C x
  letI : Finite (C.X.residueField x) := hFinite
  classical
  letI : Fintype (C.X.residueField x) := Fintype.ofFinite _
  refine Module.Finite.of_fg_top ⟨Finset.univ, ?_⟩
  simpa only [Finset.coe_univ] using
    (Submodule.span_univ :
      Submodule.span
        ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
        (Set.univ : Set (C.X.residueField x)) = ⊤)

/-- The ORIGINAL scheme's canonical residue extension satisfies the
exact cardinality formula. This uses Mathlib's PINNED finite-vector-
space cardinality theorem, now instantiated by genuine geometry.
Only finiteness of the SURFACE residue field remains an input. -/
theorem originalSurfaceResidueField_card_pow_finrank
    (C : ProjectiveFlatRelativeCurve K) (x : C.X)
    (hFinite : Finite (C.X.residueField x)) :
    letI : Algebra
        ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
        (C.X.residueField x) :=
      originalSurfaceResidueFieldAlgebra C x
    Nat.card (C.X.residueField x) =
      Nat.card ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x)) ^
      Module.finrank
        ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
        (C.X.residueField x) := by
  letI : Algebra
      ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
      (C.X.residueField x) :=
    originalSurfaceResidueFieldAlgebra C x
  letI : Module.Finite
      ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
      (C.X.residueField x) :=
    originalSurfaceResidueField_moduleFinite_of_finite C x hFinite
  exact Module.natCard_eq_pow_finrank

end ArithCoh.Faltings.Calculus
