import RequestProject.Faltings.Calculus.ForwardOriginalVerticalWeilPrimeSupport
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.BigOperators.Associated

/-!
# Faltings §2: Weil multiplicities are independent of local uniformizer representatives

A naive UFD factor list `f : Multiset A` depends on choices of
irreducible generators and units. The global Weil-divisor coefficient
must instead be the multiplicity of an ASSOCIATES CLASS.

Pinned Mathlib already proves:
- `UniqueFactorizationMonoid.factors_unique`:
  irreducible factorizations of associated elements are related
  factor-by-factor by the Associated relation;
- `Associates.rel_associated_iff_map_eq_map`:
  this relation is equality of their multisets of associates;
- `UniqueFactorizationMonoid.factors_rel_of_associated`:
  changing a uniformizer by a unit preserves its factor classes.

Here we expose these precise invariance statements and connect
them to the EXISTING actual Cartier intersection-length algebra.
Thus the local height-one prime coefficients are canonical as
ASSOCIATES classes, not arbitrary factor-index numbers.

This does NOT construct the global Weil divisor of X_v: the
remaining geometry is identifying the prime ideals of a local
surface stalk with global codimension-one points and transporting
their multiplicities across chart overlaps. Projective flatness
alone does not make the surface regular or UFD.

Lean source-only mathematical continuation.
-/

set_option autoImplicit false
noncomputable section

open ArithCoh.Mumford.SurfaceCartierIntersection

namespace ArithCoh.Faltings.Calculus

variable {A : Type*} [CommRing A] [IsDomain A]
  [UniqueFactorizationMonoid A]

/-- Canonical MULTISET of associates-classes of factors of a
nonzero original vertical uniformizer, independent of the
choice of each irreducible representative. -/
noncomputable def originalVerticalWeilLocalPrimeClasses (π : A) :
    Multiset (Associates A) :=
  (UniqueFactorizationMonoid.factors π).map Associates.mk

/-- A change of local uniformizer by a UNIT leaves the genuine
UFD Weil-prime classes with EXACT multiplicity invariant. -/
theorem originalVerticalWeilLocalPrimeClasses_associated
    {π π' : A} (h : Associated π π') :
    originalVerticalWeilLocalPrimeClasses π =
      originalVerticalWeilLocalPrimeClasses π' := by
  change
    (UniqueFactorizationMonoid.factors π).map Associates.mk =
      (UniqueFactorizationMonoid.factors π').map Associates.mk
  exact Associates.rel_associated_iff_map_eq_map.mp
    (UniqueFactorizationMonoid.factors_rel_of_associated h)

/-- The unique factorization theorem proves that any TWO
genuine irreducible local factorizations of associated vertical
uniformizers have EXACTLY the same multiset of irreducible
height-one prime CLASSES, including multiplicities.

This is a source of canonical Weil coefficients rather than
an assumption that the arithmetic intersection pairing has
a particular numerical value. -/
theorem originalVerticalWeil_irreducibleFactorClasses_unique
    (f g : Multiset A)
    (hf : ∀ t ∈ f, Irreducible t)
    (hg : ∀ t ∈ g, Irreducible t)
    (hprod : Associated f.prod g.prod) :
    f.map Associates.mk = g.map Associates.mk := by
  exact Associates.rel_associated_iff_map_eq_map.mp
    (UniqueFactorizationMonoid.factors_unique hf hg hprod)

/-- The actual Cartier intersection length with a fixed
horizontal equation is independent of the UNIT representative
of a local vertical Weil-prime factor.

This is proved from the already established invariant original
Cartier quotient ideal, not a supplied numeric equality. -/
theorem originalVerticalWeil_localCartierLength_associated
    (e : A) {t t' : A}
    (h : Associated t t') :
    finiteCartierIntersectionLength A e t =
      finiteCartierIntersectionLength A e t' := by
  obtain ⟨u : Aˣ, hu : t * (u : A) = t'⟩ := h
  calc
    finiteCartierIntersectionLength A e t =
        finiteCartierIntersectionLength A e ((u : A) * t) :=
      (finiteCartierIntersectionLength_unit_right A u e t).symm
    _ = finiteCartierIntersectionLength A e t' := by
      rw [mul_comm, hu]

end ArithCoh.Faltings.Calculus
