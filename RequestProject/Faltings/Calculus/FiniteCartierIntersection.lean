module

public import RequestProject.Mumford.SurfaceCartierIntersection
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Span

/-!
# Faltings 1984, §2: local finite intersection multiplicity of Cartier divisors

For two local Cartier equations `f`, `g`, the actual intersection algebra is
`A/(f,g)`, already constructed in `SurfaceCartierIntersection`.

The local finite intersection multiplicity is its *module length* over the
ambient local ring, not a separately supplied symmetric bilinear pairing.
The theorems below establish exchange of the divisors and invariance under
changes of Cartier equations by local units and by elementary generators.
They can be specialized literally to the stalk of the original arithmetic
surface at an intersection point.

The value is in `ℕ∞` until finite length of the geometric local intersection
is established; finiteness and the global sum weighted by log(q_v) remain
independent obligations. Nothing here asserts the §2 global pairing.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Mumford.SurfaceCartierIntersection

variable (A : Type*) [CommRing A]

/-- The actual local two-Cartier intersection quotient, not an abstract
intersection number. -/
abbrev finiteCartierIntersectionAlgebra (f g : A) : Type _ :=
  IntersectionRing A f g

/-- The source-defined local multiplicity `length_A A/(f,g)`. The value
may be `⊤` until the proper-intersection finite-length theorem is supplied. -/
noncomputable def finiteCartierIntersectionLength (f g : A) : ℕ∞ :=
  Module.length A (finiteCartierIntersectionAlgebra A f g)

/-- The ideal of an actual two-Cartier intersection does not depend on the
order of its defining equations. -/
theorem finiteCartierIntersectionIdeal_swap (f g : A) :
    intersectionIdeal A f g = intersectionIdeal A g f :=
  Ideal.span_pair_comm

/-- An actual equivalence of the two quotient *algebras*; this identifies
both local intersection schemes via their shared quotient ideal. -/
noncomputable def finiteCartierIntersectionSwap (f g : A) :
    finiteCartierIntersectionAlgebra A f g ≃ₐ[A]
      finiteCartierIntersectionAlgebra A g f :=
  Ideal.quotientEquivAlgOfEq A (finiteCartierIntersectionIdeal_swap A f g)

@[simp] theorem finiteCartierIntersectionSwap_mk (f g a : A) :
    finiteCartierIntersectionSwap A f g
      (Ideal.Quotient.mk (intersectionIdeal A f g) a) =
        Ideal.Quotient.mk (intersectionIdeal A g f) a :=
  Ideal.quotientEquivAlgOfEq_mk A (finiteCartierIntersectionIdeal_swap A f g) a

/-- Local Cartier divisors have zero finite intersection exactly when the
actual intersection quotient vanishes, i.e. their two equations generate the
unit ideal. The statement detects disjointness *at the stalk*, not by an
arbitrary numeric intersection pairing. -/
theorem finiteCartierIntersectionLength_eq_zero_iff (f g : A) :
    finiteCartierIntersectionLength A f g = 0 ↔
      intersectionIdeal A f g = ⊤ := by
  change Module.length A (A ⧸ intersectionIdeal A f g) = 0 ↔
    intersectionIdeal A f g = ⊤
  exact (Module.length_eq_zero_iff).trans Ideal.Quotient.subsingleton_iff

/-- The complementary criterion: a genuine nonempty local intersection has
strictly positive (possibly infinite) local multiplicity. -/
theorem finiteCartierIntersectionLength_pos_iff (f g : A) :
    0 < finiteCartierIntersectionLength A f g ↔
      intersectionIdeal A f g ≠ ⊤ := by
  change 0 < Module.length A (A ⧸ intersectionIdeal A f g) ↔
    intersectionIdeal A f g ≠ ⊤
  exact (Module.length_pos_iff).trans Ideal.Quotient.nontrivial_iff

/-- Exchange invariance of *actual module lengths*. This is the local
finite-place symmetry needed for the arithmetic intersection pairing. -/
theorem finiteCartierIntersectionLength_swap (f g : A) :
    finiteCartierIntersectionLength A f g =
      finiteCartierIntersectionLength A g f :=
  (finiteCartierIntersectionSwap A f g).toLinearEquiv.length_eq

/-- The intersection multiplicity depends only on the actual two-generator
ideal, so subsequent local-frame identities can be proved at ideal level. -/
theorem finiteCartierIntersectionLength_congr
    {f g f' g' : A}
    (h : intersectionIdeal A f g = intersectionIdeal A f' g') :
    finiteCartierIntersectionLength A f g =
      finiteCartierIntersectionLength A f' g' :=
  (Ideal.quotientEquivAlgOfEq A h).toLinearEquiv.length_eq

/-- The restriction of the Cartier equation `g` to the genuine divisor
`V(f)` has cokernel exactly the scheme-theoretic intersection algebra.

This is derived from the original two-Cartier short complex, including its
proved exactness; no isomorphism between a fictional pairing and a norm line
is introduced. This is the finite arithmetic content of restricting one
Cartier divisor to another. -/
noncomputable def finiteCartierRestrictionCokerEquiv (f g : A) :
    (FirstRing A f ⧸ LinearMap.range (secondMultiplication A f g)) ≃ₗ[A]
      finiteCartierIntersectionAlgebra A f g := by
  have hker : LinearMap.range (secondMultiplication A f g) =
      LinearMap.ker (intersectionProjection A f g) := by
    have he := (secondModuleRow_exact A f g).moduleCat_range_eq_ker
    change LinearMap.range (secondMultiplication A f g) =
      LinearMap.ker (intersectionProjection A f g) at he
    exact he
  have hsurj : Function.Surjective (intersectionProjection A f g) := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk (firstIdeal A f) x, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    ((intersectionProjection A f g).quotKerEquivOfSurjective hsurj)

/-- The *actual restriction cokernels* agree under exchange of the
divisors, not just their lengths. This is a canonical composite of the two
proved quotient-to-intersection maps and the equation-swap algebra map. -/
noncomputable def finiteCartierRestrictionCokerSwap (f g : A) :
    (FirstRing A f ⧸ LinearMap.range (secondMultiplication A f g)) ≃ₗ[A]
      (FirstRing A g ⧸ LinearMap.range (secondMultiplication A g f)) :=
  (finiteCartierRestrictionCokerEquiv A f g).trans
    ((finiteCartierIntersectionSwap A f g).toLinearEquiv.trans
      (finiteCartierRestrictionCokerEquiv A g f).symm)

/-- The local finite multiplicity is the length of the ACTUAL restriction
cokernel of `g` on the first Cartier divisor `V(f)`. -/
theorem finiteCartierIntersectionLength_eq_restrictionCoker (f g : A) :
    finiteCartierIntersectionLength A f g =
      Module.length A (FirstRing A f ⧸ LinearMap.range (secondMultiplication A f g)) :=
  (finiteCartierRestrictionCokerEquiv A f g).length_eq.symm

/-- Reversing the two Cartier restrictions gives exactly the same cokernel
length, not merely a formally stipulated symmetric intersection form. -/
theorem finiteCartierRestrictionCokerLength_swap (f g : A) :
    Module.length A (FirstRing A f ⧸ LinearMap.range (secondMultiplication A f g)) =
    Module.length A (FirstRing A g ⧸ LinearMap.range (secondMultiplication A g f)) := by
  rw [← finiteCartierIntersectionLength_eq_restrictionCoker,
    ← finiteCartierIntersectionLength_eq_restrictionCoker]
  exact finiteCartierIntersectionLength_swap A f g

/-- Replacing a local Cartier equation by a unit multiple does not change
the *scheme-theoretic* intersection ideal. -/
theorem finiteCartierIntersectionIdeal_unit_left (u : Aˣ) (f g : A) :
    intersectionIdeal A ((u : A) * f) g = intersectionIdeal A f g := by
  change Ideal.span {((u : A) * f), g} = Ideal.span {f, g}
  rw [Ideal.span_insert, Ideal.span_insert]
  rw [Ideal.span_singleton_mul_left_unit u.isUnit]

/-- The symmetric statement for changes of the other Cartier frame. -/
theorem finiteCartierIntersectionIdeal_unit_right (u : Aˣ) (f g : A) :
    intersectionIdeal A f ((u : A) * g) = intersectionIdeal A f g := by
  calc
    _ = intersectionIdeal A ((u : A) * g) f := finiteCartierIntersectionIdeal_swap A _ _
    _ = intersectionIdeal A g f := finiteCartierIntersectionIdeal_unit_left A u g f
    _ = intersectionIdeal A f g := finiteCartierIntersectionIdeal_swap A g f

/-- An elementary change of the first local Cartier equation preserves the
actual intersection scheme, even though it is not simply unit scaling. -/
theorem finiteCartierIntersectionIdeal_shear_left (f g c : A) :
    intersectionIdeal A (f + g * c) g = intersectionIdeal A f g :=
  Ideal.span_pair_add_mul_left c

/-- The analogous elementary modification of the second local equation. -/
theorem finiteCartierIntersectionIdeal_shear_right (f g c : A) :
    intersectionIdeal A f (g + f * c) = intersectionIdeal A f g :=
  Ideal.span_pair_add_mul_right c

/-- Local intersection length is unchanged under a genuine unit frame
transition in the first Cartier divisor. -/
theorem finiteCartierIntersectionLength_unit_left (u : Aˣ) (f g : A) :
    finiteCartierIntersectionLength A ((u : A) * f) g =
      finiteCartierIntersectionLength A f g :=
  finiteCartierIntersectionLength_congr A
    (finiteCartierIntersectionIdeal_unit_left A u f g)

/-- Unit frame transition in the second divisor. -/
theorem finiteCartierIntersectionLength_unit_right (u : Aˣ) (f g : A) :
    finiteCartierIntersectionLength A f ((u : A) * g) =
      finiteCartierIntersectionLength A f g :=
  finiteCartierIntersectionLength_congr A
    (finiteCartierIntersectionIdeal_unit_right A u f g)

/-- Invariance under a generator shear in the first divisor. -/
theorem finiteCartierIntersectionLength_shear_left (f g c : A) :
    finiteCartierIntersectionLength A (f + g * c) g =
      finiteCartierIntersectionLength A f g :=
  finiteCartierIntersectionLength_congr A
    (finiteCartierIntersectionIdeal_shear_left A f g c)

/-- Invariance under a generator shear in the second divisor. -/
theorem finiteCartierIntersectionLength_shear_right (f g c : A) :
    finiteCartierIntersectionLength A f (g + f * c) =
      finiteCartierIntersectionLength A f g :=
  finiteCartierIntersectionLength_congr A
    (finiteCartierIntersectionIdeal_shear_right A f g c)

/-- Apply the finite-place intersection construction at the *genuine stalk*
of a given arithmetic surface, not to a synthetic intersection matrix. -/
noncomputable def finiteCartierIntersectionAt
    (X : Scheme) (x : X) (f g : X.presheaf.stalk x) : ℕ∞ :=
  finiteCartierIntersectionLength (X.presheaf.stalk x) f g

/-- The resulting genuine surface-stalk multiplicity is symmetric. -/
theorem finiteCartierIntersectionAt_swap
    (X : Scheme) (x : X) (f g : X.presheaf.stalk x) :
    finiteCartierIntersectionAt X x f g =
      finiteCartierIntersectionAt X x g f :=
  finiteCartierIntersectionLength_swap (X.presheaf.stalk x) f g

/-- The local Cartier-frame change law holds on the actual surface stalk. -/
theorem finiteCartierIntersectionAt_unit_left
    (X : Scheme) (x : X) (u : (X.presheaf.stalk x)ˣ)
    (f g : X.presheaf.stalk x) :
    finiteCartierIntersectionAt X x ((u : X.presheaf.stalk x) * f) g =
      finiteCartierIntersectionAt X x f g :=
  finiteCartierIntersectionLength_unit_left (X.presheaf.stalk x) u f g

end ArithCoh.Faltings.Calculus
