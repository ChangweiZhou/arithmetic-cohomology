import RequestProject.Faltings.JacobianDefs

/-!
# Faltings 1984, §5: Picard functor and representability

The Picard functor Pic_{X/S} assigns to each S-scheme T the group
Pic(X_T)/Pic(T) of line bundles on X_T modulo pullbacks from T.

For a smooth projective curve X over a field, the Picard functor is
representable by a smooth group scheme Pic(X), the Picard scheme.
The connected component of identity is the Jacobian J = Pic^0(X).

## Mathematical content
- The Picard functor definition
- Representability (Grothendieck's theorem)
- The Jacobian as Pic^0
- Universal bundle (Poincaré bundle)

This is the foundation for the theta divisor and Abel-Jacobi map.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Picard

open ArithCoh.Faltings.Jacobian

variable {K : Type*} [Field K]
variable {X : SmoothProjectiveCurve K}

/-- The Picard functor: T ↦ Pic(X ×_K T) / pr₂^* Pic(T).

    For the Faltings paper we need this for T = Spec(L) with L/K a field
    extension (to get J(L) = Pic^0(X_L)), and for T = Pic^{g-1} itself
    (to get the universal bundle). -/
structure PicardFunctor (K : Type*) [Field K]
    (X : SmoothProjectiveCurve K) where
  -- On field-valued points: Pic(X_L)/Pic(Spec L) = Pic(X_L) (since Pic(Spec L) = 0)
  onFields : (L : Type*) → [Field L] → [Algebra K L] → Type*
  -- Functoriality in L
  -- Group structure

/-- Grothendieck's representability theorem for the Picard functor.

    For X smooth projective over K, the Picard functor is representable
    by a smooth K-group scheme Pic(X), locally of finite type.

    The proof uses: Hilbert schemes, flattening stratification,
    and the seesaw principle. This is a deep theorem in algebraic geometry.

    We record it as a structure: the representing scheme with its
    universal property. -/
structure PicardRepresentability (K : Type*) [Field K]
    (X : SmoothProjectiveCurve K) where
  pic : PicardScheme K X
  -- Universal property: Hom(T, Pic(X)) ≅ Pic(X_T)/Pic(T) functorially
  universal : True  -- placeholder for the natural isomorphism

/-- The degree map: Pic(X) → ℤ.

    Sends a line bundle to its degree. This is locally constant,
    so Pic(X) decomposes as a disjoint union of Pic^d(X) for d ∈ ℤ. -/
def degreeMap
    (rep : PicardRepresentability K X) : PicardScheme K X → ℤ :=
  fun P => P.degree

/-- The Jacobian is the degree-0 part: J = Pic^0(X).

    This is an abelian variety: proper (since X is projective),
    smooth (by representability), connected (by construction as
    the identity component), with group law from tensor product
    of line bundles. -/
def jacobian_of_representability
    (rep : PicardRepresentability K X) : PicardScheme K X :=
  ⟨0⟩  -- degree 0

/-- The Poincaré (universal) bundle on X × Pic(X).

    This is the line bundle 𝒫 such that for each p ∈ Pic(X),
    the restriction 𝒫|_{X × {p}} is the line bundle corresponding to p.

    Existence follows from representability: the identity map
    Pic(X) → Pic(X) corresponds to a universal line bundle. -/
structure PoincareBundle (K : Type*) [Field K]
    (X : SmoothProjectiveCurve K)
    (rep : PicardRepresentability K X) where
  -- The bundle on the product
  -- Universal property: pullback along {p} × X gives the bundle for p
  universal_property : True  -- placeholder

end ArithCoh.Faltings.Picard
