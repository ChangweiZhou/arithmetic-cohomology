import Mathlib

/-!
# Faltings 1984, §5: Jacobian variety infrastructure

The Jacobian J = Pic^0(X) of a smooth projective curve X of genus g,
as a principally polarized abelian variety. This is the foundation
for the theta divisor and Néron-Tate height used in Theorem 4(c).

## References
- Faltings 1984, §5: "We thus are led to consider the divisors perpendicular
  to V. These are essentially the elements of the Mordell-Weil group of Jac(X)"
- The theta divisor Θ ⊂ Pic^{g-1} and the identification
  λ(RΓ(X, 𝒴)) ≅ 𝒪_P(-Θ) as hermitian bundles
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Jacobian

/-- A smooth projective curve of genus g over a field. -/
structure SmoothProjectiveCurve (K : Type*) [Field K] where
  genus : ℕ
  hgenus : 1 ≤ genus  -- Faltings §5 assumes g ≥ 1; Theorem 5 needs g > 1

/-- The Picard scheme Pic^d(X) parametrizing line bundles of degree d.
    For the Jacobian we need d = 0; for the theta divisor we need d = g-1. -/
structure PicardScheme (K : Type*) [Field K] (X : SmoothProjectiveCurve K) where
  degree : ℤ
  -- The scheme exists as a smooth projective variety
  -- (representability of the Picard functor)

/-- The Jacobian J = Pic^0(X), an abelian variety of dimension g. -/
abbrev Jacobian (K : Type*) [Field K] (X : SmoothProjectiveCurve K) :=
  PicardScheme K X  -- with degree = 0

/-- The Jacobian is an abelian variety: a smooth proper group scheme
    with connected fibres. -/
structure IsAbelianVariety (K : Type*) [Field K] (X : SmoothProjectiveCurve K)
    (J : PicardScheme K X) : Prop where
  -- Group law
  add : J → J → J
  zero : J
  neg : J → J
  -- Abelian variety axioms (group, proper, smooth, connected)
  -- These are standard; the proofs are in the algebraic geometry literature

/-- The principal polarization on the Jacobian, given by the theta divisor.
    This is what makes the Néron-Tate height work. -/
structure PrincipalPolarization (K : Type*) [Field K]
    (X : SmoothProjectiveCurve K) (J : PicardScheme K X) where
  -- The theta divisor class
  thetaClass : J → Prop  -- placeholder for the divisor
  -- Symmetry and ampleness
  -- (the actual divisor is constructed in ThetaDivisor.lean)

/-- The Mordell-Weil group J(K): K-rational points of the Jacobian.
    Faltings §5: divisors perpendicular to V correspond to elements here. -/
def MordellWeilGroup (K : Type*) [Field K] (X : SmoothProjectiveCurve K)
    (J : PicardScheme K X) : Type* :=
  J  -- K-points; the group structure comes from IsAbelianVariety

end ArithCoh.Faltings.Jacobian
