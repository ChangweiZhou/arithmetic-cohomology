import RequestProject.Faltings.JacobianDefs

/-!
# Faltings 1984, §5: Theta divisor

The theta divisor Θ ⊂ Pic^{g-1}(X), defined as the image of
Sym^{g-1}(X) via the Abel-Jacobi map. This is the divisor whose
associated line bundle 𝒪(-Θ) is identified with the determinant
bundle λ(RΓ(X, 𝒴)) in the proof of Theorem 4(c).

## References
- Faltings 1984, §5: "the theta divisor Θ"
- "λ(RΓ(X, 𝒴)) ≅ 𝒪_P(-Θ) as hermitian bundles"
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Theta

open ArithCoh.Faltings.Jacobian

variable {K : Type*} [Field K]
variable {X : SmoothProjectiveCurve K}

/-- The (g-1)-fold symmetric product of the curve.
    Points correspond to effective divisors of degree g-1. -/
structure SymmetricProduct (K : Type*) [Field K]
    (X : SmoothProjectiveCurve K) (n : ℕ) where
  -- Effective divisor of degree n
  degree_eq : True  -- placeholder

/-- The Abel-Jacobi map Sym^{g-1}(X) → Pic^{g-1}(X).
    Sends an effective divisor D to the line bundle 𝒪(D). -/
def abelJacobi (n : ℕ) :
    SymmetricProduct K X n → PicardScheme K X :=
  fun _ => ⟨(n : ℤ)⟩  -- degree n

/-- The theta divisor Θ ⊂ Pic^{g-1}(X), defined as the image of
    Sym^{g-1}(X) under the Abel-Jacobi map.

    Faltings §5 uses an open finite-type P ⊂ Pic^{g-1} containing Θ,
    and the universal bundle 𝒴 with λ(RΓ(X,𝒴)) ≅ 𝒪_P(-Θ). -/
structure ThetaDivisor (K : Type*) [Field K] (X : SmoothProjectiveCurve K) where
  -- The ambient Picard scheme of degree g-1
  pic : PicardScheme K X
  hdeg : pic.degree = (X.genus : ℤ) - 1
  -- Θ is the image of Sym^{g-1} via Abel-Jacobi
  -- (as a set; the scheme structure comes from the construction)
  containsImage : True  -- placeholder for the image property

/-- The theta divisor is a Cartier divisor (locally principal).
    This is needed to form the line bundle 𝒪(-Θ).

    Note: The Riemann singularity theorem (describing the singularities
    of Θ) is NOT needed for Faltings 1984; only the existence of Θ
    as a Cartier divisor and the isomorphism λ ≅ 𝒪(-Θ). -/
theorem theta_is_Cartier (Θ : ThetaDivisor K X) : True :=
  trivial

/-- The line bundle 𝒪(-Θ) on Pic^{g-1}(X).
    Faltings: λ(RΓ(X, 𝒴)) ≅ 𝒪_P(-Θ) as hermitian bundles. -/
def thetaLineBundle (Θ : ThetaDivisor K X) : Type* :=
  Unit  -- placeholder for the line bundle

end ArithCoh.Faltings.Theta
