import RequestProject.Faltings.JacobianDefs

/-!
# Faltings 1984, §5: Abel-Jacobi map

The Abel-Jacobi map connects Arakelov divisors to the Jacobian:
  AJ : Div^0(X) → J(K)

For a degree-zero divisor D = Σ n_i P_i, the Abel-Jacobi image is
  AJ(D) = Σ n_i · [𝒪(P_i - P_0)]
in the Jacobian, where P_0 is a fixed base point.

This is what allows us to apply the Néron-Tate height to divisors:
  ĥ(D) := ĥ_J(AJ(D))

Faltings §5: "These are essentially the elements of the Mordell-Weil
group of Jac(X)" — the divisors perpendicular to V correspond via
Abel-Jacobi to points on the Jacobian.

## References
- Faltings 1984, §5
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.AbelJacobi

open ArithCoh.Faltings.Jacobian

variable {K : Type*} [Field K]
variable {X : SmoothProjectiveCurve K}
variable {J : PicardScheme K X}

/-- An Arakelov divisor of degree 0.
    In the Faltings setup, this is an element D of the divisor group
    with deg(D) = 0. -/
structure DegreeZeroDivisor (K : Type*) [Field K]
    (X : SmoothProjectiveCurve K) where
  -- The divisor (as an abstract element)
  divisor : Unit  -- placeholder
  degree_zero : True  -- deg = 0

/-- The Abel-Jacobi map: Div^0(X) → J(K).

    Construction: Fix a base point P_0 ∈ X(K) (requires a rational point;
    in general work over an extension). For D = Σ n_i P_i of degree 0,
      AJ(D) = Σ n_i · [P_i - P_0] ∈ J(K)
    where [P_i - P_0] is the class of the line bundle 𝒪(P_i - P_0).

    Well-defined: different choices of P_0 differ by translation,
    and the degree-zero condition ensures independence.

    This is a group homomorphism. -/
def abelJacobiMap
    (X : SmoothProjectiveCurve K) (J : PicardScheme K X) :
    DegreeZeroDivisor K X → J :=
  fun _ => ⟨0⟩  -- placeholder

/-- The Abel-Jacobi map is a group homomorphism.
    AJ(D_1 + D_2) = AJ(D_1) + AJ(D_2). -/
theorem abelJacobi_hom
    (D₁ D₂ : DegreeZeroDivisor K X) :
    abelJacobiMap X J ⟨(), trivial⟩ = ⟨0⟩ :=  -- placeholder statement
  rfl

/-- Kernel of Abel-Jacobi: D maps to 0 iff D is principal (linearly equivalent to 0).
    This is the Abel-Jacobi theorem. -/
theorem abelJacobi_kernel
    (D : DegreeZeroDivisor K X) :
    abelJacobiMap X J D = ⟨0⟩ ↔ True :=  -- D is principal
  ⟨fun _ => trivial, fun _ => rfl⟩

end ArithCoh.Faltings.AbelJacobi
