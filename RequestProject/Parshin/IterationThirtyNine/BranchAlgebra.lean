import RequestProject.Parshin.IterationThirtySeven.IntegralJ
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyNine
open ArithCoh.Parshin.IterationThirtySeven
variable {R : Type*} [CommRing R]
def cubicDiscriminant (j : R) := -4*(coefficientA j)^3-27*(coefficientB j)^2
def quadraticDiscriminant (j r : R) := -4*coefficientA j-3*r^2
def rootDerivative (j r : R) := 3*r^2+coefficientA j

theorem cubic_discriminant (j : R) :
    cubicDiscriminant j=2^8*3^6*j^2*(j-1728)^3 := by
  unfold cubicDiscriminant coefficientA coefficientB;ring

theorem cubic_root_factorization {j r : R} (hr : cubic j r=0) (x : R) :
    cubic j x=(x-r)*(x^2+r*x+coefficientA j+r^2) := by
  unfold cubic at hr ⊢
  linear_combination hr

theorem quadratic_discriminant_identity {j r : R} (hr : cubic j r=0) :
    quadraticDiscriminant j r*(rootDerivative j r)^2=cubicDiscriminant j := by
  unfold quadraticDiscriminant rootDerivative cubicDiscriminant
  unfold cubic at hr
  linear_combination 27*(coefficientB j-r^3-coefficientA j*r)*hr

theorem branch_differences {j r r₁ r₂ : R}
    (hs : r₁+r₂=-r) (hp : r₁*r₂=coefficientA j+r^2) :
    (r₁-r₂)^2=quadraticDiscriminant j r ∧
    (r-r₁)*(r-r₂)=rootDerivative j r := by
  unfold quadraticDiscriminant rootDerivative
  constructor
  · linear_combination (r₁+r₂-r)*hs-4*hp
  · linear_combination -r*hs+hp

theorem branch_coordinate_change {j r r₁ r₂ : R} (hr : cubic j r=0)
    (hs : r₁+r₂=-r) (hp : r₁*r₂=coefficientA j+r^2) (u : R) :
    cubic j (r₁+(r-r₁)*u)=
      (r-r₁)*u*((r-r₁)*(u-1))*((r-r₁)*u-(r₂-r₁)) := by
  rw [cubic_root_factorization hr]
  have hq (x : R) : x^2+r*x+coefficientA j+r^2=(x-r₁)*(x-r₂) := by
    linear_combination x*hs-hp
  rw [hq]
  ring
/-- An explicit square factor identifies the quadratic splitting squareclass.
The field extension and its normalized valuation are not constructed here. -/
theorem quadratic_discriminant_squareclass {K : Type*} [Field K]
    {j r : K} (hr : cubic j r=0) (hD : rootDerivative j r≠0) :
    quadraticDiscriminant j r=(j-1728)*(432*j*(j-1728)/rootDerivative j r)^2 := by
  have he := quadratic_discriminant_identity hr
  rw [cubic_discriminant] at he
  field_simp
  linear_combination he
end ArithCoh.Parshin.IterationThirtyNine
