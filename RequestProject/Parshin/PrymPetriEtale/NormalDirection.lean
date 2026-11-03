import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! The coefficient model of the published Prym and Petri multiplication
formulas. Its geometric identification with H^0(2K) remains separate. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymPetriEtale
variable {K : Type*} [Field K]

/-- Coordinates h^2,xh^2,...,x^4h^2,dx^2/y. -/
def normalProjection : (Fin 6 → K) →ₗ[K] K :=
  LinearMap.proj 5

/-- Products h*h, h*(xh), h*(x^2h), (xh)^2, (xh)*(x^2h), (x^2h)^2. -/
def petri (c : Fin 6 → K) : Fin 6 → K :=
  ![c 0,c 1,c 2+c 3,c 4,c 5,0]

theorem petri_normal_zero (c : Fin 6 → K) : normalProjection (petri c)=0 := by
  simp [normalProjection,petri]

/-- The canonical products fill exactly the five-dimensional old summand. -/
theorem petri_image (q : Fin 6 → K) :
    (∃ c, petri c=q) ↔ normalProjection q=0 := by
  constructor
  · rintro ⟨c,rfl⟩
    exact petri_normal_zero c
  · intro h
    refine ⟨![q 0,q 1,q 2,0,q 3,q 4],?_⟩
    funext i
    fin_cases i <;> simp_all [petri,normalProjection]

/-- In the basis alpha^2,alpha beta,beta^2 the balanced Prym products
are B h^2,dx^2/y,A h^2, exactly as in the supplied computation. -/
def balancedPrym (A B : Fin 5 → K) (c : Fin 3 → K) : Fin 6 → K :=
  ![B 0*c 0+A 0*c 2,B 1*c 0+A 1*c 2,B 2*c 0+A 2*c 2,
    B 3*c 0+A 3*c 2,B 4*c 0+A 4*c 2,c 1]

theorem balanced_normal (A B : Fin 5 → K) (c : Fin 3 → K) :
    normalProjection (balancedPrym A B c)=c 1 := by
  simp [normalProjection,balancedPrym]

theorem balanced_pure_squares (A B : Fin 5 → K) (a b : K) :
    normalProjection (balancedPrym A B ![a,0,b])=0 := by
  simp [balanced_normal]

theorem balanced_mixed_response (A B : Fin 5 → K) :
    normalProjection (balancedPrym A B ![0,1,0])=1 := by
  simp [balanced_normal]

theorem balanced_same_missing_direction (A B : Fin 5 → K) (c : Fin 3 → K) :
    (∃ old, petri old=balancedPrym A B c) ↔ c 1=0 := by
  rw [petri_image,balanced_normal]

/-- Products A h^2,xA h^2,x^2A h^2 for a quadratic A. -/
def unbalancedPrym (a : Fin 3 → K) (c : Fin 3 → K) : Fin 6 → K :=
  ![a 0*c 0,a 1*c 0+a 0*c 1,a 2*c 0+a 1*c 1+a 0*c 2,
    a 2*c 1+a 1*c 2,a 2*c 2,0]

theorem unbalanced_normal_zero (a c : Fin 3 → K) :
    normalProjection (unbalancedPrym a c)=0 := by
  simp [normalProjection,unbalancedPrym]

theorem unbalanced_in_old_image (a c : Fin 3 → K) :
    ∃ old, petri old=unbalancedPrym a c := by
  apply (petri_image _).mpr
  exact unbalanced_normal_zero a c

/-- Conditional local contact comparison: the unit must actually lie in
the coefficient ring. It is not inferred from a complex period formula. -/
theorem unit_preserves_contact {R : Type*} [CommRing R] [IsDomain R]
    (u : (PowerSeries R)ˣ) (tau : PowerSeries R) :
    PowerSeries.order ((u:PowerSeries R)*tau)=PowerSeries.order tau := by
  rw [PowerSeries.order_mul,PowerSeries.order_zero_of_unit u.isUnit,zero_add]

theorem arbitrary_contact_depth {R : Type*} [CommRing R] [IsDomain R]
    (u : (PowerSeries R)ˣ) (N : ℕ) :
    PowerSeries.order ((u:PowerSeries R)*PowerSeries.X^N)=N := by
  rw [unit_preserves_contact,PowerSeries.order_X_pow]
end ArithCoh.Parshin.PrymPetriEtale

#print axioms ArithCoh.Parshin.PrymPetriEtale.petri_normal_zero
#print axioms ArithCoh.Parshin.PrymPetriEtale.petri_image
#print axioms ArithCoh.Parshin.PrymPetriEtale.balanced_normal
#print axioms ArithCoh.Parshin.PrymPetriEtale.balanced_pure_squares
#print axioms ArithCoh.Parshin.PrymPetriEtale.balanced_mixed_response
#print axioms ArithCoh.Parshin.PrymPetriEtale.balanced_same_missing_direction
#print axioms ArithCoh.Parshin.PrymPetriEtale.unbalanced_normal_zero
#print axioms ArithCoh.Parshin.PrymPetriEtale.unbalanced_in_old_image
#print axioms ArithCoh.Parshin.PrymPetriEtale.unit_preserves_contact
#print axioms ArithCoh.Parshin.PrymPetriEtale.arbitrary_contact_depth
