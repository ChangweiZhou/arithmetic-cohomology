import RequestProject.Parshin.PetriWronskianBoundary.LocalWronskian
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.EndpointJetContact
open PetriWronskianBoundary

/-- Cubic primitive Taylor jet, specified by the first three derivatives. -/
def endpointJet {K : Type*} [Field K] (a b c t : K) : K :=
  a*t+(b/2)*t^2+(c/6)*t^3

/-- Exact cubic-jet exterior product: the last term has total degree five.
This is a Taylor-jet calculation, not existence/differentiation of Abel integrals. -/
theorem endpoint_exterior_factorization {K : Type*} [Field K] [CharZero K]
    (a1 a2 b1 b2 c1 c2 u v : K) :
    endpointJet a1 b1 c1 u * endpointJet a2 b2 c2 v -
    endpointJet a2 b2 c2 u * endpointJet a1 b1 c1 v =
    u*v*(v-u)*((a1*b2-a2*b1)/2+
      ((a1*c2-a2*c1)/6)*(u+v)+((b1*c2-b2*c1)/12)*u*v) := by
  unfold endpointJet
  ring

/-- The fourth-degree term factors further at a vanishing first Wronskian. -/
theorem weierstrass_endpoint_expansion {K : Type*} [Field K] [CharZero K]
    (a1 a2 b1 b2 c1 c2 u v : K) (h : a1*b2-a2*b1 = 0) :
    endpointJet a1 b1 c1 u * endpointJet a2 b2 c2 v -
    endpointJet a2 b2 c2 u * endpointJet a1 b1 c1 v =
      ((a1*c2-a2*c1)/6)*u*v*(v-u)*(v+u)+
      ((b1*c2-b2*c1)/12)*u^2*v^2*(v-u) := by
  rw [endpoint_exterior_factorization, h]
  ring

/-- Formal-series derivative of the Wronskian; the mixed first derivatives cancel. -/
theorem wronskian_derivative_constant {R : Type*} [CommRing R]
    (f g : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.derivative R (formalWronskian f g)) =
      2*(PowerSeries.coeff 0 f*PowerSeries.coeff 2 g-
        PowerSeries.coeff 0 g*PowerSeries.coeff 2 f) := by
  rw [PowerSeries.coeff_derivative]
  simp [formalWronskian, PowerSeries.coeff_mul, PowerSeries.coeff_derivative,
    Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero]
  ring

/-- Bridge to the existing boundary packet: the normalized second endpoint
coefficient is exactly its principal-part Wronskian. -/
theorem endpoint_second_coefficient {K : Type*} [Field K] [CharZero K]
    (f g : PowerSeries K) :
    2*((PowerSeries.coeff 0 f*PowerSeries.coeff 1 g-
      PowerSeries.coeff 0 g*PowerSeries.coeff 1 f)/2) = wronskian f g := by
  unfold wronskian
  ring

theorem endpoint_principal_part_comparison {R : Type*} [CommRing R]
    (a f g : PowerSeries R) :
    (principalPartMatrix (a*f) (a*g)).det =
      (PowerSeries.coeff 0 a)^2*wronskian f g := by
  rw [principalPartMatrix_det, wronskian_common_factor]

end ArithCoh.Parshin.EndpointJetContact
