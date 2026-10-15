import RequestProject.Parshin.DivisorCuspEscape.ParameterCertificates
import RequestProject.Parshin.DivisorCuspEscape.NormProduct
import RequestProject.Parshin.PolarizationSwitch.ReconstructionSquareClass
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Squares
open DivisorCuspEscape.ParameterCertificates
variable {K : Type*} [Field K] [CharZero K]
def R0 (q : K) := (q-2)*p q*V q*h q
def ratio (q : K) := V q*(q-2)^9*(A q)^6/(D q*(p q)^3*(h q)^3)
def U (q k : K) := (q-2)^4*(A q)^3*k/(N q*(p q)^2*(h q)^2)

theorem ratio_square (q k : K) (hn : N q ≠ 0) (hd : D q ≠ 0)
    (hp : p q ≠ 0) (hh : h q ≠ 0) (hcover : (N q)^2=k^2*D q) :
    ratio q=R0 q*(U q k)^2 := by
  unfold ratio R0 U
  field_simp
  linear_combination (V q*(q-2)^9*(A q)^6)*hcover

theorem retained_R0 (q : K) : R0 q=PolarizationSwitch.Reconstruction.R0 q := by
  unfold R0 V p h PolarizationSwitch.Reconstruction.R0
    PolarizationSwitch.Reconstruction.cuspP PolarizationSwitch.Reconstruction.cuspH
    PolarizationSwitch.Reconstruction.v2 PolarizationSwitch.Reconstruction.v3
    PolarizationSwitch.Reconstruction.v4
  ring

theorem retained_scalar_square (q i : K) (hi : i^2 = -1)
    (hr : PolarizationSwitch.Reconstruction.cluster q ≠ 0)
    (hj : PolarizationSwitch.Reconstruction.jpoly q ≠ 0) (hh : h q ≠ 0) :
    PolarizationSwitch.Reconstruction.inventoryScalar q i=
      R0 q*(PolarizationSwitch.Reconstruction.squareWitness q i)^2 := by
  rw [retained_R0]
  exact PolarizationSwitch.Reconstruction.exact_reconstruction_square q i hi hr hj hh

open DivisorCuspEscape.NormProduct

def B (w : K) := B2 w*B3 w*B4 w
def normExpression (k : K) := -k^42*B (k^2)/((2:K)^104*3^54*(k^4-432)^9)
def S (k : K) := k^21/((2:K)^52*3^27*(k^4-432)^5)

theorem norm_square_witness (k : K) (hc : k^4-432 ≠ 0) :
    normExpression k= -(k^4-432)*B (k^2)*(S k)^2 := by
  unfold normExpression S
  field_simp <;> ring

def Bhom (v u : K) :=
  (13783175*v^4-79509600*v^2*u^2-4368681216*u^4)*
  (1649*v^6+73024*v^4*u^2-5136048*v^2*u^4+60466176*u^6)*
  (5035825*v^8-314015840*v^6*u^2+7264941568*v^4*u^4-
    73569669120*v^2*u^6+279595597824*u^8)

theorem homogeneous_contact (v u : K) (hu : u ≠ 0) :
    Bhom v u=u^18*B ((v/u)^2) := by
  unfold Bhom B B2 B3 B4
  field_simp <;> ring

theorem homogeneous_square_witness (v u : K) (hu : u ≠ 0) :
    -((v/u)^4-432)*B ((v/u)^2)=
      (-(v^4-432*u^4)*Bhom v u)*(1/u^11)^2 := by
  rw [homogeneous_contact v u hu]
  field_simp <;> ring

/-- The depressed source cubic, with its exact coefficients retained. -/
theorem depressed_cubic (X w : K) :
    (X-w/3)^3+w*(X-w/3)^2+144*(X-w/3)+16*w=
      X^3-(w^2-432)*X/3+(2*w/27)*(w^2-432) := by ring
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Squares
