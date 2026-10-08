import RequestProject.Parshin.IterationFourteen.Normalization

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFourteen
open Polynomial
variable {R : Type*} [CommRing R]

def quotientCubic (z : R) : R := z^3+12*z^2+21*z+30

theorem even_quotient_identity (v : R) : evenSextic v= -quotientCubic (v^2) := by
  unfold evenSextic quotientCubic
  ring

def NormalizationPoint (R : Type*) [CommRing R] :=
  {p : R × R // p.2^2=evenSextic p.1}
def PlusPoint (R : Type*) [CommRing R] :=
  {p : R × R // p.2^2= -quotientCubic p.1}
def MinusPoint (R : Type*) [CommRing R] :=
  {p : R × R // p.2^2= -p.1*quotientCubic p.1}

def plusProjection (p : NormalizationPoint R) : PlusPoint R :=
  ⟨(p.val.1^2,p.val.2),by rw [p.property,even_quotient_identity]⟩
def minusProjection (p : NormalizationPoint R) : MinusPoint R :=
  ⟨(p.val.1^2,p.val.1*p.val.2),by
    rw [mul_pow,p.property,even_quotient_identity];ring⟩

def plusInvolution (p : NormalizationPoint R) : NormalizationPoint R :=
  ⟨(-p.val.1,p.val.2),by
    rw [p.property];unfold evenSextic;ring⟩
def minusInvolution (p : NormalizationPoint R) : NormalizationPoint R :=
  ⟨(-p.val.1,-p.val.2),by
    rw [neg_sq,p.property];unfold evenSextic;ring⟩

theorem plus_projection_invariant (p : NormalizationPoint R) :
    plusProjection (plusInvolution p)=plusProjection p := by
  apply Subtype.ext
  simp [plusProjection,plusInvolution]
theorem minus_projection_invariant (p : NormalizationPoint R) :
    minusProjection (minusInvolution p)=minusProjection p := by
  apply Subtype.ext
  simp [minusProjection,minusInvolution]

theorem plus_involution_square (p : NormalizationPoint R) :
    plusInvolution (plusInvolution p)=p := by
  apply Subtype.ext
  simp [plusInvolution]
theorem minus_involution_square (p : NormalizationPoint R) :
    minusInvolution (minusInvolution p)=p := by
  apply Subtype.ext
  simp [minusInvolution]

/-- The rational differential coefficients use the actual derivative of
z=v². Identification with global regular differentials is separate. -/
theorem actual_quotient_derivative (v : R) :
    (derivative ((X:Polynomial R)^2)).eval v=2*v := by simp;ring

theorem plus_differential_coefficient {K : Type*} [Field K] (v y : K) :
    (derivative ((X:Polynomial K)^2)).eval v/y=2*(v/y) := by
  rw [actual_quotient_derivative]
  ring

theorem minus_differential_coefficient {K : Type*} [Field K] (v y : K)
    (hv : v≠0) :
    (derivative ((X:Polynomial K)^2)).eval v/(v*y)=2/y := by
  rw [actual_quotient_derivative]
  field_simp

theorem plus_eigen_coefficients {K : Type*} [Field K] (v y : K) :
    (-1)/y= -(1/y) ∧ (-v)*(-1)/y=v/y := by constructor <;> ring

theorem regular_frame_coefficients {K : Type*} [Field K] [CharZero K]
    (v y : K) :
    -(1/2)/(y/4)= -2/y ∧ -((v+1)/2)*(1/2)/(y/4)= -(v+1)/y := by
  constructor <;> field_simp <;> ring

/-- Rational invariant of the displayed cubic coefficients. No assertion
about a projective elliptic curve or its j-map is made by the definition. -/
def cubicJ (a b c d : ℚ) : ℚ :=
  let p := (3*a*c-b^2)/(3*a^2)
  let q := (2*b^3-9*a*b*c+27*a^2*d)/(27*a^3)
  1728*4*p^3/(4*p^3+27*q^2)

theorem plus_cubicJ : cubicJ 1 12 21 30= -19683/10 := by norm_num [cubicJ]
theorem minus_cubicJ : cubicJ 30 21 12 1=1073733/1000 := by norm_num [cubicJ]


def evenBezoutLeft (z : R) : R := (-768) + (462) * z^2 + (78) * z^4
def evenBezoutRight (z : R) : R := (54) * z + (-129) * z^3 + (-13) * z^5

theorem even_bezout_polynomial :
    evenBezoutLeft (X:Polynomial R)*(evenSextic (X:Polynomial R))+
      evenBezoutRight X*(evenSextic (X:Polynomial R)).derivative=Polynomial.C 23040 := by
  unfold evenBezoutLeft evenBezoutRight evenSextic
  simp [derivative_mul,derivative_pow]
  norm_num only [Polynomial.C_ofNat,Polynomial.C_eq_natCast]
  ring

theorem even_squarefree {K : Type*} [Field K]
    (hden : (23040:K)≠0) : Squarefree (evenSextic (X:Polynomial K)) := by
  apply Polynomial.Separable.squarefree
  change IsCoprime _ _
  refine ⟨C ((23040:K)⁻¹)*evenBezoutLeft X,
    C ((23040:K)⁻¹)*evenBezoutRight X,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,even_bezout_polynomial,← map_mul]
  simp [hden]

def plusBezoutLeft (z : R) : R := (219) + (27) * z
def plusBezoutRight (z : R) : R := (-130) + (-109) * z + (-9) * z^2

theorem plus_bezout_polynomial :
    plusBezoutLeft (X:Polynomial R)*(quotientCubic (X:Polynomial R))+
      plusBezoutRight X*(quotientCubic (X:Polynomial R)).derivative=Polynomial.C 3840 := by
  unfold plusBezoutLeft plusBezoutRight quotientCubic
  simp [derivative_mul,derivative_pow]
  norm_num only [Polynomial.C_ofNat,Polynomial.C_eq_natCast]
  ring

theorem plus_squarefree {K : Type*} [Field K]
    (hden : (3840:K)≠0) : Squarefree (quotientCubic (X:Polynomial K)) := by
  apply Polynomial.Separable.squarefree
  change IsCoprime _ _
  refine ⟨C ((3840:K)⁻¹)*plusBezoutLeft X,
    C ((3840:K)⁻¹)*plusBezoutRight X,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,plus_bezout_polynomial,← map_mul]
  simp [hden]

def minusBezoutLeft (z : R) : R := (-4866) + (-2888) * z + (-292) * z^2
def minusBezoutRight (z : R) : R := (1920) + (2178) * z + (941) * z^2 + (73) * z^3

theorem minus_bezout_polynomial :
    minusBezoutLeft (X:Polynomial R)*((X:Polynomial R)*quotientCubic X)+
      minusBezoutRight X*((X:Polynomial R)*quotientCubic X).derivative=Polynomial.C 57600 := by
  unfold minusBezoutLeft minusBezoutRight quotientCubic
  simp [derivative_mul,derivative_pow]
  norm_num only [Polynomial.C_ofNat,Polynomial.C_eq_natCast]
  ring

theorem minus_squarefree {K : Type*} [Field K]
    (hden : (57600:K)≠0) : Squarefree ((X:Polynomial K)*quotientCubic X) := by
  apply Polynomial.Separable.squarefree
  change IsCoprime _ _
  refine ⟨C ((57600:K)⁻¹)*minusBezoutLeft X,
    C ((57600:K)⁻¹)*minusBezoutRight X,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,minus_bezout_polynomial,← map_mul]
  simp [hden]

end ArithCoh.Parshin.IterationFourteen
