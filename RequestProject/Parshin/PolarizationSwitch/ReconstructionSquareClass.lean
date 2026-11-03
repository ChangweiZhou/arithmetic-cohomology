import Mathlib.Tactic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! Explicit square witness reconstructed from the published scalar inventory.
`inventoryScalar` is its factored rational expression; the independent exact
checker also identifies it with the actual HSS/Mobius scalar. No geometric
reconstruction or field-discriminant assertion is assumed by this module. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.PolarizationSwitch.Reconstruction

section Polynomials
variable {K : Type*} [CommRing K]

def cluster (q : K) : K :=
  q^2 +2*q -2

def jpoly (q : K) : K :=
  q^2 +2*q +10

def cuspP (q : K) : K :=
  q^2 -10*q -2

def cuspH (q : K) : K :=
  13*q^4 -8*q^3 +24*q^2 +16*q +52

def v2 (q : K) : K :=
  7*q^2 +8*q -8

def v3 (q : K) : K :=
  q^3 +8*q^2 +10*q +12

def v4 (q : K) : K :=
  q^4 +2*q^2 -4*q +2

def l16 (q : K) : K :=
  199*q^16 -824*q^15 -92112*q^14 +10640*q^13 +3012512*q^12 +6687840*q^11 -9154496*q^10 -65327168*q^9 -135424800*q^8 -119920256*q^7 +18690304*q^6 +204135168*q^5 +253964288*q^4 +167203328*q^3 +21089280*q^2 -23702528*q -26045696

def k16 (q : K) : K :=
  61*q^16 +10648*q^15 +135120*q^14 +124592*q^13 -3064960*q^12 -8613600*q^11 +2020288*q^10 +44246848*q^9 +105905952*q^8 +60090496*q^7 -94830848*q^6 -334765824*q^5 -311706112*q^4 -153602560*q^3 +157725696*q^2 +167001088*q +133540096

def realFactor0 (q : K) : K :=
  q^4 +34*q^3 +24*q^2 +4*q -68

def realFactor1 (q : K) : K :=
  5*q^4 +2*q^3 -60*q^2 -52*q -76

def realFactor2 (q : K) : K :=
  95*q^16 -3880*q^15 -75720*q^14 +133840*q^13 +3996784*q^12 +9883680*q^11 -48736*q^10 -49269568*q^9 -110784096*q^8 -82903936*q^7 +72264320*q^6 +251102976*q^5 +244410112*q^4 +92694016*q^3 -66445824*q^2 -66976768*q -31703296

def realFactor3 (q : K) : K :=
  719*q^16 -3016*q^15 -112152*q^14 -95024*q^13 +2779120*q^12 +7154592*q^11 -5574688*q^10 -50698048*q^9 -104452704*q^8 -61174144*q^7 +126475136*q^6 +381122304*q^5 +486502144*q^4 +385633792*q^3 +162359808*q^2 +29361152*q -19722496

def R0 (q : K) : K := (q-2)*cuspP q*v2 q*v3 q*v4 q*cuspH q
def denomD (q : K) : K := (jpoly q)^10*(cuspH q)^5
def realS (q : K) : K := realFactor0 q*realFactor1 q*realFactor2 q*realFactor3 q
def imagT (q : K) : K := 12*(q-2)*(q+1)^2*cuspP q*v3 q*k16 q*l16 q
def witnessU (q : K) : K := 3*(q-2)*v3 q*l16 q
def witnessV (q : K) : K := 2*(q+1)^2*cuspP q*k16 q

theorem pythagorean_sum (q : K) : (witnessU q)^2+(witnessV q)^2 = denomD q := by
  unfold witnessU witnessV v3 l16 cuspP k16 denomD jpoly cuspH
  ring

theorem pythagorean_difference (q : K) : (witnessU q)^2-(witnessV q)^2 = realS q := by
  unfold witnessU witnessV v3 l16 cuspP k16 realS realFactor0 realFactor1 realFactor2 realFactor3
  ring

theorem pythagorean_product (q : K) : 2*witnessU q*witnessV q = imagT q := by
  unfold witnessU witnessV imagT
  ring

theorem imaginary_square (u v i : K) (hi : i^2 = -1) :
    (u+i*v)^2 = u^2-v^2+i*(2*u*v) := by
  linear_combination v^2*hi

theorem square_norm (u v i : K) (hi : i^2 = -1) :
    (u+i*v)*(u-i*v) = u^2+v^2 := by
  linear_combination -v^2*hi

theorem descended_square_norm (R a b i : K) (hi : i^2 = -1) :
    (R*(a+i*b)^2)*(R*(a-i*b)^2) = (R*(a^2+b^2))^2 := by
  calc
    _ = (R*((a+i*b)*(a-i*b)))^2 := by ring
    _ = _ := by rw [square_norm _ _ _ hi]

end Polynomials
section Field
variable {K : Type*} [Field K]

def scalarC (q : K) : K :=
  9216*(q-2)^3*(q+1)^6*(cuspP q)^3*v2 q*v3 q*v4 q /
    ((cluster q)^4*(jpoly q)^4*(cuspH q)^2)

def squareScale (q : K) : K :=
  96*(q-2)*(q+1)^3*cuspP q / ((cluster q)^2*(jpoly q)^7*(cuspH q)^4)

def inventoryScalar (q i : K) : K := scalarC q*(realS q+i*imagT q)/denomD q
def squareWitness (q i : K) : K := squareScale q*(witnessU q+i*witnessV q)

theorem rational_factor (q : K) (hr : cluster q ≠ 0) (hj : jpoly q ≠ 0)
    (hh : cuspH q ≠ 0) : scalarC q/denomD q = R0 q*(squareScale q)^2 := by
  unfold scalarC denomD R0 squareScale
  field_simp
  <;> ring

theorem exact_reconstruction_square (q i : K) (hi : i^2 = -1)
    (hr : cluster q ≠ 0) (hj : jpoly q ≠ 0) (hh : cuspH q ≠ 0) :
    inventoryScalar q i = R0 q*(squareWitness q i)^2 := by
  have hs : realS q+i*imagT q = (witnessU q+i*witnessV q)^2 := by
    rw [imaginary_square _ _ _ hi, pythagorean_difference, pythagorean_product]
  unfold inventoryScalar
  rw [hs]
  calc
    scalarC q*(witnessU q+i*witnessV q)^2/denomD q =
      (scalarC q/denomD q)*(witnessU q+i*witnessV q)^2 := by ring
    _ = R0 q*(squareWitness q i)^2 := by
      rw [rational_factor q hr hj hh]
      unfold squareWitness
      ring

theorem complex_factor_nonzero (q i : K) (hi : i^2 = -1)
    (hj : jpoly q ≠ 0) (hh : cuspH q ≠ 0) : witnessU q+i*witnessV q ≠ 0 := by
  intro hz
  have hn := square_norm (witnessU q) (witnessV q) i hi
  rw [hz, zero_mul, pythagorean_sum] at hn
  exact (mul_ne_zero (pow_ne_zero _ hj) (pow_ne_zero _ hh)) hn.symm

theorem retained_witness_nonzero [CharZero K] (q i : K) (hi : i^2 = -1)
    (hr : cluster q ≠ 0) (hj : jpoly q ≠ 0) (hh : cuspH q ≠ 0)
    (h2 : q-2 ≠ 0) (hp : cuspP q ≠ 0) (h1 : q+1 ≠ 0) : squareWitness q i ≠ 0 := by
  unfold squareWitness
  apply mul_ne_zero _ (complex_factor_nonzero q i hi hj hh)
  unfold squareScale
  apply div_ne_zero
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2) (pow_ne_zero _ h1)) hp
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hj)) (pow_ne_zero _ hh)

/-- Multiplication by the retained nonzero square witness transfers roots in
both directions. This proves square-class equality, not equality of raw orders. -/
theorem square_root_transfer (R Z : K) (hZ : Z ≠ 0) :
    (∃ x : K, x^2 = R*Z^2) ↔ (∃ y : K, y^2 = R) := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x/Z, ?_⟩
    field_simp
    simpa [mul_comm] using hx
  · rintro ⟨y,hy⟩
    refine ⟨Z*y, ?_⟩
    rw [mul_pow, hy]
    ring

end Field

/-- Equality of the actual simple intermediate fields after scaling a root
by a nonzero base-field element. Choose a root y of R; Z*y is a root of sigma. -/
theorem adjoin_scaled_root {K E : Type*} [Field K] [Field E] [Algebra K E]
    (Z : K) (hZ : Z ≠ 0) (y : E) :
    IntermediateField.adjoin K {algebraMap K E Z*y} = IntermediateField.adjoin K {y} := by
  apply le_antisymm
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ Z)
      (IntermediateField.mem_adjoin_simple_self K y)
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    have hm := IntermediateField.mem_adjoin_simple_self K (algebraMap K E Z*y)
    have hi := IntermediateField.algebraMap_mem
      (IntermediateField.adjoin K {algebraMap K E Z*y}) Z⁻¹
    have := IntermediateField.mul_mem _ hi hm
    simpa [map_inv₀, mul_assoc, hZ] using this

end ArithCoh.Parshin.PolarizationSwitch.Reconstruction
