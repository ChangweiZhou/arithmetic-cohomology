#!/usr/bin/env python3
"""Generate explicit Lean witnesses; Lean independently checks all identities."""
from pathlib import Path
import sympy as s
from check_bidirectional_reconstruction import data, ROOT, q


def expression(e, variable='q'):
    poly=s.Poly(s.expand(e),q)
    terms=[]
    for (degree,),coef in poly.terms():
        assert coef.q==1
        n=int(coef)
        mon='' if degree==0 else variable if degree==1 else f'{variable}^{degree}'
        term=str(abs(n)) if not mon else mon if abs(n)==1 else f'{abs(n)}*{mon}'
        terms.append(('-' if n<0 else '+' if terms else '')+term)
    return ' '.join(terms) or '0'


def main():
    d=data()
    # This raw real numerator is exactly the product in inventory.gp.
    rawS=s.factor(d['S'])
    factors=s.factor_list(rawS)[1]
    defs={'cluster':d['r'],'jpoly':d['j'],'cuspP':d['p'],'cuspH':d['h'],
          'v2':d['v2'],'v3':d['v3'],'v4':d['v4'],'l16':d['l16'],'k16':d['k16']}
    for idx,(pol,power) in enumerate(factors):
        assert power==1
        defs['realFactor'+str(idx)]=pol
    target=ROOT/'RequestProject/Parshin/PolarizationSwitch/ReconstructionSquareClass.lean'
    src='''import Mathlib.Tactic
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
'''
    for name,pol in defs.items():
        src+=f'\ndef {name} (q : K) : K :=\n  {expression(pol)}\n'
    realProduct='*'.join(f'realFactor{i} q' for i in range(len(factors)))
    src+=f'''
def R0 (q : K) : K := (q-2)*cuspP q*v2 q*v3 q*v4 q*cuspH q
def denomD (q : K) : K := (jpoly q)^10*(cuspH q)^5
def realS (q : K) : K := {realProduct}
def imagT (q : K) : K := 12*(q-2)*(q+1)^2*cuspP q*v3 q*k16 q*l16 q
def witnessU (q : K) : K := 3*(q-2)*v3 q*l16 q
def witnessV (q : K) : K := 2*(q+1)^2*cuspP q*k16 q

theorem pythagorean_sum (q : K) : (witnessU q)^2+(witnessV q)^2 = denomD q := by
  unfold witnessU witnessV v3 l16 cuspP k16 denomD jpoly cuspH
  ring

theorem pythagorean_difference (q : K) : (witnessU q)^2-(witnessV q)^2 = realS q := by
  unfold witnessU witnessV v3 l16 cuspP k16 realS {' '.join(f'realFactor{i}' for i in range(len(factors)))}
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
variable {{K : Type*}} [Field K]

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
theorem adjoin_scaled_root {{K E : Type*}} [Field K] [Field E] [Algebra K E]
    (Z : K) (hZ : Z ≠ 0) (y : E) :
    IntermediateField.adjoin K {{algebraMap K E Z*y}} = IntermediateField.adjoin K {{y}} := by
  apply le_antisymm
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ Z)
      (IntermediateField.mem_adjoin_simple_self K y)
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    have hm := IntermediateField.mem_adjoin_simple_self K (algebraMap K E Z*y)
    have hi := IntermediateField.algebraMap_mem
      (IntermediateField.adjoin K {{algebraMap K E Z*y}}) Z⁻¹
    have := IntermediateField.mul_mem _ hi hm
    simpa [map_inv₀, mul_assoc, hZ] using this

end ArithCoh.Parshin.PolarizationSwitch.Reconstruction
'''
    target.write_text(src)
    generate_divisors(d)


def generate_divisors(d):
    realp,imagp=s.expand(d['bp']).as_real_imag()
    realp=s.expand(realp.subs({s.re(q):q,s.im(q):0}))
    imagp=s.expand(imagp.subs({s.re(q):q,s.im(q):0}))
    normp=s.expand(realp**2+imagp**2)
    polys={'r0Poly':s.expand(d['R0']), 'sourcePoly':s.expand(d['Dsrc']),
           'r0Deriv':s.diff(d['R0'],q),'sourceDeriv':s.diff(d['Dsrc'],q),
           'b0Poly':s.expand(d['b0']), 'plusReal':realp,'plusImag':imagp,'plusNorm':normp}
    src='''import RequestProject.Parshin.PolarizationSwitch.ReconstructionSquareClass
import Mathlib.FieldTheory.Separable

/-! Integer Bezout certificates for the explicit branch divisors. Rational
and complex polynomial assertions are checked by the Lean kernel; the attached
resultant factorizations and the HSS identification are independently checked
by the exact Python checker. No exceptional-place stable model is inferred. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
open Polynomial
noncomputable section
namespace ArithCoh.Parshin.PolarizationSwitch.ReconstructionDivisors
'''
    for name,poly in polys.items():
        src+=f'\ndef {name} : ℚ[X] :=\n  {expression(poly,"X")}\n'
    src+='''
theorem r0_matches_factorization : r0Poly = Reconstruction.R0 (X : ℚ[X]) := by
  unfold r0Poly Reconstruction.R0 Reconstruction.cuspP Reconstruction.cuspH
    Reconstruction.v2 Reconstruction.v3 Reconstruction.v4
  ring
theorem r0_degree : r0Poly.natDegree=16 := by unfold r0Poly; compute_degree <;> norm_num
theorem source_degree : sourcePoly.natDegree=12 := by unfold sourcePoly; compute_degree <;> norm_num
theorem r0_derivative : r0Poly.derivative=r0Deriv := by
  unfold r0Poly r0Deriv
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  <;> try simp only [C_ofNat, C_1, C_0]
  <;> ring
theorem source_derivative : sourcePoly.derivative=sourceDeriv := by
  unfold sourcePoly sourceDeriv
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  <;> try simp only [C_ofNat, C_1, C_0]
  <;> ring
'''
    certificates=[('r0_simple','r0Poly','r0Deriv'),('source_simple','sourcePoly','sourceDeriv'),
                  ('branch_disjoint','r0Poly','sourcePoly'),('b0_norm_disjoint','b0Poly','plusNorm'),
                  ('plus_real_imag_disjoint','plusReal','plusImag')]
    for tag,f,g in certificates:
        aa,bb,gg=s.gcdex(polys[f],polys[g],q)
        assert gg==1
        coeffs=s.Poly(aa,q).all_coeffs()+s.Poly(bb,q).all_coeffs()
        mm=int(s.ilcm(*[coef.q for coef in coeffs]))
        aa,bb=s.expand(mm*aa),s.expand(mm*bb)
        src+=f'''
def {tag}A : ℚ[X] := {expression(aa,"X")}
def {tag}B : ℚ[X] := {expression(bb,"X")}
theorem {tag}_certificate : {tag}A*{f}+{tag}B*{g} = {mm} := by
  unfold {tag}A {tag}B {f} {g}
  ring
theorem {tag} : IsCoprime {f} {g} := by
  refine ⟨C (1/({mm} : ℚ))*{tag}A, C (1/({mm} : ℚ))*{tag}B, ?_⟩
  calc
    _ = C (1/({mm} : ℚ))*({tag}A*{f}+{tag}B*{g}) := by ring
    _ = 1 := by
      rw [{tag}_certificate]
      have hc : ({mm} : ℚ[X]) = C ({mm} : ℚ) := rfl
      rw [hc, ← C_mul]
      norm_num
'''
    # Certify the displayed Gaussian factorization, not just expanded tables.
    ii=s.Symbol('ii')
    bp=s.expand(d['bp'].subs(s.I,ii))
    quotient,rem=s.div(bp-realp-ii*imagp,ii**2+1,ii)
    assert s.expand(rem)==0
    def bivariate(e):
        terms=[]
        for (dq,di),coef in s.Poly(e,q,ii).terms():
            assert coef.q==1
            mon='*'.join(([f'q^{dq}' if dq!=1 else 'q'] if dq else [])+
                         ([f'i^{di}' if di!=1 else 'i'] if di else []))
            n=int(coef)
            term=str(abs(n)) if not mon else mon if abs(n)==1 else f'{abs(n)}*{mon}'
            terms.append(('-' if n<0 else '+' if terms else '')+term)
        return ' '.join(terms) or '0'
    src+=f'''
def plusRealValue {{K : Type*}} [CommRing K] (q : K) : K := {expression(realp)}
def plusImagValue {{K : Type*}} [CommRing K] (q : K) : K := {expression(imagp)}
def primitivePlus {{K : Type*}} [CommRing K] (q i : K) : K :=
  (5*q-1-3*i)*(q^2-(2+6*i)*q+6*i)*
    (17*q^2+(6+10*i)*q-8-2*i)*(73*q^2+(158+114*i)*q-176-66*i)*
    (q^3-(5+5*i)*q^2-(16+10*i)*q-10-14*i)

theorem primitive_plus_components {{K : Type*}} [CommRing K] (q i : K) (hi : i^2 = -1) :
    primitivePlus q i = plusRealValue q+i*plusImagValue q := by
  unfold primitivePlus plusRealValue plusImagValue
  linear_combination ({bivariate(quotient)})*hi
'''
    src+='''
theorem r0_squarefree : Squarefree r0Poly := by
  apply Polynomial.Separable.squarefree
  rw [Polynomial.separable_def, r0_derivative]
  exact r0_simple
theorem source_squarefree : Squarefree sourcePoly := by
  apply Polynomial.Separable.squarefree
  rw [Polynomial.separable_def, source_derivative]
  exact source_simple
theorem disjoint_branch_sets (x : ℂ) :
    aeval x r0Poly ≠ 0 ∨ aeval x sourcePoly ≠ 0 :=
  Polynomial.aeval_ne_zero_of_isCoprime branch_disjoint x

def toComplex : ℚ[X] →+* ℂ[X] := Polynomial.mapRingHom (algebraMap ℚ ℂ)
def B0 : ℂ[X] := toComplex b0Poly
def Bplus : ℂ[X] := toComplex plusReal+C Complex.I*toComplex plusImag
def Bminus : ℂ[X] := toComplex plusReal-C Complex.I*toComplex plusImag

theorem b0_matches_factorization : b0Poly =
    (X-2)*Reconstruction.v2 X*Reconstruction.v3 X*Reconstruction.v4 X := by
  unfold b0Poly Reconstruction.v2 Reconstruction.v3 Reconstruction.v4
  ring

theorem norm_polynomial : plusNorm=plusReal^2+plusImag^2 := by
  unfold plusNorm plusReal plusImag
  ring
theorem imaginary_constant_sq : (C Complex.I : ℂ[X])^2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]
theorem plus_matches_factorization : Bplus=primitivePlus X (C Complex.I) := by
  rw [primitive_plus_components _ _ imaginary_constant_sq]
  unfold Bplus plusRealValue plusImagValue plusReal plusImag
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_neg]
  simp only [toComplex, Polynomial.coe_mapRingHom, Polynomial.map_X]
theorem minus_matches_factorization : Bminus=primitivePlus X (-C Complex.I) := by
  have hi : (-C Complex.I : ℂ[X])^2 = -1 := by simpa using imaginary_constant_sq
  rw [primitive_plus_components _ _ hi]
  unfold Bminus plusRealValue plusImagValue plusReal plusImag
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_neg]
  simp only [toComplex, Polynomial.coe_mapRingHom, Polynomial.map_X]
  ring
theorem plus_times_minus : Bplus*Bminus=toComplex plusNorm := by
  unfold Bplus Bminus
  rw [Reconstruction.square_norm _ _ _ imaginary_constant_sq, norm_polynomial,
    map_add, map_pow, map_pow]

theorem old_plus_coprime : IsCoprime B0 Bplus := by
  have h := b0_norm_disjoint.map toComplex
  rw [← plus_times_minus] at h
  exact h.of_mul_right_left
theorem old_minus_coprime : IsCoprime B0 Bminus := by
  have h := b0_norm_disjoint.map toComplex
  rw [← plus_times_minus] at h
  exact h.of_mul_right_right
theorem plus_minus_coprime : IsCoprime Bplus Bminus := by
  obtain ⟨a,b,h⟩ := plus_real_imag_disjoint.map toComplex
  refine ⟨C (1/2 : ℂ)*(a-C Complex.I*b), C (1/2 : ℂ)*(a+C Complex.I*b), ?_⟩
  unfold Bplus Bminus
  have hc : (2 : ℂ[X])*C (1/2 : ℂ)=1 := by
    have h2 : (2 : ℂ[X]) = C (2 : ℂ) := rfl
    rw [h2, ← C_mul]
    norm_num
  linear_combination C (1/2 : ℂ)*2*h - C (1/2 : ℂ)*2*b*toComplex plusImag*imaginary_constant_sq + hc

theorem three_reconstruction_divisors_coprime :
    IsCoprime B0 Bplus ∧ IsCoprime B0 Bminus ∧ IsCoprime Bplus Bminus :=
  ⟨old_plus_coprime,old_minus_coprime,plus_minus_coprime⟩

/-- Constant conjugacy includes its exact square witness. These rational
component identities prove c_minus = (a+ib)^2 conjugate(c_plus). -/
theorem conjugate_constant_components :
    (14257333296/5061609123805 : ℚ) =
      ((145668/371293 : ℚ)^2-(-341525/371293 : ℚ)^2)*(-21053619504/5061609123805)+
      (2*(145668/371293 : ℚ)*(-341525/371293))*(436642272/5061609123805) ∧
    (15497548128/5061609123805 : ℚ) =
      (2*(145668/371293 : ℚ)*(-341525/371293))*(-21053619504/5061609123805)-
      ((145668/371293 : ℚ)^2-(-341525/371293 : ℚ)^2)*(436642272/5061609123805) := by norm_num

def plusConstant : ℂ := ((-21053619504/5061609123805 : ℚ) : ℂ)+
  ((436642272/5061609123805 : ℚ) : ℂ)*Complex.I
def minusConstant : ℂ := ((14257333296/5061609123805 : ℚ) : ℂ)+
  ((15497548128/5061609123805 : ℚ) : ℂ)*Complex.I
def conjugacySquare : ℂ := ((145668/371293 : ℚ) : ℂ)+
  ((-341525/371293 : ℚ) : ℂ)*Complex.I
theorem retained_constant_conjugacy : minusConstant=conjugacySquare^2*star plusConstant := by
  apply Complex.ext <;>
    norm_num [plusConstant,minusConstant,conjugacySquare,pow_two,Complex.mul_re,
      Complex.mul_im,Complex.add_re,Complex.add_im]

/-- Residues of the actual HSS scalar are certified in the independent
checker; this kernel certificate proves the order-one / unit consequences. -/
theorem prime89_residue_controls :
    5874%89=0 ∧ 1691%89=0 ∧ 5874%7921≠0 ∧ 1691%7921≠0 ∧
    4741%89≠0 ∧ 4999%89≠0 ∧ 4296%89≠0 ∧ 5147%89≠0 := by decide +kernel

end ArithCoh.Parshin.PolarizationSwitch.ReconstructionDivisors
'''
    (ROOT/'RequestProject/Parshin/PolarizationSwitch/ReconstructionDivisors.lean').write_text(src)


if __name__=='__main__':
    main()
