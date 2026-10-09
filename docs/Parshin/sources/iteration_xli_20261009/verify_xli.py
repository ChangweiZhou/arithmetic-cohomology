#!/usr/bin/env python3
"""Iteration XLI: exact rational certificate for a necessary Parshin constant.

All assertions operate on Python fractions, never on approximate Gamma,
logarithm, or pi values. The geometric inputs (Bost--Mestre--Moret-Bailly's
model, exact Faltings height identity, and Faltings' e >= 0) are PUBLISHED
EXTERNAL THEOREMS, not proved by this finite arithmetic verifier.

For q=1,2,3,4, Euler's integral gives Gamma(q/5); Taylor remainder bounds
for exp(-t) on t>=0 and tail <= exp(-32) justify gamma_interval below.
Machin's formula gives pi=16 atan(1/5)-4 atan(1/239).
"""
from fractions import Fraction as F
from math import factorial

ZERO, ONE = F(0), F(1)

def exp_lower(x, terms):
    assert x >= 0 and terms >= 1
    return sum((x**k / factorial(k) for k in range(terms)), ZERO)

def exp_upper(x, n):
    # Terms 0..n, geometric majorant from term n+1 onward.
    assert x > 0 and n+2 > x
    s = exp_lower(x, n+1)
    first = x**(n+1) / factorial(n+1)
    return s + first / (ONE - x/F(n+2))

def atan_interval(x, n=7):
    # alternating Maclaurin series for 0<x<1, with 2n+1 terms
    assert 0 < x < 1
    even_partial = sum(((-1)**k*x**(2*k+1)/F(2*k+1)
                        for k in range(2*n+1)), ZERO)
    odd_partial = even_partial - x**(4*n+3)/F(4*n+3)
    return odd_partial, even_partial

def gamma_interval(a, n=60, trunc=70):
    # Integrate exp(-t) alternating Taylor bounds on 0..32 exactly;
    # 32**(a/5)=2**a makes every endpoint rational.
    assert a in (1,2,3,4)
    x = F(a,5)
    def integral_partial(max_k):
        return sum(((-1)**k * F(2**a * 32**k,1) /
                    ((x+k)*factorial(k)) for k in range(max_k+1)),ZERO)
    left = integral_partial(2*n+1)
    middle_upper = integral_partial(2*n)
    # 0<=int_32^inf t^(x-1) exp(-t) dt <= exp(-32).
    # exp(32)>=sum_{k=0}^{trunc-1}32**k/k!  > 0.
    far_upper = ONE / exp_lower(F(32),trunc)
    right = middle_upper + far_upper
    assert 0 < left < right
    return left, right

def main():
    # Rigorous rational pi enclosure (Machin + alternating arctangent).
    l5,u5 = atan_interval(F(1,5))
    l239,u239 = atan_interval(F(1,239))
    pi_low=16*l5-4*u239
    pi_up=16*u5-4*l239
    assert 0<pi_low<pi_up<F(31416,10000)

    # Useful exponential/log bounds, all via polynomial positivity.
    assert exp_lower(F(919,500),15)>2*F(31416,10000)   # log(2pi)<1.838
    assert exp_lower(F(347,500),11)>2                   # log2<0.694
    assert exp_lower(F(161,100),19)>5                   # log5<1.61

    g={a:gamma_interval(a) for a in (1,2,3,4)}
    p_lower=g[1][0]**5*g[2][0]**3*g[3][0]/g[4][1]
    p_upper=g[1][1]**5*g[2][1]**3*g[3][1]/g[4][0]
    assert p_lower>0

    # h = log(4*pi) - (1/2) log(P).
    # h<-2597/1000 iff P > (4*pi)^2 exp(5194/1000).
    x=F(5194,1000)
    threshold=16*pi_up**2*exp_upper(x,40)
    assert p_lower > threshold

    # K: [K:Q]=40 and |disc K|=2^72*5^85 (BMM), hence
    # dK=(72*log2+85*log5)/40<117/25=4.68.
    root_disc_bound=(72*F(347,500)+85*F(161,100))/40
    assert root_disc_bound<F(117,25)

    # Noether: delta_F=12h-e+8log(2*pi); with e>=0:
    # delta_F < -16.460-e.
    d_coeff=12*F(-2597,1000)+8*F(919,500)
    assert d_coeff==F(-823,50)  # -16.46

    # Parshin's corrected formula (10), for g=2, normalized, is
    # e <= c1*delta_F + 2*c2*dK + c3.
    # With c1=3,c2=1: c3>40.02+4e >= 40.02.
    constant_needed=-3*d_coeff-2*F(117,25)
    assert constant_needed==F(2001,50)

    # Counterexample to the naive arithmetic c1^2 <= A c2:
    # arithmetic c2=12h-e+2dK<12*(-2.597)+2*(4.68)<0,
    # arithmetic c1^2=e+4dK>0 (dK>0, e>=0).
    naive_c2_bound=12*F(-2597,1000)+2*F(117,25)
    assert naive_c2_bound<0

    print('All exact-rational verification gates passed.')
    print('Source: Bost--Mestre--Moret-Bailly (1990), genus-2 y^2+y=x^5')
    print('Gamma product rational lower bound:',format(float(p_lower),'.11f'))
    print('Gamma product threshold:',format(float(threshold),'.11f'))
    print('Certified: stable Faltings height h < -2597/1000')
    print('Certified: root discriminant dK < 117/25')
    print('Certified: Faltings delta < -823/50 - e')
    print('Certified: for (c1,c2)=(3,1), c3 >',constant_needed,'=',float(constant_needed))
    print('Certified: naive arithmetic c2 <',float(naive_c2_bound),'and c1^2 > 0')

if __name__=='__main__': main()
