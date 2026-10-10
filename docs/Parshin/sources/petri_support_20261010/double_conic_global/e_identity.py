"""(e) Global identity on the double-conic line, checked exactly and numerically.

Integer a, |a| >= 1:
   H_odd(a)  = sum_{p odd} v_p(a) log p
   D0_odd(a) = sum_{p odd} 2 v_p(4a^4-1) log p
   CLAIM: H_odd = D0_odd/8 - (1/2) log 2 - (1/4) log(1 - 1/(4a^4)) - v_2(a) log 2.
Exact form (exponentiate x8):  prod_{p odd} p^{8 v_p(a)} * 2^4 * 2^{8 v_2(a)} * (1 - 1/(4a^4))^2
                               == prod_{p odd} p^{2 v_p(4a^4-1)}           (rational identity)

Rational a = u/v, gcd(u,v)=1, u != 0:
   H_odd  = sum_{p odd} v_p(u) log p                 (Petri index at odd p | u)
   D0_odd = sum_{p odd} 2 v_p(4u^4 - v^4) log p      (= 2 v_p(4a^4-1) log p since p | 4u^4-v^4 => p not| v)
   M = max(|2u|, |v|),  Lambda_inf = log(M^4/|4u^4 - v^4|) >= 0,  lamH_inf = log max(1, |v|/|2u|) >= 0
   CLAIM: H_odd + lamH_inf = D0_odd/8 + Lambda_inf/4 - log 2 - v_2(u) log 2 + (1/4) v_2(4u^4-v^4) log 2,
          v_2(4u^4 - v^4) in {0, 2}.
"""
import random
from fractions import Fraction
from sympy import factorint
import mpmath as mp

mp.mp.dps = 60
LOG2 = mp.log(2)


def odd_ledgers(n):
    """return (exp-form product, log-sum) over odd primes of |n| with exponent multiplier."""
    fac = factorint(abs(n))
    return fac


def check_int(a):
    fa = factorint(abs(a))
    M = 4*a**4 - 1
    fM = factorint(M)
    assert 2 not in fM
    v2 = fa.get(2, 0)
    # exact rational check
    lhs = Fraction(1)
    for p, e in fa.items():
        if p != 2:
            lhs *= Fraction(p)**(8*e)
    lhs *= Fraction(2)**4 * Fraction(2)**(8*v2) * (1 - Fraction(1, 4*a**4))**2
    rhs = Fraction(1)
    for p, e in fM.items():
        rhs *= Fraction(p)**(2*e)
    exact_ok = (lhs == rhs)
    # float check
    H = mp.fsum(e*mp.log(p) for p, e in fa.items() if p != 2)
    D0 = mp.fsum(2*e*mp.log(p) for p, e in fM.items())
    R = D0/8 - LOG2/2 - mp.log(1 - mp.mpf(1)/(4*mp.mpf(a)**4))/4 - v2*LOG2
    return exact_ok, H - R, H, D0


def check_rat(u, v):
    fu = factorint(abs(u)) if abs(u) > 1 else {}
    Q = 4*u**4 - v**4
    fQ = factorint(abs(Q))
    v2u = fu.get(2, 0)
    v2Q = fQ.get(2, 0)
    assert v2Q in (0, 2) and (v2Q == 2) == (v % 2 == 0)
    H = mp.fsum(e*mp.log(p) for p, e in fu.items() if p != 2)
    D0 = mp.fsum(2*e*mp.log(p) for p, e in fQ.items() if p != 2)
    Mx = max(abs(2*u), abs(v))
    Lam = mp.log(mp.mpf(Mx)**4/abs(Q))
    lamH = mp.log(max(mp.mpf(1), mp.mpf(abs(v))/abs(2*u)))
    lhs = H + lamH
    rhs = D0/8 + Lam/4 - LOG2 - v2u*LOG2 + mp.mpf(v2Q)/4*LOG2
    # exact exponentiated form:  8*(lhs - rhs) = 0  <=>
    #  oddpart(u)^8 * max(1,|v|/|2u|)^8 * 2^8 * 2^{8 v2u} * |Q|^2 / (M^8 * 2^{2 v2Q} * oddpart(Q)^2) == 1
    ou = Fraction(1)
    for p, e in fu.items():
        if p != 2:
            ou *= Fraction(p)**e
    oQ = Fraction(1)
    for p, e in fQ.items():
        if p != 2:
            oQ *= Fraction(p)**e
    lamHfrac = max(Fraction(1), Fraction(abs(v), abs(2*u)))
    E = (ou**8 * lamHfrac**8 * Fraction(2)**8 * Fraction(2)**(8*v2u) * Fraction(Q)**2 /
         (Fraction(Mx)**8 * Fraction(2)**(2*v2Q) * oQ**2))
    return E == 1, lhs - rhs, Lam, lamH


if __name__ == '__main__':
    worst = mp.mpf(0)
    allex = True
    print("a = 5^m and 3^m:")
    for base in (5, 3):
        for m in range(1, 11):
            a = base**m
            ex, diff_, H, D0 = check_int(a)
            allex &= ex
            worst = max(worst, abs(diff_))
            print(f"  a={base}^{m}: exact={ex}  |H_odd - RHS|={mp.nstr(abs(diff_), 5)}  "
                  f"H_odd={mp.nstr(H, 12)}  D0_odd/8={mp.nstr(D0/8, 12)}  H_odd/(2*D0_odd)={mp.nstr(H/(2*D0), 8)}")
    random.seed(20261010)
    ints = [random.choice([-1, 1])*random.randint(1, 10**7) for _ in range(200)]
    ints += [2**k for k in range(1, 12)] + [6, 12, 48, 2*3**7]
    for a in ints:
        ex, diff_, H, D0 = check_int(a)
        allex &= ex
        worst = max(worst, abs(diff_))
    print(f"\n{len(ints)} further integers (200 random in [-1e7,1e7], powers of 2, mixed): all exact={allex}, "
          f"max float |H_odd - RHS| = {mp.nstr(worst, 5)}")

    # rational a = u/v
    allr = True
    worst = mp.mpf(0)
    random.seed(7)
    cnt = 0
    examples = []
    while cnt < 300:
        u = random.choice([-1, 1])*random.randint(1, 10**5)
        v = random.randint(1, 10**5)
        from math import gcd
        if gcd(u, v) != 1:
            continue
        ex, d, Lam, lamH = check_rat(u, v)
        allr &= ex
        worst = max(worst, abs(d))
        cnt += 1
        if cnt <= 5:
            examples.append((u, v, mp.nstr(Lam, 8), mp.nstr(lamH, 8)))
    # near-root examples: u/v close to 1/sqrt2 (continued fraction convergents of 1/sqrt2)
    near = [(1, 1), (2, 3), (5, 7), (12, 17), (29, 41), (70, 99), (169, 239), (408, 577), (985, 1393)]
    print(f"\n300 random rationals u/v (|u|,v <= 1e5): exact identity holds for all = {allr}, "
          f"max float error = {mp.nstr(worst, 5)}")
    print("  sample (u, v, Lambda_inf, lamH_inf):", examples)
    print("  convergents of 1/sqrt2 (archimedean proximity to Delta_0):")
    for u, v in near:
        ex, d, Lam, lamH = check_rat(u, v)
        Q = 4*u**4 - v**4
        print(f"    a={u}/{v}: 4u^4-v^4={Q}, Lambda_inf={mp.nstr(Lam, 8)}, exact={ex}")
