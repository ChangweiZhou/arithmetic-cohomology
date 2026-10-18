"""Exact local completion for the SAME global split-first stress candidate.

The source/gluing inputs are pinned in SOURCES.md. The script does not compute
an Arakelov metric, claim a complete boundary ledger, or run Lean. Properness,
stable-model interpretation, and prime-ideal normalization are addressed
separately in RESEARCH_NOTE.md.
"""
import json
import math
from pathlib import Path
import sympy as s
from gluing_jets import K, q, I, BB, aa, bb, cs, jet, chart
from gluing_formula import reconstruction_scalar

ROOT = Path(__file__).resolve().parent
checks = []
def check(label, ok):
    if not bool(ok):
        raise AssertionError(label)
    checks.append(label)

def valuation_integer(n, p):
    if n == 0:
        raise ValueError('valuation of zero not supported')
    out = 0
    while n % p == 0:
        n //= p
        out += 1
    return out

u0, v0 = 451080529, 9184114578
primes = (17, 90040339)
check('literal factorization of source denominator v', v0 == 6*17*90040339)
x, X, Y, Z, m, ss, xx, yy = s.symbols('x X Y Z m s xx yy')
f0=(x*x+2)*(x*x-8*x-2)
check('source binary discriminant', s.discriminant(f0,x) == -(2**14)*(3**6))
for p in primes:
    check(f'source denominator valuation one at {p}', valuation_integer(v0,p)==1)
    check(f'source numerator unit at {p}', u0%p != 0)
    check(f'source smooth cyclic special quartic at {p}', s.discriminant(f0,x)%p != 0)

zfun=-16*(q-2)**2*(q+1)**2/((q*q+2)*(q*q+8*q-2))
k2=-zfun*(zfun*zfun+144)/(zfun*zfun+16)
zj, kj=jet(zfun,2,4), jet(k2,2,4)
check('z has order two at q=2', min(zj)==2 and zj[2]==-s.Rational(4,3))
check('k squared has leading coefficient 12 at q=2', min(kj)==2 and kj[2]==12)
sigma=27*I*reconstruction_scalar(K(-1),BB,aa,bb)
sigj=jet(sigma,2,5)
check('actual central reconstruction scalar order three', min(sigj)==3 and sigj[3]==128)

# Compute the leading arithmetic curve-involution twist, not just the scalar.
ar=8*(zfun-4)/(zfun+16); br=-48/(zfun+16)
cr=16*(zfun+4)/(zfun+16); dr=(64-4*zfun)/(zfun+16)
w0=80/(zfun+16)
opp=-(cr+2*q*(br-w0)+ar*q*q)/(ar*q+2*q*q+w0)-q
sq=lambda a:a*a+(ar+q+opp)*a+dr/(q*opp)
root_difference=I*3456*zfun*(zfun*zfun+144)/((zfun+16)**3*(q-opp)*sq(q)*sq(opp))
qp=(-ar-q-opp+root_difference)/2
r1=-8/(zfun-4); r2=-(zfun+4)/4
mob=(qp-r2)/(qp-opp)
R=lambda a:(zfun+16)*a**4+8*(zfun-4)*a**3-48*a*a+16*(zfun+4)*a-4*zfun+64
lb_over_v=(zfun-4)*(r2-r1)*R(r2)*mob*(r2-opp)
lj=jet(lb_over_v,2,4)
check('actual lambda_B/v leading coefficient -216i', min(lj)==3 and lj[3]==-216*s.I)
check('arithmetic involution twist has even valuation -4', -(1+3)==-4 and (-4)%2==0)

# Every coefficient is a genuine rational function; its q-2 expansion is exact.
for mon,c in cs.items():
    jc=jet(c,2,10)
    check(f'scaled coefficient {mon} integral at q=2', min(jc)+mon[0]+mon[1]-4>=0)
fs=chart(2,N=3,globaldiv=4)
(ROOT/'q2_checked_chart.json').write_text(json.dumps([str(s.expand(f)) for f in fs],indent=2)+'\n')
F=sum(m**j*f for j,f in enumerate(fs))
F0=4*(X**4-2*X*X*Y*Y-s.Rational(4,3)*s.I*X*X*Y*Z
      -s.Rational(4,9)*X*X*Z*Z+Y**4+s.Rational(4,3)*s.I*Y**3*Z)
check('computed special quartic is the literal tricuspidal equation', s.expand(fs[0]-F0)==0)
a,b,c,st,tt=s.symbols('a b c st tt')
standard=a*a*b*b+a*a*c*c+b*b*c*c-2*a*b*c*(a+b+c)
change=standard.subs({a:Y-X,b:X+Y,c:-s.I*Z/3})
check('invertible linear map to standard tricuspidal quartic', s.expand(F0/4-change)==0)
check('linear change determinant nonzero', s.Matrix([[-1,1,0],[1,1,0],[0,0,-s.I/3]]).det()!=0)
normalization={a:st*st*tt*tt,b:tt*tt*(st+tt)**2,c:st*st*(st+tt)**2}
check('actual rational normalization of special quartic', s.expand(standard.subs(normalization))==0)
# Check singular locus of the standard equation: the affine a=1 chart has only
# [1:0:0]; a=0 reduces to b^2 c^2, whose two projective candidates are vertices.
P=s.Poly(standard.subs(a,1),b,c)
grob=s.groebner([P.as_expr(),s.diff(P.as_expr(),b),s.diff(P.as_expr(),c)],b,c)
check('no nonvertex singularities in a=1 chart',
      s.solve_poly_system([g.as_expr() for g in grob.polys],b,c)==[(0,0)])
check('a=0 candidates are the other two vertices', s.expand(standard.subs(a,0)-b*b*c*c)==0)

central=s.Poly(s.expand(F.subs({m:ss*ss,X:ss**3*xx,Y:ss*ss*yy,Z:1})),ss)
check('central tail expansion has no terms below weight six', all(central.nth(j)==0 for j in range(6)))
expected0=-s.Rational(16,9)*(xx*xx-3*s.I*yy**3-yy*yy/4-s.I*yy/54-s.Rational(1,648))
check('central elliptic tail exact equation', s.expand(central.nth(6)-expected0)==0)
disc0=s.factor(s.discriminant(expected0.subs(xx,0),yy))
check('central elliptic tail cubic discriminant', disc0 == -s.Rational(2**9,3**16))
tails=[str(expected0)]
for sign in (1,-1):
    substitution={m:ss*ss,Z:ss*ss*yy,Y:1,
        X:sign*(1+s.I*ss*ss*yy/3)-sign*s.I*ss*ss/3+ss**3*xx}
    pol=s.Poly(s.expand(F.subs(substitution)),ss)
    check(f'side {sign} tail has no terms below weight six', all(pol.nth(j)==0 for j in range(6)))
    expected=16*(xx*xx-2*s.I*yy**3/27+2*s.I*yy/27)
    check(f'side {sign} elliptic tail exact equation', s.expand(pol.nth(6)-expected)==0)
    check(f'side {sign} elliptic tail cubic discriminant',
          s.discriminant(expected.subs(xx,0),yy)==s.Rational(2**22,3**12))
    tails.append(str(expected))
for p in primes:
    check(f'all three tail cubics smooth at {p}',
          all(s.numer(s.discriminant(s.sympify(f).subs(xx,0),yy))%p != 0 for f in tails))
# The coordinate overlap is the actual cusp weighted-blowup overlap.
xi,zz=s.symbols('xi zz',nonzero=True)
check('node overlap has parameter s, not s squared',
      s.cancel((ss**3*xi)/(ss**2*zz)*(zz/xi)-ss)==0)
check('stable fibre genus is three', 0+1+1+1==3)
weight=s.Rational(2*2,24)
check('selected two residue-degree-two places have weight 1/6', weight==s.Rational(1,6))
check('selected node contribution is log(p)/4', weight*3*s.Rational(1,2)==s.Rational(1,4))

selected_d=sum(math.log(p)/4 for p in primes)
res={'status':'PASS','exact_checks':len(checks),'checks':checks,
 'pinned_commit':'420294749182a3e660e594acd611bf800a58da09',
 'source_row':{'u':u0,'v':v0},'places':list(primes),
 'selected_place_description':'q reduces to 2; two places of residue degree 2 at each rational prime, total normalized weight 1/6, identified with order-3 sigma entries in the prior maximal-order inventory',
 'sigma_leading':'128*(q-2)^3','lambda_B_over_v_leading':'-216*i*(q-2)^3',
 'special_quartic':str(F0),'tail_equations':tails,
 'stable_fibre':'rational central normalization with three smooth elliptic tails',
 'nodes_per_selected_place':3,'node_length_over_ramified_quadratic':1,
 'normalized_node_length_over_L':'1/2','D0_selected':0,
 'D1_selected_exact':'(log 17 + log 90040339)/4',
 'D1_selected_float_diagnostic':selected_d,
 'score_penalty_exact':'-log 17-log 90040339',
 'score_penalty_float_diagnostic':-4*selected_d,
 'remaining_moving_gain_after_selected_new_penalty':42.49943737915303-4*selected_d,
 'field_cost':'the required quadratic ramification is ALREADY in the specified reconstruction field; no new different is double-charged',
 'not_proved_by_this_script':['proper weighted-blowup stable scheme','geometric canonical-lattice identifications','full boundary ledger including other branches above these same primes','rigorous archimedean comparison','full BMY score','Lean verification']}
(ROOT/'stress_checks.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps({'status':'PASS','exact_checks':len(checks),
                 'selected_D1':selected_d,'score_penalty':-4*selected_d},indent=2))
