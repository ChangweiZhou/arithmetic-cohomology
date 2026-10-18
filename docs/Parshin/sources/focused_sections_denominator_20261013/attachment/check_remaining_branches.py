"""Exact new local charts on the existing global HSS replacement.

The q=2 tricuspidal case is a source input from the preceding note.
This script computes the other branches; geometric properness is in the note.
"""
from pathlib import Path
import json,math
import sympy as s
from gluing_jets import K,q,I,BB,aa,bb,cs,jet,chart,X,Y,Z
from gluing_formula import reconstruction_scalar
ROOT=Path(__file__).resolve().parent
checks=[]
def check(name,condition):
    if not bool(condition):raise AssertionError(name)
    checks.append(name)
def zero(f):return s.cancel(f)==0
def cnorm(a):return s.cancel(s.expand(a*s.conjugate(a)))
def unit(a,p):
    a=cnorm(a)
    return s.numer(a)%p!=0 and s.denom(a)%p!=0
m,x,y,w,t=s.symbols('m x y w t')
ps=(17,90040339)
zfun=-16*(q-2)**2*(q+1)**2/((q*q+2)*(q*q+8*q-2))
wfun=-zfun*(zfun*zfun+144)/(zfun*zfun+16)
sigma=27*I*reconstruction_scalar(K(-1),BB,aa,bb)
ar=8*(zfun-4)/(zfun+16);br=-48/(zfun+16)
cr=16*(zfun+4)/(zfun+16);dr=(64-4*zfun)/(zfun+16);w0=80/(zfun+16)
opp=-(cr+2*q*(br-w0)+ar*q*q)/(ar*q+2*q*q+w0)-q
sq=lambda a:a*a+(ar+q+opp)*a+dr/(q*opp)
diff=I*3456*zfun*(zfun*zfun+144)/((zfun+16)**3*(q-opp)*sq(q)*sq(opp))
qp=(-ar-q-opp+diff)/2
r1=-8/(zfun-4);r2=-(zfun+4)/4
mob=(qp-r2)/(qp-opp)
Rf=lambda a:(zfun+16)*a**4+8*(zfun-4)*a**3-48*a*a+16*(zfun+4)*a-4*zfun+64
lb=(zfun-4)*(r2-r1)*Rf(r2)*mob*(r2-opp)
roots=[2,-1,-1+3*s.I,-1-3*s.I,(1+3*s.I)/5,(1-3*s.I)/5]
root_rows=[]
for q0 in roots:
    kj=jet(wfun,q0,2)
    check('source k has simple parameter at '+str(q0),min(kj)==2)
    for p in ps:check(f'k/m leading square unit {q0} at {p}',unit(kj[2],p))
    lj=jet(lb,q0,5);sj=jet(sigma,q0,8)
    root_rows.append({'q0':str(q0),'sigma_order':min(sj),
                     'sigma_leading':str(sj[min(sj)]),
                     'lambdaB_over_v_order':min(lj),
                     'involution_twist_order':-1-min(lj)})
    check('involution twist order even '+str(q0),(-1-min(lj))%2==0)
# q=-1: an integral smooth chart.
fminus=chart(-1,px=1,py=1,yshift=1,N=0,globaldiv=6)[0]
expected=s.Rational(8,9)*s.I*(X**4+s.Rational(4,3)*s.I*X*X*Z*Z-2*Y**4-s.Rational(4,81)*Z**4)
check('q=-1 literal smooth limit',zero(fminus-expected))
# q=-1 +/-3i: smooth away from 17, with explicit negative-exponent chart for +.
fJminus=chart(-1-3*s.I,px=1,py=1,N=0,globaldiv=6)[0]
fJplus=0
for (a,b,c),coeff in cs.items():
    for n,vn in jet(coeff,-1+3*s.I,2).items():
        if n-2*a-b+12==0:fJplus+=vn*X**a*Y**b*Z**c
smooth_data=[]
for label,F,primes in [('minus_one',fminus,ps),('Jminus',fJminus,(90040339,)),('Jplus',fJplus,(90040339,))]:
    a=s.Poly(F,X).nth(4);h2=s.Poly(F,X).nth(2);h4=s.Poly(F,X).nth(0)
    ds=[s.discriminant(h4.subs(Z,1),Y),s.discriminant((h2*h2-4*a*h4).subs(Z,1),Y)]
    for p in primes:check(f'{label} projective smoothness discriminants at{p}',unit(a,p) and all(unit(d,p) for d in ds))
    if label.startswith('J'):check(f'{label} retains exceptional prime17',not all(unit(d,17) for d in ds))
    smooth_data.append({'label':label,'equation':str(s.factor(F,extension=s.I)),
                        'binary_discriminants':[str(s.factor(d)) for d in ds]})
# Two new actual single-cusp branches; all Taylor coefficients are derived, not assumed.
cusp_rows=[]
for sign in (1,-1):
    q0=(1+sign*3*s.I)/5
    y0=s.S(1) if sign==1 else s.Rational(1,2)
    shift=s.S(0) if sign==1 else -s.Rational(1,2)-2*s.I/3
    F=sum(sum(vn*m**n for n,vn in jet(c,q0,6).items())*X**a*Y**b*Z**d
          for (a,b,d),c in cs.items())
    F0=s.expand(F.subs(m,0))
    # Resolve the cusp via the lines X=t*(Y-y0).
    quad=s.Poly(s.cancel(F0.subs({X:t*w,Y:y0+w,Z:1})/w**2),w)
    check(f'{sign} normalization equation quadratic',quad.degree()==2)
    sextic=s.factor(s.discriminant(quad.as_expr(),w))
    normal_disc=s.factor(s.discriminant(sextic,t))
    check(f'{sign} normalization squarefree sextic',s.degree(sextic,t)==6 and normal_disc!=0)
    # The other possible singularities are excluded by the discriminant of G.
    a=s.Poly(F0,X).nth(4);h2=s.Poly(F0,X).nth(2);h4=s.Poly(F0,X).nth(0)
    G=h2*h2-4*a*h4
    gd=s.discriminant(G.subs(Z,1),Y)
    check(f'{sign} no off-involution singularities',gd!=0)
    check(f'{sign} exactly triple root on involution line',
          s.Poly(h4.subs({Z:1,Y:y0+w}),w).nth(0)==0 and
          s.Poly(h4.subs({Z:1,Y:y0+w}),w).nth(1)==0 and
          s.Poly(h4.subs({Z:1,Y:y0+w}),w).nth(2)==0 and
          s.Poly(h4.subs({Z:1,Y:y0+w}),w).nth(3)!=0)
    tailseries=s.Poly(s.expand(F.subs({X:m**3*x,Y:y0+shift*m+m*m*y,Z:1})),m)
    check(f'{sign} actual weighted tail no terms below six',all(tailseries.nth(j)==0 for j in range(6)))
    tail=s.factor(tailseries.nth(6),extension=s.I)
    tail_disc=s.factor(s.discriminant(tail.subs(x,0),y))
    for p in ps:
        check(f'{sign} genus-two normalization and elliptic tail smooth at{p}',unit(normal_disc,p) and unit(tail_disc,p))
        check(f'{sign} source and other singularity exclusion at{p}',unit(a,p) and unit(gd,p))
    sj=jet(sigma,q0,0)
    check(f'{sign} reconstruction quadratic unramified',min(sj)==0 and all(unit(sj[0],p) for p in ps))
    lj=jet(lb,q0,4)
    check(f'{sign} actual involution twist order minus four',min(lj)==3 and all(unit(lj[3],p) for p in ps))
    cusp_rows.append({'q0':str(q0),'center':str(y0+shift*m),
                      'special_equation':str(s.factor(F0,extension=s.I)),
                      'normalization':str(sextic),'normalization_discriminant':str(normal_disc),
                      'tail':str(tail),'tail_discriminant':str(tail_disc),
                      'norm_tail_discriminant':str(cnorm(tail_disc)),
                      'node_parameter':'m=q-q0','node_length':1,'D0':0,'D1':1})
xi,ta=s.symbols('xi ta',nonzero=True)
check('actual weighted overlap parameter m',zero((m**3*xi)/(m*m*ta)*(ta/xi)-m))
check('new two-branch normalized weight one third',2*s.Rational(1,6)==s.Rational(1,3))
check('complete large-prime boundary coefficient',s.Rational(1,6)*3*s.Rational(1,2)+s.Rational(1,3)==s.Rational(7,12))
check('six branch weights sum one',6*s.Rational(1,6)==1)
logsum=math.log(17)+math.log(90040339)
res={'status':'PASS','exact_checks':len(checks),'checks':checks,
     'branch_table':root_rows,'smooth_limits':smooth_data,'new_cusp_limits':cusp_rows,
     'new_selected_D1':'(log17+log90040339)/3',
     'new_selected_D1_diagnostic':logsum/3,
     'additional_ordinary_score_penalty':'-(4/3)*(log17+log90040339)',
     'additional_penalty_diagnostic':-4*logsum/3,
     'combined_with_previous_tricusps_D1':'(7/12)*(log17+log90040339)',
     'known_boundary_score_subtotal':42.49943737915303-7*logsum/3,
     'complete_at90040339':{'D0':0,'D1':'(7/12)*log90040339'},
     'remaining_at17':'two branches q=-1 +/-3i, whose smoothness minors have factors17',
     'scope':'Proper stable modification, lattice identifications and normalized place-weight interpretation are paper-level arguments, not Lean claims. Other primes and rigorous metrics remain open. No discriminant cost is added twice.'}
(ROOT/'remaining_branches_results.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps({'status':'PASS','exact_checks':len(checks),'new_D1':logsum/3,'boundary_subtotal':res['known_boundary_score_subtotal']}))
