#!/usr/bin/env python3
"""Reproduce the attached research note from the labelled HSS gluing.

No alternative field discriminant, stable model or cycle height is assigned.
Witnesses are reconstructed from the inventory and compared with the supplied
archive. We do not execute the supplied scripts or count their printed claims.
"""
import hashlib
import json
from pathlib import Path
import sympy as s
from genus3_gluing_formula import reconstruction_scalar
from run_genus3_split_first import U as SOURCE_U, V as SOURCE_V
from run_genus3_split_first import branch_quartic, opposite_root, modulus_value

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'docs/Parshin/sources/bidirectional_20261012'
q = s.Symbol('q')


def data():
    r = q*q+2*q-2
    j = q*q+2*q+10
    p = q*q-10*q-2
    h = 13*q**4-8*q**3+24*q*q+16*q+52
    v2, v3, v4 = 7*q*q+8*q-8, q**3+8*q*q+10*q+12, q**4+2*q*q-4*q+2
    b0 = (q-2)*v2*v3*v4
    R0 = p*h*b0
    Dsrc = ((q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)
            *(17*q**4+20*q**3-24*q*q-40*q+68))
    inventory = ROOT/'docs/Parshin/sources/split_first_milestone_20261012/inventory.gp'
    raw = next(line[4:-1] for line in inventory.read_text().splitlines() if line.startswith('sig='))
    sigma = s.sympify(raw.replace('qL','q').replace('iL','I').replace('^','**'))
    real = s.expand(sigma).coeff(s.I, 0)
    imag = s.expand(sigma).coeff(s.I, 1)
    C = 9216*(q-2)**3*(q+1)**6*p**3*v2*v3*v4/(r**4*j**4*h**2)
    D = j**10*h**5
    S, T = s.cancel(real/C*D), s.cancel(imag/C*D)
    # The two degree-sixteen factors are derived from the inventory imaginary
    # part, rather than copied from an unavailable attachment.
    factors = [factor for factor, power in s.factor_list(T)[1] if s.degree(factor,q)==16]
    assert len(factors)==2
    for l16,k16 in (factors, factors[::-1]):
        uu, vv = 3*(q-2)*v3*l16, 2*(q+1)**2*p*k16
        if s.expand(uu*uu+vv*vv-D)==0:
            break
    else:
        raise AssertionError('degree-sixteen Pythagorean witnesses')
    s0 = 96*(q-2)*(q+1)**3*p/(r*r*j**7*h**4)
    bp = ((5*q-1-3*s.I)*(q*q-(2+6*s.I)*q+6*s.I)
          *(17*q*q+(6+10*s.I)*q-8-2*s.I)
          *(73*q*q+(158+114*s.I)*q-176-66*s.I)
          *(q**3-(5+5*s.I)*q*q-(16+10*s.I)*q-10-14*s.I))
    bm = s.conjugate(bp).subs(s.conjugate(q),q)
    return locals()


def labelled_gluing():
    # Exact polynomial-domain arithmetic avoids repeatedly expanding enormous
    # expression trees. This still calls the repository's HSS scalar directly.
    from sympy.polys.domains import QQ_I
    K=QQ_I.frac_field('q')
    qq,ii=K.gens[0],K.convert(s.I)
    z = -16*(qq-2)**2*(qq+1)**2/((qq*qq+2)*(qq*qq+8*qq-2))
    opp = opposite_root(qq,z)
    ar, dr = 8*(z-4)/(z+16), (64-4*z)/(z+16)
    rem = lambda x: x*x+(ar+qq+opp)*x+dr/(qq*opp)
    delta = ii*3456*z*(z*z+144)/((z+16)**3*(qq-opp)*rem(qq)*rem(opp))
    qp, qm = (-ar-qq-opp+delta)/2, (-ar-qq-opp-delta)/2
    r1, r2 = -8/(z-4), -(z+4)/4
    mobius_scale = (qp-r2)/(qp-opp)
    mobius = lambda x: mobius_scale*(x-opp)/(x-r2)
    beta,h1,h2 = map(mobius, (qm,r1,qq))
    aa,bb = -h1-h2, h1*h2
    variants = {}
    for alpha,lam in ((s.Integer(-1),-27*s.I),(s.Integer(2),-27*s.I),(s.Rational(1,2),-216*s.I)):
        variants[str(alpha)] = K.to_sympy(-K.convert(lam)*reconstruction_scalar(K.convert(alpha),beta,aa,bb))
    return {'z':K.to_sympy(z),'opposite':K.to_sympy(opp),'qplus':K.to_sympy(qp),'qminus':K.to_sympy(qm),
            'beta':K.to_sympy(beta),'a':K.to_sympy(aa),'b':K.to_sympy(bb),'variants':variants}


def run():
    OUT.mkdir(parents=True,exist_ok=True)
    checks=[]
    def check(label, condition):
        if not condition: raise AssertionError(label)
        checks.append(label)
        print('PASS',label,flush=True)
    d=data()
    check('explicit sum of squares D=U^2+V^2',s.expand(d['uu']**2+d['vv']**2-d['D'])==0)
    check('inventory real numerator S=U^2-V^2',s.expand(d['uu']**2-d['vv']**2-d['S'])==0)
    check('inventory imaginary numerator T=2UV',s.expand(2*d['uu']*d['vv']-d['T'])==0)
    check('retained rational square C/D=R0*s0^2',s.cancel(d['C']/d['D']-d['R0']*d['s0']**2)==0)
    for name,degree in (('R0',16),('Dsrc',12)):
        poly=s.Poly(d[name],q)
        check(name+' exact degree',poly.degree()==degree)
        check(name+' squarefree',s.gcd(poly,poly.diff()).degree()==0)
    check('disjoint source and reconstruction branch sets',s.gcd(d['R0'],d['Dsrc'])==1)
    for a,b in (('b0','bp'),('b0','bm'),('bp','bm')):
        check(a+'/'+b+' coprime over Q(i)',s.Poly(s.gcd(d[a],d[b],extension=s.I),q).degree()==0)
        norm=s.expand(s.resultant(d[a],d[b],q)*s.conjugate(s.resultant(d[a],d[b],q))).subs(s.conjugate(q),q)
        d[a+'_'+b+'_resultant_norm']=str(s.factorint(int(norm)))
        d[a+'_'+b+'_resultant_factors']={str(p):int(e) for p,e in s.factorint(int(norm)).items()}
    gl=labelled_gluing()
    check('independent HSS scalar equals inventory',s.cancel(gl['variants']['-1']-d['sigma'])==0)
    attachment=OUT/'attachment'
    archive_checks={}
    square_witnesses={}
    if attachment.exists():
        from sympy.polys.domains import QQ_I
        K=QQ_I.frac_field('q')
        for name,digest in json.loads((attachment/'SHA256.json').read_text()).items():
            archive_checks[name]=hashlib.sha256((attachment/name).read_bytes()).hexdigest()==digest
            check('archive SHA256 '+name,archive_checks[name])
        variants=json.loads((attachment/'gluing_variants.json').read_text())
        comparison=json.loads((attachment/'compare_variants.json').read_text())
        for tag,a,b in (('AB','b0','bp'),('AC','b0','bm'),('BC','bp','bm')):
            check('independent resultant norm factorization '+tag,
                  d[a+'_'+b+'_resultant_factors']==comparison[tag]['norm_factors'])
        ws={}
        for label,(name,row) in zip(('-1','2','1/2'),variants.items()):
            cn,fn=s.sympify(row['numerator_factors'])
            cd,fd=s.sympify(row['denominator_factors'])
            raw=K.from_sympy(cn)/K.from_sympy(cd)
            witness=K.one
            for factor,power in fn:
                power=int(power)
                raw*=K.from_sympy(factor)**power
                witness*=K.from_sympy(factor)**(power//2)
            for factor,power in fd:
                power=int(power)
                raw/=K.from_sympy(factor)**power
                witness/=K.from_sympy(factor)**((power+1)//2)
            check('archive actual scalar '+label,raw==K.from_sympy(gl['variants'][label]))
            rep=K.from_sympy(s.sympify(row['representative']))
            check('retained square witness '+label,raw==rep*witness**2)
            ws[label]=K.to_sympy(witness)
            square_witnesses[label]=str(ws[label])
            primitive=d['p']*d['h']*d[{'-1':'b0','2':'bp','1/2':'bm'}[label]]
            const=s.sympify(comparison[name]['constant'])
            check('primitive representative constant '+label,
                  rep==K.from_sympy(const*primitive))
        cplus=s.sympify(list(comparison.values())[1]['constant'])
        cminus=s.sympify(list(comparison.values())[2]['constant'])
        conj=lambda e:s.conjugate(e).subs(s.conjugate(q),q)
        cc=(s.Integer(145668)-341525*s.I)/371293
        check('retained constant conjugacy',s.expand(cminus-cc**2*conj(cplus))==0)
        wconj=K.from_sympy(cc)*K.from_sympy(ws['1/2'])/K.from_sympy(conj(ws['2']))
        check('actual alternative scalars conjugate up to explicit square',
              K.from_sympy(gl['variants']['1/2'])==K.from_sympy(conj(gl['variants']['2']))*wconj**2)
        square_witnesses['alternative_conjugacy']=str(K.to_sympy(wconj))
    factored={label:str(s.factor(scalar,extension=s.I)) for label,scalar in gl['variants'].items()}
    local=[]
    modulus=89**2
    expected={34:[5874,4741,4999],55:[1691,4296,5147]}
    for i0 in (34,55):
        ilift=next(i0+89*n for n in range(89) if ((i0+89*n)**2+1)%modulus==0)
        vals=[modulus_value(val.subs({q:2688,s.I:ilift}),modulus) for val in gl['variants'].values()]
        check(f'actual three gluing scalars at89 i={i0}',vals==expected[i0])
        check(f'old order one at89 i={i0}',vals[0]%89==0 and vals[0]!=0)
        check(f'alternatives units at89 i={i0}',all(v%89 for v in vals[1:]))
        source_equation=(SOURCE_U**2*(4*(q-2)*(q+1)*(q*q+2*q+10)*(5*q*q-2*q+2))**2-SOURCE_V**2*d['Dsrc'])
        check(f'Hensel q label solves source relation at89 i={i0}',int(source_equation.subs(q,2688))%modulus==0)
        check(f'Hensel q label is simple at89 i={i0}',int(s.diff(source_equation,q).subs(q,2688))%89!=0)
        local.append({'i_residue':i0,'i_lift':ilift,'q_lift':2688,'z_lift':modulus_value(gl['z'].subs(q,2688),modulus),'scalar_residues':vals})
    result={'checks_passed':len(checks),'checks':checks,'l16':str(d['l16']), 'k16':str(d['k16']),
            'R0':str(d['R0']),'square_witness_s0':str(d['s0']), 'U':str(d['uu']),'V':str(d['vv']),
            'gluing_scalars_factored':factored,'local89':local,
            'retained_square_witnesses':square_witnesses,'archive_hashes_verified':archive_checks,
            'resultant_norms':{key:d[key] for key in d if key.endswith('_resultant_norm')},
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'inventory_sha256':hashlib.sha256(d['inventory'].read_bytes()).hexdigest(),
            'alternative_full_field_cost_computed':False,'geometric_cycle_comparison_constructed':False,
            'scope':'Exact rational-function and residue checks; not field discriminant or BMY score certification.'}
    (OUT/'exact_checks.json').write_text(json.dumps(result,indent=2)+'\n')
    return d,gl,result


if __name__=='__main__':
    run()
