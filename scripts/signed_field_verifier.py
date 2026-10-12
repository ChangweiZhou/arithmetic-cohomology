#!/usr/bin/env python3
"""Portable exact verification of the twelve signed cusp-field receipts.

Uses only Python's standard library. The caller supplies primes already proven
by its independent primality-certificate verifier. Integral-order closure,
trace determinants and power-order indices are proved here by exact rational
arithmetic. Maximality remains the archived PARI/local-field-proof claim unless
fresh GP replay is requested; it is not inferred from order closure alone.
"""
from fractions import Fraction as Q
import ast
import json
import math
import subprocess
from pathlib import Path

N=6

def _add(a,b): return [x+y for x,y in zip(a,b)]
def _neg(a): return [-x for x in a]
def _mul(a,b,P):
    c=[Q(0)]*11
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    for k in range(10,5,-1): c[k-6]+=P*c[k]
    return c[:6]

def _constant(z): return [Q(z)]+[Q(0)]*5

def _polynomial(text,P):
    """Parse the small rational-polynomial language used in PARI nfbasis output."""
    tree=ast.parse(text.replace('^','**'),mode='eval')
    def visit(t):
        if isinstance(t,ast.Constant) and type(t.value) is int: return _constant(t.value)
        if isinstance(t,ast.Name) and t.id=='x': return [Q(0),Q(1)]+[Q(0)]*4
        if isinstance(t,ast.UnaryOp) and isinstance(t.op,ast.USub): return _neg(visit(t.operand))
        if isinstance(t,ast.UnaryOp) and isinstance(t.op,ast.UAdd): return visit(t.operand)
        if isinstance(t,ast.BinOp):
            if isinstance(t.op,ast.Pow):
                assert isinstance(t.right,ast.Constant) and type(t.right.value) is int
                exponent=t.right.value; assert 0<=exponent<=10
                a=visit(t.left); b=_constant(1)
                for _ in range(exponent): b=_mul(b,a,P)
                return b
            a,b=visit(t.left),visit(t.right)
            if isinstance(t.op,ast.Add): return _add(a,b)
            if isinstance(t.op,ast.Sub): return _add(a,_neg(b))
            if isinstance(t.op,ast.Mult): return _mul(a,b,P)
            if isinstance(t.op,ast.Div):
                assert b[0]!=0 and all(z==0 for z in b[1:])
                return [z/b[0] for z in a]
        raise AssertionError('Unsupported integral-basis expression')
    return visit(tree.body)

def _det(M):
    A=[list(map(Q,row)) for row in M]; n=len(A); value=Q(1)
    assert all(len(row)==n for row in A)
    for k in range(n):
        pivot=next((j for j in range(k,n) if A[j][k]),None)
        if pivot is None: return Q(0)
        if pivot!=k: A[k],A[pivot]=A[pivot],A[k]; value=-value
        d=A[k][k];value*=d
        for i in range(k+1,n):
            c=A[i][k]/d
            for j in range(k+1,n): A[i][j]-=c*A[k][j]
    return value

def _inverse(M):
    A=[list(map(Q,row))+[Q(i==j) for j in range(N)] for i,row in enumerate(M)]
    for k in range(N):
        pivot=next(j for j in range(k,N) if A[j][k])
        A[k],A[pivot]=A[pivot],A[k]
        d=A[k][k];A[k]=[z/d for z in A[k]]
        for i in range(N):
            if i!=k:
                d=A[i][k];A[i]=[a-d*b for a,b in zip(A[i],A[k])]
    return [row[N:] for row in A]

def _apply(M,v): return [sum((a*b for a,b in zip(row,v)),Q(0)) for row in M]

def verify_signed_fields(rows,certified_primes):
    """Verify all twelve c=-6 rows using caller-proven prime keys/values.

    `rows` is the list at rows in the archived field_data.json receipt.
    `certified_primes` is an iterable/set, or a mapping whose keys are primes;
    its mathematical provenance must be independently checked by the caller.
    """
    primes={int(p) for p in certified_primes}
    signed=[r for r in rows if r.get('c')==-6]
    assert len(signed)==12 and sorted(int(r['n']) for r in signed)==list(range(1,13))
    result=[]
    for r in sorted(signed,key=lambda z:int(z['n'])):
        u,v,w,P,D=map(int,(r['u'],r['v'],r['w'],r['P'],r['field_discriminant']))
        assert u>0 and v>0 and w>0 and math.gcd(u,v)==1
        assert P==432*u**4-v**4==-6*w*w
        assert r['degree']==6 and int(r['radicand'])==P
        assert int(r['sixth_power_removed'])==1 and w%12==0
        A=w//12
        assert math.gcd(A,6)==1
        pf={int(p):int(e) for p,e in r['P_factors'].items()}
        df={int(p):int(e) for p,e in r['discriminant_factors'].items()}
        assert set(pf)|set(df)<={p for p in primes if p>=2}
        assert math.prod(p**e for p,e in pf.items())==abs(P)
        assert math.prod(p**e for p,e in df.items())==abs(D)
        assert pf[2]==5 and pf[3]==3 and all(e==2 for p,e in pf.items() if p>=5)
        assert A==math.prod(p for p in pf if p>=5)
        b=3 if (2*A)%9 in (1,8) else 7
        assert D==-2**11*3**b*A**4
        assert df[2]==11 and df[3]==b
        assert all(df[p]==4 for p in pf if p>=5)
        # Exact Eisenstein transport: beta=theta^5/16, beta^6=-2*3^15*A^10.
        assert P**5//16**6==-2*3**15*A**10 and P**5%16**6==0
        assert (2*3**15*A**10)%2==0 and (2*3**15*A**10)%4==2
        basis=[_polynomial(z,P) for z in r['basis']]
        assert len(basis)==6
        B=[[basis[j][i] for j in range(6)] for i in range(6)]
        inv=_inverse(B);detB=_det(B); assert detB!=0
        index=1/detB; assert index.denominator==1 and index>0
        # An integral basis contains1 and its lattice is a ring.
        assert all(z.denominator==1 for z in _apply(inv,_constant(1)))
        multiplication=[]
        for a in basis:
            mrow=[]
            for c in basis:
                coords=_apply(inv,_mul(a,c,P))
                assert all(z.denominator==1 for z in coords)
                mrow.append(list(map(int,coords)))
            multiplication.append(mrow)
        assert multiplication==r['multiplication_table']
        # Tr(theta^k)=0 for1<=k<=5; reduce products modulo theta^6-P first.
        T=[[6*_mul(a,c,P)[0] for c in basis] for a in basis]
        assert [[str(z) for z in row] for row in T]==r['trace_matrix']
        assert _det(T)==D==int(r['trace_determinant'])
        order_disc=6**6*P**5
        assert order_disc==int(r['power_order_discriminant'])==index**2*D
        assert index==int(r['power_order_index'])
        # Compute actual tame/wild selected-field costs and the explicit remainder threshold.
        d=math.log(abs(D))/6
        tame=sum((2/3)*math.log(p) for p in pf if p>=5)
        selected_wild=(11*math.log(2)+b*math.log(3))/6
        h=u
        while h%2==0: h//=2
        while h%3==0: h//=3
        H=math.log(h)
        D1=sum(e*math.log(p)/6 for p,e in pf.items() if p>=5)
        for got,expected in [(r['normalized_log_absolute_discriminant'],d),(r['complete_tame_cusp_different'],tame),(r['actual_selected_field_wild_different_2_3'],selected_wild),(r['H_tame'],H),(r['D1_tame_full_thickness'],D1),(r['R_required'],9*d/4-H)]:
            assert abs(got-expected)<1e-10
        assert abs(tame+selected_wild-d)<1e-10 and r['D0_tame']==0
        assert not r['wild_stabilization_at_2_3_proven']
        assert not r['full_stable_field_discriminant_computed']
        assert not r['metric_ledger_complete']
        assert r['actual_J'] is None and r['actual_G3'] is None
        assert r['arithmetic_admission']=='pending_wild_stabilization_and_metrics'
        result.append({'n':int(r['n']),'field_degree':6,'discriminant':str(D),'three_exponent':b,'integral_order_closure':True,'trace_discriminant_and_index':True,'local_formula_agrees':True,'normalized_selected_field_cost':d,'R_required':9*d/4-H})
    return {'status':'PASS','signed_field_rows':12,'three_exponent_three_rows':[r['n'] for r in result if r['three_exponent']==3],'exact_arithmetic':'standard-library Fraction polynomial arithmetic','maximality_newly_proved_by_this_checker':False,'maximality_provenance':'archived PARI nfbasis/nfdisc plus stated local-field argument; closure alone does not prove maximality','wild_stable_model_proven':False,'metric_ledger_complete':False,'arithmetic_admission':'pending','rows':result}

def replay_signed_fields_with_gp(rows,gp_executable='gp',timeout=120):
    """Optional fresh maximal-order backend replay using the COMPLETE support list."""
    result=[]
    for r in sorted((z for z in rows if z.get('c')==-6),key=lambda z:int(z['n'])):
        P=int(r['P']);primes=sorted({int(p) for p in r['P_factors']}|{2,3})
        source='f=x^6-('+str(P)+');T=[f,['+','.join(map(str,primes))+']];print(polisirreducible(f));print(nfdisc(T));quit();\n'
        p=subprocess.run([str(gp_executable),'-q'],input=source,text=True,capture_output=True,check=True,timeout=timeout)
        values=[z.strip() for z in p.stdout.splitlines() if z.strip()]
        assert values==['1',r['field_discriminant']],(p.stdout,p.stderr)
        result.append({'n':int(r['n']),'fresh_nfdisc_agrees':True})
    assert len(result)==12
    return {'status':'PASS','backend':'fresh PARI nfdisc replay, maximal at every prime in complete power-order discriminant support','rows':result}

if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('receipt',type=Path)
    a.add_argument('--certified-primes',type=Path,required=True,help='JSON list of primes already certified by another verifier')
    a.add_argument('--gp',help='Optional PARI/GP executable for fresh nfdisc replay')
    args=a.parse_args()
    rows=json.loads(args.receipt.read_text())['rows']
    summary=verify_signed_fields(rows,json.loads(args.certified_primes.read_text()))
    if args.gp: summary['fresh_gp_replay']=replay_signed_fields_with_gp(rows,args.gp)
    print(json.dumps(summary,indent=2))
