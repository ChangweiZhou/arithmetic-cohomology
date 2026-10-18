#!/usr/bin/env python3
"""Exact polarized k=0 calculation on the existing depth-two packet.

Requires Python, SymPy, NumPy. Small integer array operations only; all lattice
arithmetic uses rational matrices and integer Hermite normal forms. No periods,
point counts, or floating-point ranks are used to classify decompositions.
The original packet checker is replayed byte-for-byte in a temporary directory.
Its geometric meaning and the completeness proof for the 63 lines are in the note.
"""
from __future__ import annotations
from pathlib import Path
from itertools import product, combinations
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from math import gcd
import hashlib, io, json, runpy, shutil, tempfile
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

ROOT=Path(__file__).resolve().parent
checks=[]
def check(label, value):
    if not bool(value): raise AssertionError(label)
    checks.append(label)
def rows(M): return [[str(x) for x in M.row(j)] for j in range(M.rows)]
def integral(M): return all(x.q==1 for x in M)
def integer_array(M):
    assert integral(M)
    return np.array(M.tolist(),dtype=np.int64)
def save(name,obj): (ROOT/name).write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')

# Actual source k=0 equation and a fixed algebraic Fermat transformation.
x,z=sp.symbols('x z')
f0=(x*x+2*z*z)*(x*x-8*x*z-2*z*z)
check('literal binary Fermat identity',sp.expand(3*f0-4*(x-z)**4+(x+2*z)**4)==0)

# HLP quotient of E^3, E=C/Z[i], Q=(1+i)/2, P=1/2.
J=sp.zeros(6);I=sp.eye(6)
for j in range(3): J[2*j,2*j+1]=1;J[2*j+1,2*j]=-1
h1=sp.Matrix([0,0,1,1,1,1]);h2=sp.Matrix([1,1,0,0,1,1]);h3=sp.Matrix([1,0,1,0,1,0])
Hmod={tuple(int(t)%2 for t in a*h1+b*h2+c*h3) for a,b,c in product(range(2),repeat=3)}
check('HLP kernel has order eight',len(Hmod)==8)
check('HLP kernel is isotropic modulo two',all((sp.Matrix(a).T*J*sp.Matrix(b))[0]%2==0 for a in Hmod for b in Hmod))
HG=hermite_normal_form((2*I).row_join(h1).row_join(h2).row_join(h3));M=HG/2
check('Fermat source lattice index is eight',abs(M.det())==sp.Rational(1,8))
check('source form is integral principal',integral(M.T*(2*J)*M) and (M.T*(2*J)*M).det()==1)
T=sp.Matrix([
[1,sp.Rational(-3,2),0,sp.Rational(-1,2),0,0],
[0,sp.Rational(1,2),0,0,0,0],
[0,-1,2,sp.Rational(-3,2),1,sp.Rational(-1,2)],
[0,0,0,0,0,sp.Rational(1,2)],
[0,sp.Rational(-1,2),1,sp.Rational(-1,2),0,sp.Rational(-1,2)],
[0,sp.Rational(1,2),-1,1,0,sp.Rational(-1,2)]])
change=M.inv()*T
check('explicit normal basis is a full basis of the Fermat lattice',integral(change) and abs(change.det())==1)
check('explicit normal basis is symplectic',T.T*(2*J)*T==J)
U=sp.Matrix.hstack(I[:,0],2*I[:,1]+I[:,2])
Up=T.inv()*I[:,:2]
check('marked fixed elliptic lattice has the required normal form',Up[:,0]==U[:,0] and Up[:,1]==3*U[:,0]+U[:,1])
check('marked elliptic polarization has degree two',U.T*J*U==sp.Matrix([[0,2],[-2,0]]))

# A primitive Gaussian line cannot enlarge by index four in Gamma.
def cm(v): return (-J)*sp.Matrix(v)
iH={tuple(int(t)%2 for t in cm(a))for a in Hmod}
intersection=Hmod&iH
check('H intersect iH has exactly four elements',len(intersection)==4)
check('all H intersect iH coordinates divisible by Gaussian 1+i',all(all(a[2*j]%2==a[2*j+1]%2 for j in range(3))for a in intersection))
check('all its Q-coordinate triples have even parity',all((a[0]+a[2]+a[4])%2==0 for a in intersection))

# Euclidean Gaussian gcd, with exact rational nearest-integer division.
def gaussian_div(a,b):
    n=b[0]**2+b[1]**2
    return (int(round(sp.Rational(a[0]*b[0]+a[1]*b[1],n))),
            int(round(sp.Rational(a[1]*b[0]-a[0]*b[1],n))))
def gaussian_gcd(a,b):
    while b!=(0,0):
        qr,qi=gaussian_div(a,b)
        r=(a[0]-qr*b[0]+qi*b[1],a[1]-qr*b[1]-qi*b[0])
        assert r[0]**2+r[1]**2 < b[0]**2+b[1]**2
        a,b=b,r
    return a

lines={};examined=0
for vv in product(range(-2,3),repeat=6):
    n=sum(t*t for t in vv)
    if not 0<n<=4: continue
    g=(0,0)
    for j in range(3): g=gaussian_gcd(g,vv[2*j:2*j+2])
    if g[0]**2+g[1]**2!=1: continue
    r=sp.Matrix(vv);ir=cm(r)
    key=min(tuple(r),tuple(ir),tuple(-r),tuple(-ir))
    if key in lines:continue
    ts=[(a,b)for a,b in product(range(2),repeat=2)
        if tuple(int(t)%2 for t in a*r+b*ir)in Hmod]
    h=len(ts);degree=sp.Rational(2*n,h)
    assert h<=2
    if degree not in (1,2,4):continue
    # Full saturation: Gamma is contained in (1/2)O^3, and r is Gaussian primitive.
    HL=hermite_normal_form((2*sp.eye(2)).row_join(sp.Matrix(ts).T))/2
    Fbasis=sp.Matrix.hstack(r,ir)*HL;Q=T.inv()*Fbasis
    assert integral(Q)
    assert abs((Q.T*J*Q)[0,1])==degree
    # Full integer saturation in Lambda, checked by all two-by-two minors.
    minors=[int(Q[a,0]*Q[b,1]-Q[b,0]*Q[a,1])for a,b in combinations(range(6),2)]
    assert gcd(*minors)==1
    lines[key]={'primitive_gaussian_vector':list(vv),'norm':n,'enlargement_index':h,
                'source_polarization_degree':int(degree),'normal_lattice_basis':integer_array(Q).tolist()}
check('complete potentially principal line count',len(lines)==63)
check('fifteen degree-two and forty-eight degree-four lines',Counter(a['source_polarization_degree']for a in lines.values())=={2:15,4:48})
check('line norm/enlargement distribution',Counter((a['norm'],a['enlargement_index'])for a in lines.values())=={(1,1):3,(2,2):12,(4,2):48})

# Replay actual supplied packet instead of substituting a new selection.
SRC=ROOT/'inputs/parshin_depth_two_packet_20261016'
with tempfile.TemporaryDirectory(prefix='packet-input-')as td:
    target=Path(td)/'source';shutil.copytree(SRC,target)
    capture=io.StringIO()
    with redirect_stdout(capture):ctx=runpy.run_path(str(target/'check_packet.py'))
    check('original packet output reproduced byte-identically',(target/'results.json').read_bytes()==(SRC/'results.json').read_bytes())
packet=ctx['packet'];Bs=ctx['B'];normal=ctx['normalize_mod4']
check('same source symplectic module',np.array_equal(ctx['J'],integer_array(J)) and np.array_equal(ctx['U'],integer_array(U)))
principal=[]
for line in lines.values():
    Q=np.array(line['normal_lattice_basis'],dtype=np.int64)
    pts=np.array(list(product(range(4),repeat=2)),dtype=np.int64)@Q.T%4
    assert len({tuple(a)for a in pts})==16
    count=sum((ctx['membership'](a,packet).astype(int)for a in pts),np.zeros(len(packet),dtype=int))
    numerator=4*line['source_polarization_degree']
    assert not np.any(numerator%count)
    deg=numerator//count
    line['target_degree_histogram']={str(k):v for k,v in sorted(Counter(map(int,deg)).items())}
    line['principal_packet_positions']=list(map(int,np.flatnonzero(deg==1)))
    principal.append(deg==1)
principal=np.array(principal);counts=principal.sum(axis=0)
check('k=0 partition of the actual 576 kernels',Counter(map(int,counts))=={0:464,1:72,3:40})
# Independence of membership code for Kstar.
Kstar=ctx['Kstar'];Kset={tuple(int(x)%4 for x in a@Kstar)for a in np.array(list(product(range(4),repeat=3)))}
bid=ctx['lookup'][tuple(normal(Kstar).flat)];pos=list(packet).index(bid)
for line in lines.values():
    Q=np.array(line['normal_lattice_basis']);Fset={tuple(int(x)%4 for x in a@Q.T)for a in np.array(list(product(range(4),repeat=2)))}
    assert 4*line['source_polarization_degree']!=len(Fset&Kset)
check('original explicit kernel is independently indecomposable at k=0',pos==0 and counts[pos]==0)
# Triple principal factors are pairwise orthogonal for the target as well.
ll=list(lines.values())
for p in np.flatnonzero(counts==3):
    inds=list(np.flatnonzero(principal[:,p]))
    for a,b in combinations(inds,2):
        assert sp.Matrix(ll[a]['normal_lattice_basis']).T*J*sp.Matrix(ll[b]['normal_lattice_basis'])==sp.zeros(2)
check('all forty triple decompositions have orthogonal elliptic factors',True)

# Period matrix for Kstar with the exact target lattice and polarization.
target_generators=(8*T).row_join(2*T*sp.Matrix(Kstar.T))
check("target HNF input is integral",integral(target_generators))
GG=hermite_normal_form(sp.Matrix(target_generators.rows,target_generators.cols,[int(x) for x in target_generators]))/8
check('target lattice has expected index',abs(GG.det()/T.det())==sp.Rational(1,64))
Tp=sp.Matrix([
[1,sp.Rational(1,8),0,sp.Rational(1,4),sp.Rational(-1,2),0],
[0,sp.Rational(1,8),0,0,0,0],
[0,sp.Rational(1,4),1,sp.Rational(5,8),sp.Rational(-1,2),0],
[0,0,0,sp.Rational(1,8),0,0],
[0,sp.Rational(3,8),0,sp.Rational(3,8),sp.Rational(1,2),sp.Rational(3,4)],
[0,sp.Rational(1,8),0,sp.Rational(1,8),0,sp.Rational(1,4)]])
Bchange=GG.inv()*Tp
check('period basis is full target lattice',integral(Bchange) and abs(Bchange.det())==1)
check('target period basis has principal polarization',Tp.T*(8*J)*Tp==J)
complex_period=sp.Matrix([[Tp[2*j,c]+sp.I*Tp[2*j+1,c]for c in range(6)]for j in range(3)])
AA=complex_period[:,[0,2,4]];BB=complex_period[:,[1,3,5]]
Omega=sp.simplify(AA.inv()*BB)
Xi=sp.Matrix([[4,5,6],[5,8,6],[6,6,12]]);Yi=sp.Matrix([[2,1,2],[1,2,2],[2,2,4]])
check('exact explicit Siegel period matrix',Omega==(Xi+sp.I*Yi)/8 and Omega==Omega.T)
Ybound=2*Yi-sp.eye(3)
check('Im Omega strictly greater than I/16', [Ybound[:j,:j].det()for j in (1,2,3)]==[3,5,3])
save('period_certificate.json',{'source_lattice_basis':rows(M),'normal_basis':rows(T),
    'target_lattice_basis':rows(GG),'target_symplectic_basis':rows(Tp),'Omega':rows(Omega),
    'real_times_8':integer_array(Xi).tolist(),'imag_times_8':integer_array(Yi).tolist(),
    'positive_lower_minors':[3,5,3], 'kernel_packet_position':pos})

# A compatibility subgroup, emphatically NOT an asserted monodromy group.
WW=ctx['W'];cols=[WW[:,j]for j in range(4)]
vectors=cols+[cols[a]+cols[b]for a,b in combinations(range(4),2)]
packetids=list(map(int,packet));idx={j:i for i,j in enumerate(packetids)}
perms=[];matrices=[]
for vector in vectors:
    mat=np.eye(6,dtype=np.int64)+np.outer(vector,ctx['J']@vector)
    assert np.array_equal(mat.T@ctx['J']@mat%4,ctx['J']%4)
    assert np.array_equal(mat@ctx['U']%4,ctx['U']%4)
    pm=[idx[ctx['lookup'][tuple(normal(Bs[j]@mat.T).flat)]]for j in packetids]
    assert sorted(pm)==list(range(576))
    perms.append(pm);matrices.append(mat.tolist())
rem=set(range(576));orbits=[]
while rem:
    start=min(rem);seen={start};todo=[start]
    while todo:
        current=todo.pop()
        for pm in perms:
            nxt=pm[current]
            if nxt not in seen:seen.add(nxt);todo.append(nxt)
    rem-=seen;orbits.append(sorted(seen))
summary=[{'size':len(o),'factor_counts':{str(k):v for k,v in sorted(Counter(int(counts[j])for j in o).items())}}for o in orbits]
check('three compatibility orbits of size192',[a['size']for a in summary]==[192,192,192])
check('every compatibility orbit contains good and bad quotients',all(any(counts[j]==0 for j in o) and any(counts[j]>0 for j in o)for o in orbits))
check('compatibility orbit distributions', [a['factor_counts']for a in summary]==[{'0':144,'1':8,'3':40},{'0':160,'1':32},{'0':160,'1':32}])
save('compatibility_orbits.json',{'scope':'These U-fixing transformations are NOT identified with actual family monodromy.',
     'matrices':matrices,'permutations':perms,'orbits':orbits,'summary':summary})
save('kzero_certificate.json',{'scope':'Exact lattices and finite checks; HLP and geometric polarization interpretation are external inputs.',
    'checks':checks,'checks_count':len(checks),'source_packet_sha256':hashlib.sha256((SRC/'check_packet.py').read_bytes()).hexdigest(),
    'binary_glue':sorted(Hmod),'glue_intersect_i_glue':sorted(intersection),'line_count':len(lines),
    'lines':list(lines.values()),'factor_counts':list(map(int,counts)),
    'indecomposable_packet_positions':list(map(int,np.flatnonzero(counts==0))),
    'packet_indices':packetids,'partition':{'indecomposable':464,'one_principal_elliptic':72,'three_principal_elliptics':40},
    'explicit_kernel_position':pos,'compatibility_summary':summary})
print(json.dumps({'new_check_groups':len(checks),'potentially_principal_lines':len(lines),
  'packet_partition':{'indecomposable':464,'elliptic_times_surface':72,'three_elliptics':40},
  'explicit_kernel_packet_position':pos,'compatibility_orbits':summary},indent=2))
