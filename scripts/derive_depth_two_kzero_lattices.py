#!/usr/bin/env python3
"""Derive exact auxiliary change-of-basis witnesses; Lean checks every identity."""
import json,sympy as sp
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
S=ROOT/'docs/Parshin/sources/depth_two_kzero_20261017'
import argparse
parser=argparse.ArgumentParser();parser.add_argument('--output-dir',type=Path,default=S);args=parser.parse_args();O=args.output_dir;O.mkdir(parents=True,exist_ok=True)
p=json.loads((S/'period_certificate.json').read_text())
M=sp.Matrix(p['source_lattice_basis']);T=sp.Matrix(p['normal_basis']);G=sp.Matrix(p['target_lattice_basis']);Tp=sp.Matrix(p['target_symplectic_basis'])
pd=json.loads((ROOT/'docs/Parshin/sources/depth_two_packet_20261016/CERTIFICATE_DATA.json').read_text());K=sp.Matrix(pd['bases'][pd['packet'][0]]).T
R=4*T.inv()*G
C=sp.Matrix(3,6,lambda i,j:int(R[pd['pivots'][pd['packet'][0]][i],j])%4)
Z=T.inv()*G-K*C/4
assert all(x.q==1 for x in Z)
P=sp.Matrix([[Tp[2*j,k]+sp.I*Tp[2*j+1,k]for k in range(6)]for j in range(3)])
A=P[:,[0,2,4]];B=P[:,[1,3,5]]
matrices={'MtoT':M.inv()*T,'TtoM':T.inv()*M,'GtoTp':G.inv()*Tp,'TptoG':Tp.inv()*G,'GtoT':G.inv()*T,'GtoKernel':G.inv()*T*K/4,'targetZ':Z,'targetC':C,'Kstar':K,'Ar':sp.re(A),'Ai':sp.im(A),'Br':sp.re(B),'Bi':sp.im(B),'inverseAr':sp.re(A.inv()),'inverseAi':sp.im(A.inv())}
(O/'LATTICE_DATA.json').write_text(json.dumps({k:[[str(x)for x in m.row(j)]for j in range(m.rows)]for k,m in matrices.items()},indent=2)+'\n')

p=json.loads((S/'period_certificate.json').read_text());c=json.loads((S/'kzero_certificate.json').read_text());T=sp.Matrix(p['normal_basis']);out=[]
for line in c['lines']:
 r=sp.Matrix(line['primitive_gaussian_vector']);ir=sp.Matrix(sum(([-r[k+1],r[k]]for k in range(0,6,2)),[]));R=sp.Matrix.hstack(r,ir);Q=sp.Matrix(line['normal_lattice_basis']);j=next(j for j in range(3)if r[2*j] or r[2*j+1]);C=R[[2*j,2*j+1],:].inv()*(T*Q)[[2*j,2*j+1],:]
 assert R*C==T*Q
 assert abs(C.det())==sp.Rational(1,line['enlargement_index'])
 out.append([[str(x)for x in C.row(j)]for j in range(2)])
(O/'LINE_COORDINATES.json').write_text(json.dumps(out,indent=2)+'\n')
