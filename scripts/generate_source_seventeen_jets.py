#!/usr/bin/env python3
"""Instrument the reviewed checker in a scratch copy to preserve arithmetic jets.
The source archive remains byte-for-byte intact. Lean checks all four identities
in the genuine quadratic algebra over Z/289Z, without a Field assumption there.
"""
from pathlib import Path
import tempfile,shutil,subprocess,sys,json,sympy as s
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'docs/Parshin/sources/source_channel_seventeen_20261013/attachment';OUT=ROOT/'RequestProject/Parshin/SourceChannelSeventeen'
with tempfile.TemporaryDirectory(prefix='parshin-seventeen-jets-') as tmp:
 dest=Path(tmp)/'attachment';shutil.copytree(BASE,dest)
 p=dest/'check17.py';code=p.read_text().replace('rows.append(row);print(row,flush=True)','row["first_jet_coefficients"] = {"".join(map(str,abc)): c.pair() for abc,c in coeff.items()}\n  rows.append(row);print(row,flush=True)')
 p.write_text(code)
 result=subprocess.run([sys.executable,str(p)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 if result.returncode:raise RuntimeError(result.stdout)
 rows=json.loads((dest/'check17_results.json').read_text())['rows']
x,t=s.symbols('x t')
def lean(e):
 out=[]
 for mon,c in s.Poly(s.expand(e),x,t).terms():
  c=int(c);f=[]
  for var,n in zip(('X','T'),mon):
   if n:f.append(var if n==1 else f'{var}^{n}')
  mon='*'.join(f);v=mon if abs(c)==1 and mon else str(abs(c))+('*'+mon if mon else '')
  out.append(('-' if c<0 else '+' if out else '')+v)
 return ' '.join(out) or '0'
src='''import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.SourceChannelSeventeen.Jets
open Polynomial
abbrev R := QuadraticAlgebra (ZMod 289) 3 0
def root : R := ⟨0,1⟩
def T : R[X] := C root
theorem T_square : T^2=3 := by
  unfold T
  rw [← C_pow]
  congr 1
theorem modulus_zero : (289:R[X])=0 := by
  rw [← C_ofNat,← C_0]
  congr 1
'''
for j,row in enumerate(rows):
 cc=row['first_jet_coefficients'];v=lambda key:cc[key][0]+cc[key][1]*t
 a=v('400');h2=sum(v(f'2{n}{2-n}')*x**n for n in range(3));h4=sum(v(f'0{n}{4-n}')*x**n for n in range(5))
 gf=sum((aa+bb*t)*x**n for n,(aa,bb) in enumerate(row['G_over_17_mod17']))
 residual=s.expand(h2*h2-4*a*h4-17*gf);q,r=s.div(residual,t*t-3,t)
 assert all(int(c)%289==0 for c in s.Poly(r,x,t).coeffs())
 src+=f'\ndef row{j}A : R[X] := {lean(a)}\ndef row{j}H2 : R[X] := {lean(h2)}\ndef row{j}H4 : R[X] := {lean(h4)}\ndef row{j}Branch : R[X] := {lean(gf)}\n'
 src+=f'theorem row{j}_first_arithmetic_jet : row{j}H2^2-4*row{j}A*row{j}H4=17*row{j}Branch := by\n  unfold row{j}H2 row{j}A row{j}H4 row{j}Branch\n  linear_combination ({lean(q)})*T_square+({lean(r/289)})*modulus_zero\n'
src+='\nend ArithCoh.Parshin.SourceChannelSeventeen.Jets\n'
(OUT/'SeventeenJets.lean').write_text(src)
(ROOT/'docs/Parshin/sources/source_channel_seventeen_20261013/first_jet_coefficients.json').write_text(json.dumps(rows,indent=2)+'\n')
