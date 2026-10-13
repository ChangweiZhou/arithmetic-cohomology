#!/usr/bin/env python3
"""Generate explicit factor certificates; Lean independently checks every identity."""
from pathlib import Path
import os
os.chdir(Path(__file__).resolve().parents[1])
import sympy as s
q,i=s.symbols('q i')
n=(-1-i)*q+2;d=q+1-i
N=lambda x,y:4*(x-2*y)*(x+y)*(x*x+2*x*y+10*y*y)*(5*x*x-2*x*y+2*y*y)
D=lambda x,y:(x*x+2*y*y)*(x*x+8*x*y-2*y*y)*(x**4-4*x**3*y+8*x*x*y*y+8*x*y**3+4*y**4)*(17*x**4+20*x**3*y-24*x*x*y*y-40*x*y**3+68*y**4)
def expr(e):
 return str(s.expand(e)).replace('**','^')
def cert(e):
 quot,rem=s.div(s.Poly(s.expand(e),i,q,domain=s.QQ),s.Poly(i*i+1,i,q,domain=s.QQ));assert not rem
 return expr(quot.as_expr())
a=-1-i;b=2;c=1;e=1-i
n2=a*n+b*d;d2=n+e*d;n3=a*n2+b*d2;d3=n2+e*d2
src='''import Mathlib.Tactic
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.GlobalConjugacy.SourceSymmetry
variable {K : Type*} [Field K] [CharZero K]
def num (q i : K) := (-1-i)*q+2
def den (q i : K) := q+1-i
def T (q i : K) := num q i / den q i
def sourceN (x y : K) := 4*(x-2*y)*(x+y)*(x*x+2*x*y+10*y*y)*(5*x*x-2*x*y+2*y*y)
def sourceD (x y : K) := (x*x+2*y*y)*(x*x+8*x*y-2*y*y)*(x^4-4*x^3*y+8*x*x*y*y+8*x*y^3+4*y^4)*(17*x^4+20*x^3*y-24*x*x*y*y-40*x*y^3+68*y^4)
def actualEquation (x y : K) := 451080529^2*(sourceN x y)^2-9184114578^2*sourceD x y
'''
for name,lhs,rhs,poly in [
 ('numerator_transform','sourceN (num q i) (den q i)','-64*sourceN q 1',N(n,d)+64*N(q,1)),
 ('denominator_transform','sourceD (num q i) (den q i)','4096*sourceD q 1',D(n,d)-4096*D(q,1)),
 ('matrix_cube_numerator','(-1-i)*((-1-i)*num q i+2*den q i)+2*(num q i+(1-i)*den q i)','(-8*i)*q',n3-(-8*i)*q),
 ('matrix_cube_denominator','((-1-i)*num q i+2*den q i)+(1-i)*(num q i+(1-i)*den q i)','-8*i',d3-(-8*i))]:
 src+=f'\ntheorem {name} (q i : K) (hi : i^2 = -1) :\n    {lhs} = {rhs} := by\n  simp only [sourceN, sourceD, num, den]\n  linear_combination ({cert(poly)})*hi\n'
src+='''
theorem actual_equation_transform (q i : K) (hi : i^2 = -1) :
    actualEquation (num q i) (den q i) = 4096*actualEquation q 1 := by
  unfold actualEquation
  rw [numerator_transform q i hi, denominator_transform q i hi]
  ring

theorem source_zero_preserved (q i : K) (hi : i^2 = -1)
    (hq : actualEquation q 1 = 0) : actualEquation (num q i) (den q i) = 0 := by
  rw [actual_equation_transform q i hi, hq, mul_zero]

theorem cube_scalar_nonzero (i : K) (hi : i^2 = -1) : -8*i ≠ 0 := by
  intro hz
  have h1 : i=0 := by linear_combination (-1/8 : K)*hz
  rw [h1] at hi
  norm_num at hi

theorem source_ratio_preserved (q i : K) (hi : i^2 = -1) :
    (sourceN (num q i) (den q i))^2/sourceD (num q i) (den q i) =
      (sourceN q 1)^2/sourceD q 1 := by
  rw [numerator_transform q i hi, denominator_transform q i hi]
  by_cases h : sourceD q 1 = 0
  · simp [h]
  · field_simp
    <;> ring

/-- Homogeneous chart identities retain all pole exclusions. -/
theorem sourceN_chart (x y : K) (hy : y ≠ 0) : sourceN (x/y) 1 = sourceN x y/y^6 := by
  unfold sourceN
  field_simp
  <;> ring

theorem sourceD_chart (x y : K) (hy : y ≠ 0) : sourceD (x/y) 1 = sourceD x y/y^12 := by
  unfold sourceD
  field_simp
  <;> ring

theorem actualEquation_chart (x y : K) (hy : y ≠ 0) :
    actualEquation (x/y) 1 = actualEquation x y/y^12 := by
  unfold actualEquation
  rw [sourceN_chart x y hy, sourceD_chart x y hy]
  field_simp
  <;> ring

theorem actual_root_preserved (q i : K) (hi : i^2 = -1) (hd : den q i ≠ 0)
    (hq : actualEquation q 1 = 0) : actualEquation (T q i) 1 = 0 := by
  unfold T
  rw [actualEquation_chart _ _ hd, source_zero_preserved q i hi hq, zero_div]

theorem T_chart (x y i : K) (hy : y ≠ 0) :
    T (x/y) i = ((-1-i)*x+2*y)/(x+(1-i)*y) := by
  unfold T num den
  field_simp
  <;> ring

/-- Order three on the valid affine charts; poles are not silently removed. -/
theorem T_cubed (q i : K) (hi : i^2 = -1) (hd : den q i ≠ 0)
    (hd2 : num q i+(1-i)*den q i ≠ 0) : T (T (T q i) i) i=q := by
  have ht2 : T (T q i) i =
      ((-1-i)*num q i+2*den q i)/(num q i+(1-i)*den q i) := by
    exact T_chart (num q i) (den q i) i hd
  rw [ht2, T_chart _ _ i hd2, matrix_cube_numerator q i hi,
    matrix_cube_denominator q i hi]
  exact mul_div_cancel_left₀ q (cube_scalar_nonzero i hi)

end ArithCoh.Parshin.GlobalConjugacy.SourceSymmetry
'''
# Add exact z transformation in homogeneous coordinates.
zn=lambda x,y:-16*(x-2*y)**2*(x+y)**2
zd=lambda x,y:(x*x+2*y*y)*(x*x+8*x*y-2*y*y)
zcert=cert(zn(n,d)*(zn(q,1)+4*i*zd(q,1))-4*(i*zn(q,1)+12*zd(q,1))*zd(n,d))
extra=f"""
def zN (x y : K) := -16*(x-2*y)^2*(x+y)^2
def zD (x y : K) := (x*x+2*y*y)*(x*x+8*x*y-2*y*y)
def z (q : K) := zN q 1/zD q 1

theorem z_transform_cross (q i : K) (hi : i^2 = -1) :
    zN (num q i) (den q i)*(zN q 1+4*i*zD q 1)=
      4*(i*zN q 1+12*zD q 1)*zD (num q i) (den q i) := by
  unfold zN zD num den
  linear_combination ({zcert})*hi

theorem zN_chart (x y : K) (hy : y ≠ 0) : zN (x/y) 1=zN x y/y^4 := by
  unfold zN
  field_simp
  <;> ring

theorem zD_chart (x y : K) (hy : y ≠ 0) : zD (x/y) 1=zD x y/y^4 := by
  unfold zD
  field_simp
  <;> ring

theorem z_transform (q i : K) (hi : i^2 = -1) (hd : den q i ≠ 0)
    (hz : zD q 1 ≠ 0) (hzt : zD (num q i) (den q i) ≠ 0)
    (hp : zN q 1+4*i*zD q 1 ≠ 0) : z (T q i)=4*(i*z q+12)/(z q+4*i) := by
  unfold z T
  rw [zN_chart _ _ hd, zD_chart _ _ hd]
  have hc := z_transform_cross q i hi
  field_simp
  linear_combination hc

theorem T_not_fixed (q i : K) (hd : den q i ≠ 0) (hr : q^2+2*q-2 ≠ 0) :
    T q i ≠ q := by
  intro h
  have hx := (div_eq_iff hd).mp h
  unfold num den at hx
  apply hr
  linear_combination -hx
"""
src=src.replace('end ArithCoh.Parshin.GlobalConjugacy.SourceSymmetry',extra+'\nend ArithCoh.Parshin.GlobalConjugacy.SourceSymmetry')
Path('RequestProject/Parshin/GlobalConjugacy/SourceSymmetry.lean').write_text(src)
# Factorwise raw-scalar proof. Constants and square witnesses are retained.
import json
att=Path('docs/Parshin/sources/global_conjugacy_cycle_20261012/attachment')
rows=list(json.loads((att/'inputs/gluing_variants.json').read_text()).values())
oldcn,oldnf=s.sympify(rows[0]['numerator_factors']); oldcd,olddf=s.sympify(rows[0]['denominator_factors'])
newcn,newnf=s.sympify(rows[1]['numerator_factors']);newcd,newdf=s.sympify(rows[1]['denominator_factors'])
allfs=[]
def reg(f):
 f=s.expand(f)
 if f not in allfs:allfs.append(f)
 return 'f'+str(allfs.index(f))
for f,e0 in oldnf+olddf+newnf+newdf:reg(f)
# Convert Gaussian coefficients to rational expressions in the formal i.
def formal(e):return s.expand(e).subs(s.I,i)
def homogeneous(f):
 deg=s.degree(f,q);return s.expand(s.Poly(formal(f),q).homogenize(s.Symbol('y')).as_expr()).subs(s.Symbol('y'),s.Symbol('y'))
def hom_expr(f):return expr(homogeneous(f)).replace('y','y')
y=s.Symbol('y')
trans=[];cn=1;cd=1
for fs,part in [(oldnf,'N'),(olddf,'D')]:
 for f,e0 in fs:
  deg=s.degree(f,q);out=s.cancel(f.subs(q,((-1-s.I)*q+2)/(q+1-s.I))*(q+1-s.I)**deg,extension=s.I)
  cc,fac=s.factor_list(out,q,extension=s.I);assert len(fac)==1 and fac[0][1]==1
  g=fac[0][0];reg(g)
  trans.append((reg(f),reg(g),formal(cc),f,g))
  if part=='N':cn*=formal(cc)**e0
  else:cd*=formal(cc)**e0
src='''import RequestProject.Parshin.GlobalConjugacy.SourceSymmetry
import Mathlib.Tactic
/-! Raw HSS FACTORED inventory conjugacy. The independent checker identifies
these inventories with the pinned raw HSS formula and ordered root parameters.
This module proves their conjugacy, retaining every leading coefficient. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.GlobalConjugacy.RawScalar
open SourceSymmetry
variable {K : Type*} [Field K] [CharZero K]
'''
for idx,f in enumerate(allfs):src+=f'\ndef f{idx} (q y i : K) : K := {hom_expr(f)}\n'
for name,gname,cc,f,g in trans:
 ef=homogeneous(f).subs({q:n,y:d},simultaneous=True)
 eg=formal(cc)*formal(g)
 src+=f'\ntheorem {name}_transform (q i : K) (hi : i^2 = -1) :\n    {name} (num q i) (den q i) i=({expr(cc)})*{gname} q 1 i := by\n  simp only [{name}, {gname}, num, den]\n  linear_combination ({cert(ef-eg)})*hi\n'
def prod(fs,x='q',y='y'):
 return '*'.join(f'({reg(f)} {x} {y} i)^{e0}' for f,e0 in fs)
src+=f'''
def oldCN (i : K) : K := {expr(formal(oldcn))}
def newCN (i : K) : K := {expr(formal(newcn))}
def commonCD (i : K) : K := {expr(formal(oldcd))}
def transformCN (i : K) : K := {str(cn).replace('**','^')}
def transformCD (i : K) : K := {str(cd).replace('**','^')}
def squareConstant (i : K) : K := (122+597*i)/1024
'''
consteq=formal(oldcn)*cn-formal(newcn)*cd*(122+597*i)**2/1024**2
src+=f'''\ntheorem retained_constant (i : K) (hi : i^2 = -1) :
    oldCN i*transformCN i=newCN i*transformCD i*(squareConstant i)^2 := by
  unfold oldCN transformCN newCN transformCD squareConstant
  linear_combination ({cert(consteq)})*hi
'''
for name,fs,cname in [('oldN',oldnf,'oldCN'),('oldD',olddf,'commonCD'),('newN',newnf,'newCN'),('newD',newdf,'commonCD')]:
 src+=f'\ndef {name} (q y i : K) : K := {cname} i*{prod(fs)}\n'
transmap={name:(g,cc) for name,g,cc,f,gg in trans}
for name,fs,cname,tc in [('oldN',oldnf,'oldCN','transformCN'),('oldD',olddf,'commonCD','transformCD')]:
 pp='*'.join(f'({transmap[reg(f)][0]} q 1 i)^{e0}' for f,e0 in fs)
 src+=f'\ndef {name}After (q i : K) : K := {cname} i*{tc} i*{pp}\n'
 src+=f'\ntheorem {name}_transform (q i : K) (hi : i^2 = -1) : {name} (num q i) (den q i) i={name}After q i := by\n  unfold {name}\n'
 for f,e0 in fs:src+=f'  rw [{reg(f)}_transform q i hi]\n'
 src+=f'  unfold {name}After {tc}\n  ring\n'
# Exact cross-multiplied witness, where all factor values stay opaque to ring.
lminus=reg(q+1-3*s.I);hm=reg(q*q+q*(-4-6*s.I)/13+(10-24*s.I)/13)
lplus=reg(q+1);pp=reg(q*q-10*q-2)
src+=f'''\ndef Wnum (q i : K) := squareConstant i*({lminus} q 1 i)^10*({hm} q 1 i)^5
def Wden (q i : K) := ({lplus} q 1 i)^10*({pp} q 1 i)^5
'''
commonfactor='*'.join(f'({transmap[reg(f)][0]} q 1 i)^{e0}' for f,e0 in oldnf)+'*'+prod(newdf,y='1')+f'*(({lplus} q 1 i)^10*({pp} q 1 i)^5)^2'
src+=f'''\ntheorem raw_conjugacy_cross (q i : K) (hi : i^2 = -1) :
    oldN (num q i) (den q i) i*newD q 1 i*(Wden q i)^2 =
      newN q 1 i*oldD (num q i) (den q i) i*(Wnum q i)^2 := by
  rw [oldN_transform q i hi, oldD_transform q i hi]
  unfold oldNAfter oldDAfter newN newD Wden Wnum
  linear_combination (commonCD i*({commonfactor}))*(retained_constant i hi)

def oldScalar (q i : K) := oldN q 1 i/oldD q 1 i
def newScalar (q i : K) := newN q 1 i/newD q 1 i
def squareWitness (q i : K) := Wnum q i/Wden q i
'''
# Charts are each degree36, so the common affine scaling cancels.
for name,fs,cname in [('oldN',oldnf,'oldCN'),('oldD',olddf,'commonCD')]:
 src+=f'\ntheorem {name}_chart (x y i : K) (hy : y ≠ 0) : {name} (x/y) 1 i={name} x y i/y^36 := by\n  unfold {name}\n'
 for f,e0 in fs:
  fn=reg(f);deg=s.degree(f,q)
  src+=f'  have hc_{fn} : {fn} (x/y) 1 i={fn} x y i/y^{deg} := by\n    unfold {fn}\n    field_simp\n    <;> ring\n  rw [hc_{fn}]\n'
 src+='  field_simp\n  <;> ring\n'
src+='''
theorem raw_conjugacy (q i : K) (hi : i^2 = -1)
    (hd : den q i ≠ 0) (hold : oldD (num q i) (den q i) i ≠ 0)
    (hnew : newD q 1 i ≠ 0) (hw : Wden q i ≠ 0) :
    oldScalar (T q i) i=newScalar q i*(squareWitness q i)^2 := by
  unfold oldScalar T
  rw [oldN_chart _ _ _ hd, oldD_chart _ _ _ hd]
  unfold newScalar squareWitness
  have hc := raw_conjugacy_cross q i hi
  field_simp
  linear_combination hc
end ArithCoh.Parshin.GlobalConjugacy.RawScalar
'''
extra="""
theorem oldScalar_map {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (q i : K) : f (oldScalar q i)=oldScalar (f q) (f i) := by
  simp only [oldScalar, oldN, oldD, oldCN, commonCD, f0, f1, f2, f3,
    f4, f5, f6, f7, f8, f9, f10, f11, map_add, map_sub, map_mul,
    map_pow, map_div₀, map_neg, map_one, map_ofNat]
"""
src=src.replace('end ArithCoh.Parshin.GlobalConjugacy.RawScalar',extra+'\nend ArithCoh.Parshin.GlobalConjugacy.RawScalar')
Path('RequestProject/Parshin/GlobalConjugacy/RawScalar.lean').write_text(src)
