#!/usr/bin/env python3
"""Deterministic proof data for the intrinsic descent note; Lean trusts no Python assertions."""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
import json,sympy as s,itertools
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'docs/Parshin/sources/intrinsic_descent_20261015/attachment'
DEST=ROOT/'RequestProject/Parshin/IntrinsicDescent'
q=s.Symbol('q');ii=s.I
rows=json.loads((SRC/'deck_result.json').read_text())
mat=[s.Matrix(2,2,[s.sympify(x) for x in r['matrix']]) for r in rows]
can=lambda m:tuple(s.cancel(x/m[0,0],extension=ii) for x in m)
lookup={can(m):j for j,m in enumerate(mat)}
table=[[lookup[can(m*n)] for n in mat] for m in mat]
inv=[next(k for k in range(12) if table[j][k]==0) for j in range(12)]
def rat(x):
 x=s.Rational(x);return str(x.p) if x.q==1 else f'({x.p}/{x.q})'
def g(x):
 x=s.expand(x);return f'⟨{rat(s.re(x))},{rat(s.im(x))}⟩'
def cs(expr):return list(reversed(s.Poly(expr,q,extension=ii).all_coeffs()))
def lst(vals,fn=str):return '['+','.join(fn(x) for x in vals)+']'
def vec(vals,fn=str):return '!['+','.join(fn(x) for x in vals)+']'
def pp(expr):return 'poly '+lst(cs(expr),g)
def wr(rel,txt):
 p=DEST/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(txt)
head='noncomputable section\nset_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\n'
N=4*(q-2)*(q+1)*(q*q+2*q+10)*(5*q*q-2*q+2)
D=(q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)*(17*q**4+20*q**3-24*q*q-40*q+68)
V=(7*q*q+8*q-8)*(q**3+8*q*q+10*q+12)*(q**4+2*q*q-4*q+2)
# Find an actual A4 permutation representation with the identical multiplication table.
Id=tuple(range(4));pa=(1,0,3,2);pb=(2,3,0,1)
comp=lambda a,b:tuple(a[b[j]] for j in range(4))
perm=None
for pt in itertools.permutations(range(4)):
 if comp(comp(pt,pt),pt)!=Id or pt==Id:continue
 cand=[]
 for r in rows:
  p=Id
  for ch in r['word'] if r['word']!='id' else '':p=comp(p,{'a':pa,'b':pb,'t':pt}[ch])
  cand.append(p)
 if len(set(cand))==12 and all(comp(cand[j],cand[k])==cand[table[j][k]] for j in range(12) for k in range(12)):
  perm=cand;break
assert perm
# Index is a genuine finite group, explicitly isomorphic to Mathlib's alternating group.
txt='import RequestProject.Parshin.IntrinsicDescent.CertificateAlgebra\nimport Mathlib.GroupTheory.SpecificGroups.Alternating\n'+head+'namespace ArithCoh.Parshin.IntrinsicDescent.Deck\nopen Certificate\nstructure Element where\n  index : Fin 12\n  deriving DecidableEq, Fintype\n'
txt+='def table : Fin 12 → Fin 12 → Fin 12 := '+vec([vec(r) for r in table])+'\n'
txt+='def invTable : Fin 12 → Fin 12 := '+vec(inv)+'\n'
txt+='instance : Group Element where\n  mul x y := ⟨table x.index y.index⟩\n  one := ⟨0⟩\n  inv x := ⟨invTable x.index⟩\n  mul_assoc := by decide +kernel\n  one_mul := by decide +kernel\n  mul_one := by decide +kernel\n  inv_mul_cancel := by decide +kernel\n'
txt+='def permutation (x : Element) : Equiv.Perm (Fin 4) :=\n  let f : Fin 4 → Fin 4 := ('+vec([vec(p) for p in perm])+') x.index\n  let b : Fin 4 → Fin 4 := ('+vec([vec([p.index(j) for j in range(4)]) for p in perm])+') x.index\n  ⟨f,b,by rcases x with ⟨x⟩; fin_cases x <;> decide +kernel,by rcases x with ⟨x⟩; fin_cases x <;> decide +kernel⟩\n'
txt+='theorem permutation_mul : ∀ x y, permutation (x*y)=permutation x*permutation y := by decide +kernel\n'
txt+='theorem permutation_even : ∀ x, permutation x ∈ alternatingGroup (Fin 4) := by\n  have hh : ∀ x, Equiv.Perm.sign (permutation x)=1 := by decide +kernel\n  intro x; exact (Equiv.Perm.mem_alternatingGroup).mpr (hh x)\n'
txt+='def toA4 : Element →* alternatingGroup (Fin 4) where\n  toFun x := ⟨permutation x,permutation_even x⟩\n  map_one\' := by decide +kernel\n  map_mul\' x y := Subtype.ext (permutation_mul x y)\n'
txt+='theorem toA4_injective : Function.Injective toA4 := by\n  have hh : ∀ x y : Element, permutation x=permutation y → x=y := by decide +kernel\n  intro x y h; exact hh x y (congrArg Subtype.val h)\n'
txt+='theorem card_A4 : Fintype.card (alternatingGroup (Fin 4))=12 := by decide +kernel\n'
txt+='theorem toA4_bijective : Function.Bijective toA4 := by\n  apply (Fintype.bijective_iff_injective_and_card _).mpr\n  exact ⟨toA4_injective,by rw [card_A4]; rfl⟩\n'
txt+='noncomputable def a4Equiv : Element ≃* alternatingGroup (Fin 4) := MulEquiv.ofBijective toA4 toA4_bijective\n'
txt+='def matrix : Fin 12 → Fin 4 → GQ := '+vec([vec(list(m),g) for m in mat])+'\n'
txt+='def multiply (m n : Fin 4 → GQ) : Fin 4 → GQ := ![m 0*n 0+m 1*n 2,m 0*n 1+m 1*n 3,m 2*n 0+m 3*n 2,m 2*n 1+m 3*n 3]\n'
txt+='def determinant (m : Fin 4 → GQ) : GQ := m 0*m 3-m 1*m 2\n'
txt+='theorem matrix_nondegenerate : ∀ j, determinant (matrix j) ≠ 0 := by decide +kernel\n'
txt+='theorem matrix_projective_composition : ∀ j k, multiply (matrix j) (matrix k) = fun t => (multiply (matrix j) (matrix k) 0)*matrix (table j k) t := by decide +kernel\n'
txt+='theorem matrix_distinct : Function.Injective matrix := by\n  have hh : ∀ j k, matrix j=matrix k → j=k := by decide +kernel\n  exact hh\n'
txt+='theorem element_count : Fintype.card Element=12 := rfl\n'
txt+='def cross2 (j k : Fin 12) : GQ := matrix j 0*matrix k 2-matrix k 0*matrix j 2\n'
txt+='def cross1 (j k : Fin 12) : GQ := matrix j 0*matrix k 3+matrix j 1*matrix k 2-matrix k 0*matrix j 3-matrix k 1*matrix j 2\n'
txt+='def cross0 (j k : Fin 12) : GQ := matrix j 1*matrix k 3-matrix k 1*matrix j 3\n'
txt+='theorem cross_separation : ∀ j k, cross2 j k=0 → cross1 j k=0 → cross0 j k=0 → j=k := by decide +kernel\n'
txt+='def elementOrder : Fin 12 → ℕ := '+vec([r['order'] for r in rows])+'\n'
txt+='theorem exact_orders : ∀ g : Element, g^(elementOrder g.index)=1 ∧ ∀ m : Fin 3, 0<m.val → m.val<elementOrder g.index → g^m.val ≠ 1 := by decide +kernel\n'
txt+='theorem order_distribution : ((List.finRange 12).filter (fun j => elementOrder j=1)).length=1 ∧ ((List.finRange 12).filter (fun j => elementOrder j=2)).length=3 ∧ ((List.finRange 12).filter (fun j => elementOrder j=3)).length=8 := by decide +kernel\n'

txt+='def N : Polynomial GQ := '+pp(N)+'\ndef D : Polynomial GQ := '+pp(D)+'\ndef V : Polynomial GQ := '+pp(V)+'\n'
for name,expr in [('N',N),('D',D),('V',V),('Zn',-16*(q-2)**2*(q+1)**2),('Zd',(q*q+2)*(q*q+8*q-2))]:txt+=f'def {name}coeff : List GQ := '+lst(cs(expr),g)+'\n'
txt+='end ArithCoh.Parshin.IntrinsicDescent.Deck\n'
wr('Deck/Group.lean',txt)
cert=json.loads((SRC/'deck_certificates.json').read_text())['bezout'];cert={r['word']:r for r in cert}
for j,r in enumerate(rows):
 m=mat[j];ns=f'G{j:02}'
 txt='import RequestProject.Parshin.IntrinsicDescent.Deck.Group\n'+head+f'namespace ArithCoh.Parshin.IntrinsicDescent.Deck.{ns}\nopen Certificate\n'
 txt+=f'def pullV : Polynomial GQ := homogeneousPull Vcoeff (matrix {j} 0) (matrix {j} 1) (matrix {j} 2) (matrix {j} 3)\n'
 txt+=f'theorem preserves_parameter : (homogeneousPull Ncoeff (matrix {j} 0) (matrix {j} 1) (matrix {j} 2) (matrix {j} 3))^2*D=N^2*(homogeneousPull Dcoeff (matrix {j} 0) (matrix {j} 1) (matrix {j} 2) (matrix {j} 3)) := by\n  unfold homogeneousPull N D\n  rw [← poly_pow,← poly_pow,← poly_mul,← poly_mul]\n  apply polynomial_eq\n  decide +kernel\n'
 if j in [1,2,4]:
  txt+=f'theorem preserves_source_root : (homogeneousPull Zncoeff (matrix {j} 0) (matrix {j} 1) (matrix {j} 2) (matrix {j} 3))*poly Zdcoeff=poly Zncoeff*(homogeneousPull Zdcoeff (matrix {j} 0) (matrix {j} 1) (matrix {j} 2) (matrix {j} 3)) := by\n  unfold homogeneousPull\n  rw [← poly_mul,← poly_mul]\n  apply polynomial_eq\n  decide +kernel\n'
 if j:
  row=cert[r['word']]
  txt+='def bezoutU : Polynomial GQ := '+pp(s.sympify(row['u']))+'\ndef bezoutW : Polynomial GQ := '+pp(s.sympify(row['v']))+'\n'
  txt+='theorem contact_bezout : bezoutU*V+bezoutW*pullV=1 := by\n  unfold bezoutU bezoutW V pullV homogeneousPull\n  apply polynomial_bezout\n  decide +kernel\n'
  txt+='theorem contact_coprime : IsCoprime V pullV := ⟨bezoutU,bezoutW,contact_bezout⟩\n'
  txt+='theorem contact_no_common {K : Type*} [CommRing K] [Nontrivial K] (φ : GQ →+* K) (x : K) : ¬(V.eval₂ φ x=0 ∧ pullV.eval₂ φ x=0) := bezout_no_common_root φ _ _ _ _ contact_bezout x\n'
 txt+=f'end ArithCoh.Parshin.IntrinsicDescent.Deck.{ns}\n'
 wr(f'Deck/G{j:02}.lean',txt)
print('generated group and twelve deck identity modules')
# The raw HSS polynomials are transcribed as ring expressions, including the scalar.
sys.path.insert(0,str(SRC))
from gluing_formula import gluing_coefficients,reconstruction_scalar
alpha,beta,aa,bb=s.symbols('alpha beta aa bb')
co=gluing_coefficients(alpha,beta,aa,bb)
keys=[(4,0,0),(2,0,2),(2,1,1),(2,2,0)]+[(0,j,4-j) for j in range(5)]
def ringexpr(expr,gens):
 po=s.Poly(s.expand(expr),*gens);out=[]
 for mons,c in po.terms():
  term=[str(c)]+[(str(x) if n==1 else f'{x}^{n}') for x,n in zip(gens,mons) if n]
  out.append('('+'*'.join(term)+')')
 return '+'.join(out) if out else '0'
txt='import RequestProject.Parshin.IntrinsicDescent.Deck.Group\n'+head+'namespace ArithCoh.Parshin.IntrinsicDescent.Model\nopen Certificate\n'
txt+='def hss {R : Type*} [CommRing R] (alpha beta aa bb : R) : Fin 9 → R := '+vec([ringexpr(co[k],[alpha,beta,aa,bb]) for k in keys])+'\n'
txt+='def reconstruction {R : Type*} [CommRing R] (alpha beta aa bb : R) : R := '+ringexpr(reconstruction_scalar(alpha,beta,aa,bb),[alpha,beta,aa,bb])+'\n'
data=next(iter(json.loads((SRC/'inputs/gluing_variants.json').read_text()).values()))
polys=[]
for key in ['beta','a','b']:
 num,den=s.fraction(s.cancel(s.sympify(data[key]),extension=ii));polys.append((cs(num),cs(den)))
txt+='def sourceParameters : Fin 3 → List GQ × List GQ := '+vec(['('+lst(n,g)+','+lst(d,g)+')' for n,d in polys])+'\n'
txt+='def coefficient {p : ℕ} [NeZero p] (i : GP p) (z : GQ) : GP p := ⟨ratMod p z.re,0⟩+⟨ratMod p z.im,0⟩*i\n'
txt+='def numerator {p : ℕ} [NeZero p] (i x : GP p) (j : Fin 3) : Jet p := horner ((sourceParameters j).1.map (fun z => constant (coefficient i z))) (jetVariable x)\n'
txt+='def denominator {p : ℕ} [NeZero p] (i x : GP p) (j : Fin 3) : Jet p := horner ((sourceParameters j).2.map (fun z => constant (coefficient i z))) (jetVariable x)\n'
txt+='def parameters {p : ℕ} [NeZero p] (i x : GP p) (j : Fin 3) : Jet p := jetDivide (numerator i x j) (denominator i x j)\n'
txt+='def raw {p : ℕ} [NeZero p] (i x : GP p) : Fin 9 → Jet p := hss (-1) (parameters i x 0) (parameters i x 1) (parameters i x 2)\n'
txt+='def H2 {p : ℕ} [NeZero p] (i x : GP p) (j : Fin 3) : Jet p := raw i x ⟨j.val+1,by omega⟩\n'
txt+='def H4 {p : ℕ} [NeZero p] (i x : GP p) (j : Fin 5) : Jet p := raw i x ⟨j.val+4,by omega⟩\n'
txt+='def gap {p : ℕ} [NeZero p] (i x : GP p) (t : Fin 5) : Jet p := (∑ j : Fin 3, ∑ k : Fin 3, if j.val+k.val=t.val then H2 i x j*H2 i x k else 0)-4*(raw i x 0)*H4 i x t\n'
txt+='def scalar {p : ℕ} [NeZero p] (i x : GP p) : Jet p := 27*constant i*reconstruction (-1) (parameters i x 0) (parameters i x 1) (parameters i x 2)\n'
txt+='def matrixCoefficient {p : ℕ} [NeZero p] (i : GP p) (j : Fin 12) (t : Fin 4) : GP p := coefficient i (Deck.matrix j t)\n'
txt+='def imageDenominator {p : ℕ} [NeZero p] (i x : GP p) (j : Fin 12) : GP p := matrixCoefficient i j 2*x+matrixCoefficient i j 3\n'
txt+='def image {p : ℕ} [NeZero p] (i x : GP p) (j : Fin 12) : GP p := (matrixCoefficient i j 0*x+matrixCoefficient i j 1)*inverse (imageDenominator i x j)\n'
txt+='def h2List {p : ℕ} [NeZero p] (i x : GP p) : List (GP p) := (List.finRange 3).map (fun j => (H2 i x j).re)\n'
txt+='def h4List {p : ℕ} [NeZero p] (i x : GP p) : List (GP p) := (List.finRange 5).map (fun j => (H4 i x j).re)\n'
txt+='def gapList {p : ℕ} [NeZero p] (i x : GP p) : List (GP p) := (List.finRange 5).map (fun j => (gap i x j).re)\n'
txt+='def branchList {p : ℕ} [NeZero p] (i x : GP p) : List (GP p) := (List.finRange 5).map (fun j => (gap i x j).im)\n'
txt+='def contactTests {p : ℕ} [NeZero p] (i x : GP p) : Prop := (raw i x 0).re ≠ 0 ∧ (∀ j, (gap i x j).re=0) ∧ (H2 i x 1).re^2-4*(H2 i x 0).re*(H2 i x 2).re ≠ 0 ∧ (scalar i x).re=0 ∧ (scalar i x).im ≠ 0\n'
txt+='def planeTests {p : ℕ} [NeZero p] (i x : GP p) : Prop := (raw i x 0).re ≠ 0 ∧ (scalar i x).re ≠ 0\n'
txt+='def denominatorTests {p : ℕ} [NeZero p] (i x : GP p) : Prop := ∀ j, (denominator i x j).re*inverse (denominator i x j).re=1\n'
txt+='instance contactTestsDecidable {p : ℕ} [NeZero p] (i x : GP p) : Decidable (contactTests i x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))\n'
txt+='instance planeTestsDecidable {p : ℕ} [NeZero p] (i x : GP p) : Decidable (planeTests i x) := inferInstanceAs (Decidable (_ ∧ _))\n'
txt+='instance denominatorTestsDecidable {p : ℕ} [NeZero p] (i x : GP p) : Decidable (denominatorTests i x) := inferInstanceAs (Decidable (∀ j : Fin 3, _))\n'
txt+='end ArithCoh.Parshin.IntrinsicDescent.Model\n'
wr('Model.lean',txt)
# Extended Euclidean witnesses over the concrete finite residue rings.
from local_fields import F,trim,sub,mul,deriv

def divrem(a,b):
 a=trim(a);b=trim(b);quo=[F() for _ in range(max(len(a)-len(b)+1,0))]
 while len(a)>=len(b) and a:
  f=a[-1]/b[-1];n=len(a)-len(b);quo[n]=quo[n]+f
  for j,c in enumerate(b):a[n+j]=a[n+j]-f*c
  a=trim(a)
 return trim(quo),a

def xgcd(a,b):
 r0,r1=trim(a),trim(b);u0,u1=[F(1)],[];v0,v1=[],[F(1)]
 while r1:
  quo,r=divrem(r0,r1);r0,r1=r1,r;u0,u1=u1,sub(u0,mul(quo,u1));v0,v1=v1,sub(v0,mul(quo,v1))
 assert len(r0)==1 and r0[0]
 return [x/r0[0] for x in u0],[x/r0[0] for x in v0]

def ff(x):return f'⟨{x.a},{x.b}⟩'
def fl(vals):return lst(vals,ff)
def derivFF(vals):return trim([j*vals[j] for j in range(1,len(vals))])
local=json.loads((SRC/'local_moduli_results.json').read_text())
for row in local:
 p=int(row['p']);F.p=p;idx=row['row'];ns=f'Row{idx}'
 txt='import RequestProject.Parshin.IntrinsicDescent.LocalCriterion\n'+head+f'namespace ArithCoh.Parshin.IntrinsicDescent.Local.{ns}\nopen Certificate Model\n'
 txt+=f'abbrev p : ℕ := {p}\ndef i : GP p := ⟨{row["i"][0]},{row["i"][1]}⟩\ndef root : GP p := ⟨{row["root"][0]},{row["root"][1]}⟩\n'
 txt+='theorem prime : Nat.Prime p := by norm_num [p]\ntheorem imaginary : i^2= -1 := by decide +kernel\n'
 txt+='def conjugates : Fin 12 → GP p := '+vec([f'⟨{place["q"][0]},{place["q"][1]}⟩' for place in row['places']])+'\n'
 txt+='theorem actual_images : ∀ j, image i root j=conjugates j := by decide +kernel\n'
 txt+='theorem images_distinct : Function.Injective conjugates := by\n  have hh : ∀ j k, conjugates j=conjugates k → j=k := by decide +kernel\n  exact hh\n'
 txt+='theorem mobius_denominators : ∀ j, imageDenominator i root j*inverse (imageDenominator i root j)=1 := by decide +kernel\n'
 txt+='theorem parameter_denominators : ∀ j, denominatorTests i (conjugates j) := by\n  change ∀ j, ∀ k, _; decide +kernel\n'
 txt+='theorem contact_jet : contactTests i (conjugates 0) := by decide +kernel\n'
 txt+='theorem other_plane_tests : ∀ j : Fin 12, j ≠ 0 → planeTests i (conjugates j) := by\n  change ∀ j : Fin 12, j ≠ 0 → _ ∧ _; decide +kernel\n'
 # Check actual source parameter equation and selected V factor at the actual root.
 ar=next(r for r in json.loads((SRC/'arithmetic_results.json').read_text())['rows'] if r['row']==idx)
 u,v=int(ar['u']),int(ar['v'])
 nn=f'horner (Deck.Ncoeff.map (coefficient i)) root'
 dd=f'horner (Deck.Dcoeff.map (coefficient i)) root'
 txt+=f'theorem actual_source : ({nn})^2=(⟨{v%p},0⟩*inverse (⟨{u%p},0⟩:GP p))^2*({dd}) := by decide +kernel\n'
 txt+='theorem contact_factor : horner (Deck.Vcoeff.map (coefficient i)) root=0 := by decide +kernel\n'
 txt+=f'theorem unit_parameter : ({u}:ℕ)%p ≠ 0 ∧ ({v}:ℕ)%p ≠ 0 ∧ (({v}:ℤ)^4-432*({u}:ℤ)^4)%p ≠ 0 := by decide +kernel\n'
 for j,place in enumerate(row['places']):
  x=f'(conjugates {j})'
  if j==0:
   a=[F(*c) for c in place['branch']];b=[F(*c) for c in place['conic'][1:]]
   cases=[('branch_derivative',a,derivFF(a),f'poly (branchList i {x})',f'(poly (branchList i {x})).derivative'),('branch_projection',a,b,f'poly (branchList i {x})',f'poly (h2List i {x})'),('reverse_branch_derivative',list(reversed(a)),derivFF(list(reversed(a))),f'poly (branchList i {x}).reverse',f'(poly (branchList i {x}).reverse).derivative'),('reverse_branch_projection',list(reversed(a)),list(reversed(b)),f'poly (branchList i {x}).reverse',f'poly (h2List i {x}).reverse')]
  else:
   h4=[F(*c) for c in place['H4']];gg=[F(*c) for c in place['G']]
   cases=[]
   for nm,aa0,expr in [('h4',h4,f'h4List i {x}'),('gap',gg,f'gapList i {x}')]:
    cases.append((nm,aa0,derivFF(aa0),f'poly ({expr})',f'(poly ({expr})).derivative'))
    cases.append(('reverse_'+nm,list(reversed(aa0)),derivFF(list(reversed(aa0))),f'poly ({expr}).reverse',f'(poly ({expr}).reverse).derivative'))
  for name,a,b,P,Q in cases:
   U,W=xgcd(a,b)
   txt+=f'def U_{j}_{name} : Polynomial (GP p) := poly {fl(U)}\ndef W_{j}_{name} : Polynomial (GP p) := poly {fl(W)}\n'
   txt+=f'theorem bezout_{j}_{name} : U_{j}_{name}*({P})+W_{j}_{name}*({Q})=1 := by\n  unfold U_{j}_{name} W_{j}_{name}\n  try rw [poly_derivative]\n  apply polynomial_bezout\n  decide +kernel\n'
   txt+=f'theorem coprime_{j}_{name} : IsCoprime ({P}) ({Q}) := ⟨U_{j}_{name},W_{j}_{name},bezout_{j}_{name}⟩\n'
 txt+='theorem contact_certificate : LocalCriterion.ContactCertificate i (conjugates 0) := ⟨contact_jet,coprime_0_branch_derivative,coprime_0_branch_projection,coprime_0_reverse_branch_derivative,coprime_0_reverse_branch_projection⟩\n'
 txt+='theorem other_certificates : ∀ j : Fin 12, j ≠ 0 → LocalCriterion.PlaneCertificate i (conjugates j) := by\n  intro j hj\n  fin_cases j\n  · exact (hj rfl).elim\n'
 for j in range(1,12):txt+=f'  · exact ⟨other_plane_tests {j} (by decide),coprime_{j}_h4,coprime_{j}_reverse_h4,coprime_{j}_gap,coprime_{j}_reverse_gap⟩\n'
 txt+=f'theorem moduli_stabilizer {{X : Type*}} [MulAction Deck.Element X] (x : X) (hyper : X → Prop)\n    (hc : LocalCriterion.ContactCertificate i (conjugates 0) → hyper x)\n    (hn : ∀ j : Fin 12, j ≠ 0 → LocalCriterion.PlaneCertificate i (conjugates j) → ¬hyper ((⟨j⟩:Deck.Element) • x)) :\n    ∀ g : Deck.Element, g • x=x → g=1 := LocalCriterion.trivial_stabilizer x hyper i conjugates contact_certificate other_certificates hc hn\n'
 txt+=f'end ArithCoh.Parshin.IntrinsicDescent.Local.{ns}\n'
 wr(f'Local/Row{idx}.lean',txt)
print('generated raw model and nine local modules, including reversal/infinity Bezout witnesses')
# Strengthened unit-source arithmetic certificates reuse prior cusp/prime proofs.
import math
arith=json.loads((SRC/'arithmetic_results.json').read_text())['rows']
prior=json.loads((SRC/'inputs/field_account_results.json').read_text())['rows']
for row in arith:
 idx=row['row'];old=next(r for r in prior if r['index']==idx);u,v=int(row['u']),int(row['v']);delta=v**4-432*u**4;B=abs(math.prod(map(int,old['B_factors'])));BP=int(row['unit_contact_support_product']);contacts={int(p):int(e) for p,e in row['certified_unit_contact_primes'].items()}
 txt=f'import RequestProject.Parshin.AbsoluteBudgetCorestriction.Rows.Row{idx}\nimport RequestProject.Parshin.IntrinsicDescent.Local.Row{idx}\nimport RequestProject.Parshin.IntrinsicDescent.CoefficientSupport\n'+head+f'namespace ArithCoh.Parshin.IntrinsicDescent.Rows.Row{idx}\nopen ArithCoh.Parshin.AbsoluteBudgetCorestriction\n'
 prev=f'ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row{idx}'
 for n in ['u','v','delta','cuspProduct']:txt+=f'abbrev {n} := {prev}.{n}\n'
 txt+=f'def Bvalue : ℕ := {B}\ndef contactProduct : ℕ := {BP}\n'
 txt+='theorem actual_Bvalue : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel\n'
 for p,e in contacts.items():
  cof=B//p**e
  prime=f'Local.Row{idx}.prime' if p==row['moduli_witness_prime'] else f'Primality.prime_{p}'
  txt+=f'theorem unit_contact_order_{p} : padicValNat {p} Bvalue={e} := Support.exact_padic_order {p} {e} {cof} _ {prime} (by decide +kernel) (by decide +kernel)\n'
  txt+=f'theorem unit_contact_member_{p} : {p} ∈ UnitSupport.primes Bvalue u v delta.natAbs :=\n  UnitSupport.member {p} {e} {cof} _ _ _ _ {prime} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n'
 ss=f'({list(contacts)}:List ℕ).toFinset'
 txt+='theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ UnitSupport.O2unit Bvalue u v delta.natAbs := by\n'
 txt+=f'  have hs : {ss} ⊆ UnitSupport.primes Bvalue u v delta.natAbs := by\n    intro p hp\n    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp\n    rcases hp with '+' | '.join('rfl' for _ in contacts)+'\n'
 for p in contacts:txt+=f'    · exact unit_contact_member_{p}\n'
 txt+=f'  have hp : (∏ p ∈ {ss},p)=contactProduct := by decide +kernel\n  have hh := UnitSupport.partial_log {ss} Bvalue u v delta.natAbs hs\n  simpa only [hp] using hh\n'
 txt+=f'theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := {prev}.cusp_partial_log\n'
 txt+='theorem certified_intrinsic_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+UnitSupport.O2unit Bvalue u v delta.natAbs/24 ≤ d) :\n    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by\n  have hc := cusp_partial_log\n  have hb := contact_partial_log\n  linarith\n'
 txt+='theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel\n'
 txt+=f'theorem negative_intrinsic_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by\n  apply Logarithm.costed_main_negative\n  · norm_num [u,{prev}.u]\n  · norm_num [v,{prev}.v]\n  · norm_num [delta,{prev}.delta]\n  · norm_num [cuspProduct,{prev}.cuspProduct]\n  · norm_num [contactProduct]\n  · exact_mod_cast exact_costed_main_sign\n'
 txt+='theorem actual_fixed_loss : Support.O2 Bvalue delta.natAbs-UnitSupport.O2unit Bvalue u v delta.natAbs ≤ Real.log ((5*7*17*41*97*113:ℕ):ℝ) := by\n  rw [← UnitSupport.fixed_log]\n  apply UnitSupport.fixed_loss\n  rw [← actual_Bvalue]\n  exact CoefficientSupport.actual_support_loss u v delta.natAbs '+prev+'.actual_parameter.1\n'
 txt+=f'end ArithCoh.Parshin.IntrinsicDescent.Rows.Row{idx}\n'
 wr(f'Rows/Row{idx}.lean',txt)
print('generated nine intrinsic unit-support and exact main-expression modules')
