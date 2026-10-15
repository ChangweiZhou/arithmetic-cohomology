#!/usr/bin/env python3
"""Generate exact Lean proof data. All equalities are checked by Lean's kernel."""
from pathlib import Path
import sys,json,itertools,math
sys.dont_write_bytecode=True
sys.set_int_max_str_digits(0)
import sympy as s
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'docs/Parshin/sources/modular_packet_power_stress_20261015/attachment'
DEST=ROOT/'RequestProject/Parshin/ModularPacketPowerStress'
head='noncomputable section\nset_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n'
def wr(name,txt):
 p=DEST/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(txt)
def lst(x,f=str):return '['+','.join(map(f,x))+']'
def vec(x,f=str):return '!['+','.join(map(f,x))+']'
def rat(x):
 x=s.Rational(x);return str(x.p) if x.q==1 else f'({x.p}/{x.q})'
q=s.Symbol('q');r=s.sqrt(3)
N=4*(q-2)*(q+1)*(q*q+2*q+10)*(5*q*q-2*q+2)
D=(q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)*(17*q**4+20*q**3-24*q*q-40*q+68)
def qr(x):
 x=s.expand(x);return '⟨'+rat(x.coeff(r,0))+','+rat(x.coeff(r,1))+'⟩'
def coeff(e,f=qr):return lst(reversed(s.Poly(e,q,extension=r).all_coeffs()),f)
txt='import RequestProject.Parshin.IntrinsicDescent.CertificateAlgebra\n'+head+'''namespace ArithCoh.Parshin.ModularPacketPowerStress.Modular
open ArithCoh.Parshin.IntrinsicDescent.Certificate
abbrev R := QuadraticAlgebra ℚ 3 0
def sqrtThree : R := ⟨0,1⟩
def b : R := 3*sqrtThree-5
def a : R := 12*sqrtThree
theorem sqrtThree_square : sqrtThree^2=3 := by decide +kernel
theorem mobius_determinant_nonzero : b*b+2 ≠ 0 := by decide +kernel
'''
for nm,e in [('N',N),('D',D),('U',(3*r-5)*q-2),('V',q+3*r-5),('A',-6*(q*q-12*r)),('B',-8*q*(q*q-12*r))]:txt+=f'def {nm}c : List R := {coeff(e)}\ndef {nm} : Polynomial R := poly {nm}c\n'
txt+='''def jNc : List R := scaleList 27 (mulList (powList Uc 3) (powList (addList (powList Uc 3) (scaleList 8 (powList Vc 3))) 3))
def jDc : List R := mulList (powList Vc 3) (powList (addList (powList Uc 3) (scaleList (-1) (powList Vc 3))) 3)
def jN : Polynomial R := poly jNc
def jD : Polynomial R := poly jDc
theorem jN_formula : jN=27*U^3*(U^3+8*V^3)^3 := by
  simp [jN,jNc,U,V,poly_scale,poly_mul,poly_pow,poly_add,Polynomial.C_ofNat,mul_assoc]
theorem jD_formula : jD=V^3*(U^3-V^3)^3 := by
  simp [jD,jDc,U,V,poly_scale,poly_mul,poly_pow,poly_add,sub_eq_add_neg]
theorem exact_modular_pullback :
    jN*(Polynomial.C a*D+N^2)=1728*(Polynomial.C a*D-N^2)*jD := by
  have h := polynomial_eq
    (mulList jNc (addList (scaleList a Dc) (powList Nc 2)))
    (scaleList 1728 (mulList (addList (scaleList a Dc) (scaleList (-1) (powList Nc 2))) jDc))
    (by decide +kernel)
  convert h using 1 <;> simp [jN,jD,N,D,poly_mul,poly_add,poly_scale,poly_pow,sub_eq_add_neg,Polynomial.C_ofNat] <;> ring
'''
# Exact Bezout proves degree twelve without an unproved cancellation premise.
u,w,_=s.gcdex(N,D,q)
txt+=f'def bezoutU : Polynomial R := poly {coeff(u)}\ndef bezoutW : Polynomial R := poly {coeff(w)}\n'
txt+='''theorem parameter_coprime : IsCoprime N D := by
  refine ⟨bezoutU,bezoutW,?_⟩
  unfold bezoutU bezoutW N D
  apply polynomial_bezout
  decide +kernel
theorem parameter_degrees : N.natDegree=6 ∧ D.natDegree=12 := by
  constructor <;> simp only [N,D,Nc,Dc,poly,mul_zero,add_zero] <;> compute_degree! <;> decide +kernel
def discC : List R := scaleList (-16) (addList (scaleList 4 (powList Ac 3)) (scaleList 27 (powList Bc 2)))
def disc : Polynomial R := poly discC
theorem discriminant_formula : disc= -16*(4*A^3+27*B^2) := by
  simp [disc,discC,A,B,poly_scale,poly_add,poly_pow,Polynomial.C_ofNat,neg_mul]
  ring
'''
expected=-13824*(q*q-12*r)**2*(q*q+12*r)
txt+=f'def expectedDisc : Polynomial R := poly {coeff(expected)}\n'
txt+='''theorem auxiliary_discriminant : disc=expectedDisc := by
  unfold disc expectedDisc
  apply polynomial_eq
  decide +kernel
theorem auxiliary_j : (-48*A)^3*(poly [a,0,1])=1728*(poly [a,0,-1])*disc := by
  have h := polynomial_eq
    (mulList (powList (scaleList (-48) Ac) 3) [a,0,1])
    (scaleList 1728 (mulList [a,0,-1] discC)) (by decide +kernel)
  convert h using 1 <;> simp [A,disc,poly_mul,poly_pow,poly_scale,Polynomial.C_ofNat] <;> ring
'''
AH=-27*q*(q**3+8);BH=54*(q**6-20*q**3-8)
txt+=f'def HAc : List R := {coeff(AH)}\ndef HBc : List R := {coeff(BH)}\n'
txt+='''def HDc : List R := scaleList (-16) (addList (scaleList 4 (powList HAc 3)) (scaleList 27 (powList HBc 2)))
theorem hesse_j :
    (-48*poly HAc)^3*(poly [-1,0,0,1])^3=
      27*(poly [0,1])^3*(poly [8,0,0,1])^3*poly HDc := by
  have h := polynomial_eq
    (mulList (powList (scaleList (-48) HAc) 3) (powList [-1,0,0,1] 3))
    (scaleList 27 (mulList (mulList (powList [0,1] 3) (powList [8,0,0,1] 3)) HDc))
    (by decide +kernel)
  simpa [poly_mul,poly_pow,poly_scale,Polynomial.C_ofNat,mul_assoc,neg_mul] using h
abbrev C := QuadraticAlgebra R (-1) 0
def zeta : C := ⟨⟨-1/2,0⟩,⟨0,1/2⟩⟩
def flex (pos j : Fin 3) : Fin 3 → C :=
  if pos=0 then ![0,1,-zeta^j.val]
  else if pos=1 then ![1,0,-zeta^j.val] else ![1,-zeta^j.val,0]
theorem zeta_cube : zeta^3=1 ∧ zeta ≠ 1 := by decide +kernel
theorem flex_identities : ∀ pos j,
    let v := flex pos j
    v 0^3+v 1^3+v 2^3=0 ∧ v 0*v 1*v 2=0 := by decide +kernel
theorem on_hesse_and_hessian (t : C) (pos j : Fin 3) :
    let v := flex pos j
    v 0^3+v 1^3+v 2^3-3*t*v 0*v 1*v 2=0 ∧
    (216-54*t^3)*v 0*v 1*v 2-54*t^2*(v 0^3+v 1^3+v 2^3)=0 := by
  have hh := flex_identities pos j
  dsimp only at hh ⊢
  constructor
  · linear_combination hh.1-3*t*hh.2
  · linear_combination (216-54*t^3)*hh.2-54*t^2*hh.1
theorem flexes_distinct : Function.Injective (fun p : Fin 3 × Fin 3 => flex p.1 p.2) := by
  have hh : ∀ p q : Fin 3 × Fin 3, flex p.1 p.2=flex q.1 q.2 → p=q := by decide +kernel
  exact hh
theorem genus_five_RH (g : ℤ) (h : 2*g-2= -2*12+4*(12-4)) : g=5 := by omega
end ArithCoh.Parshin.ModularPacketPowerStress.Modular
'''
wr('ModularIdentity.lean',txt)
# Actual SL2(F3), its projective action, and an explicit equivalence with A4.
mat=[m for m in itertools.product(range(3),repeat=4) if (m[0]*m[3]-m[1]*m[2])%3==1]
idm=(1,0,0,1);mat.remove(idm);mat.insert(0,idm)
def multiply(m,n):return ((m[0]*n[0]+m[1]*n[2])%3,(m[0]*n[1]+m[1]*n[3])%3,(m[2]*n[0]+m[3]*n[2])%3,(m[2]*n[1]+m[3]*n[3])%3)
table=[[mat.index(multiply(m,n)) for n in mat] for m in mat]
inv=[next(k for k in range(24) if table[j][k]==0) for j in range(24)]
pts=[(1,0),(0,1),(1,1),(2,1)]
def norm(p):
 x,y=[a%3 for a in p];return (x*pow(y,-1,3)%3,1) if y else (1,0)
perms=[tuple(pts.index(norm((m[0]*x+m[1]*y,m[2]*x+m[3]*y))) for x,y in pts) for m in mat]
ps=list(dict.fromkeys(perms));minus=mat.index((2,0,0,2))
txt='import RequestProject.Parshin.IntrinsicDescent.Deck.Group\n'+head+'''namespace ArithCoh.Parshin.ModularPacketPowerStress.Level
structure Element where
  index : Fin 24
  deriving DecidableEq, Fintype
'''
txt+='def table : Fin 24 → Fin 24 → Fin 24 := '+vec(table,lambda a:vec(a))+'\n'
txt+='def inverses : Fin 24 → Fin 24 := '+vec(inv)+'\n'
txt+='def matrix : Fin 24 → Fin 4 → ZMod 3 := '+vec(mat,vec)+'\n'
txt+='''def multiply (m n : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 :=
  ![m 0*n 0+m 1*n 2,m 0*n 1+m 1*n 3,m 2*n 0+m 3*n 2,m 2*n 1+m 3*n 3]
theorem determinant : ∀ j, matrix j 0*matrix j 3-matrix j 1*matrix j 2=1 := by decide +kernel
theorem actual_matrix_multiplication : ∀ j k, multiply (matrix j) (matrix k)=matrix (table j k) := by decide +kernel
theorem all_SL2 : ∀ m : Fin 4 → ZMod 3, m 0*m 3-m 1*m 2=1 → ∃ j, matrix j=m := by decide +kernel
'''
txt+='def points : Fin 4 → Fin 2 → ZMod 3 := '+vec(pts,vec)+'\n'
txt+='''def normalize (v : Fin 2 → ZMod 3) : Fin 2 → ZMod 3 :=
  if v 1=0 then ![1,0] else ![v 0*(v 1)⁻¹,1]
def act (m : Fin 4 → ZMod 3) (v : Fin 2 → ZMod 3) : Fin 2 → ZMod 3 :=
  ![m 0*v 0+m 1*v 1,m 2*v 0+m 3*v 1]
'''
txt+='def image : Fin 24 → Fin 4 → Fin 4 := '+vec(perms,vec)+'\n'
txt+='''theorem actual_projective_action : ∀ j k, normalize (act (matrix j) (points k))=points (image j k) := by decide +kernel
def permutation (g : Element) : Equiv.Perm (Fin 4) :=
  ⟨image g.index,image (inverses g.index),by rcases g with ⟨g⟩; fin_cases g <;> decide +kernel,
    by rcases g with ⟨g⟩; fin_cases g <;> decide +kernel⟩
theorem permutation_mul : ∀ g h, permutation (⟨table g.index h.index⟩:Element)=permutation g*permutation h := by decide +kernel
theorem even_action : ∀ g, Equiv.Perm.sign (permutation g)=1 := by decide +kernel
def toA4 (g : Element) : alternatingGroup (Fin 4) :=
  ⟨permutation g,Equiv.Perm.mem_alternatingGroup.mpr (even_action g)⟩
'''
txt+=f'theorem projective_kernel : ∀ g, permutation g=1 ↔ g.index=0 ∨ g.index={minus} := by decide +kernel\n'
# Use earlier actual A4 equivalence to prove surjectivity without an enormous Perm enumeration.
decksrc=ROOT/'docs/Parshin/sources/intrinsic_descent_20261015/attachment/deck_result.json'
# Read previous Lean permutation table directly, avoiding re-running its generator.
import re
text=(ROOT/'RequestProject/Parshin/IntrinsicDescent/Deck/Group.lean').read_text()
block=text.split('let f : Fin 4 → Fin 4 := (')[1].split(') x.index')[0]
deckperms=[tuple(map(int,a.split(','))) for a in re.findall(r'!\[([0-9,]+)\]',block)]
reps=[perms.index(p) for p in deckperms]
txt+='def liftDeck : ArithCoh.Parshin.IntrinsicDescent.Deck.Element → Element := fun g => ⟨('+vec(reps)+') g.index⟩\n'
txt+='''theorem lift_action : ∀ g, toA4 (liftDeck g)=ArithCoh.Parshin.IntrinsicDescent.Deck.toA4 g := by decide +kernel
theorem onto_A4 : Function.Surjective toA4 := by
  intro p
  obtain ⟨g,hg⟩ := ArithCoh.Parshin.IntrinsicDescent.Deck.toA4_bijective.2 p
  exact ⟨liftDeck g,(lift_action g).trans hg⟩
theorem no_quadratic_character (chi : ArithCoh.Parshin.IntrinsicDescent.Deck.Element →* Multiplicative (ZMod 2)) :
    ∀ g, chi g=1 := by
  have hpow : ∀ g : ArithCoh.Parshin.IntrinsicDescent.Deck.Element, g^3=1 → chi g=1 := by
    intro g hg
    have hp := congrArg chi hg
    rw [chi.map_pow,chi.map_one] at hp
    have hx : ∀ x : Multiplicative (ZMod 2), x^3=1 → x=1 := by decide +kernel
    exact hx _ hp
  have hgen : ∀ g : ArithCoh.Parshin.IntrinsicDescent.Deck.Element,
      ∃ a b, a^3=1 ∧ b^3=1 ∧ a*b=g := by decide +kernel
  intro g
  obtain ⟨a,b,ha,hb,hab⟩ := hgen g
  rw [← hab,chi.map_mul,hpow a ha,hpow b hb,one_mul]
end ArithCoh.Parshin.ModularPacketPowerStress.Level
'''
wr('ProjectiveLevel.lean',txt)
small=json.loads((SRC/'small_stress_results.json').read_text())
sys.path.insert(0,str(SRC/'inputs/intrinsic_evaluator'))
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
local=[dict(r['moduli_witness'], row=r['row']['index']) for r in small['rows']]+[dict(small['fixed_moduli_control31'],row='Control31')]
for row in local:
 p=int(row['p']);F.p=p;idx=row['row'];ns=f'Row{idx}'
 txt='import RequestProject.Parshin.IntrinsicDescent.LocalCriterion\n'+head+f'namespace ArithCoh.Parshin.ModularPacketPowerStress.Local.{ns}\nopen ArithCoh.Parshin.IntrinsicDescent Certificate Model\n'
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
 ar=next((r['row'] for r in small['rows'] if r['row']['index']==idx),{'u':11686,'v':53277})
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
 txt+=f'end ArithCoh.Parshin.ModularPacketPowerStress.Local.{ns}\n'
 wr(f'Local/Row{idx}.lean',txt)
# Arithmetic support and sign certificates for all sixteen new parameters.
large=json.loads((SRC/'power_stream_results.json').read_text())['rows']
used=set(json.loads((SRC/'power_stream_results.json').read_text())['prime_trial_certificates'])
for row in small['rows']:used.update(row['cusp_certified_primes']);used.add(row['O2_witness'])
txt='import Mathlib.Tactic\n'+head+'namespace ArithCoh.Parshin.ModularPacketPowerStress.Primality\n'
for p in sorted(used):txt+=f'theorem prime_{p} : Nat.Prime {p} := by norm_num\n'
txt+='end ArithCoh.Parshin.ModularPacketPowerStress.Primality\n';wr('Primality.lean',txt)
allrows=[]
for row in small['rows']:
 ar=row['row'];idx=ar['index'];factors=json.loads((SRC/f'partial_small_{idx}.json').read_text())['factors']
 cs=[(p,int(factors[str(p)])) for p in row['cusp_certified_primes']]
 ns=[(p,int(factors[str(p)])) for p,g in row['new_odd_cusp_support']]
 allrows.append((f'Small{idx}',ar,cs,ns,[(row['O2_witness'],1)],True))
for ar in large:allrows.append((f'Power{ar["power"]}_{ar["index"]}',ar,ar['cusp_primes'],ar['additional_odd_cusp_primes'],ar['unit_contact_primes'],False))
for ns,ar,cs,nsup,bs,smallrow in allrows:
 u,v=int(ar['u']),int(ar['v']);delta=int(ar['Delta']);S,T=int(ar['S']),int(ar['T']);m=int(ar['power'])
 x,y=v*v,u*u
 B=abs((13783175*x*x-79509600*x*y-4368681216*y*y)*(1649*x**3+73024*x*x*y-5136048*x*y*y+60466176*y**3)*(5035825*x**4-314015840*x**3*y+7264941568*x*x*y*y-73569669120*x*y**3+279595597824*y**4))
 C=math.prod(p for p,e in cs);A=math.prod(p**math.gcd(3,e) for p,e in nsup);O=math.prod(p for p,e in bs)
 txt='import RequestProject.Parshin.ModularPacketPowerStress.Supports\nimport RequestProject.Parshin.ModularPacketPowerStress.Budget\nimport RequestProject.Parshin.ModularPacketPowerStress.Primality\nimport RequestProject.Parshin.ModularPacketPowerStress.Local.RowControl31\n'+head+f'namespace ArithCoh.Parshin.ModularPacketPowerStress.Rows.{ns}\nopen ArithCoh.Parshin.AbsoluteBudgetCorestriction ArithCoh.Parshin.IntrinsicDescent\n'
 for name,value,typ in [('s',S,'ℕ'),('t',T,'ℕ'),('u',u,'ℕ'),('v',v,'ℕ'),('delta',delta,'ℤ'),('Bvalue',B,'ℕ'),('cuspProduct',C,'ℕ'),('oddProduct',A,'ℕ'),('contactProduct',O,'ℕ')]:txt+=f'def {name} : {typ} := {value}\n'
 txt+=f'theorem actual_parameter : Nat.Coprime u v ∧ u=t^{m} ∧ v=s^{m} ∧ delta=(v:ℤ)^4-432*(u:ℤ)^4 ∧ 0<u ∧ 0<v ∧ delta ≠ 0 := by decide +kernel\n'
 txt+='theorem actual_contact_polynomial : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel\n'
 txt+='theorem orbit_residues : (v:ZMod 5)=u ∧ (v:ZMod 19)=u ∧ (u:ZMod 5) ≠ 0 ∧ (u:ZMod 19) ≠ 0 := by decide +kernel\n'
 txt+=f'theorem zero_odd_denominator : Supports.Vodd v=0 := by\n  have h : v=s^(2*{m//2}) := by decide +kernel\n  rw [h]\n  exact Supports.even_power_Vodd _ _ (by decide +kernel)\n'
 for p,e in sorted(set(map(tuple,cs+nsup))):
  co=abs(delta)//p**e
  txt+=f'theorem cusp_order_{p} : padicValNat {p} delta.natAbs={e} := Support.exact_padic_order {p} {e} {co} _ Primality.prime_{p} (by decide +kernel) (by decide +kernel)\n'
  if (p,e) in map(tuple,cs):txt+=f'theorem cusp_member_{p} : {p} ∈ Support.cuspPrimes delta.natAbs := Support.cusp_certificate_member {p} {e} {co} _ Primality.prime_{p} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n'
  if (p,e) in map(tuple,nsup):txt+=f'theorem odd_cusp_member_{p} : {p} ∈ Supports.oddCusp delta.natAbs := Supports.odd_cusp_member {p} {e} {co} _ Primality.prime_{p} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n'
 for p,e in bs:
  co=B//p**e
  txt+=f'theorem contact_order_{p} : padicValNat {p} Bvalue={e} := Support.exact_padic_order {p} {e} {co} _ Primality.prime_{p} (by decide +kernel) (by decide +kernel)\n'
  txt+=f'theorem contact_member_{p} : {p} ∈ UnitSupport.primes Bvalue u v delta.natAbs := UnitSupport.member {p} {e} {co} _ _ _ _ Primality.prime_{p} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n'
 for nm,items,mem,product,bound,fun in [('cusp',cs,'Support.cuspPrimes delta.natAbs','cuspProduct','Support.C3 delta.natAbs','Support.certified_cusp_log'),('odd',nsup,'Supports.oddCusp delta.natAbs','oddProduct','Supports.Aodd delta.natAbs','Supports.odd_cusp_partial_log'),('contact',bs,'UnitSupport.primes Bvalue u v delta.natAbs','contactProduct','UnitSupport.O2unit Bvalue u v delta.natAbs','UnitSupport.partial_log')]:
  vals=lst([p for p,e in items]);ss=f'({vals}:List ℕ).toFinset'
  txt+=f'theorem {nm}_partial_log : Real.log ({product}:ℝ) ≤ {bound} := by\n  have hs : {ss} ⊆ {mem} := by\n    intro p hp\n    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp\n'
  if items:
   txt+='    rcases hp with '+' | '.join(['rfl']*len(items))+'\n'
   for p,e in items:txt+=f'    · exact '+('odd_cusp' if nm=='odd' else nm)+f'_member_{p}\n'
  else:pass
  if nm=='odd':
   # Replace valuations by the individually proved exact orders to evaluate the product.
   txt+=f'  have hp : (∏ p ∈ {ss},p^(Nat.gcd 3 (padicValNat p delta.natAbs)))={product} := by\n'
   if items:txt+='    simp only [List.toFinset_cons,List.toFinset_nil,Finset.prod_insert,Finset.prod_empty]\n    norm_num ['+','.join(f'cusp_order_{p}' for p,e in items)+f',{product}]\n'
   else:txt+=f'    decide +kernel\n'
   txt+=f'  have hh := {fun} {ss} delta.natAbs hs\n'
  else:
   txt+=f'  have hp : (∏ p ∈ {ss},p)={product} := by decide +kernel\n'
   txt+=f'  have hh := {fun} {ss} '+('delta.natAbs hs\n' if nm=='cusp' else 'Bvalue u v delta.natAbs hs\n')
  txt+='  simpa only [hp] using hh\n'
 txt+='''theorem certified_partial_cost (d : ℝ)
    (hfull : (2/3)*Support.C3 delta.natAbs+Supports.Aodd delta.natAbs/24+
      Supports.Vodd v/12+UnitSupport.O2unit Bvalue u v delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (oddProduct:ℝ)/24+Real.log (contactProduct:ℝ)/24 ≤ d := by
  rw [zero_odd_denominator] at hfull
  have hc := cusp_partial_log
  have ha := odd_partial_log
  have ho := contact_partial_log
  linarith
'''
 positive=abs(delta)**5*v*v<u**20
 txt+=f'theorem relative_main_sign : '+('(abs delta)^5*(v:ℤ)^2 < (u:ℤ)^20' if positive else '(u:ℤ)^20 ≤ (abs delta)^5*(v:ℤ)^2')+' := by decide +kernel\n'
 negative=v**72*abs(delta)**20<u**80*C**144*A**9*O**9
 txt+='theorem exact_costed_main_sign : '+('(v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(oddProduct:ℤ)^9*(contactProduct:ℤ)^9' if negative else '(u:ℤ)^80*(cuspProduct:ℤ)^144*(oddProduct:ℤ)^9*(contactProduct:ℤ)^9 ≤ (v:ℤ)^72*|delta|^20')+' := by decide +kernel\n'
 if smallrow:
  txt+='''theorem negative_real_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-
      2*Real.log (cuspProduct:ℝ)-Real.log (oddProduct:ℝ)/8-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Budget.costed_main_negative
  · norm_num [u]
  · norm_num [v]
  · norm_num [delta]
  · norm_num [cuspProduct]
  · norm_num [oddProduct]
  · norm_num [contactProduct]
  · exact_mod_cast exact_costed_main_sign
'''
 if not smallrow:
  mod31=31**2
  txt+='theorem retained_31_contact : ((v:ZMod 961)*((u:ZMod 961))⁻¹)=(-53277:ZMod 961)*(11686:ZMod 961)⁻¹ ∧ padicValNat 31 Bvalue=1 := by\n  constructor\n  · decide +kernel\n  · exact contact_order_31\n'
  txt+='theorem actual_31_source :\n    (Certificate.horner (Deck.Ncoeff.map (Model.coefficient Local.RowControl31.i)) Local.RowControl31.root)^2=\n    ((⟨(v:ZMod 31),0⟩:Certificate.GP 31)*Certificate.inverse (⟨(u:ZMod 31),0⟩:Certificate.GP 31))^2*\n      Certificate.horner (Deck.Dcoeff.map (Model.coefficient Local.RowControl31.i)) Local.RowControl31.root := by decide +kernel\n'
  # Root enclosure and bounded rational approximation, independent of CF history.
  base=10**700;rt=int(s.integer_nthroot(432*base**(4*m),4*m)[0]);M=int(ar['M'])
  txt+=f'theorem exact_approximation_enclosure : |(s:ℤ)*{base}-{rt}*(t:ℤ)| *(t:ℤ) ≤ 4*{M}^2*{base} ∧ |(s:ℤ)*{base}-{rt+1}*(t:ℤ)| *(t:ℤ) ≤ 4*{M}^2*{base} := by decide +kernel\n'
  if ar['cube_blind_control']:
   txt+='theorem cube_blind_229 : padicValNat 229 delta.natAbs=3 ∧ (Bvalue % 229) ≠ 0 ∧ 229 ∈ Supports.oddCusp delta.natAbs := ⟨cusp_order_229,by decide +kernel,odd_cusp_member_229⟩\n'
 txt+=f'end ArithCoh.Parshin.ModularPacketPowerStress.Rows.{ns}\n';wr(f'Rows/{ns}.lean',txt)
print('Generated modular identities, SL2 action, 48 local types and sixteen arithmetic rows')
# Exact numerator/denominator factorizations of the archived chart functions.
# No assertion here identifies them with a proper stable model.
sys.path.insert(0,str(SRC/'inputs/focused_double_squeeze_20261013'))
ctx={'__file__':str(SRC/'check_inertia_account.py')}
exec(compile((SRC/'check_inertia_account.py').read_text().split('lj=jet(')[0],str(SRC/'check_inertia_account.py'),'exec'),ctx)
qs=ctx['qs'];ii=s.I

def gc(x):
 x=s.expand(x);return '⟨'+rat(s.re(x))+','+rat(s.im(x))+'⟩'
def gp(expr):return lst(reversed(s.Poly(expr,qs,domain=s.QQ_I).all_coeffs()),gc)
txt='import RequestProject.Parshin.IntrinsicDescent.CertificateAlgebra\n'+head+'namespace ArithCoh.Parshin.ModularPacketPowerStress.Charts\nopen ArithCoh.Parshin.IntrinsicDescent.Certificate\n'
txt+='def cusp : Polynomial GQ := poly [⟨-2,0⟩,⟨2,0⟩,⟨1,0⟩]\n'
for nm,expr,fac in [('lambdaCusp',ctx['lb'],ctx['rf']),('sigmaCusp',ctx['sigma'],ctx['rf']),('zCusp',ctx['z']**2-48,ctx['rf']),('sourceCusp',ctx['w']**2-432,ctx['rf']),('lambdaTri',ctx['lb'],qs-2),('sigmaTri',ctx['sigma'],qs-2)]:
 nn,dd=s.fraction(s.cancel(expr.as_expr() if hasattr(expr,"as_expr") else expr,extension=ii))
 num,den=s.Poly(nn,qs,domain=s.QQ_I),s.Poly(dd,qs,domain=s.QQ_I);ff0=s.Poly(fac,qs,domain=s.QQ_I);exps=[];units=[]
 for pol in [num,den]:
  e=0
  while pol.rem(ff0).is_zero:e+=1;pol=pol.exquo(ff0)
  exps.append(e);units.append(pol)
 txt+=f'namespace {nm}\ndef factor : Polynomial GQ := poly {gp(fac)}\ndef numerator : Polynomial GQ := poly {gp(nn)}\ndef denominator : Polynomial GQ := poly {gp(dd)}\n'
 for side,pol,e,unit in zip(['num','den'],[num,den],exps,units):
  txt+=f'def {side}Unit : Polynomial GQ := poly {gp(unit.as_expr())}\n'
  txt+=f'theorem {side}_factorization : '+('numerator' if side=='num' else 'denominator')+f'=factor^{e}*{side}Unit := by\n  unfold '+('numerator' if side=='num' else 'denominator')+f' factor {side}Unit\n  rw [← poly_pow,← poly_mul]\n  apply polynomial_eq\n  decide +kernel\n'
  U,W,G=s.gcdex(unit,ff0)
  assert G.degree()==0
  txt+=f'def {side}BezoutU : Polynomial GQ := poly {gp(U.as_expr())}\ndef {side}BezoutW : Polynomial GQ := poly {gp(W.as_expr())}\n'
  txt+=f'theorem {side}_unit_coprime : IsCoprime {side}Unit factor := by\n  refine ⟨{side}BezoutU,{side}BezoutW,?_⟩\n  unfold {side}BezoutU {side}BezoutW {side}Unit factor\n  apply polynomial_bezout\n  decide +kernel\n'
 txt+=f'theorem signed_order : ({exps[0]}:ℤ)-{exps[1]}={exps[0]-exps[1]} := by norm_num\n'
 if nm.endswith('Tri'):
  # Normalized leading coefficients without division in the quadratic algebra.
  lead=-216*ii if nm=='lambdaTri' else s.Integer(128)
  txt+=f'theorem actual_leading_coefficient : numUnit.eval 2=({gc(lead)}:GQ)*denUnit.eval 2 ∧ denUnit.eval 2 ≠ 0 := by\n  simp only [numUnit,denUnit,eval_poly]\n  decide +kernel\n'
 txt+=f'end {nm}\n'
txt+='end ArithCoh.Parshin.ModularPacketPowerStress.Charts\n';wr('CuspFactorizations.lean',txt)
print('Generated six exact chart factorizations and twelve unit Bezout identities')
