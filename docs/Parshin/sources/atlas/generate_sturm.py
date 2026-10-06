from pathlib import Path
import json,math,functools
from fractions import Fraction
root=Path(__file__).resolve().parents[4]
d=json.loads((root/'docs/Parshin/sources/k4-pencil/coefficients.json').read_text())['D']
class Poly:
 def __init__(self,c):
  self.c=[Fraction(v) for v in c]
  while len(self.c)>1 and self.c[-1]==0:self.c.pop()
 def degree(self):return len(self.c)-1
 def nth(self,i):return self.c[i] if i<len(self.c) else Fraction(0)
 def LC(self):return self.c[-1]
 def all_coeffs(self):return self.c
 def eval(self,a):return sum(v*a**i for i,v in enumerate(self.c))
 def diff(self):return Poly([i*v for i,v in enumerate(self.c)][1:])
 def __neg__(self):return Poly([-v for v in self.c])
 def __mul__(self,a):return Poly([v*a for v in self.c])
 def clear_denoms(self):
  m=math.lcm(*(v.denominator for v in self.c));return m,self*m
 def primitive(self):
  g=math.gcd(*(abs(int(v)) for v in self.c));return g,self*Fraction(1,g)
 def terms(self):return [((i,),v) for i,v in reversed(list(enumerate(self.c))) if v]
def divide(a,b):
 r=a.c[:];q=[Fraction(0)]*max(1,len(a.c)-len(b.c)+1)
 while len(r)>=len(b.c) and any(r):
  i=len(r)-len(b.c);v=r[-1]/b.c[-1];q[i]+=v
  for j,w in enumerate(b.c):r[i+j]-=v*w
  while len(r)>1 and r[-1]==0:r.pop()
 return Poly(q),Poly(r)
p=Poly(d);seq=[p,p.diff()];cert=[]
while seq[-1].degree()>0:
 q,r=divide(seq[-2],seq[-1]);r=-r
 den,rr=r.clear_denoms();cont,rr=rr.primitive();factor=Fraction(cont,den)
 seq.append(rr);qden,qint=q.clear_denoms();A=math.lcm(qden,factor.denominator);Q=q*A;B=int(factor*A);assert A>0 and B>0
 cert.append((A,Q,B))
print(len(seq),'sequence; maxdigits',max(len(str(abs(int(c)))) for p in seq for c in p.all_coeffs()))
def expr(p):return '+'.join(f'({int(c)})*x^{i[0]}' for i,c in p.terms())
out='''module
public import RequestProject.Parshin.Atlas.Rational
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas
open ArithCoh.Parshin.K4Pencil
variable {R : Type*} [CommRing R]
'''
for i,p in enumerate(seq):out+=f'def sturm{i} (x : R) : R := {expr(p)}\n'
out+='theorem sturm_initial (x : R) : sturm0 x = D x ∧ sturm1 x = parameterDerivative x := by\n  constructor\n  · unfold sturm0 D; ring\n  · unfold sturm1 parameterDerivative; ring\n'
for i,(A,Q,B) in enumerate(cert):out+=f'theorem sturm_step{i} (x : R) : ({A})*sturm{i} x = ({expr(Q)})*sturm{i+1} x-({B})*sturm{i+2} x := by\n  unfold sturm{i} sturm{i+1} sturm{i+2}\n  ring\n'
out+='def sturmValue (i : Fin 22) (x : R) : R :=\n  match i.val with\n'+''.join(f'  | {i} => sturm{i} x\n' for i in range(21))+'  | _ => sturm21 x\n'
points=[-82,-81,-56,-55,-29,-28,-2,-1,3,4,5,6]
# deduplicate
points=list(dict.fromkeys(points));signs=[]
for a in points:
 vals=[int(p.eval(a)) for p in seq];sg=[v>0 for v in vals];assert all(vals)
 signs.append((a,sg))
def booleans(v):return '#['+','.join('true' if a else 'false' for a in v)+']'
out+='def endpointSign (a : ℤ) : Fin 22 → Bool :=\n  match a with\n'+''.join(f'  | {a} => fun i => {booleans(sg)}[i.val]!\n' for a,sg in signs)+'  | _ => fun _ => false\n'
out+='def atlasEndpoints : Finset ℤ := {'+','.join(str(a) for a in points)+'}\n'
out+='theorem sturm_endpoint_signs (a : ℤ) (ha : a ∈ atlasEndpoints) (i : Fin 22) :\n    (if endpointSign a i then (0:ℝ) < sturmValue i (a:ℝ) else sturmValue i (a:ℝ) < 0) := by\n  simp only [atlasEndpoints,Finset.mem_insert,Finset.mem_singleton] at ha\n  rcases ha with '+ ' | '.join('h'+str(k) for k in range(len(points)))+' <;> subst a <;> fin_cases i <;>\n    norm_num [endpointSign,sturmValue,'+','.join('sturm'+str(i) for i in range(22))+']\n'
# minfty / pinfty signs based degrees
neg=[(p.LC()*(-1)**p.degree())>0 for p in seq];pos=[p.LC()>0 for p in seq]
out+='def negativeInfinitySign : Fin 22 → Bool := fun i => '+booleans(neg)+'[i.val]!\n'
out+='def positiveInfinitySign : Fin 22 → Bool := fun i => '+booleans(pos)+'[i.val]!\n'
out+='def variations (sg : Fin 22 → Bool) : ℕ :=\n  (Finset.univ.filter (fun i : Fin 21 => sg ⟨i.val,by omega⟩ ≠ sg ⟨i.val+1,by omega⟩)).card\n'
out+='theorem sturm_variations : variations negativeInfinitySign = 14 ∧ variations positiveInfinitySign = 7 ∧\n'+ ' ∧\n'.join(f'    variations (endpointSign ({a})) = {sum(sg[i]!=sg[i+1] for i in range(21))}' for a,sg in signs)+' := by decide +kernel\n'
out+='end ArithCoh.Parshin.Atlas\n'
(root/'RequestProject/Parshin/Atlas/Sturm.lean').write_text(out)
(root/'docs/Parshin/sources/atlas/sturm_certificate.json').write_text(json.dumps({'coefficients':[[int(p.nth(i)) for i in range(p.degree()+1)] for p in seq],'recurrences':[{'scale':A,'quotient':[int(Q.nth(i)) for i in range(Q.degree()+1)],'next_scale':B} for A,Q,B in cert],'endpoint_signs':signs,'negative_infinity':neg,'positive_infinity':pos},indent=2)+'\n')
