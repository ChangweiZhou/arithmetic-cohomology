import sympy as s,json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
checks=[]
certs=[]
def check(name,value):
 assert bool(value),name
 checks.append(name)
q=s.symbols('q');i=s.I
can=lambda M: tuple(s.cancel(x/next(v for v in M if v!=0),extension=i) for x in M)
A=s.Matrix([[1,4],[2,-1]])
B=s.Matrix([[-2+6*i,-8-6*i],[5,2-6*i]])
T=s.Matrix([[-1-i,2],[1,1-i]])
Id=s.eye(2)
group={can(Id):''}; queue=[Id]
while queue:
 m=queue.pop(0)
 for n,nm in [(A,'a'),(B,'b'),(T,'t')]:
  p=m*n;c=can(p)
  if c not in group:
   group[c]=group[can(m)]+nm;queue.append(s.Matrix(2,2,c))
check('exactly twelve projective transformations',len(group)==12)
V=(7*q*q+8*q-8)*(q**3+8*q*q+10*q+12)*(q**4+2*q*q-4*q+2)
vp=s.Poly(V,q,extension=i)
N=4*(q-2)*(q+1)*(q*q+2*q+10)*(5*q*q-2*q+2)
D=(q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)*(17*q**4+20*q**3-24*q*q-40*q+68)
out=[]
for c,nm in group.items():
 a,b,c_,d=c;f=a*q+b;g=c_*q+d
 def pull(poly):
  po=s.Poly(poly,q,extension=i);de=po.degree()
  return s.Poly(sum(co*f**(de-j)*g**j for j,co in enumerate(po.all_coeffs())),q,extension=i)
 pulled=pull(V)
 gd=s.gcd(vp,pulled)
 nd=s.Poly(pull(N).as_expr()**2*D-N**2*pull(D).as_expr(),q,extension=i)
 check((nm or 'id')+': preserves actual parameter w=N^2/D',nd.is_zero)
 mat=s.Matrix(2,2,c);order=next(j for j in range(1,13) if can(mat**j)==can(Id))
 check((nm or 'id')+': contact intersection degree',gd.degree()==(9 if not nm else 0))
 if nm:
  u,v,h=s.gcdex(vp,pulled)
  check(nm+': actual polynomial Bezout identity',u*vp+v*pulled==s.Poly(1,q,extension=i))
  certs.append({'word':nm,'u':str(u.as_expr()),'v':str(v.as_expr()),'transformed_contact':str(pulled.as_expr())})
 out.append({'word':nm or 'id','matrix':[str(a) for a in c],'order':order,'common':gd.degree()})
for a in group:
 for b in group:
  check('closure '+group[a]+' '+group[b],can(s.Matrix(2,2,a)*s.Matrix(2,2,b)) in group)
check('A4 order distribution',[sum(x['order']==n for x in out) for n in [1,2,3]]==[1,3,8])
(ROOT/'deck_result.json').write_text(json.dumps(out,indent=2))
(ROOT/'deck_certificates.json').write_text(json.dumps({'checks':checks,'bezout':certs},indent=2))
print(json.dumps({'deck_checks':len(checks),'group_size':len(out),'bezout_certificates':len(certs)}))
