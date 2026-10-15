"""Factor the actual row's degree-eighteen contact polynomial using the
repository's already certified prime list. Primality is a retained source input.
"""
from pathlib import Path
from math import log,prod
import json
root=Path(__file__).resolve().parent
u=451080529;v=9184114578
Bs=[13783175*v**4-79509600*v*v*u*u-4368681216*u**4,
1649*v**6+73024*v**4*u*u-5136048*v*v*u**4+60466176*u**6,
5035825*v**8-314015840*v**6*u*u+7264941568*v**4*u**4-73569669120*v*v*u**6+279595597824*u**8]
pr=[2,3,11,17,29,71,89,229,449,1091,57073,181039,1333901,15554501,49904681,90040339,228503057,1100307193,11471254229291,135564380381231656683402169,12027485956815760321908996631823473,66804619968154389319555396691129249,574237287997404796571226293417066211802912698843916877]
rows=[];checks=[];total={}
for j,val in enumerate(Bs):
 n=abs(val);fac={}
 for p in pr:
  e=0
  while n%p==0:n//=p;e+=1
  if e:fac[p]=e;total[p]=total.get(p,0)+e
 assert n==1;checks.append(f'B{j+2} has no remaining cofactor')
 assert prod(p**e for p,e in fac.items())==abs(val);checks.append(f'B{j+2} exact factorization')
 rows.append({'degree':j+2,'value':str(val),'factors':fac})
assert total[17]==4;checks.append('17 contact polynomial order four')
assert total[2]==19 and total[3]==12;checks.append('fixed 2/3 polynomial orders retained')
val=sum(e*log(p) for p,e in total.items() if p>=5)/24
out={'checks':len(checks),'labels':checks,'rows':rows,'total':total,'tame_contact_diagnostic':val,'previous_twenty_plus_four_diagnostic':17.26843612792635+log(17)/6,'scope':'Exact products and valuations; the identification with geometric contact uses the proved divisor-completeness argument and the existing local charts. No new primality proof or 2/3 model is claimed.'}
(root/'current_row_contact_polynomial.json').write_text(json.dumps(out,indent=2))
print(json.dumps({'checks':len(checks),'tame_contact':val},indent=2))
