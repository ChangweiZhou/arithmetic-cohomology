from cover_defect import *
a,b,c=S.symbols('a b c',positive=True)
v=evaluate(4,[(0,3,a),(1,3,b),(2,3,c)],[1,1,1,0])
for k in ('base','cover','T','F'):
 print(k,v[k],flush=True)
T=S.factor(v['T']);B=-S.Rational(1244,43)*(a+b+c)
print('BOUND DIFFERENCE',S.factor(B-T),flush=True)
num,den=S.fraction(S.factor(B-T));print('NUM EXPAND',S.Poly(S.expand(num),a,b,c),flush=True);print('DEN',den,flush=True)
__import__('pathlib').Path('/private/tmp/prym-graph-defect-audit/tripod-symbolic.json').write_text(json.dumps(dict(T=str(T),bound_minus_T=str(S.factor(B-T)),numerator=str(S.expand(num)),denominator=str(den)),indent=2))
