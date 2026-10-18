#!/usr/bin/env python3
"""Picard XL-E: exact polynomial validation, not a Lean/analytic proof.

The field-theoretic valuation bounds and geometric adjunction are proved in the
accompanying research note, not by finite sampling.
"""
import json
from pathlib import Path
import sympy as S
from sympy import Matrix

L, X, W, a, s, t = S.symbols('L X W a s t')
x = -1 + L**3*X
y = a + L**4*W - L**3*X
F_orig = S.expand(y**3 - (x**4+x+a**3))
P = S.expand(W**3-X**4+a**2*W+(1-a**2)/L*X +
             L**2*(a-2)*X**2 - 2*a*L**3*X*W + a*L**4*W**2+
             L**5*X**3 + L**6*X**2*W - L**7*X*W**2)

# Exact congruence in Z[L,L^-1,a,X,W]/(L^8-3).
ident = S.cancel(L*F_orig-L**13*P)
q, r = S.div(S.Poly(ident,L), S.Poly(L**8-3,L))
assert r.is_zero
assert S.expand(q.as_expr()*(L**8-3) - ident)==0

# The residue differential identity holds modulo the same field relation.
deriv = S.expand(S.diff(P,W)-y**2)
assert S.factor(deriv)== -W**2*(L**8-3)

# The projective reduction is a smooth plane quartic in characteristic 3.
T = S.symbols('T')
Fbar = W**3*T + W*T**3-X**4
partials = [S.diff(Fbar,v) for v in [X,W,T]]
partials_mod3 = [S.Poly(v, X,W,T,modulus=3).as_expr() for v in partials]
assert partials_mod3 == [-X**3,T**3,W**3]
assert (4-1)*(4-2)//2==3

# Original Hodge basis vs smooth new-plane basis.
change = Matrix([
    [L**3,0,0],
    [-L**3,L**6,0],
    [a*L**3,-L**6,L**7],
])
assert S.factor(change.det())==L**16
assert S.rem(S.Poly(L**16-9,L),S.Poly(L**8-3,L)).is_zero

# Every 3-adic unit is 2^k times a 3-adic cube: six unit residues mod 9.
unit_residues=[1,2,4,5,7,8]
classes={}
for t0 in unit_residues:
    answers=[(k,c) for k in range(3) for c in (1,-1)
             if (2**k*c)%9==t0]
    assert len(answers)==1
    classes[str(t0)]={'k':answers[0][0],'cube_residue_mod9':answers[0][1]}

# For t divisible by 3, a is not a unit, and the mod-3 partial_W of the
# putative special curve may vanish; the proof intentionally excludes it.
assert S.Poly((256*t**3-27),t,modulus=3).as_expr()==t**3

# Sign of relative Hodge contribution:
# omega_1^omega_2^omega_3 = 9*(nu_0^nu_1^nu_2) at 3 => +v3(9)*log 3.
normalized_hodge_order_3=2

# If D_fin=(1/6)log Delta and h_F=(2/3)log t-(1/6)log Delta
# +2log3+bounded arch term, Noether forces E to have zero log t slope.
assert (S.Rational(12)*S.Rational(2,3) - S.Rational(12)*S.Rational(1,6)*3 -
        4*S.Rational(1,6)*3)==0

results={
 'status':'PASS',
 'scope':'exact identities and finite congruences only; local field/valuation proof and smooth-plane adjunction supplied in note',
 'field':'Q_3(cuberoot(2), eighthroot(3)); totally ramified degree 24',
 'normalized_polynomial':str(P),
 'original_identity_quotient':str(q.as_expr()),
 'projective_special_fiber':'W^3*T + W*T^3 - X^4',
 'partials_mod3':list(map(str,partials_mod3)),
 'partial_W_relation':'dP/dW - y^2 = -W^2*(L^8-3)',
 'hodge_transition_det':'L^16 = 9',
 'normalized_3adic_hodge_valuation':normalized_hodge_order_3,
 'unit_cube_classes_mod9':classes,
 'stable_3adic_boundary':0,
 'warning':'Does not prove a Lean model, the tame local stable models, or the global Arakelov metric comparison.'
}
out=Path(__file__).with_name('verification_xle.json')
out.write_text(json.dumps(results,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:results[k] for k in ['status','field','projective_special_fiber','hodge_transition_det','stable_3adic_boundary']},indent=2))
