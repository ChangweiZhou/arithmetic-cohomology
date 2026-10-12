#!/usr/bin/env python3
"""Exact cusp/tail/overlap calculation for the globally chosen unmixed line.

The symbolic HSS family uses e=1/m(q), h=m(r1)/m(q). Units in the involution
twist are removed over an unramified extension. Stable-model interpretation
of the explicit blow-up charts is geometric input, not a Lean construction.
"""
import hashlib
import json
import math
from pathlib import Path
import sympy as s
from exact_tower_field import Tower
from genus3_gluing_formula import quartic, reconstruction_scalar
from run_genus3_split_first import ROOT, U, V, CUSP_PRIMES, opposite_root, branch_quartic


def run(output):
    checks = []
    def check(label, assertion):
        if not assertion:
            raise AssertionError(label)
        checks.append(label)
    X, Y, Z, e, h, beta, t = s.symbols('X Y Z e h beta t')
    family = s.Poly(s.expand(e**4*quartic(-1, beta, -(h+1)/e, h/e**2, X/e, Y, Z)), e)
    limit = family.nth(0)
    affine = s.Poly(limit.subs(Z, 1), Y)
    sextic = s.factor(affine.nth(1)**2-4*affine.nth(2)*affine.nth(0))
    expected = 4*beta*h*(beta-1)*(beta+1)**2*(-X**2+h)*(beta*h+X**2)*(beta*h+2*X**2-h)
    check('genus-two normalization exact sextic', s.expand(sextic-expected) == 0)
    normalization_disc = s.factor(s.discriminant(sextic, X))
    check('normalization discriminant nonzero formula', normalization_disc ==
          2**27*beta**11*h**25*(beta-1)**11*(beta+1)**32)
    cusp = s.Poly(limit.subs(Y, 1), X, Z)
    check('ordinary cusp quadratic coefficient', s.factor(cusp.coeff_monomial(X**2)-h*(beta+1)**2) == 0)
    check('ordinary cusp cubic coefficient', s.factor(cusp.coeff_monomial(Z**3)-2*beta*(1-beta**2)*h**2) == 0)
    tail_expansion = s.Poly(s.expand(family.as_expr().subs({e:t*t, X:t**3*X, Y:1, Z:t*t*Z})), t)
    check('tail blowup has no terms below t6', all(tail_expansion.nth(j) == 0 for j in range(6)))
    tail = s.factor(tail_expansion.nth(6))
    tail_poly = tail.subs(X, 0)
    tail_disc = s.factor(s.discriminant(tail_poly, Z))
    check('elliptic tail exact discriminant', tail_disc == 4*beta**4*h**3*(beta-1)**4*(beta+1)**4*(h-1)**4)
    p = s.Poly(tail_poly, Z)
    a, b, c = [p.nth(j) for j in (3, 2, 1)]
    tail_j = s.factor(256*(b*b-3*a*c)**3/(a*a*tail_disc))
    check('tail j formula', s.cancel(tail_j-16*(h*h+14*h+1)**3/(h*(h-1)**4)) == 0)
    # On the annular overlap xi=X/Z, tau=Z_tail/X_tail, hence xi*tau=t.
    tau, xt, zt = s.symbols('tau xt zt')
    check('exact node overlap xi tau=t', s.cancel((t**3*xt/(t*t*zt))*(zt/xt)-t) == 0)
    mu = s.cancel(e**4*reconstruction_scalar(-1, beta, -(h+1)/e, h/e**2))
    check('central obstruction order minus four', s.factor(mu.subs(e, 0)) == beta*h*h*(beta-1)*(beta+1)**3)
    rows = []
    for prime in CUSP_PRIMES:
        k = V*pow(U, -1, prime) % prime
        zc = -k*k*pow(3, -1, prime) % prime
        # The residue of sqrt(3) is zc/4. The two rational slopes and the
        # unique clustered quartic-root slope fix h for this global kernel.
        f = s.GF(prime)
        sq3 = f(zc)/4
        dr1, dr2, dq = (2+sq3)/4, f(-1)/4, -(1+sq3)/16
        h0 = (dq-dr2)/(dr1-dr2)
        check(f'actual unmixed tail h relation at {prime}', h0*h0-h0+f(1)/16 == 0)
        if prime % 4 == 1:
            irts = s.sqrt_mod(-1, prime, all_roots=True)
            casts = [(f, f(i)) for i in irts]
        else:
            ext = Tower('i', [1, 0, 1], f)
            casts = [(ext, ext.generator), (ext, -ext.generator)]
        local_labels = []
        for cast, i in casts:
            zc0, q = cast(zc), cast(-(zc+4))*cast(4)**-1
            opp = opposite_root(q, zc0)
            ar = 8*(zc0-4)/(zc0+16)
            d = (64-4*zc0)/(zc0+16)
            S = lambda x: x*x+(ar+q+opp)*x+d/(q*opp)
            delta = i*3456*zc0*(zc0*zc0+144)/((zc0+16)**3*(q-opp)*S(q)*S(opp))
            qp, qm = (-ar-q-opp+delta)/2, (-ar-q-opp-delta)/2
            check(f'global outside labels at {prime} i={i}', all(branch_quartic(r, zc0) == 0 for r in [q,opp,qp,qm]))
            D = (qp-q)/(qp-opp)
            B = D*(qm-opp)/(qm-q)
            check(f'actual outside Legendre relation at {prime} i={i}', B*B-B+1 == 0)
            check(f'both normalization and tail discriminants units at {prime} i={i}',
                  all(cast(x) for x in [B,B-1,B+1,h0,h0-1]))
            serialize = lambda x: x.serialize() if hasattr(x, 'serialize') else str(int(x))
            local_labels.append({'beta':serialize(B),'h':str(int(h0)),'i':serialize(i)})
        rows.append({'p':prime,'z_residue':zc,'unmixed_weight':'1/4',
                     'epsilon_valuation_over_cubic':2,'cubic_ramification_index':3,
                     'node_equation':'xi*tau=s, s^2=e=1/m(q), e/epsilon a unit',
                     'node_length_over_cubic':1,'normalized_local_D1':'1/3',
                     'normalized_unmixed_contribution':'log(p)/12',
                     'D0':0,'central_squareclass_valuation_parity':'even (-8)',
                     'local_labels':local_labels})
    total = sum(math.log(p)/3 for p in CUSP_PRIMES)
    result = {'checks_passed':len(checks),'checks':checks,
              'normalized_family':str(family.as_expr()),'cusped_limit':str(limit),
              'normalization_sextic':str(sextic),'normalization_discriminant':str(normalization_disc),
              'elliptic_tail':str(tail),'elliptic_tail_discriminant':str(tail_disc),
              'elliptic_tail_j':str(tail_j),'unmixed_places':rows,
              'moving_source_D1':total,'moving_target_D1':total/4,
              'moving_boundary_saving':3*total/4,'moving_boundary_score_gain':3*total,
              'stable_geometry_scope':'Explicit cusp resolution and overlap identify one separating node joining a smooth genus-two normalization to a smooth elliptic tail. Algebraic certificates checked; proper stable modification and canonical lattice not internalized in Lean.',
              'full_boundary_inventory_complete':False,
              'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({key:result[key] for key in ['checks_passed','moving_source_D1','moving_target_D1','moving_boundary_saving','moving_boundary_score_gain']},indent=2))


if __name__ == '__main__':
    run(ROOT/'docs/Parshin/sources/split_first_milestone_20261012/unmixed.json')
