#!/usr/bin/env python3
"""Exact actual-curve test; final BMY scores stay pending until the ledger exists.

Requires Python 3.10+ and SymPy. Optional --gp /path/to/gp recomputes maximal
orders. No Lean declarations or external probable-prime assumptions are used.
"""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
from hashlib import sha256
import json
from math import gcd, prod
from pathlib import Path
import shutil
import subprocess
import tempfile
import sympy as S

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'docs/Parshin/sources/signed_arithmetic_stress_20261011'


def ec_add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    xx, yy = q
    if x == xx and y == -yy:
        return None
    m = (3*x*x+48)/(2*y) if p == q else (yy-y)/(xx-x)
    r = m*m-x-xx
    z = m*(x-r)-y
    assert z*z == r*r*r+48*r
    return r, z


def prime_certificates(capture):
    certs = capture['certificates']
    verified, active = set(), set()

    def verify(p):
        if p in verified:
            return
        assert p not in active, 'cyclic prime certificate'
        active.add(p)
        c = certs[str(p)]
        assert int(c['prime']) == p
        if c.get('base_case'):
            assert p == 2
        else:
            assert p > 2
            fac = {int(q): int(e) for q, e in c['n_minus_one_factorization'].items()}
            assert all(1 < q < p and e > 0 for q, e in fac.items())
            for q in fac:
                verify(q)
            assert prod(q**e for q, e in fac.items()) == p-1
            a = int(c['witness'])
            assert pow(a, p-1, p) == 1
            assert all(gcd(pow(a, (p-1)//q, p)-1, p) == 1 for q in fac)
        active.remove(p)
        verified.add(p)

    assert not capture['unresolved']
    for p in certs:
        verify(int(p))
    assert len(verified) == capture['certificate_count'] == 160
    return verified


def verify_factorization(n, fac, primes):
    ff = {int(p): int(e) for p, e in fac.items()}
    assert all(p in primes and e > 0 for p, e in ff.items())
    assert prod(p**e for p, e in ff.items()) == abs(n)
    return ff


def symbolic_producers():
    x, y, u, v, X, Y, Z = S.symbols('x y u v X Y Z')
    N, D = y+6*x-24, y+2*x+24
    R = x**3-36*x*x-48*x-576-96*y
    ec = y*y-x**3-48*x
    correction = 2*x**3-144*x*x+3552*x+2*y*y+384*y-11520
    assert S.expand(3*D**4-N**4-2*R**2-ec*correction) == 0
    f = (x*x+2)*(x*x-8*x-2)
    assert S.discriminant(f, x) == -2**14*3**6
    g = v*v*x*x-u*u*f
    assert S.expand(S.discriminant(g, x)+64*u**4*(432*u**4-v**4)**2) == 0
    model = S.Poly((v*X*Z-Y*Y)**2-u*u*(X*X+2*Z*Z)*(X*X-8*X*Z-2*Z*Z), X, Y, Z)
    assert model.coeff_monomial(Y**4) == 1
    # This tests the actual twist d=v. The odd squarefree twist recorded in
    # the raw search capture is a diagnostic and is not our chosen Q-curve.
    f0 = (X*X+2*Z*Z)*(X*X-8*X*Z-2*Z*Z)
    rational_equation = (X*Z-v*Y*Y)**2-(u/v)**2*f0
    assert S.expand(v*v*rational_equation.subs(Y, Y/v)-model.as_expr()) == 0
    # Non-torsion certificate: a nonzero good 7-adic formal-group point.
    q = (F(4), F(-16))
    q2 = ec_add(q, q)
    q4 = ec_add(q2, q2)
    assert q2 == (F(1), F(7))
    assert q4 == (F(2209, 196), F(-121871, 2744))
    assert -16*4*48**3 == -2**18*3**3
    assert 196 % 49 == 0 and 2744 % 343 == 0
    assert 2209 % 7 and 121871 % 7
    return 'exact map, projective smoothness discriminants, primitive model, non-torsion certificate'


def ln(n):
    return Decimal(n).ln()


def check(gp=None):
    capture = json.loads((DATA/'curve_data.json').read_text())
    fields = json.loads((DATA/'field_data.json').read_text())['rows']
    cert = json.loads((DATA/'prime_certificates.json').read_text())
    assert sha256((DATA/'curve_data.json').read_bytes()).hexdigest() == cert['source_data_sha256']
    primes = prime_certificates(cert)
    producer_summary = symbolic_producers()
    curves = capture['rows_fully_factored']
    assert not capture['unresolved_no_actual_score']
    assert [r['n'] for r in curves] == list(range(1, 13))
    assert [r['n'] for r in fields] == list(range(1, 13))
    denoms = {r['n']: r for r in cert['denominator_factorizations']}
    point = None
    summaries = []
    with localcontext() as ctx:
        ctx.prec = 60
        for row, field in zip(curves, fields):
            n = row['n']
            point = ec_add(point, (F(4), F(-16)))
            x, y = point
            a = (y+6*x-24)/(6*(y+2*x+24))
            assert a == F(row['a'])
            u, v, w, P = map(int, (row['u'], row['v'], row['w'], row['P']))
            assert (abs(a.numerator), a.denominator) == (u, v)
            assert gcd(u, v) == 1 and u > 0 and v > 0
            assert P == 432*u**4-v**4 == -6*w*w < 0
            z = -(x**3-36*x*x-48*x-576-96*y)/(3*(y+2*x+24)**2)
            assert -6*z*z == 432*a**4-1
            assert abs(z)*v*v == w
            pf = verify_factorization(P, row['P_factorization'], primes)
            wf = verify_factorization(w, row['w_factorization'], primes)
            df = verify_factorization(v, denoms[n]['factorization'], primes)
            assert denoms[n]['v'] == str(v)
            d = prod(p for p, e in df.items() if p >= 5 and e % 2)
            assert str(d) == row['d_denominator_twist'] == denoms[n]['d']
            assert pf[2] == 5 and pf[3] == 3 and df[2] == 1 and df[3] >= 1
            assert wf[2] == 2 and wf[3] == 1 and u % 2 and u % 3
            assert w % 12 == 0
            A = w//12
            assert gcd(A, 6) == 1 and all(e == 2 for p, e in pf.items() if p >= 5)
            assert A == prod(p for p in pf if p >= 5)
            b = 3 if 2*A % 9 in (1, 8) else 7
            delta = -2**11*3**b*A**4
            assert field['n'] == n and field['degree'] == 6 and field['c'] == -6
            assert [int(field[k]) for k in ('u', 'v', 'w', 'P', 'A')] == [u, v, w, P, A]
            assert int(field['field_discriminant']) == delta
            assert int(field['radicand']) == P and int(field['sixth_power_removed']) == 1
            verify_factorization(delta, field['discriminant_factors'], primes)
            assert field['predicted_three_exponent'] == b and field['two_A_mod9'] == 2*A % 9
            assert field['actual_J'] is None and field['actual_G3'] is None
            assert field['arithmetic_admission'] == 'pending_wild_stabilization_and_metrics'
            assert not field['wild_stabilization_at_2_3_proven']
            assert not field['full_stable_field_discriminant_computed']
            assert not field['metric_ledger_complete']
            # These are known tame contributions, with full node multiplicity.
            S_tame = sum((Decimal(1)-Decimal(gcd(6, e))/6)*ln(p) for p, e in pf.items() if p >= 5)
            D1 = sum(Decimal(e)*ln(p)/6 for p, e in pf.items() if p >= 5)
            H = ln(u)  # u is a 2,3-unit here, already checked.
            wild = (11*ln(2)+b*ln(3))/6
            whole = ln(abs(delta))/6
            assert abs(whole-S_tame-wild) < Decimal('1e-55')
            assert abs(D1-ln(A)/3) < Decimal('1e-55')
            required = Decimal(9)*whole/4-H
            for key, value in [('normalized_log_absolute_discriminant', whole), ('complete_tame_cusp_different', S_tame), ('H_tame', H), ('D1_tame_full_thickness', D1), ('R_required', required)]:
                assert abs(float(value)-field[key]) < 1e-10
            safe = F(1, 25) <= abs(a) <= F(9, 50)
            summaries.append({'n': n, 'a': str(a), 'actual_twist_parameter_v': str(v), 'actual_Q_curve': f'({v}*X*Z-Y^2)^2={u}^2*(X^2+2*Z^2)*(X^2-8*X*Z-2*Z^2)', 'role': ('small_height_control' if u == 1 else 'compact_real_cohort' if safe else 'near_cusp_control'), 'A': str(A), 'three_adic_discriminant_exponent': b, 'H_tame': str(H), 'D1_tame_full_thickness': str(D1), 'd_whole_chosen_cusp_field': str(whole), 'R_required_for_G3_zero': str(required), 'actual_J': None, 'actual_G3': None, 'final_ledger_status': 'pending_wild_stabilization_and_metrics'})
        saving = Decimal(2)*ln(3)/3
        assert [r['n'] for r in summaries if r['three_adic_discriminant_exponent'] == 3] == [3, 7, 12]
    from signed_field_verifier import verify_signed_fields
    order_summary = verify_signed_fields(fields, primes)
    fresh = []
    backend_version = None
    if gp:
        version = subprocess.run([gp, '-q'], input='print(version());quit;\n', text=True, capture_output=True, check=True, timeout=10)
        backend_version = version.stdout.strip()
        for field in fields:
            support = sorted(set(map(int, field['P_factors'])) | {2, 3})
            source = f"f=x^6-({field['P']});T=[f,{support}];print(polisirreducible(f));print(nfdisc(T));b=nfbasis(T);for(i=1,6,print(b[i]));quit;\n"
            proc = subprocess.run([gp, '-q'], input=source, text=True, capture_output=True, check=True, timeout=60)
            lines = [z.strip() for z in proc.stdout.splitlines() if z.strip()]
            assert len(lines) == 8 and lines[0] == '1' and int(lines[1]) == int(field['field_discriminant'])
            fresh.append({'n': field['n'], 'nfdisc': lines[1], 'integral_basis': lines[2:], 'stderr': proc.stderr})
    source_files = ['scripts/check_signed_arithmetic_stress.py', 'scripts/signed_field_verifier.py', 'docs/Parshin/SIGNED_ARITHMETIC_STRESS_TEST_2026-10-11.txt']
    return {'status': 'PASS', 'scope': '12 actual rational curves and whole chosen cusp fields, not 12 complete BMY ledgers', 'lucas_certificate_nodes_verified': len(primes), 'integral_order_checks': order_summary, 'symbolic_producers': producer_summary, 'normalized_three_adic_cost_saving': str(saving), 'fresh_PARI_backend_version': backend_version, 'fresh_PARI_maximal_order_replays': fresh, 'rows': summaries, 'complete_BMY_admission_count': None, 'missing_producers': ['wild semistability at 2,3 for the same curves and field', 'whole discriminant of any further stable field', 'actual delta_F and Petri metric with normalization and certified errors'], 'artifact_sha256': {p.name: sha256(p.read_bytes()).hexdigest() for p in sorted(DATA.glob('*')) if p.is_file()}, 'source_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in source_files}}


def check_guards():
    """Reject six substantive corruptions without changing repository data."""
    global DATA
    original = DATA
    mutations = {
        'substitute_height_for_actual_J': lambda x: x['rows'][5].update(actual_J=x['rows'][5]['planning_proxy_log_u']),
        'price_cubic_instead_of_sextic': lambda x: x['rows'][5].update(degree=3),
        'discard_node_thickness': lambda x: x['rows'][5].update(D1_tame_full_thickness=0),
        'omit_three_adic_discriminant_factor': lambda x: x['rows'][5].update(field_discriminant=str(int(x['rows'][5]['field_discriminant'])//3)),
        'claim_unproved_wild_semistability': lambda x: x['rows'][5].update(wild_stabilization_at_2_3_proven=True),
        'corrupt_integral_basis': lambda x: x['rows'][5]['basis'].__setitem__(0, '1/2'),
    }
    results = {}
    try:
        for name, mutate in mutations.items():
            with tempfile.TemporaryDirectory(prefix='signed-stress-guard-') as raw:
                destination = Path(raw)
                for p in original.glob('*.json'):
                    shutil.copy2(p, destination/p.name)
                field_file = destination/'field_data.json'
                fields = json.loads(field_file.read_text())
                mutate(fields)
                field_file.write_text(json.dumps(fields))
                DATA = destination
                try:
                    check()
                except AssertionError:
                    results[name] = 'REJECTED'
                else:
                    raise RuntimeError('Corrupt row escaped validation: '+name)
    finally:
        DATA = original
    return {'scope': 'six adversarial rejection checks, not extra arithmetic curves', 'mutations': results}


def main():
    if not __debug__:
        raise SystemExit('Run without -O: exact validation assertions must be enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gp', help='Optional PARI/GP executable: recompute nfdisc and nfbasis')
    parser.add_argument('--output', type=Path, help='Save JSON receipt')
    parser.add_argument('--check-guards', action='store_true', help='Also reject six deliberate data corruptions')
    args = parser.parse_args()
    result = check(args.gp)
    if args.check_guards:
        result['guard_rejections'] = check_guards()
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'actual_curves': len(result['rows']), 'whole_chosen_fields': result['integral_order_checks']['signed_field_rows'], 'prime_certificates': result['lucas_certificate_nodes_verified'], 'fresh_PARI_replays': len(result['fresh_PARI_maximal_order_replays']), 'complete_BMY_admission_count': None, 'final_ledger': 'pending'}, indent=2))


if __name__ == '__main__':
    main()
