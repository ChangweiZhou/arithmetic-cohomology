#!/usr/bin/env python3
"""All twelve complex places of the actual coefficient field.

Produces numerical period diagnostics. Symmetry, intersection rank, radical
periods and positive imaginary part are admission checks. These computations
do not certify theta-integral quadrature or Faltings delta error bounds.
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import mpmath as mp
from bielliptic_periods import periods
from genus3_gluing_formula import gluing_coefficients, reconstruction_scalar
from run_genus3_split_first import ROOT, U, V, opposite_root


def serialize_matrix(matrix):
    return [[[float(z.real),float(z.imag)] for z in row] for row in matrix]


def run(output, order=384):
    mp.mp.dps=70
    k=mp.mpf(V)/U
    zrts=mp.polyroots([1,k*k,144,16*k*k],maxsteps=2000)
    rows=[]
    source=periods(1,[0,-2*float(k),0],[4,16,float(k*k),8,-1],order)
    source_row={'tau':serialize_matrix(source['tau']),
                'symmetry_error':source['symmetry_error'],
                'radical_period_residual':source['radical_period_residual'],
                'imaginary_eigenvalues':source['imaginary_eigenvalues'].tolist()}
    for iz,z in enumerate(zrts):
        roots=mp.polyroots([z+16,8*(z-4),-48,16*(z+4),64-4*z],maxsteps=2000)
        for iq,q in enumerate(roots):
            opp=opposite_root(q,z)
            ar,dr=8*(z-4)/(z+16),(64-4*z)/(z+16)
            S=lambda x:x*x+(ar+q+opp)*x+dr/(q*opp)
            delta=1j*3456*z*(z*z+144)/((z+16)**3*(q-opp)*S(q)*S(opp))
            qp,qm=(-ar-q-opp+delta)/2,(-ar-q-opp-delta)/2
            r1,r2=-8/(z-4),-(z+4)/4
            D=(qp-r2)/(qp-opp);mob=lambda x:D*(x-opp)/(x-r2)
            beta,h1,h2=mob(qm),mob(r1),mob(q)
            a,b=-h1-h2,h1*h2
            sigma=27j*reconstruction_scalar(-1,beta,a,b)
            coeff={m:complex(c) for m,c in gluing_coefficients(-1,beta,a,b).items()}
            # The involution twist is removed by a complex coordinate change.
            A=coeff[4,0,0];H2=[coeff[2,j,2-j] for j in range(3)]
            H4=[coeff[0,j,4-j] for j in range(5)]
            out=periods(A,H2,H4,order)
            admitted=bool(out['symmetry_error']<2e-6 and out['radical_period_residual']<2e-6
                      and min(out['imaginary_eigenvalues'])>0)
            row={'z_label':iz,'q_label':iq,'z':[float(mp.re(z)),float(mp.im(z))],
                 'q':[float(mp.re(q)),float(mp.im(q))],'i_label':'+i',
                 'sigma_log_absolute':float(mp.log(abs(sigma))),
                 'tau':serialize_matrix(out['tau']),
                 'symmetry_error':out['symmetry_error'],
                 'radical_period_residual':out['radical_period_residual'],
                 'imaginary_eigenvalues':out['imaginary_eigenvalues'].tolist(),
                 'numerical_period_admitted':admitted}
            rows.append(row)
            print(f'complex place z{iz} q{iq}: symmetry={out["symmetry_error"]:.2g}, '
                  f'radical={out["radical_period_residual"]:.2g}, admitted={admitted}',flush=True)
            output.parent.mkdir(parents=True,exist_ok=True)
            output.write_text(json.dumps({'source':source_row,'places':rows},indent=2)+'\n')
    normdata=json.loads((ROOT/'docs/Parshin/sources/split_first_20261012/global_field.json').read_text())
    expected=mp.log(mp.mpf(normdata['sigma_rational_norm'].split('/')[0])/
                    mp.mpf(normdata['sigma_rational_norm'].split('/')[1]))/24
    actual=sum(row['sigma_log_absolute'] for row in rows)/12
    result={'source':source_row,'places':rows,'complex_pairs_count':len(rows),
            'quadrature_order':order,'sigma_mean_log_absolute':actual,
            'sigma_mean_log_from_exact_norm':float(expected),
            'norm_crosscheck_error':abs(actual-float(expected)),
            'periods_certified_intervals':False,'faltings_delta_evaluated':False,
            'height_difference_interval':['-log(64)/2','log(64)/2'],
            'height_score_allowance':float(6*mp.log(64)),
            'sha256':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in
                      [Path(__file__),Path(__file__).with_name('bielliptic_periods.py')]}}
    output.write_text(json.dumps(result,indent=2)+'\n')
    print('All twelve complex pairs covered; exact norm crosscheck',result['norm_crosscheck_error'],flush=True)


if __name__ == '__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--order',type=int,default=384)
    parser.add_argument('--output',type=Path,default=ROOT/'docs/Parshin/sources/split_first_milestone_20261012/archimedean.json')
    args=parser.parse_args()
    run(args.output,args.order)
