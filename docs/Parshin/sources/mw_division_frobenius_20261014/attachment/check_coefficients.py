#!/usr/bin/env python3
"""Exact coefficient controls, not a proof of geometric or approximation inputs."""
from fractions import Fraction as F
from pathlib import Path
import json
checks={
 'stable_boundary_coefficient': F(1,2)*4-F(7,3)==-F(1,3),
 'finite_Kummer_coefficient': F(1)+1+F(4,6)==F(8,3),
 'section_height_scaling': 4*F(2,3)==F(8,3),
 'separating_delta_source': F(4*1*2,3)*F(1,6)==F(4,9),
 'separating_delta_target': F(1,4)*F(4,9)==F(1,9),
 'cusp_metric_gain': -4*(F(1,9)-F(4,9))==F(4,3),
 'cusp_total_proximity': F(4,3)-F(1,2)==F(5,6),
 'cusp_required_ratio': F(1,3)/F(5,6)==F(2,5),
 'odd_modulus_factorization': 3**3*5*7*11*17==176715,
 'signed_row':432*451080529**4-9184114578**4==-864*(229*1091*11471254229291)**2,
}
assert all(checks.values()),checks
result={'scope':'Coefficient controls only. Roth-Ridout and geometric realization are paper inputs.', 'checks':checks}
Path(__file__).with_name('coefficient_results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
