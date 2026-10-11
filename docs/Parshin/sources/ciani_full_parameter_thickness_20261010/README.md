# Full-parameter Ciani thickness iteration

Read `CIANI_FULL_PARAMETER_THICKNESS.md` for the complete new paper-level argument.
Run `python verify_quotient_switch.py` to reproduce the exact checks.

Main scoped result, under the specified inherited geometric and metric inputs:

    W(C_{s,a}) + D_1(C_{s,a}) <= 2 D_0(C_{s,a}) + 192

for every smooth rational pair in

    (XZ-Y^2)^2 = s^2 (X^4+aX^2Z^2+Z^4).

This removes the old real-parameter band assumptions at coefficient two. The
stronger coefficient-one bounds remain on their previously proved subdomains.
The new mechanism is an actual quotient-diagram switch and a reduced-denominator
bound; no compactness of the moving elliptic moduli is assumed.

No Lean build or repository write was performed for this package. The exact checks
are not a certification of the inherited geometric/analytic theory.
