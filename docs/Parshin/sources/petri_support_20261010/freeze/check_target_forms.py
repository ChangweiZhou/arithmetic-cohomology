#!/usr/bin/env python3
"""Freeze check: the three forms of the genus-3 target (T) in the repo's ledgers.

Sources (origin/codex/parshin-ramification, head a9a1ae8):
  LedgerRelations.lean:12-15,24-49,57-73     (N), (DP), (M), (Arch), parshin_iff_index, direct_section_*
  DoubleConicCompensation/Ledger.lean:7-14   target_defect, target_iff
  PetriBoundaryGeneralization/Arithmetic.lean:6-25  petri_self_intersection, direct_degree_iff
All checks are linear algebra over Q(symbols); sympy 1.14.
"""
import sympy as sp

h, W, D, D0, D1, dl, c, Ind, A, S, C, H, L, logPsi, Psi, cT, I = sp.symbols(
    'h W D D0 D1 delta c Ind A S C H L logPsi Psi cT I', real=True)

ok = True
def check(name, cond):
    global ok
    print(f"[{'PASS' if cond else 'FAIL'}] {name}")
    ok = ok and bool(cond)

# (N) 12h = W + D + delta - c ; (DP) W = 3h + Ind + A ; (M) 18h = 2Ind + 2D - S
N  = sp.Eq(12*h, W + D + dl - c)
DP = sp.Eq(W, 3*h + Ind + A)
M  = sp.Eq(18*h, 2*Ind + 2*D - S)

# 1. arch_of_N_DP_M: solve N, DP, M for (h, W, S)
sol = sp.solve([N, DP, M], [h, W, S], dict=True)[0]
check("Arch forced by (N),(DP),(M): S = 2c - 2A - 2delta  (LedgerRelations.lean:38)",
      sp.simplify(sol[S] - (2*c - 2*A - 2*dl)) == 0)
check("Docstring LedgerRelations.lean:15 'S = 24 c - 2A - 2delta' is NOT what (N),(DP),(M) force",
      sp.simplify(sol[S] - (24*c - 2*A - 2*dl)) != 0)

# 2. W_of_N_DP: W = (D+delta)/3 + 4/3 (Ind + A) - c/3
solNDP = sp.solve([N, DP], [h, W], dict=True)[0]
WNDP = solNDP[W]
check("W_of_N_DP: W = (D+delta)/3 + 4/3(Ind+A) - c/3  (LedgerRelations.lean:43)",
      sp.simplify(WNDP - ((D + dl)/3 + sp.Rational(4, 3)*(Ind + A) - c/3)) == 0)

# 3. parshin_iff_index: W - 3(D+delta) - C = (4/3) * [Ind - (2(D+delta) - A + c/4 + 3C/4)]
lhs_W = WNDP - 3*(D + dl) - C
rhs_I = Ind - (2*(D + dl) - A + c/4 + sp.Rational(3, 4)*C)
check("parshin_iff_index: W-3(D+d)-C = 4/3 * (Ind - [2(D+d) - A + c/4 + 3C/4])  (LedgerRelations.lean:48)",
      sp.simplify(lhs_W - sp.Rational(4, 3)*rhs_I) == 0)

# 4. direct_section_defect: 3W = 4H + D0 + 9D1 - logPsi  =>  W - 3(D0+D1+delta) = 4/3 H - 8/3 D0 - 3delta - logPsi/3
Wds = (4*H + D0 + 9*D1 - logPsi)/3
check("direct_section_defect (LedgerRelations.lean:57-58)",
      sp.simplify(Wds - 3*((D0 + D1) + dl) - (sp.Rational(4, 3)*H - sp.Rational(8, 3)*D0 - 3*dl - logPsi/3)) == 0)
# H-form from direct section: (T) <=> H <= 2 D0 + 9/4 delta + logPsi/4 + 3C/4
expr = Wds - 3*((D0 + D1) + dl) - C
check("H-form via direct section: W-3(D+d)-C = 4/3*(H - [2D0 + 9/4 d + logPsi/4 + 3C/4])",
      sp.simplify(expr - sp.Rational(4, 3)*(H - (2*D0 + sp.Rational(9, 4)*dl + logPsi/4 + sp.Rational(3, 4)*C))) == 0)

# 5. target_defect / target_iff: W = 4/3H + D0/3 + 3D1 + delta/3 - 4/3 L + cT
WT = sp.Rational(4, 3)*H + D0/3 + 3*D1 + dl/3 - sp.Rational(4, 3)*L + cT
check("target_defect: W - 3(D0+D1+d) = 4/3 (H - 2D0 - 2d - L) + cT  (DoubleConicCompensation/Ledger.lean:7-9)",
      sp.simplify(WT - 3*(D0 + D1 + dl) - (sp.Rational(4, 3)*(H - 2*D0 - 2*dl - L) + cT)) == 0)
check("target_iff: W-3(D0+D1+d)-C = 4/3*(H - 2D0 - 2d - L - 3/4(C - cT))  (Ledger.lean:10-12)",
      sp.simplify(WT - 3*(D0 + D1 + dl) - C - sp.Rational(4, 3)*(H - 2*D0 - 2*dl - L - sp.Rational(3, 4)*(C - cT))) == 0)

# 6. Consistency between the two W formulas: logPsi = 4L - delta - 3cT
sol_lp = sp.solve(sp.Eq(Wds, WT), logPsi)[0]
check("Equating 3W formulas forces logPsi = 4L - delta - 3cT  (derived; not stated in repo)",
      sp.simplify(sol_lp - (4*L - dl - 3*cT)) == 0)
print("   logPsi =", sol_lp)

# 7. Index form -> H-form via Ind = H + 2D1 (de Jong Prop 9.6 / 'contact/index comparison'), A = -L
#    (petri_self_intersection: P = W - 3h, P = H + 2D1 - logj  => Ind + A = H + 2D1 - L)
subsI = {Ind: H + 2*D1, A: -L, D: D0 + D1}
WI = WNDP.subs(subsI)
check("With Ind=H+2D1, A=-L, (N)+(DP) give W = 4/3H + D0/3 + 3D1 + d/3 - 4/3L - c/3 (petri_self_intersection, PetriBoundaryGeneralization/Arithmetic.lean:6-9)",
      sp.simplify(WI - (sp.Rational(4, 3)*H + D0/3 + 3*D1 + dl/3 - sp.Rational(4, 3)*L - c/3)) == 0)
print("   so target_iff's cT = -c/3, where c = Noether constant 12 log(2 pi)")
idx_form = (2*(D + dl) - A + c/4 + sp.Rational(3, 4)*C).subs(subsI) - 2*D1
check("Index form with Ind=H+2D1, A=-L becomes H <= 2D0 + 2d + L + c/4 + 3C/4",
      sp.simplify(idx_form - (2*D0 + 2*dl + L + c/4 + sp.Rational(3, 4)*C)) == 0)
Hform_T = (2*D0 + 2*dl + L + sp.Rational(3, 4)*(C - cT)).subs(cT, -c/3)
check("target_iff RHS with cT=-c/3 equals index-form RHS (same H-form)",
      sp.simplify(Hform_T - (2*D0 + 2*dl + L + c/4 + sp.Rational(3, 4)*C)) == 0)

# 8. finite_excess_consistency & direct_degree_iff
check("finite_excess_consistency: I - 2D = H - 2D0 when I = H + 2D1, D = D0 + D1",
      sp.simplify((I - 2*D).subs({I: H + 2*D1, D: D0 + D1}) - (H - 2*D0)) == 0)
check("direct_degree_iff: 4I + D = 4H + D0 + 9D1 under I = H+2D1, D = D0+D1",
      sp.simplify((4*I + D).subs({I: H + 2*D1, D: D0 + D1}) - (4*H + D0 + 9*D1)) == 0)

# 9. Thickness-erratum form (sources/thickness-erratum/...md:43,50): W-3(D+d) = 4I/3 - 8D/3 - 4Psi,
#    Psi = delta + S/6 - 3 log 2pi, using 18h = 2I + 2D - S and 12h = W + D + d - 12 log 2pi
lg = sp.symbols('log2pi', positive=True)
hh = (2*Ind + 2*D - S)/18
Werr = 12*hh - D - dl + 12*lg
Psi_e = dl + S/6 - 3*lg
check("Erratum (T) identity: W-3(D+d) = 4/3 Ind - 8/3 D - 4 Psi, Psi = d + S/6 - 3 log2pi",
      sp.simplify(Werr - 3*(D + dl) - (sp.Rational(4, 3)*Ind - sp.Rational(8, 3)*D - 4*Psi_e)) == 0)

# 10. Slope test on a curve B (fifth record 2.0): leading order h ~ (lambda.B) t, D + prox ~ (delta.B) t
lam, dB = sp.symbols('lamB deltaB', positive=True)
# (T) <=> 3h <= Delta + delta_F + C  (Noether + W): leading coefficient 3 lam <= dB
check("h-form: W <= 3(Delta+d)+C  <=>  3h <= Delta + d + (C - c)/4 (Noether only)",
      sp.simplify((12*h - D - dl + c) - 3*(D + dl) - C - 4*(3*h - (D + dl) - (C - c)/4)) == 0)
# Double-conic test numbers (fourth record 2.3): H.B=1, D0.B=8, D1.B=0, lambda.B=1
HB, D0B, D1B, lB = 1, 8, 0, 1
check("Double-conic B: 9 lambda.B = H.B + D0.B + 3 D1.B  (1 + 8 = 9)", 9*lB == HB + D0B + 3*D1B)
check("Double-conic B: 3 lambda.B / delta.B = 3/8", sp.Rational(3*lB, D0B + D1B) == sp.Rational(3, 8))

print("ALL PASS" if ok else "SOME CHECK FAILED")
