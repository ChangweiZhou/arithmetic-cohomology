#!/usr/bin/env python3
"""Exact rational checks for the quartic determinant / modified Step-8 rerun.

The script deliberately checks only algebraic identities recorded as DERIVED in
the accompanying report.  It does not certify the open metric, dyadic, or
short-vector estimates.
"""

from fractions import Fraction as Q


def character_dimensions_degree_four() -> None:
    """Count characters in H^0(C, omega^4) for the plane quartic."""
    # A degree-four monomial U^a W^b V^c has character c mod 4 because
    # U,W have character 1 and V has character 2.  Remove the quartic
    # equation, which has character zero.
    dims = {j: 0 for j in range(4)}
    for c in range(5):
        dims[c % 4] += 5 - c
    dims[0] -= 1
    assert dims == {0: 5, 1: 4, 2: 3, 3: 2}


def determinant_block() -> None:
    """Check det [[alpha,beta],[beta,gamma]] and the W-plane restriction."""
    alpha, beta, gamma = Q(0), Q(1), Q(-1)
    assert alpha * gamma - beta * beta == -1
    # On W_{chi^2}=<M^*_{1,2},M^*_{2,2}> one has alpha=0, hence det=-beta^2.
    for b in range(-5, 6):
        for g in range(-5, 6):
            assert Q(0) * g - b * b == -(b * b)


def corrected_hodge_twist() -> None:
    """Check the exponents of the corrected double-cover line."""
    # Write every line as a power of the elliptic Hodge line H.
    det_f_O2O = Q(-2)
    K_squared = Q(3)
    det_f_M = det_f_O2O + K_squared  # rank-two tensor by K
    det_D = det_f_M + 4
    det_coh_M_inverse = det_f_M + 2
    det_coh_O = Q(1)
    trace_line = det_coh_M_inverse - det_coh_O
    assert det_f_M == 1
    assert det_D == 5
    assert trace_line == 2
    assert det_D - trace_line == 3


def cusp_orders() -> None:
    """Check D = H^5(-D0-D1-Dinf) from stable cusp frames."""
    d_orders = (-1, -1, 4)
    v_orders = (0, 0, 1)
    assert tuple(d - 5 * v for d, v in zip(d_orders, v_orders)) == (-1, -1, -1)

    # For the bare coefficient beta=1, det(b)=-d^{-2} has order -2 ord(d).
    assert tuple(-2 * d for d in d_orders) == (2, 2, -8)

    # For a locally-free Hartshorne--Serre shell generator, beta has the
    # same cusp orders as d, so the determinant divisor has zero leading order.
    shell_beta_orders = d_orders
    assert tuple(2 * b - 2 * d for b, d in zip(shell_beta_orders, d_orders)) == (0, 0, 0)

    # For the integral (non-shell) W-lattice used in the modified route,
    # beta has orders 0,0,5.  The determinant divisor is at least twice the
    # boundary order at all three cusps; infinity has one extra unit of order.
    integral_beta_orders = (0, 0, 5)
    det_orders = tuple(2 * b - 2 * d for b, d in zip(integral_beta_orders, d_orders))
    assert det_orders == (2, 2, 2)


def shell_route_coefficients() -> None:
    """Check the revised shell converter and its balanced-region obstruction."""
    q = Q(1, 9)
    B = Q(7, 10)
    delta_coefficient = (B - 3 * q / 8) / (5 - 9 * q / 2)
    assert delta_coefficient == Q(79, 540)
    assert delta_coefficient < Q(3, 14)

    # The old B=10/21 and the trial B=7/10 both fail uniformly in the
    # balanced radical-small regime: the universal lower bridge has a
    # positive constant term 2/3 while delta/H -> 0.
    for trial_B in (Q(10, 21), B):
        rho = Q(0)
        bridge_left = Q(2, 3) + Q(4, 27) * rho
        bridge_right = trial_B * Q(14, 9) * rho
        assert bridge_left > bridge_right


def integral_modified_route_region() -> None:
    """Check the all-rho leading margin for the non-shell integral route."""
    alpha = Q(3, 7)  # historical determinant-average coefficient c_3^Q
    B = Q(7, 10)

    def margin(rho: Q) -> Q:
        # 5 h_E/H minus alpha W/H minus B delta/H, under the retained
        # leading Frey ledger h=(1+rho)H/6, W=(1+4rho/9)H,
        # delta=(14rho/9)H.
        return (
            Q(5, 6) * (1 + rho)
            - alpha * (1 + Q(4, 9) * rho)
            - B * Q(14, 9) * rho
        )

    assert margin(Q(0)) == Q(17, 42)
    assert margin(Q(1, 2)) == Q(229, 1260)
    assert margin(Q(0)) > 0 and margin(Q(1, 2)) > 0

    # Since the margin is affine in rho, endpoint positivity covers [0,1/2].
    B_upper = Q(45, 28) - Q(11, 7) * alpha
    assert B_upper == Q(183, 196)
    assert B < B_upper


def main() -> None:
    character_dimensions_degree_four()
    determinant_block()
    corrected_hodge_twist()
    cusp_orders()
    shell_route_coefficients()
    integral_modified_route_region()
    print("all exact quartic determinant / modified Step-8 checks passed")


if __name__ == "__main__":
    main()
