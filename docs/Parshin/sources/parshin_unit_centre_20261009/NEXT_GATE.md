# Next acceptance gate: stable Hodge adapter for the unit-centre packet

**Repository snapshot:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, inspected through `41507b0c388457` on 2026-10-09. **No changes made to GitHub and no new Lean kernel audit.**

## Frozen geometry (proved on paper and exactly symbolically checked)

Let `rho^2-rho+1=0`, `R=Z[rho,A]`, `Q=XZ-Y^2`, `G=X^4+Y^4+Z^4` and `C_A:(A+1)Q^2+A G=0`.

* `P=[rho:0:1]` is an off-curve projection centre for every fibre: `F_A(P)=rho^2`, a unit.
* `pi=[Y:X-rho Z]` is a finite flat degree-four morphism onto `P^1_R`. Its three fixed fibres at `0,1,rho` form a finite flat Cartier divisor of degree 12 over all of `R`.
* The chosen coefficient-extraction matrices for `O_C(1)` and `O_C(2)` have selected maximal minors `1` and `-1`; hence both are split injections everywhere on the **plane family**.
* Each fixed complex fibre polynomial has discriminant of exact degree 6 in `A`; one root escapes linearly at infinity. These are *auxiliary* discriminants, not stable boundary.

## One new theorem to prove—not another packet

**Construct a single isometry/degree comparison** between the determinant of this 12-point coefficient-evaluation packet and the determinant of the **stable dualizing/Hodge** evaluation object at `A=5^(2m)` after its required local semistable model, retaining the nonarchimedean codifferent and complex operator norms.

Requirements:

1. Construct the actual relative plane quartic and prove the two finite-flat quartic charts and the Cartier pullback divisor. Use the existing `PetriTraceDuality` actual quotient algebra and residue functional, not a new monogenic API.
2. Identify `H0(O_C(1))` and `H0(O_C(2))` through relative projective cohomology and adjunction, then prove the same **global** 12x3 and 12x6 maps on the coefficient modules with unit minors.
3. At the prime 5, construct or import the genuine stable weighted model `Q=sW, W^2=G` with `s^2=-A/(A+1)`; prove the **stable** canonical/bicanonical lattice transition, including the Petri cokernel order `v_5(s)`. Primitive **plane** minors must not be mistaken for zero stable Horikawa index.
4. At each finite projection fibre, compare the coefficient-residue duality pairing to the actual trace/codifferent pairing. Do not declare parasitic ramification free just because the residue Gram determinant is a unit.
5. At infinity, prove the geometric Hermitian norm comparison under the *same global bases*. The fibre roots satisfy `z_esc(A)= -2(rho-2)A/rho^2+O(1)` and each fibre discriminant is `c_b A^6+O(A^5)` with nonzero `c_b`; these are regression tests for the metric adapter.
6. Compute the resulting one-sided **signed** global witness cost. The reduced-node acceptance target is `12 E <= D_thick+3 R_contracted+4 delta_infty+field/fixed terms`. Do not replace `R_contracted` by `D_thick` or hide `3(D-R)`.

### Stop condition

If the complete signed metric/witness comparison retains an uncontrolled positive multiple of a stable node thickness or an uncompensated `log A` term, report its **exact coefficient and geometric source**. A locally primitive Fitting ideal alone is not success on Parshin's reduced-node conjecture.

### Reproduction

Run `python verify_unit_centre.py`. This is an **exact algebraic** SymPy check, not a Lean or Arakelov theorem. The companion research report gives complete proofs of the unit centre, finite-flat projection, primitive minors, and asymptotic discriminant growth.
