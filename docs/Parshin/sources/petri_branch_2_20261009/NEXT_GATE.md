# Petri--Plücker next gate: one global correlated witness

**Pin:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, inspected at `49ddb8ea0f3d1a` on 2026-10-09. No repository mutations or new Lean kernel certification are claimed by this handoff.

## Completed local mathematical gate (paper-level + independently executable polynomial tests)

For `C_a : (a+1)(XZ-Y^2)^2+a(X^4+Y^4+Z^4)=0` over a DVR with residue characteristic `q >= 7`, containing `i`, and `k=v(3a+1)>0`:

- `3*Phi_{-1/3}` is the negative product of four transverse linear forms; stable special fibre is `K4`, with six nonseparating nodes and thickness `k` each.
- `pi=[X:Z]` is base-point-free at this locus; `D=pi^{-1}({0,2,3})` is an **actual finite étale degree-12 divisor** given by three monic quartic fibre algebras.
- Integral evaluation maps of `omega` and `omega^2` in the coordinate bases have selected full-rank minors `2` and `12`, so their **full Fitting/Plücker content ideals are units** independent of `k`.
- Petri multiplication is a unit isomorphism for the relative plane quartic; `d pi` is a unit along D. A *locally selected* triple from the split degree-12 packet thus has zero finite evaluation/derivative cost, whereas stable thickness is `6k` and reduced nodes are six.

**Proof obligations for Lean:** construct the relative Cartier divisor and fibre algebra isomorphism; relative adjunction/cohomology-base-change identification; unit minors; local ordinary-node normal form with parameter `3a+1`; and the derivative-unit statement. A `norm_num` lemma involving abstract matrices alone is not an acceptable replacement for their geometric realizations.

## New mechanism: globally fixed redundant base values

For any smooth genus-3 fibre in residue characteristic `q >= 17` where `[X:Z]` extends as a separable degree-four map, its ramification divisor has degree **12**. Among **15 globally fixed values** `0,...,14` at least three are unbranched; their 12 points admit primitive evaluation minors

`I_3(E_omega) = (1)`, `I_6(E_omega2) = (1)`,

and local derivative units. Use the full 60-point Plücker vector, not a prime-by-prime chosen minor. At `q | 2a+1`, switch to an *actually constructed complementary projection*, retaining all transition data.

## First global hard gate

**Prove a trace/Vandermonde corrected arithmetic comparison** for the 60-point finite algebra, including its Hermitian evaluation norm and the existing *negative* `-I(P)` cokernel contribution. The generic fibre-discriminant identity is

`disc_y f_a(b,y) = 256 a^2 (2a+1) C_b(a) M_b(a)^2`,

`C_b=(a+1)b^2+a(b^4+1)`, `M_b=(a+1)b^2+(2a+1)(b^4+1)`.

These produce **parasitic good-reduction primes**; e.g. at `a=25`, the `b=2` fibre has discriminant valuation two at 23, though the quartic itself has smooth reduction at 23. Avoid counting these as stable-conductor primes or silently discarding their derivative costs.

**Acceptance criterion:** one globally legal packet plus a proved bound on the *correlated finite-and-archimedean quotient*, not separate one-sided bounds for numerator and denominator; test signed costs at `q | a-1`, `q | 2a+1`, `q | 5a+3`, and `q=5`. **Stop condition:** if the net packet retains an unavoidable positive multiple of a stable-node thickness at any stratum, state that obstruction and adjust the detector family before another numerical consumer.
