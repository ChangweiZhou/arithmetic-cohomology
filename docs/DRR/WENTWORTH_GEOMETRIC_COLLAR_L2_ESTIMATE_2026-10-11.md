# Actual smooth-collar L² estimate towards Wentworth Lemma 3.3

This extends the genuine collar Green/normal-trace checkpoint 088616631d373b2da99dc120f1ade70311d1dd25. Source: Wentworth (2008), §3, Lemma 3.3, pp.343–344, https://www.math.umd.edu/~raw/papers/bose.pdf.

## The proved estimate

For an actual real function `u : ℝ × ℝ → ℝ`, assume:

- global C² regularity in logarithmic-radius/angular coordinates;
- angular period 2π;
- its actual coordinate Laplacian vanishes on `[a,b] × [0,2π]`, with a ≤ b;
- the actual longitudinal boundary flux at the outer end b is nonpositive.

Then `boundaryTrace_norm_outer_le_inner` proves

    ‖boundaryTrace(b)‖ ≤ ‖boundaryTrace(a)‖

in the existing complex circle L² space with probability Haar measure. The trace is the real field's genuine circle function embedded into ℂ, rather than an abstract sequence or an assumed Hilbert-space curve. Both the constant and nonconstant modes are included; no zero-mean premise is imposed.

Specializing a = log ε and b = 0, with 0 < ε ≤ 1, gives the direction of the smooth real-field estimate in Wentworth's Lemma 3.3. No claim is made that continuation exists for every L² boundary value.

## Proof from actual boundary calculus

`boundaryMass_sub` applies the planar divergence theorem to the genuine vector field `(u²,0)`. It proves

    M(b) − M(a) = 2 ∫ₐᵇ normalFlux(t) dt,

where M(t) is the actual angular integral of u(t,θ)². This identity needs no harmonicity, periodicity or ordering of the endpoints: interval integrals are oriented.

The preceding Green theorem implies that the longitudinal flux is nondecreasing along a harmonic periodic collar. If its value at b is nonpositive, every intervening flux is nonpositive. `boundaryMass_antitone` integrates that sign and obtains M(b) ≤ M(a).

`boundaryTrace_norm_sq` identifies the genuine Hilbert norm squared with M(t)/(2π), including the exact Haar normalization. The L² estimate follows from this proved identity and the actual mass inequality. No Green-positive operator, coefficient inequality or abstract curve-derivative equation is supplied as a premise.

## The exact remaining exterior attachment

The outer-flux hypothesis is strictly weaker than the zero-outer-flux condition in the preceding finite-collar positivity example. For an attached compact exterior cap R(eᵇ), the missing geometric theorem should identify this flux with minus the cap's Dirichlet energy:

    normalFlux(b) = −Ecap ≤ 0.

This must be proved from the actual cap Green formula and compatible geometric boundary values/normals. It has not been encoded as a structure field or discharged by a conditional positivity wrapper. Gluing then gives minus the inner flux as collar energy plus cap energy.

The present regularity and real-field hypotheses remain explicit. General complex fields, arbitrary Sobolev boundary-value existence/uniqueness, construction of the compact exterior DtN operator, maximal-domain harmonic continuation, trace-class determinant limits, bosonization and arithmetic DRR remain separate work.

## Verification

Three new sources passed focused local checks under the shared single-process bounds, with four direct axiom reports containing only propext, Classical.choice and Quot.sound. The receipt binds exact source hashes, the unchanged imported geometry/Fourier producers, and raw logs. Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365 match the branch pins. No whole-repository build or hosted CI is claimed.
