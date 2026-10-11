# Wentworth §3 — signed Fourier/Haar coefficient bridge (2026-10-11)

## Actual mathematical milestone

The preceding geometric Wronskian and decaying-mode producers construct,
for every smooth real harmonic exterior field and signed frequency n∈ℤ,

  R_{n,L}(u,t) = ∫₀²π L(exp(inθ)) (−∂_t u − |n|u) dθ

for L=Re or Im, and prove the exact outward-transport identity

  R_{n,L}(u,a) = exp(−|n|(b−a)) R_{n,L}(u,b), a≤b.

This iteration identifies these literal REAL angular test integrals
with the actual complex Hilbert-space Haar pairing, with the correct
1/(2π) factor. On smooth periodic u:

  ⟪modePartH(L,n), −longitudinalTrace(u,t) − |n| boundaryTrace(u,t)⟫
    = (2π)⁻¹ R_{n,L}(u,t).

Using the PREVIOUSLY established real+imaginary decomposition of
the genuine two-sided complex Fourier mode, with conjugate linearity
in the FIRST inner-product argument:

  coeff_n(−longitudinalTrace(u,t) − |n| boundaryTrace(u,t))
    = (2π)⁻¹[R_{n,Re}(u,t) − i R_{n,Im}(u,t)].

The second new Lean producer applies this to the actual original
geometric DtN T, with the TRUE original harmonic-exterior witness
F in the ORIGINAL compact complex fibre. For EVERY original domain
vector v it establishes:

  coeff_n(Q_geom v) = coeff_n(Tv) − |n| coeff_n(v),

and proves coeff_0(Q_geom v)=0 from the previously proved global
compact-exterior Green/Stokes theorem.

The original smooth representative can be chosen so the formula
above matches its TRUE scaled exterior normal and original
boundary trace, not an independently stipulated Fourier Q.

## Remaining non-formalized PDE gate

To exploit Wronskian damping at a larger comparison radius c>b,
show that the original *normal trace* is independent of the
compact coordinate cutoff, as was already proved for value traces.
Then estimate the TRUE outer Robin data in a fixed Sobolev/energy
norm, transport modewise and sum by the actual two-sided Parseval
identity. A uniform L² estimate and regularity of the MINIMAL closed
DtN graph are still required before self-adjoint Robin solvability.

## Certification

Lean source candidates, a dedicated recursive axiom audit, no
placeholders or additional mathematical hypotheses. No local
Lean/lake toolchain or usable Mathlib cache; no compilation or
audit output generated; no GitHub Actions minutes used.
