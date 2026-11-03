# Wentworth §3 — decaying Fourier test and geometric transport

Branch codex/wentworth-branch; parent 5b74091cf2182beb3bc64119e540b5241a0ea785.

The missing Wronskian input is now a genuinely harmonic real decaying
test for every signed n ∈ ℤ. We reflect the original smooth harmonic
disk Fourier polynomial across a logarithmic-radius line t=b, deriving
the partial-derivative reflection law and Laplacian invariance. The
reflected field is exactly

    v_{n,b,L}(t,θ) = exp(|n|(b−t)) L(exp(inθ)),
    ∂_t v_{n,b,L} = −|n| v_{n,b,L},

with L a real continuous linear component (cosine or sine), including
n=0. The result is not an independently imposed Fourier ODE.

The *real Fourier-tested* original exterior Robin remainder is

    R_{n,L}(u,t)
     = ∫₀²π L(exp(inθ)) (−∂_t u(t,θ)−|n|u(t,θ)) dθ.

The source defines this as a difference of genuine interval integrals.
The original harmonic Wronskian is

    W_t(u,v_{n,a,L}) = exp(|n|(a−t)) R_{n,L}(u,t).

Hence for harmonic u and a≤b,

    R_{n,L}(u,a) = exp(−|n|(b−a)) R_{n,L}(u,b)
    |R_{n,L}(u,a)| ≤ |R_{n,L}(u,b)|.

The original compact complex-fibre producer instantiates this theorem
with the existing genuine smooth harmonic exterior and the proved
geometric log-polar Laplacian. It does not pass an abstract Q parameter.

Remaining gates: identify these real Fourier-test integrals with the
actual Haar coefficients of Q_geom=Λ_ext−|D| on the outer boundary
(including exact normalization); prove a genuine outer normal/Robin
estimate and, using Parseval, a uniform L² operator bound for Q_geom.
Neither closed-DtN domain equality nor Robin-surjectivity or the BFK
determinant follows from transport alone.

The source and recursive axiom audit are UNCOMPILED Lean proof
candidates; no Lean/lake executable is present in this runtime, and
no GitHub Actions minutes were used.
