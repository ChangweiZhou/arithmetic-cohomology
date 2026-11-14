# Jorgenson forward — explicit positive-genus normalization differential (2026-10-11)

**Repository**: `ChangweiZhou/arithmetic-cohomology`, forward branch `jorgenson/forward-deligne-20261011`, starting from `41c0d9f`. **Paper**: Jorgenson, *Degenerating hyperbolic Riemann surfaces and an evaluation of the constant in Deligne's arithmetic Riemann–Roch theorem* (2019), §2, Proposition 2.2 and the corrected single-nonseparating component of Theorem 2.4.

## 1. New mathematical producer, not a conditional Fay hypothesis

Fix an elliptic normalization `E_τ = C/(Z+τ Z)` with `Im τ>0`, with marked points `P,Q` (distinct modulo the lattice). Set `s=(1+τ)/2` and, using the ACTUAL convergent Jacobi theta series already in pinned Mathlib,

    h_P(z) = θ₃(z-P-s | τ),
    h_Q(z) = θ₃(z-Q-s | τ),
    F(z) = h_P(z)/h_Q(z).

Mathlib `JacobiTheta/TwoVariable.lean` already proves

    θ(z+1)=θ(z),
    θ(z+τ)=exp(-πi(τ+2z)) θ(z),
    θ'(z+1)=θ'(z),
    θ'(z+τ)=exp(-πi(τ+2z))[θ'(z)-2πi θ(z)].

Thus `F(z+1)=F(z)` and `F(z+τ)=exp(2πi(P-Q))*F(z)` where defined. The cross-multiplied tau law remains valid at zeros. The connection coefficient

    K(z) = h'_P(z)/h_P(z) - h'_Q(z)/h_Q(z)

is genuinely doubly periodic on the complement of its poles; it therefore descends mathematically to a meromorphic differential `K(z) dz` on the elliptic normalization. This is an actual positive-genus, two-marked-point producer, not a field containing the desired Fay period expansion.

The half-period shift places the theta zero at each marked point: `h_P(P)=h_Q(Q)=0`. It follows directly from evenness, unit periodicity, τ quasi-periodicity, and `exp(-πi)=-1`. A new Lean proof draft supplies this result. The assertion that these zeros are *simple* follows mathematically from the standard Jacobi theta product formula (only one factor vanishes, to first order). **That simplicity theorem is not yet encoded in Lean**. Hence the poles have residues +1 and -1 mathematically, but not yet formally certified.

Scale by `1/(2πi)` to obtain residues `±1/(2πi)`, the relevant nonseparating plumbing convention.

## 2. Exact A/B holonomy and off-diagonal period

The multiplicative holonomy of `F` is 1 on the A generator and `exp(2πi(P-Q))` on the B generator. Consequently for canonical cycles with compatible paths and a continuous logarithm avoiding the zero/pole divisor,

    (1/(2πi))∫_A K(z) dz = 0,
    (1/(2πi))∫_B K(z) dz = P-Q.

For arbitrary choices the integrals can differ by integers; the robust statements are the automorphy factors. This identifies the candidate *off-diagonal period* in Fay's elliptic-normalization genus-two degeneration as the Abel–Jacobi difference `P-Q` modulo periods.

The B-period computation does **not** require a heat-kernel theorem. It is derived directly from theta automorphy and the logarithmic primitive on suitable paths. **Neither integral is yet a Lean theorem** and the compact torus quotient is not represented as a Lean analytic manifold in these files.

## 3. New Lean files and proved-at-source statements

- `ForwardEllipticThirdKindAutomorphy.lean` defines the theta shifted to marked points and its derivative, proves the 1/τ transformation laws, the ratio's cross-multiplied and conditional quasi-period identities, and the half-period zero.
- `ForwardEllipticThirdKindConnection.lean` identifies the marked theta derivative using pinned Mathlib `hasDerivAt_jacobiTheta₂_fst`; defines the two-point logarithmic-derivative coefficient; proves its exact 1/τ invariance away from theta zeros and for its residue-normalized scalar multiple.

These are explicit `sorry`-free **draft** proof terms, **NOT Lean-kernel verified**. The runtime has no Lean or Lake and the container cannot resolve GitHub to install them. No CI / GitHub Actions run. The code imports pinned Mathlib theta identities, but exact elaboration needs later focused checks.

## 4. Independent audit

`elliptic_third_kind_audit.py` passed **733 checks**, including 72 cases each for both marked theta automorphy laws and both derivative laws, theta-ratio automorphy, double periodicity of the logarithmic derivative, and numerical half-period zero / nonzero derivative, plus 8 local residue convergence checks and A/B period integrations. SymPy independently checked the exponent cancellations. The integrated periods with `τ=.19+.98i`, `P=.22+.12i`, `Q=.57+.25i` agree with A=0, B=P-Q to approximately 1e-28 after dividing by `2πi`. Numerical checks do not establish new Lean theorems.

## 5. Remaining frontier to corrected Theorem 2.4

1. **Global geometry**: construct the actual smoothing of the two-marked elliptic curve and solve the holomorphic differential matching/jump problem, not just the limiting meromorphic form. Prove uniform collar estimates for the normalized holomorphic forms and the `O(τ)` period-matrix error.
2. **Formal residues and periods**: prove simple zeros of the shifted theta in Lean, quotient descent, and A/B period integrals. Automorphy and zero placement have Lean source drafts only.
3. **Analytic-to-metric integration**: feed the actual genus-two period family into `ForwardActualPlumbing` (which is also not yet compiled), with the corrected polarization inverse rate `O(1/|log τ|)`.
4. **Theorem's scope**: keep separating nodes free of the log-log term. Control theta-null vanishing and multi-node rank. The unrestricted published Theorem 2.4 is contradicted by separating examples; do not assert it as printed.
5. **Compilation**: compile the small new theta files first, then the longer forward chain. No proof is kernel-certified merely because it contains no `sorry`.

The reverse branch's spectral/Mellin/spin/Quillen work is untouched and should meet the forward path only when the geometric theta producer is validated.
