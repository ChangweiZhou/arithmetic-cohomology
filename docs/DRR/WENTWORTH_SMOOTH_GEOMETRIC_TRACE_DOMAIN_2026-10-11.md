# Actual smooth geometric traces in Wentworth's maximal |V| domain

This attaches the actual smooth collar boundary fields to the existing two-sided circle multiplier domain. Source: Wentworth (2008), §3, pp.343–344, https://www.math.umd.edu/~raw/papers/bose.pdf. It extends the geometric Green/normal-trace and L²-estimate checkpoints 08861663 and 28a70cc1, with the original maximal multiplier checkpoint f24d243a.

## Differentiation is geometric before it is spectral

Let f : ℝ → ℝ be C¹ and 2π-periodic. `derivativeTrace` is the genuine complex circle L² class of the actual real derivative of f, descended by its proved periodicity. Its continuity follows from C¹ regularity.

`coeff_periodicTrace_eqOn` identifies the coefficients of the genuine circle L² trace with the corresponding interval Fourier coefficients. Mathlib's integration-by-parts theorem then supplies `coeff_derivativeTrace_nonzero`:

    coefficient(derivativeTrace, n) = i n coefficient(trace, n), for n ≠ 0.

The boundary term vanishes because f is periodic. This coefficient identity is proved from differentiation and integration of the original function; it is not supplied as an input identifying a proposed derivative.

## Weighted square summability and the actual operator domain

The |V| frequency is |n|, for both signs of n. `weighted_coeff_norm_le_derivative` proves that the norm of each |n|-weighted coefficient is bounded by the corresponding derivative-trace coefficient norm. For n ≠ 0 it follows from the proved derivative law and |i n| = |n|; for n = 0 the weighted coefficient is zero. No zero-average premise is imposed on f.

The genuine derivative trace already belongs to circle L², so its Fourier coefficients form an ℓ² sequence. Comparison therefore proves that the |n|-weighted trace coefficients are square summable. `periodicTrace_mem_absDDomain` puts the original actual circle trace in the exact previously constructed maximal |V| domain.

This is a one-way producer for C¹ real periodic fields, embedded in the complex circle space. It does not assert an equivalence between an independently defined weak Sobolev H¹ space and the Fourier domain, nor a converse regularity theorem.

## Application to genuine geometric collar fields

For a real C² collar field u(t,θ) of angular period 2π:

- `boundaryTrace_mem_absDDomain` proves that each actual circle value trace belongs to the maximal |V| domain.
- The already-derived radial chain rule expresses the actual exterior normal derivative as −ε⁻¹ ∂ₜu(log ε,θ). `innerNormal_contDiff` proves this derivative is C¹ in the angular variable.
- `innerNormalTrace_mem_absDDomain` consequently proves that the actual exterior normal trace also belongs to the maximal domain.

These are constructions from regularity of the actual field. Weighted Fourier summability is not an assumption on either trace. Harmonicity and an outer-flux condition are unnecessary for these domain statements.

## Verification and remaining scope

The focused local receipt binds four new sources, the unchanged imported circle/geometry sources, raw logs and eight direct standard-only axiom reports. Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365 match the branch pins. No whole-repository build or hosted CI is claimed.

The compact exterior cap's actual Green formula and compatible traces remain the principal global geometric gap. Sobolev boundary-value existence/uniqueness, an exterior DtN operator, the full maximal-domain continuation theorem, trace-ideal determinant limits, bosonization and arithmetic DRR are still separate work.
