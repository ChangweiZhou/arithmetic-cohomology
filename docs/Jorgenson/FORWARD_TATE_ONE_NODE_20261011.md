# Jorgenson forward sweep: a genuine genus-one one-node specialization of Theorem 2.4

Date: 2026-10-11. Source: Jorgenson, *Degenerating hyperbolic Riemann surfaces and an evaluation of the constant in Deligne's arithmetic Riemann–Roch theorem*, May 30 2019, pp. 10–12, especially Theorem 2.4 and Proposition 2.2. This work belongs to the forward branch only.

## Why this iteration is different

All previous forward theta metric theorems were attached to **prescribed model period matrices** or assumed a Fay period-error input. Here we identify a true compact genus-one family whose period ratio is computed EXACTLY. The normalized theta asymptotic is then proved using an already established theorem from the PINNED Mathlib library. This closes a genuine one-node specialization of corrected Theorem 2.4 **mathematically** without a general Fay theorem.

We DO NOT claim this closes the manuscript's unrestricted Theorem 2.4: it is false for separating nodes, and the general nonseparating case still requires global normalization and characteristic transport. Nor do we claim the complex torus quotient is Lean-formalized.

## 1. Genuine elliptic family and its exact period

Let T>0 and q=exp(-T/2), so 0<q<1. Define

    E_q = C^*/q^Z.

Choose Omega_T=i T/(4 pi). Then exp(2 pi i Omega_T)=q. The ordinary exponential map u -> exp(2 pi i u) induces a holomorphic group isomorphism

    C/(Z + Omega_T Z) ≅ C^*/q^Z.

Because Im Omega_T>0, the additive period subgroup is a lattice, so E_q is a compact complex Riemann surface of genus one. The holomorphic differential

    omega=dz/(2 pi i z)

pulls back to du; its A-period is 1 and its B-period is **exactly** Omega_T, without an O(q) or O(T^-1) term. This is genuine A-normalization, not a conditional period-matrix hypothesis.

The standard Tate q-uniformization extends over q=0 with nodal cubic special fibre y²+xy=x³. Its normalization is explicitly parameterized by

    X(z)=z/(1-z)^2,
    Y(z)=z^2/(1-z)^3.

Direct algebra proves Y²+XY=X³. Both z=0 and z=infinity map to the node (0,0); the tangent cone is y(y+x)=0, two different lines. The rational inverse on the nonsingular locus is z=Y/(X+Y). These algebraic facts are source-drafted in ForwardTateNodalCubic.lean. The explicit q-uniformization and compact holomorphic quotient construction are **mathematical, not yet Lean-declared**.

For context, the usual Tate coordinate q-series have the form

    X_q(z)=Sum_{n∈Z} q^n z/(1-q^n z)^2 - 2 Sum_{n>=1} n q^n/(1-q^n),
    Y_q(z)=Sum_{n∈Z} (q^n z)^2/(1-q^n z)^3 + Sum_{n>=1} n q^n/(1-q^n).

They are q-equivariant and locally uniformly converge to X,Y away from the two marked branches. This gives the explicit geometry behind the nodal limit, though these infinite q-series have not been encoded in Lean.

## 2. The theta estimate comes from an existing Mathlib theorem

The checked Mathlib manifest of the arithmetic-cohomology repo pins revision 8f9d9cff6bd728b17a24e163c9402775d9e6a365. At that revision,

    Mathlib/NumberTheory/ModularForms/JacobiTheta/OneVariable.lean

already contains `norm_jacobiTheta_sub_one_le` for the ACTUAL Z-indexed complex Jacobi theta. With

    t=Im Omega_T=T/(4pi),   r=exp(-pi t)=exp(-T/4)=sqrt(q),

it gives

    |theta(0,Omega_T)-1| <= 2r/(1-r).                (1)

This is not an axiomatized theta convergence assertion. It holds for the true theta infinite series, including complex periods (our family uses a pure imaginary period).

For r<=1/5, the right side in (1) is <=1/2, so theta is nonzero. The elementary real logarithm inequality for positive x with |x-1|<=delta<=1/2,

    |log x| <= 2 delta,

yields the exact quantitative theta-metric estimate

    N_T=sqrt(T/(4pi))*|theta(0,Omega_T)|^2,
    | -log N_T - 1/2 log(4pi/T) | <= 8r/(1-r).    (2)

Since r=exp(-T/4), (2) proves the required o(1), with an exponentially decaying explicit rate. T>=4 log 5 is sufficient for the stated threshold. In the manuscript's convention log||theta||²(P^1)=0, this is the genus-one, one-nonseparating-node case of Theorem 2.4. It uses the CORRECT log(4pi/T) normalization; this is 1/2[log(2pi/T)+log 2] in the printed Theorem 2.4.

## 3. What is formalized and what is not

NEW `ForwardTateNodalCubic.lean`: rational nodal cubic parametrization, node point, generic rational inverse and singular tangent cone. All proofs are sorry-free source drafts.

NEW `ForwardTateThetaOneNode.lean`: genuine Mathlib theta bound specialized to Omega_T, positivity of the imaginary period, nonzero theta for r<=1/5, exact log-metric identity and quantitative version of (2). Includes its own elementary scalar logarithm inequality and imports only Mathlib, NOT any uncompiled previous forward module.

Verification: independent SymPy confirms the nodal cubic equation, normalization inverse and singularity. High-precision mpmath checks passed for 800 period-relation, infinite-theta, nonvanishing and normalized-metric cases; 16 additional numerical checks verified Tate q-series periodicity and approach to the rational nodal cubic (finite truncation tolerance 1e-38). No Lean executable or Mathlib checkout exists in this runtime. These remain UNCOMPILED and must not be reported as kernel-certified Lean theorems.

## 4. Frontier for the FULL corrected Theorem 2.4

1. Formalize the complex analytic torus quotient and uniformization `C/(Z+Omega_T Z) ≅ C^*/q^Z`; then connect its actual normalized Hodge differential to the constructed period `Omega_T` in Lean.
2. Generalize from genus-one Tate quotients to a normalization of positive genus: construct the globally A-normalized third-kind differential and solve the plumbing collar matching/jump equation with uniform remainders. This is the substantive Fay-producer gap.
3. Handle multiple independent nonseparating nodes; separating nodes contribute finite factors, not log-log terms; theta-null vanishing and characteristic transport require separate cases.
4. Perform focused Lean 4.28.0 kernel compilation, proof repair, and axioms audit; no CI minutes have been spent on this iteration.

The reverse agent's spin/heat/Mellin/Quillen work is a separate branch and should not be duplicated.
