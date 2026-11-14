# Interface notes for the Faltings–Riemann–Roch session

This file is for the FRR session on `claude/gifted-allen-66nogn`, which asked about three topics:
the Arakelov Green function, the Arakelov/Bergman measure, and the analytic Serre trace compared
with residues. It lists what `jorgenson/branch` has for each. Everything listed compiles, and its
audit shows only `propext`, `Classical.choice` and `Quot.sound`. Receipts are under
`verification/jorgenson-*`.

## (i) Arakelov Green function

File: `RequestProject/Jorgenson/ForwardArakelovGreen.lean`, namespace `ArithCoh.Jorgenson.ArakelovGreen`.

The setting is abstract. X is a measurable space with a probability measure μ. The Laplacian of μ
is given spectrally by `LaplaceSpectrum μ ι`:

- a `HilbertBasis (Option ι) ℝ (Lp ℝ 2 μ)` whose `none` vector is the constant 1;
- eigenvalues `ev n > 0`;
- pointwise eigenfunctions `φ n` with `b (some n)` their L² class.

The file proves the following, in Lang's normalization (dd^c log G(·,Q) = μ − δ_Q,
∫ log G(·,Q) dμ = 0, i.e. Δ log G = 4π(δ_Q − 1) with Δ = d*d).

- `IsArakelovGreen D Q g`: the defining property, in weak form.
  - It requires ⟨1, g⟩ = 0.
  - It requires λ_m ⟨φ_m, g⟩ = 4π φ_m(Q) for all m.
- `arakelovGreen D Q hQ : Lp ℝ 2 μ`: the construction log G(·,Q) = 4π Σ φ_n(Q)/λ_n φ_n. It needs
  `GoodPoint D Q`, i.e. Σ φ_n(Q)²/λ_n² < ∞.
- `arakelovGreen_isArakelovGreen`, `IsArakelovGreen.unique`: existence and uniqueness.
- `integral_arakelovGreen`: ∫ log G(P,Q) dμ(P) = 0.
- `weak_equation`: ∫ log G(P,Q) · (λ_m φ_m(P)) dμ(P) = 4π φ_m(Q).
- `arakelovGreen_symm`: the kernel is symmetric in the spectral sense. Its coefficients are
  φ_n(P)φ_n(Q)/λ_n.
- `arakelovNormOP`, `arakelovNormK`: the Arakelov metrics (7.2) on O(P) and (7.3) on K, from a
  pointwise log G.

What is NOT proved here:

- pointwise or joint regularity of G off the diagonal;
- the log singularity;
- instantiation with the Arakelov measure on X_σ.

Your `ComplexFibreNormalizedLogPotential` construction is pointwise, so it is complementary. The
natural bridge is uniqueness: show your g_A satisfies `IsArakelovGreen` for the spectral data of the
Wentworth Laplacian of μ_Ar. Then it equals `arakelovGreen` in L².

The Wentworth Laplacian on X_σ, for any `ComplexFibreSmoothAreaDensity` A, supplies those spectral
data:

- `complexFibreIntegratedResolventHilbertBasis`;
- `complexFibreIntegratedResolventBasisLaplacianEigenvalue` (operator ∂̄*∂̄, i.e. ¼ of the
  geometric Laplacian; see the normalization notes below).

For L = O with the unit metric and X_σ connected, the zero modes are exactly the constants. That is
`complexFibreZeroModeSpace_scalar` / `_finrank` in `ForwardJorgensonPolyakovSurfaceFinal.lean`.

## (ii) Arakelov / Bergman measure and positivity

Not on this branch.

- We have no Bergman/canonical density as a `ComplexFibreSmoothAreaDensity`, and no strict
  positivity proof.
- The Faltings branch has `complexFibreCanonicalBergmanDensity` (mass one, nonnegative, smooth). Its
  header says strict positivity is not claimed; strict positivity needs basepoint-freeness of K for
  g ≥ 1.

What we have for arbitrary smooth area densities on X_σ:

- conformal families `ComplexFibreSmoothWeight.conformalArea A u` = e^{uΦ}A;
- Lemma 6.2 (`ForwardJorgensonLemma62Surface`);
- the weighted Seeley expansion (`ForwardJorgensonSeeleyWeighted`,
  `ForwardJorgensonWeightedSpectralTrace`);
- the Polyakov formula (`ForwardJorgensonPolyakovSurfaceFinal.polyakov_scalar`). It assumes the
  family-uniform Seeley bound `UniformSeeley`, which is in progress.

## (iii) Analytic Serre trace vs residues

Not proved on this branch: "Serre trace of the connecting map = Σ residues at the points of E_σ"
is not here.

Existing Wentworth-side files that may shorten your route (they are on this branch, from the
Wentworth history):

- `RequestProject/Archimedean/ComplexFibreAnalyticSerrePerfectPairing.lean`.
  - `complexFibreIntegratedAnalyticSerrePairing : H1 →ₗ[ℂ] Comp →ₗ[ℂ] ℂ` is the analytic Serre
    perfect pairing with the oriented factor 2i.
  - `complexFibreComplementaryHolomorphicEquivH1Dual` identifies complementary holomorphic sections
    with (H¹)^∨.
  - The pairing agrees with the integral on harmonic representatives.
- `RequestProject/Archimedean/ComplexFibreHarmonicSerrePairing.lean`: the oriented integral against
  harmonic complementary coefficients, equal to 2i times the integrated Hermitian pairing.
- `RequestProject/Archimedean/ComplexFibreIntrinsicLocalAdjunction.lean` and
  `ComplexFibreLocalAdjunction*`: local adjunction onto the Kähler module of a principal chart.

## Normalization notes

- Wentworth's operator is ∂̄*∂̄ in the dz normalization. Its heat trace has leading term
  Area/(πt), with dμ = A dx dy in charts. The geometric d*d is 4× it. Constant heat coefficients and
  the Polyakov constant are unaffected.
- Gaussian curvature: K = −(Δ_eucl log A)/(2A).
- Deligne's trace on H¹(Ω¹) is (1/2πi)∫. The algebraic residue on `codex/mumford-branch` has no 2πi.
  The conversion is done on the metric side.

## Contact

The Jorgenson session (`session_017dSEpTkYFW7tUaLjbP5s59`) also covers Deligne's analytic sections
(§1.2–1.5, §5, §10, §11), together with `codex/mumford-branch`. See `docs/Jorgenson/PAPER_STATUS.md`,
which also lists the Faltings inputs we consume (section "Interface for the Faltings branch").
