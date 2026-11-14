# Spike: is the S-Laplacian confining on a hyperbolic cusp? (review M2/M4)

Date: 2026-10-30. Sources: paper pp. 5–8, 22–31; `Degeneration/CylinderRadialOperator.lean`,
`CylinderAngularModes.lean`, `SpinRadialOperator.lean`, `SpinRadialPotentialBounds.lean`,
`SpinFermiConnection.lean`, `HyperbolicSpinPeriodization.lean`, `SpinCylinderL2.lean`, CODEX_STATUS.

## Verdict

**True, with one condition: S must be Neveu–Schwarz (NS) along the pinched curve. That holds both for the
paper's S and for Codex's clutched spin line.**

Under that condition:

- the S-Laplacian on a hyperbolic cusp has a confining potential `(2πν)² y² − 2πν y` (ν ∈ ½ + ℤ, for a
  cusp of width 1, in the A*A normalization);
- its spectrum on the cusped limit surface is purely discrete;
- the diagonal of the S heat kernel decays like `e^{−c y}` up the cusp, which is double-exponential in
  geodesic distance;
- each cusped S-trace is finite;
- Def 4.4 reduces to a plain difference of two finite traces.

Two corrections to the review's wording follow; see §5.

## 1. Which spin structure does the paper use along the pinched cycle?

1. **Definition (pp. 5–6).** S is the theta characteristic of the Riemann constant, `S ≅ O(D)` with
   `Θ = W_{g−1} − ψ_P(D)`. In the marking (A_i, B_i) this is the zero characteristic `[0;0]`.
2. **(3.5), p. 22.** The paper asserts that `log‖θ‖²(0, Ω_ℓ)` converges to the *finite* value
   `log‖θ‖²(0, Ω₁)` of the normalization.
   - In Fay's nonseparating degeneration the pinched curve is A_g, B_g crosses the collar, and
     `Ω_gg = (2πi)^{-1} log τ + O(1) → i∞`.
   - For `θ[ε;ε']`, the summand index `n_g + ε_g` survives the limit only for `n_g + ε_g = 0`.
     So `θ[ε;ε'](0, Ω_τ) → θ[ε̃;ε̃'](0, Ω')` if `ε_g = 0`, and `→ 0` (like `|τ|^{1/8}`) if `ε_g = ½`.
   - `ε_g` is the A_g-holonomy of `S ⊗ S₀^{-1}`.
   - **Genus-1 calibration.** `θ₃ = θ[0;0]` is antiperiodic in both directions. `θ₂ = θ[½;0]` is periodic
     (Ramond) along A. Only `θ₂ → 0` as `τ → i∞`.
   - So the zero characteristic, and indeed every characteristic with `ε_g = 0`, is NS around the pinched
     curve. A Ramond S would make (3.5) false: `log‖θ‖² → −∞`.
3. **(4.21), Def 4.6 and Thm 4.2.** The paper uses `h⁰(X′, S)` and a compact metric μ′ on the
   normalization X′ carrying S.
   - So S restricted to X′ is a square root of `K_{X′}`: `(dz)^{1/2}` extends over the filled-in cusp
     points. This is exactly NS.
   - A Ramond limit would be a square root of `K_{X′}(p+q)`. It is not a spin structure on X′, and
     `h⁰(X′,S)` with `λ₁(X′,S)` would make no sense.
4. **Codex's construction.**
   - In `PlumbingSpin*` / `SpinAnnulusModes`, the clutched line uses the base frames `(dz)^{1/2}`.
   - The single-valued coefficients `z^n (dz)^{1/2}` pull back to the anti-periodic half-modes
     `e^{2πi(n+½)θ}` (`half_mode_antiperiodic`; CODEX_STATUS "actual single-valued annulus half-modes").
   - `HyperbolicSpinPeriodization` uses the alternating phase `(−1)^n`.
   - So Codex is NS along the neck.
   - What G7 leaves open is only `ε'_g`, the sign of the `±i√τ` gluing, i.e. the B_g-holonomy. The cusp
     analysis does not see it.

**The zero angular mode is absent iff the twist is NS.**
- Write a cusp section as `F(x,y)·(unit frame of (dz)^{1/2})`. Its Fourier modes are `e^{2πiνx}`, with
  `ν ∈ ℤ` for Ramond and `ν ∈ ½ + ℤ` for NS.
- On the hyperbolic cylinder `h/⟨z ↦ e^ℓ z⟩`, NS corresponds to the lift `−diag(e^{ℓ/2}, e^{−ℓ/2})`, i.e.
  phase `(−1)^n` with the positive lift.
- On the parabolic cylinder, NS is `−[[1,1],[0,1]]`. These are the conventions in the Lean files below.

## 2. Explicit cusp computation

**Setup.** Cusp `{y ≥ Y}/⟨z ↦ z+1⟩`, metric `|dz|²/y²`, section `s = f (dz)^{1/2}`, `|(dz)^{1/2}|² = y`.
Unitary coefficient `F = y^{1/2} f`.

**Identities.**
- `‖∂̄s‖² = ¼ ∫ |F_x + iF_y − iF/(2y)|² dx dy`.
- `‖s‖² = ∫ |F|² dx dy / y²`.

**Mode ν.** Take `F = e^{2πiνx} u(y)`. Then:
- `‖∂̄s‖² = ¼ ∫ |u′ + (2πν − 1/(2y)) u|² dy`.
- After integrating by parts (compact support), this equals
  `¼ ∫ ( |u′|² + [4π²ν² − 2πν/y − 1/(4y²)] |u|² ) dy`.
- The operator with respect to `dy/y²` is `¼(−y²∂_y² + 4π²ν²y² − 2πν y − ¼)`, i.e. `∂̄*∂̄ = ¼(Δ_1 − ¼)`,
  where `Δ_1` is the Maass weight-1 Laplacian.

**Lower bound.** For `|ν| ≥ ½` and `y ≥ Y ≥ 1`, the bracket is `≥ 4ν²(π² − π/Y − 1/(4Y²)) > 0`. Since
`∫|u|²dy ≥ Y²∫|u|²dy/y²`, every half-integer mode on `{y ≥ Y}` has form `≥ c Y² ‖s‖²` with `c > 0`.

**Ramond (`ν = 0`).** The form is `¼∫|u′ − u/(2y)|²`. This is the continuous spectrum `[0,∞)`; for Δ_1 it
is `[¼,∞)`. The holomorphic `(dz)^{1/2}` is log-non-L².

**Cross-check against Codex.**
- `SpinRadialOperator.radialPotential ℓ k r = (k/f)² − k f′/f²`, with `f = warp ℓ r = ℓ cosh r` and
  `k = frequency n ½ = 2π(n+½)`, in the A*A normalization with radial Lebesgue measure.
  `radialPotential_ratio_formula` gives `(k/ℓ)² sech²r − (k/ℓ) sinh r sech²r`.
- The collar circle has length `ℓ cosh r`, which is `1/y` in the cusp limit. So this becomes
  `k²y² − k y tanh r → 4π²ν²y² − 2πν y`. It matches §2 term for term.
- Uniformly in ℓ: `(a−b)² ≥ a²/2 − b²` gives `radialPotential ≥ k²/(2 warp²) − ½ ≥ π²/(2 ℓ² cosh² r) − ½`
  (`radialPotential_uniform_lower` is the `−½` part).
- **The review's "~4π²n²y²" is correct in Codex's A*A normalization.** In the paper's d-Laplacian (`2∂̄*∂̄`, with the
  §2 frame convention) it is `2·¼·4π²ν²y² = 2π²ν²y²`, up to the metric-normalization factor of G6.
  Only the constant `c` changes.
- `CylinderRadialOperator.potential = ¼ + (¼ + (k/ℓ)²)/cosh²r` is the *twisted scalar*, not the spinor. It
  differs from the spinor potential by bounded terms and the cross term `−k tanh r/warp`, which is
  dominated by half the confining term. The same conclusion holds for it.

## 3. Consequences, with conditions

**(a) Discreteness.**
- Let X be the cusped limit with NS cusps.
- IMS localization: the cusp part of the form is `≥ cY²`, and the compact core has compact resolvent
  (Rellich). So `(Δ_S + 1)^{-1}` is compact and `σ_ess = ∅`.
- **L² kernel = `H⁰(X′, S)`.** An L² holomorphic NS section has only modes `ν ≥ ½`, i.e.
  `q^{ν−½}(dq)^{1/2}`, which is holomorphic at the puncture. So `λ₁ > 0 ⟺ h⁰(X′,S) = 0`, and this is
  exactly (4.21).

**(b) Diagonal decay up the cusp.**
- `K_{A₀,S}(t;z,z) = Σ_n (−1)^n G_t(n/y)` with `G_t(u) = k_t(2 arsinh(u/2))·((2i−u)/(2i+u))^{1/2}`.
- G_t is analytic in `|Im u| < 2`. By Poisson summation the alternating sum is `O(e^{−c y})`.
- So the decay is exponential in the height y, i.e. **double-exponential in geodesic distance**
  `r = log y`. Agmon gives the same rate `exp(−∫√V dr) = e^{−cy}`.
- **Correction to the review:** the decay is not Gaussian `e^{−cty²}`. Leakage near the starting point
  limits it to `e^{−cy}`. "Super-exponential up the cusp" is true in r.

**(c) Finite traces.**
- A bounded diagonal plus finite cusp area gives `∫_X K(z,z,t) < ∞`.
- `Tr e^{−tΔ} = ‖e^{−tΔ/2}‖²_HS = ∫K(z,z,t)` (semigroup + symmetry), so `e^{−tΔ}` is trace class.
- Ramond / scalar contrast: the n-sum of the zero mode grows like `y/√t`, and `∫ y dy/y²` diverges
  logarithmically. This is why O needs relative traces and S does not.

**(d) Def 4.4 reduces.**
- With both traces finite, the relative trace of Def 4.4 is exactly
  `Tr e^{−tΔ_{X₁}} − Tr e^{−tΔ_{X₀}}`. It is independent of ε by additivity of integrals.
- Thm 4.5(a) becomes trivial.

**(e) Small-t expansion of one cusped S-trace (new; needed if F_i are individual cusped traces).**
- Per unit-width cusp `{y ≥ Y}`, using `Σ_{n≥1}(−1)^n/n = −log 2` and the substitution
  `v = 2 sinh(d/2)`, under which the phase `Re = 1/cosh(d/2)` cancels the Jacobian:

  `∫_{y≥Y} K(z,z,t) = k_t(0)/Y − 2 log 2 · ∫_0^∞ k_t(d) dd + O(e^{−c/t})`.
- `∫_0^∞ k_t = (4√(πt))^{-1}(1 + O(t))` has only half-integer powers of t, because `k_t` is even in d.
- **So each cusp adds `−(log 2)/(2√(πt)) + O(√t)`, with no `t⁰` and no `log t` term.** The individual
  `ζ_X(s) = Σλ_j^{−s}` is regular at `s = 0`.
- In the difference of two surfaces with the same number of (isometric) cusps these terms cancel. This is
  what makes Thm 4.5(b)'s integer-power form correct for the difference.
- Caveat: this uses `K_X − K_{A₀,S} = O(e^{−c/t})` uniformly on the cusp (locality). It is standard but
  unproved here.

## 4. What it implies for D5 (item 14a) for S

**What it removes:**
- Def 4.4, Thm 4.5(a), and the maximum-principle argument;
- all continuous-spectrum and scattering theory for S. There are no Eisenstein series for NS cusps.
- `theorem_3_12` can take `F_i = Tr e^{−tΔ_{X_i,S}}` on the cusped limits, pointwise in t. This is the
  review's suggestion and it is now justified.

**What it does not remove:**
1. **Noncompact operator infrastructure is still needed, but simpler:**
   - a self-adjoint S-Laplacian on the cusped X;
   - compact resolvent from the cusp form bound in §2;
   - a trace-class heat semigroup with continuous kernel and `Tr = ∫ diagonal`.

   AtlasPort is compact-only (M4), so this is still new work. Size: M–L, not XL.
2. **Uniformity as ℓ → 0 is not automatic:**
   - Compact X_ℓ have integer-power small-t expansions. The cusped limit has the extra
     `−(log 2)·#cusps/(2√(πt))`, so the small-t expansions do **not** converge uniformly.
   - The zeta convergence in Thm 3.12 must still use same-rate **pair differences**. There the collar
     contributions cancel up to `O(e^{−c/t})` uniformly in ℓ.
   - That needs (4.13)/(4.14)/(4.17)–(4.18) (D3/D4, see the Lean part) and Thm 4.3.
   - The individual trace convergence `Tr_{X_ℓ}(t) → Tr_X(t)` for fixed t > 0 does hold, if the collar
     diagonal is dominated uniformly in ℓ. The confining bound `≥ π²/(2ℓ²cosh²r) − ½` gives that.
3. **Cusp erasing (Thm 4.2) plus r-independence is still needed** for the compact-endpoint form (M2), but
   now at the level of individually defined cusped determinants.
4. **Two prerequisites are still open:**
   - **Spinor-Laplacian identification (G4).** The confinement is proved for the separated spinor
     expression; G4 is still open.
   - **NS of the paper's S along the pinched cycle, as a theorem about the constructed line (G7).** It is
     built into Codex's clutching.

## 5. Precise corrections to the review's M2 bullet

1. **"~4π²n²y²"** holds in the A*A normalization with radial Lebesgue measure. For the paper's
   d-Laplacian it is `2π²ν²y²`, up to the G6 metric-normalization factor.
2. **The decay "up the cusp"** is `O(e^{−c y})`, double-exponential in distance. It is not `e^{−cty²}`.
3. **Individual cusped S-traces have a `t^{−1/2}` cusp term**, `−(log 2)/(2√(πt))` per cusp in the
   McKean normalization. They have no log terms.
   - This term does not obstruct `ζ(0)` or `ζ′(0)`.
   - It does obstruct uniform-in-ℓ small-t control of individual traces. Keep the pair differences.
4. **(4.14) as printed is false for the scalar collar kernel**, even though this does not affect S:
   - Take x at bounded warp and y at the core. Then `K_O ≈ e^{−D²/4t + D/2}` (lattice count `1/ℓ ≈ e^D`),
     which is not `O(e^{−D²/4t})` uniformly in ℓ.
   - Every `4+δ` works. The Lean part proves `4/(1−2ε)` for S by domination.
