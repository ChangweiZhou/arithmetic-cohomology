# Can C3, C1, C2 and C1′ be built from scratch in Lean? (read-only study, 2026-10-31)

Scope: the inputs that `jorgenson/branch` currently cites as named hypotheses.

**Sources read**
- Paper pp. 15–31 and 47–49 (bibliography).
- Deligne §11 (tex lines 3700–3775).
- `ROADMAP.md`: joint decisions and cross-branch interfaces.
- `ROADMAP_REVIEW.md`: B3 and M1–M8.
- `S_CUSP_SPIKE.md`.
- `ForwardJorgensonCitedInputs.lean`, `ForwardJorgensonGenusLawCurves.lean`, `ForwardJorgensonZetaContinuity.lean` and `ForwardJorgensonGenusOne.lean`.
- A listing and line count of `Degeneration/` (≈45k lines), `Surface/AtlasPort/` (≈38k), `UniformHeat/` (≈16k) and `ModelHeat/` (≈2.5k).
- Mathlib API probed with `lake env lean` on a scratch file (`scratchpad/feas/Api.lean`).

**Limits**
- Web access was partial: arxiv.org and math.umd.edu do not resolve from this session.
- So JoLu1, JoLu2, Lundelius, Fay [F1] and Wentworth were not read in full. Statements about their contents come from their titles and abstracts, and from memory. Each such claim is marked *(unverified)*.

---

## 0. Summary

| Input | What the proof of 3.13 actually uses | Cheapest honest route | Size | Recommendation |
|---|---|---|---|---|
| **C1** (Deligne 11.3) | J(X) depends only on g, for g ≥ 3 | None that is cheap. Needs the moduli space M_g, H¹(M_g,ℝ)=0, a compactification with boundary of codim ≥ 2, and pluriharmonicity of J (curvature of Quillen metrics). | XXL, multi-person-year; Mathlib has none of it | **Cite permanently.** Prefer citing the bosonization form directly (§2.4). |
| **C3** (JoLu O-theory, compact-endpoint form) | c(X_{ℓ,1}) − c(X_{ℓ,0}) → c(X′₁) − c(X′₀) for same-rate grafted pairs | (a) The JoLu route (cusps, continuous spectrum, Eisenstein series) is XXL and research-level, because the paper's sev glue is missing (M3). (b) **A compact gluing route** (BFK/Mayer–Vietoris with a flat-cylinder neck, Wentworth-style) has no cusps and no continuous spectrum. | (a) XXL; (b) XL, ≈25–50k lines, 6–12 person-months | **Cite for M0.** If it is ever built, take route (b), and share it with C4. |
| **C2** (genus-2 constancy) | J constant on genus 2 | R-a: `genusTwo_of_closure` is already proved, so only the *producer* is missing: iterated plumbing with arbitrary genus-2 bases | L (8–15k lines), on top of the pair producer and C5 on fibres | **Derive it, do not cite it.** It becomes C1(g=3) + C3 + C4 + iterated plumbing. Keep it as a flagged hypothesis until then. |
| **C1′** (J=0 on genus-1 plumbing fibres) | J = 0 on plumbed P¹'s and on the two genus-1 bases | Tate presentation, using the existing `theorem_8_2` | L (≈4–8k lines, 1–2 person-months) | **Build it first.** It is independent and cheap, and it shares spin Polyakov with M7 and M2. |
| **S side** (§4; C4 is a target, not a citation) | Thm 3.12 in compact-endpoint form | The NS-discrete cusp (spike) removes Def 4.4 and Thm 4.5(a). What remains: D3-S, a compact S-parametrix (D4), Thm 4.3, a cusped S-operator, Thm 4.2 and r-independence. Alternatively, the same gluing route as C3(b). | XL | This is the long pole; it stays the target. |

**Totals**
- The honest minimum for an unconditional "Thm 3.13 for J":
  - C1 stays cited forever.
  - C3 is cited, or built via (b).
  - C1′ and C2 are built.
- Expected effort beyond the C4 work already planned: about 2–4 person-months for C1′ and C2 (excluding C5).
- Building C3 via (b) adds another 6–12 person-months. Most of that infrastructure (boundary problems, DN maps) does not exist anywhere.
- Building C3 via JoLu adds 1–3 person-years and contains an unproved step.

---

## 1. C3: Jorgenson–Lundelius relative spectral theory for O

### 1.1 What the paper actually uses

The proof of Thm 3.13 (pp. 21–22) uses Thm 3.11. It does not use Props 3.4, 3.5, 3.8 and 3.10 directly. Thm 3.11 is "proved by combining Prop 3.8 and Prop 3.10 with Polyakov" (p. 21), and the paper gives no proof of its own.

The form actually used is the compact-endpoint form, already stated on the branch as `CitedInputs.Theorem311Compact`:

> For same-rate grafted pairs with isometric collars and irreducible one-node limits,
> c(X_{ℓ,1}) − c(X_{ℓ,0}) → c(X′₁, µ′₁) − c(X′₀, µ′₀), where c = log det*Δ_O − log vol.

Every object in this statement is compact and already defined on the branch (`plumbingStructureConst`, `baseStructureConst`).

The paper's route to it goes through noncompact objects:

1. **Defs 3.1–3.3 and Prop 3.4 [Lu, JoLu1].** These define the relative heat trace of two cusped surfaces with isometric cusps, which includes the continuous-spectrum contribution. Prop 3.4 covers:
   - convergence and ε-independence;
   - the small-t expansion;
   - an O(1) bound for large t;
   - Tr* = O(e^{−t/4}) after the small eigenvalues are removed.
2. **Prop 3.5.** The relative zeta function, its meromorphic continuation, and det*.
3. **Prop 3.8 [JoLu1].** Continuity of det* − sev through hyperbolic degeneration.
4. **Prop 3.10 [JoLu2].** Cusp erasing: for every r, the relative det* of the μ^{(r)} pair equals the difference of the compact determinants. This uses Polyakov for relative determinants (JoLu2 §7).
5. **Thm 3.11** combines 3.8, 3.10 and Polyakov. As review M3 notes, it also needs:
   - sev(X_ℓ) → sev(cusped limit), including eigenvalues tending to ¼ from below;
   - the passage from hyperbolic to grafted metrics.

   The paper never derives either. The printed displays also contain index misprints.

**Sources, from the bibliography.**
- [Lu] Lundelius, Duke 71 (1993), *Asymptotics of the determinant of the Laplacian on hyperbolic surfaces of finite volume*.
- [JoLu1] Duke 80 (1995), *Convergence theorems for relative spectral functions on hyperbolic Riemann surfaces of finite volume*.
- [JoLu2] Duke 84 (1996), *Continuity of hyperbolic spectral theory through metric degeneration*.
- [M] Müller, Math. Nachr. 111 (1983), spectral theory on manifolds with cusps.
- [Wp1] Wolpert, CMP 112 (1987).
- Related work that the papers above build on *(unverified)*: Jorgenson–Lundelius in JFA (1997) on the normalized spectral counting function, Ji, Wolpert, Hejhal.

**Proof structure of the JoLu papers** (from the paper's own summary and from memory; *unverified in detail*):
- heat-kernel convergence on degenerating surfaces, via the parametrix (4.8)–(4.12) with the hyperbolic-cylinder model kernel;
- the maximum principle (Dodziuk) for the cusp integral;
- the spectral expansion of the heat kernel with the continuous part, (1/4π)∫e^{−(¼+r²)t}E(z,½+ir)E(w,½−ir)dr, which needs Eisenstein series for metrics that are only hyperbolic in the cusps (Müller's theory);
- convergence of spectral counting functions near ¼;
- uniform convergence of the relative zeta function in half-planes.

### 1.2 Prerequisites and what exists

| Needed | Mathlib | Branch |
|---|---|---|
| Unbounded self-adjoint operators and their spectral theorem | `LinearPMap.adjoint`, `IsSelfAdjoint` (for `A† = A`), closedness. **No** spectral theorem or functional calculus for unbounded operators. `cfc` is for C*-algebras, i.e. bounded operators. | AtlasPort builds compact-resolvent Hilbert bases by hand (`IntegratedResolventHilbertBasis`), and **only under `[CompactSpace 𝔐]`** |
| Trace class and Hilbert–Schmidt operators, `Tr = ∫ K(x,x)` | **None.** Only the finite-dimensional `LinearMap.trace` (`InnerProductSpace/Trace.lean`). | Compact heat-trace identities exist (`IntegratedHeatDiagonalTrace`, `ChartHeatFiniteTraceAssembly`) |
| Compact self-adjoint spectral theorem | Only finite-dimensional (`InnerProductSpace/Spectrum.lean`) plus Rayleigh quotients | Done by hand in AtlasPort |
| Mellin transform and Γ | `mellin`, `mellin_differentiableAt_of_isBigO_rpow`, `Complex.GammaIntegral` | `ZetaContinuity.derivValue_tendsto` and `IntegratedHeatZetaContinuation` |
| Fuchsian groups, cusps, Eisenstein series for non-arithmetic Γ or for non-hyperbolic interiors, the Selberg trace formula, scattering matrices | `UpperHalfPlane` with its metric (`UpperHalfPlane.dist_eq`), Möbius action, `ModularGroup.fd`, holomorphic Eisenstein series for Γ(N) only. **No** Maass forms, non-holomorphic Eisenstein series, scattering or trace formula. | Cusp *geometry* only (`PlumbingCusp*`, about 25 files) and the hyperbolic-cylinder model kernel (`ModelHeat/HyperbolicPeriodization`, `HyperbolicCylinder*`) |
| Riemann surfaces and moduli | Charted spaces and manifolds; no Riemann-surface theory, Teichmüller theory or moduli | `FiniteHolAtlas`, `LineAtlas`, plumbing `Fiber` |
| Boundary-value problems (Dirichlet Laplacian, DN map) | None | None. Everything is closed-surface. |

### 1.3 Routes

**(a) Faithful JoLu route.** Size XXL: roughly 50–150k lines, 1–3 person-years.

It needs a new noncompact spectral stack:
- a Friedrichs extension;
- a spectral decomposition with continuous spectrum, i.e. Eisenstein series with meromorphic continuation for a general metric that is hyperbolic only in the cusps (Müller 1983, about 90 pages);
- relative traces;
- a maximum principle for heat kernels on complete surfaces.

It then needs both JoLu papers on top of that.

It is research-level in one place: the sev continuity, including eigenvalues → ¼⁻ (M3), is not in the paper. Whether JoLu1 covers it as needed is unverified.

**Not recommended.**

**(b) Compact gluing route (recommended if C3 is ever built).** The compact-endpoint statement only compares compact surfaces. It can be proved without ever forming the cusped limit:

1. **Neck change by Polyakov.** On both pair members, change the grafted hyperbolic collar to the flat-cylinder plumbing metric |dz|²/|z|² on the annulus. The conformal factor is the same on both members, and the anomaly is local, so it cancels in the difference. The branch already has `AtlasScalarPolyakov.polyakov_scalar_atlas` and `AtlasPlumbingPolyakov`. One caveat: c contains log vol, which is not local. Because the anomaly formula is for log det*Δ − log A, it still works in c-form, which is why C3 is stated for c.
2. **BFK / Mayer–Vietoris gluing.** Burghelea–Friedlander–Kappeler, JFA 107 (1992). In 2D:

   det′Δ_X / A_X = det Δ_{X∖Σ, Dir} · det′ N_Σ / ℓ(Σ),

   where N_Σ is the Dirichlet-to-Neumann operator on the cut. Cut X_ℓ at the core circle of the neck and at the boundaries of the marked disks:
   - the collar pieces are identical across the pair and cancel exactly;
   - the Dirichlet determinants of X′ᵢ ∖ (disks) are τ-independent.
3. **The DN maps are conformally invariant in 2D** (Dirichlet energy is), so the flat disk and the half-cylinder have the same DN on the nonzero Fourier modes (|k|).
   - On the neck, the collar DN differs from the disk DN only by an exponentially small error on modes k ≠ 0, and by a rank-one zero-mode term of size ~1/L, where L ~ log(1/|τ|).
   - det(M + εP₀) with dim ker M = 1 is ε·det′M·(an explicit constant) + O(ε²).
   - The divergent log ε depends only on the collar, so it cancels in the pair.
   - The limit is the difference of compact base quantities, which BFK identifies with c(X′₁) − c(X′₀).
4. Literature: Wentworth, *Gluing formulas for determinants of Dolbeault Laplacians on Riemann surfaces* (Comm. Anal. Geom. 2012), and *Precise constants in bosonization formulas* I and II. These follow essentially this programme for plumbing with flat necks, for both functions and line bundles *(unverified: network blocked; titles and abstracts confirmed by search)*.

What makes it attractive:
- no continuous spectrum, no Eisenstein series, no scattering, no sev glue;
- the zero mode is handled by finite-dimensional linear algebra;
- it treats O and S uniformly. For S with the NS twist there is no zero mode, which is even simpler.

What it costs:
- a new **boundary** stack: Dirichlet Laplacians on compact surfaces with smooth boundary, with heat asymptotics including boundary terms;
- the DN map as a first-order elliptic ΨDO on a circle, with its zeta determinant (on the circle, Fourier multipliers suffice, which helps);
- a proof of the BFK formula itself, via a variational formula or Forman/Lee.

Size XL: about 25–50k lines, 6–12 person-months. Risk: BFK's proof and the boundary heat asymptotics are the hard parts. Nothing on the branch helps except the Fourier and circle machinery.

**(c) Direct Duhamel or parametrix on compact X_ℓ with collar subtraction**, mirroring the S-side D4.
- Small t: the collar contributions cancel up to O(e^{−c/t}). This is the same machinery as UniformHeat and D4.
- Large t: the problem is the scalar zero angular mode on the neck. It produces about L eigenvalues of size (πk/L)², whose pair-difference is controlled by base-dependent "scattering lengths". That is effectively the content of (b) or of JoLu, so this route is not cheaper.
- Useful only as a cross-check.

**(d) Avoid O altogether.** No route found.
- J contains ½c_Δ intrinsically.
- Bosonization (det Δ_S ↔ ‖θ‖²(det′Δ/A det Im Ω)^{−1/2}) *is* the statement "J is constant" (C1), so using it would be circular.

**Independence.** C3 via (b) is independent of C1, C2 and C1′. It shares the neck-Polyakov step with M2 r-independence, and could replace part of the C4 pipeline.

---

## 2. C1: Deligne 11.3 (constancy on M_g)

### 2.1 What is used

`GenusLawCurves.C1`: J X depends only on genus X for g ≥ 3.

- Without it the argument only constrains boundary limits. The `B3Counterexample` / `LinearModel` files show that the pair relations alone leave a free constant, and they also allow nonconstant J.
- So constancy is part of the theorem's content, not a technical convenience.
- In J-form, C1 also bundles Thm 1.2 (J = Deligne's a(X) + const, i.e. Faltings, Moret-Bailly and the Mumford isomorphism) and Riemann existence, so that Deligne's moduli statement applies to `LineAtlas` / plumbing surfaces.

### 2.2 Deligne's proof (tex lines 3730–3770)

1. Φ is pluriharmonic (11.1.2). This needs the curvature of the Quillen metric in families (Bismut–Gillet–Soulé; refs [3, 6]) to match the curvature of the Deligne-pairing metrics.
2. Hence a and b are pluriharmonic; b = 0 by Serre duality.
3. H¹(M_g, ℝ) = 0 for every g, so a is the real part of a holomorphic function.
4. For g ≠ 1, 2, M_g has a normal compactification (Satake, via the Torelli map) whose boundary has codimension ≥ 2. By Hartogs the function extends and is therefore constant.

### 2.3 Prerequisites

None of these is in Mathlib or on the branch:
- the moduli space or stack M_g as a complex orbifold;
- the Torelli map and the Satake/Baily–Borel compactification;
- H¹(Mod_g; ℝ) = 0, i.e. finite abelianization of the mapping class group (Mumford, Powell, Harer). Mathlib has `groupCohomology` but no mapping class groups;
- Hartogs extension on normal complex spaces;
- curvature of determinant line bundles in families (BGS, or Belavin–Knizhnik for J).

### 2.4 Alternatives considered

- **Pluriharmonicity plus boundedness at the Deligne–Mumford boundary.**
  - A pluriharmonic J that is bounded near a boundary divisor extends: locally J = α log|t| + Re h(t), and boundedness forces α = 0.
  - With M̄_g compact, this would give constancy for **all** g, including 2.
  - But it still needs M̄_g, the Quillen-curvature theorem, and boundedness of J near *every* boundary stratum, including separating nodes, which the paper never analyses.
  - Not cheaper.
- **Constancy only along the families used.** Not possible. The conclusion is about all X of genus g, and the B3 model shows the analytic pair relations cannot pin it.
- **Honest reduced deliverable.** Prove the *pair relation* as the analytic theorem:

  lim[J(X_{ℓ,1}) − J(X_{ℓ,0})] = J(X′₁) − J(X′₀),

  which is (3.5) + Thm 3.11 + Thm 3.12, and present the genus law as a corollary of cited C1. This is what Jorgenson's paper itself contributes.
- **Better citation target.** Instead of chaining "Deligne 11.3 + Thm 1.2 + Riemann existence", cite the bosonization statement directly: for even S with h⁰ = 0, log det Δ_S + ½c_Δ − log‖θ‖² is a constant c_g. Candidate sources: Fay, Mem. AMS 464 (1992) [F1]; Alvarez-Gaumé–Bost–Moore–Nelson–Vafa, CMP 1987; Bost, Sém. Bourbaki 1987. This removes the dependence on Thm 1.2 and on GAGA for the J-route.
  - *Unverified:* which of these proves genus-only dependence rigorously and for which g. Check [F1]; it is in the paper's bibliography.

**Verdict.** XXL, multi-person-year, and it requires foundational algebraic and complex geometry that Mathlib is years from. **Cite permanently**, as review M5 says.

---

## 3. C2: genus-2 constancy

### 3.1 What is used

`C2`: J is constant on genus 2. Deligne 11.3 excludes g = 2: the complement of M₂ in A₂ is a divisor (products of elliptic curves), so the Satake argument fails. This is a genuine hole in the printed argument (review B3).

### 3.2 What exists

`genusTwo_of_closure`, `c2_of_closure` and `genus_law_of_closure` (`ForwardJorgensonGenusLawCurves.lean:513ff`) are **proved**. Given C1 (at genus 3 only), C1′, and a fixed (2,1) pair p, they derive J = −J(P¹) on admissible genus-2 surfaces, under two hypotheses:
- **(hclose)** Every admissible genus-2 X is the base B₁ of a (3,2) pair whose genus-2 family reparametrizes p.F₁, and whose genus-1 base lies in G₁.
- **(hfib)** The genus-2 fibres of p are eventually admissible.

`closure_without_fibres` shows that (hfib) cannot be dropped.

### 3.3 What remains (the producer side)

1. **A pair producer for an arbitrary genus-2 base X.**
   - Plumb X at two marked points, with the same τ as p.
   - Match the marked-disk metrics with p.B₁. Choose metrics in the conformal class, and use Polyakov / metric independence of J to return to any metric.
   - Supply spin data on X (genus 2: all six even theta-nulls are nonzero on smooth curves, so h⁰ = 0 holds for every even S. This is a C5-type fact).
   - Supply the C3/C4 limits for the (3,2) pair.
2. **Iterated plumbing.** Each fibre `Fiber B τ` of p (genus 2) must itself be a legal base:
   - a `FiniteHolAtlas` with two new marked disks where the metric is fixed;
   - spin data clutched on the fibre;
   - Ω and θ ≠ 0 for small τ. This comes from the Cor 2.3 block asymptotics and the Thm 2.4 limit, using D1b sewing.

   This is the same work as M6/G10 (bases by induction through iterated plumbing).
3. **Uniform analytic hypotheses for C3 and C4 when the base varies.** This is not an issue: each pair is a separate degeneration with a fixed base.

### 3.4 Size and dependencies

- Size L: 8–15k lines, 2–3 person-months.
- Dependencies: `GeometricOneNodePair` (B1), C5 on fibres (Faltings/FRR session plus D1b marking), spin clutching on fibres, spin Polyakov (M7).
- It cannot be done independently. It is a corollary of the pair machinery, so it adds no new *analysis*.

### 3.5 Alternatives

- **R-b (two nodes)** pins J(3) but does not give genus 2 itself.
- **Citing the literature for genus 2.**
  - The constant was later determined for all g, via Gillet–Soulé arithmetic Riemann–Roch plus Bismut–Lebeau, and via Wentworth's bosonization constants. The addendum to Wentworth's gluing paper has a section on Deligne's constant.
  - Whether any of these proves genus-2 constancy *independently* of Deligne's argument is *unverified*, because the network blocked those sources.
  - Worth checking before investing in R-a. If it holds, C2 can join C1 as a citation.

**Recommendation.** Keep C2 as a flagged hypothesis for M0. Discharge it via R-a once the pair producer and iterated plumbing exist.

---

## 4. C1′: genus-1 vanishing on genus-1 plumbing fibres

### 4.1 What is used

J = 0 on the class G₁, which consists of:
- the fibres of the g₀ = 1 family (P¹ plumbed at two points);
- the genus-1 bases of the (2,1) and (3,2) pairs. Under R-a these are again P¹-plumbing fibres.

### 4.2 What exists

- `theorem_8_2` (`ForwardJorgensonGenusOne.lean:102`): `jorgensonGenusOneA a b hb c = 0` for every flat torus and all three even kinds. It is built from explicit Fourier spectra, η, and θ.
- `ForwardTateThetaOneNode.lean`: the Tate nome and period, Ω_T = iT/4π, with θ estimates. Its docstring says the compact quotient C*/q^ℤ is *not* constructed.
- `AtlasScalarPolyakov.polyakov_scalar_atlas` exists.
- **Spin Polyakov does not exist** (M7).

### 4.3 Route (Tate, review M1)

| Step | Size |
|---|---|
| (i) A biholomorphism `Fiber(P¹; 0, ∞; τ) ≅ ℂ/(ℤ + τ′ℤ)` with τ′ = log τ / 2πi. Plumbing P¹ at 0 and ∞ is C*/τ^ℤ, so the map is explicit. | M |
| (ii) Naturality of the AtlasPort determinants (scalar and spin) under biholomorphisms and change of finite atlas. **This is the main hidden cost:** I found no atlas-independence lemma for `complexFibreIntegratedZetaDeterminant`. It should be a unitary-equivalence argument, but it touches the partition, area-density and metric data. | M–L |
| (iii) Metric independence of J: scalar Polyakov (exists), spin Polyakov (j = ½), and the coefficient check that the anomalies cancel in the J combination | M |
| (iv) AtlasPort determinant of the flat torus = the explicit Fourier determinants used by `theorem_8_2`. This is the M8 normalization test. | M |
| (v) Ω of the fibre = τ′ (explicit: dz/z has A-period 2πi and B-period log τ), and matching the characteristic to the kind (zero characteristic ↔ `.diagonal`, NS along A as in the spike) | S–M |

- Total: L, about 4–8k lines, 1–2 person-months.
- Independent of C1, C2 and C3.
- Steps (ii) and (iii) are reused by C2, by M2 r-independence, and by the a(0) test on P¹.

**Recommendation.** Build this first: it is the cheapest of the four and de-risks the shared infrastructure.

---

## 5. The S side (§4), as context for C4

What §4 actually uses:
- Thm 4.1 (heat-kernel convergence via the parametrix (4.8)–(4.12));
- Thm 4.2 (cusp erasing at the heat-kernel level);
- Thm 4.3 (uniform large-time bound from λ₁(X′, S) > 0);
- Def 4.4 and Thm 4.5 (relative S-trace);
- Def 4.6 (relative ζ and det).
The joining step on p. 31 needs r-independence, which the paper does not state for S (M2).

**The spike (`S_CUSP_SPIKE.md`) shows that the S-Laplacian has discrete spectrum on NS cusps.**
- It confirms the paper's S and Codex's clutching are NS.
- Hence:
  - individual cusped S-traces are finite;
  - Def 4.4 and Thm 4.5(a) reduce to differences of individual traces;
  - there is no continuous spectrum or Eisenstein series for S.
- Each cusp adds −(log 2)/(2√(πt)) to the small-t expansion. This cancels in pairs, but it prevents uniform small-t control of *individual* traces.

What remains (Track A):
- D3-S (4.13)/(4.14);
- a compact S-parametrix with uniform Volterra bounds (D4);
- Thm 4.3;
- a minimal cusped S-operator: compact resolvent via an IMS/confinement bound, trace class via Tr = ‖e^{−tΔ/2}‖²_HS. This is M–L, because AtlasPort is compact-only;
- Thm 4.2 and r-independence (M).

Overall XL. The branch already has ≈45k lines of cylinder and spin-collar operators and ≈16k lines of UniformHeat Volterra machinery to build on.

**Possible economy.** The C3(b) gluing route applies verbatim to S, and is easier there because NS has no zero mode. A single "compact gluing" stack could therefore discharge both C4 and C3, replacing the cusped S-operator and the Thm 4.2 / r-independence items.
- This deserves a 1–2 day design spike comparing (Track A remainder) against (BFK stack) before D4 is started in earnest.
- Main risk of that switch: BFK and the boundary heat asymptotics are entirely new infrastructure, whereas Track A reuses the existing UniformHeat and ModelHeat work.

---

## 6. Recommendation

1. **Now (M0):** keep C1 and C3 cited, and keep C2 as a flagged hypothesis.
   - State C1 in bosonization form if [F1] supports it. That drops the hidden dependence on Thm 1.2 and GAGA.
   - State the main analytic theorem also in "pair relation" form, so that a C1-free statement exists.
2. **Build first: C1′ via Tate** (L, 1–2 person-months). It is independent, and it produces spin Polyakov, atlas or biholomorphism naturality, and the M8 torus test, all of which are reused later.
3. **Then C2 via R-a** (L, 2–3 person-months, after `GeometricOneNodePair`, C5 on fibres and iterated plumbing). This removes the only *mathematical gap* in the printed argument that the branch can close.
4. **C4 (the target)** proceeds on Track A. Run a short design spike on whether a compact BFK gluing stack would discharge C4 *and* C3 together.
5. **C3:** cite it. Only if (4) chooses the gluing stack should C3 be built, for an extra 6–12 person-months via route (b). Never build it via JoLu: that is 1–3 person-years, needs Eisenstein series and scattering theory with no Mathlib support, and contains an unproved sev step.
6. **C1:** cite it permanently. It requires moduli spaces, the cohomology of mapping class groups, the Satake compactification, Hartogs, and the curvature of Quillen metrics. All of these are foundational projects far beyond current Mathlib.

**Expected total to remove C1′ and C2:** about 3–5 person-months (roughly 12–23k Lean lines at this branch's density), not counting C5 or C4.

**Research-level or unverified points**
- The sev continuity in Thm 3.11 (M3).
- r-independence for S (M2; a sketch exists).
- Whether the literature proves genus-2 constancy (to verify).
- The exact statements of Fay's and Wentworth's theorems (to verify: arxiv.org and math.umd.edu must be allowed in the session's network settings).

**Web sources found (titles and abstracts only):**
- [Wentworth, Precise constants in bosonization formulas I](https://www.math.umd.edu/~raw/papers/bose.abs.html)
- [Wentworth, Precise constants II, arXiv:1008.2914](https://arxiv.org/abs/1008.2914v1)
- [Wentworth CAG addendum (Deligne's constant)](https://math.umd.edu/~raw/papers/CAG-Addendum.pdf)
- [Wentworth, Asymptotics of determinants from functional integration](https://math.umd.edu/~raw/papers/jmp.abs.html)
- [Jorgenson–Lundelius, normalized spectral counting function (JFA 1997)](https://acnpsearch.tweb-dev.unibo.it/singlejournalindex/9933575)
