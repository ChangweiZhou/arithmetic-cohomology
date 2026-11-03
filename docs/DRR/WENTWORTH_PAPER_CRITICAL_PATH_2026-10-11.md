# Wentworth: paper-level proof roadmap

> Current navigation and verification status: [Wentworth status, 2026-10-12](WENTWORTH_STATUS_2026-10-12.md). The implementation-gate and baseline sections below are the historical roadmap at preparation time; the later checked exterior realization and subsequent source candidates are distinguished in that index.

Updated 2026-10-11. The objective is the actual major theorems, not merely operator models or formulas conditional on bosonization. This roadmap distinguishes checked prerequisites from the remaining geometric and analytic theorems. It is not a claim that a main theorem is complete.

## Primary sources and targets

- **W08:** R. A. Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces. I*, Commun. Math. Phys. 282 (2008), 339–355, [author PDF](https://math.umd.edu/~raw/papers/bose.pdf), DOI [10.1007/s00220-008-0560-z](https://doi.org/10.1007/s00220-008-0560-z). Inspected PDF SHA-256: `9ecdb5a35ddfbf532fe141d54500c197d59cd7914baeb79e37d520efba4645ae`.
- **W12:** *Gluing formulas for determinants of Dolbeault laplacians on Riemann surfaces*, Commun. Anal. Geom. 20 (2012), 455–499, [author PDF](https://math.umd.edu/~raw/papers/det.pdf). This is the insertion/gluing dependency explicitly used by the Addendum.
- **Addendum:** [author PDF](https://math.umd.edu/~raw/papers/CAG-Addendum.pdf), inspected SHA-256 `02ca45543127b5dc87aab54256d22aae881a7ea0d6c058fe2190e269cc6cb2fe`. Citations below use its printed section/proposition numbers and PDF pages.

The primary W08 endpoint is **Theorem 1.3**, p. 340: the actual genus constant in equation (1.1) satisfies

`c_g = (1-g)c_0 + g c_1`,
`c_1 = -8 log(2π)`,
`c_0 = -24 ζ'(-1) + 1 - 6 log(2π) - 2 log 2`.

This concerns the zeta determinant of the actual Arakelov Laplacian and the actual Faltings invariant. Proving the same algebra for a free real parameter called `ζd`, or assuming equation (1.1) with an already chosen `c_g`, does not prove this theorem. The spin-1 identity is W08 equation (1.2), p. 340; its theta/Green/determinant interpretation must also be attached to the original surface.

## The main dependency chain

**Actual exterior boundary problem → W08 Proposition 3.5 → Corollary 3.6 → Proposition 5.1 → Theorem 1.3.**

Two other indispensable branches enter before Proposition 5.1:

1. **BFK gluing (Theorem 1.8) and conformal anomaly (2.3)–(2.4) → Proposition 2.5.**
2. **Plumbing abelian differentials/prime forms (Lemmas 4.9 and 4.18) → uniform Arakelov metric asymptotics (Proposition 4.6) → anomaly asymptotics (Lemma 5.2).**

The proof of Theorem 1.3 additionally uses the delta degeneration result quoted as **Theorem 1.7**, the actual genus-one evaluation, and the determinant/invariant relation (1.1). These are explicit dependencies, not facts supplied by definitions of the desired constant.

### Boundary and determinant branch

- **Lemma 3.3**, pp. 343–344: the inward harmonic continuation expands the boundary norm on its proper domain; its inverse is uniformly bounded. **Lemma 3.4**, p. 344: it preserves constants and the mean-zero splitting. The checked geometric cap energy and mean identities give these estimates for actual smooth exterior fields and their actual trace relation. Missing: realization for arbitrary boundary data and the correct complete boundary spaces.
- **Proposition 3.5**, p. 344: identify the actual exterior Dirichlet-to-Neumann operator by the Fourier transfer formula involving `V`, `T_ε`, `U_ε^-` and `E_R(ε)^-1`. Required: actual Dirichlet realization, normal trace and operator domains, plus the literal harmonic-collar Fourier identities. An abstract positive `Q`, a supplied inverse or a Galerkin identity is not this theorem.
- **Remark 3.1** and **Remark 3.2**, p. 343: the decaying trace-class Fourier terms and the geometric disk identity `ε P_B(ε) = |V|`. Existing genuine circle/disk work supplies the disk side and multiplier infrastructure. Any older one-sided Fourier model must be attached to the two-sided geometric circle, preserving normalization and the real/complex distinction.
- **Corollary 3.6**, p. 345: each stated jump-determinant/length ratio tends to **1/2**. This is the first substantial endpoint of the active boundary route. It additionally needs the actual jump operator, its zero mode, conformal invariance, `ζ_N(0) = -1`, continuity of the regularized determinant under the proved trace-class perturbation, and the determinant of `2|V|`. A norm bound or even Proposition 3.5 alone does not establish this determinant limit.
- **Proposition 2.5**, pp. 342–343: determinant factorization across the plumbing neck. Its proof combines actual scalar BFK gluing, the Polyakov–Alvarez anomaly and small-disk normalization. Neither the BFK identity nor anomaly may be hidden as an unproved geometric field of a structure if the endpoint is described as a re-proof.

### Metric degeneration and final constant

- **Lemma 4.9**, pp. 347–348: analytic plumbing expansions of normalized abelian differentials, with uniform errors and boundary derivative control. The Appendix, pp. 353–354, corrects the relation with earlier plumbing-coordinate expansions. A fixed-surface holomorphic-form basis is only a prerequisite.
- **Lemma 4.18**, pp. 348–350: corresponding uniform prime-form asymptotics, including the cross-component term and derivative bound. Actual periods, theta functions, the prime form and their plumbing variation remain necessary.
- **Proposition 4.6**, pp. 346–350: the conformal factors of the actual Arakelov metrics have the specified logarithmic/Green expansion uniformly up to the shrinking neck, with derivative bound (4.8). A fixed-pole Green function for an arbitrary positive area density is not this degeneration theorem; canonical metric identification and a family are required.
- **Lemma 5.2**, pp. 351–352: evaluate the complete anomaly, including the normal-derivative boundary term (5.8). This term is essential to the constant; omitting it repeats the error discussed in Remark 1.4.
- **Proposition 5.1**, pp. 351–352: obtain the exact constant term `-c_0/6` in the logarithmic determinant degeneration. Its proof uses Proposition 2.5, Corollary 3.6, Lemma 5.2 and the actual Euclidean disk determinant evaluation cited there.
- **Theorem 1.3**, p. 352 proof: compare Proposition 5.1 with Theorem 1.7 and (1.1), obtain the genus recurrence, and use the genus-one base case. Only after these analytic identities are produced can the existing constant arithmetic close this theorem.

## The insertion/Deligne branch

W12 **Theorem 1.1** (p. 456) is the framed, real Alvarez-boundary gluing identity. Its jump operator has order zero and requires the stated regularizer. W12 **Theorem 1.2** (p. 457) gives insertion with the exact `2π` factor when `h¹(L)=0`; **Corollary 1.1** (p. 458) evaluates Fay's constants. These need the actual boundary problem, determinant norms and admissible metrics, not just scalar analogues.

The Addendum then supplies separate endpoints: **Proposition 3.1** (pp. 3–4) treats insertion for `K → K(q)` through a family and the small-eigenvalue limit; **Proposition 3.3** (pp. 4–5) identifies the Deligne constant through repeated insertion. Equations **(10), (15), (19)** record the resulting constants. **Lemma 4.1** (p. 6) and §4 compare normalization conventions. Existing scalar scaling/telescoping algebra is reusable only after the actual metric and determinant identities are proved.

Two printed discrepancies must remain explicit: Addendum (9)'s positive square-root expression requires `λ^-1/2`, as its preceding squared identity shows; Proposition 3.3's proof gives `a(g)+c_g+4(g+1)log(2π)=0`, without the extra printed `π`. The old W08 Remark 1.5 convention is not silently identified with Addendum Definition 3.2.

## What is actually available

Published Wentworth head before this roadmap: `989c515b82fc777606739677d70c110c2dc48fb3`.

- `WentworthCircleFourier`, `WentworthCircleAbsDGraph`, `WentworthCircleWeakDomain`: genuine probability-Haar circle L², two-sided Fourier modes and actual maximal/weak derivative domains.
- `WentworthSmoothDiskDtN`, `WentworthDiskFourierField`, `WentworthDiskRadialLimit`: actual smooth disk DtN and Poisson extension/radial convergence.
- `WentworthAnnulusGreen`, `WentworthBilinearDiskGreen`, `WentworthCollarL2Estimate`, `WentworthCollarMean`, `WentworthDiskMeanConservation`: literal geometric Green identities and collar estimates.
- `WentworthCircleTraceLinear`: real linearity of the genuine quotient-circle trace; the latest published slice has four standard-only recursive axiom reports.
- A separately checked cap/continuation packet constructs the original smooth real harmonic exterior space, its trace graph, the bounded actual-range restriction, and its unique extension to that range's closure. It has 45 successful checks and 64 standard-only reports. Its exact source union contains 326 modules (307 input entries plus checked-root snapshots, deduplicated). This commit publishes its 36 checked Wentworth consumer/audit sources and 18 exact dependencies already published in Faltings Green closure `e20e777df1ed7b621f1e1ac2bf989474201eba7b`; it is not a proof of full boundary solvability. See [the source-matched receipt](../../verification/wentworth-actual-exterior-continuation-20261011/receipt.json).
- `WentworthConstants_Bosonization` explicitly takes the analytic bosonization relation as a hypothesis. `WentworthGreenHilbertLaxMilgram` explicitly leaves the geometric PDE attachment open. These are reusable lemmas, not completed paper theorems.
- Existing heat/zeta/determinant infrastructure does not by itself identify the Arakelov Laplacian, prove the gluing/anomaly identities or supply their degeneration constants.

## Immediate implementation gate: actual exterior realization

The next work is tied to Proposition 3.5 and ultimately Corollary 3.6, rather than further generic closure lemmas.

1. In the existing **actual global closed-dbar Hilbert graph**, define the closed variation subspace by requiring its genuine scalar-area L² input to vanish a.e. on a smaller coordinate disk. Construct the energy minimizer for a prescribed original smooth scalar by projection onto the closed derivative range. Prove the literal variational equation. No abstract coercivity, arbitrary `Q` or assumed Dirichlet solution is an input.
2. Convert that variational equation to the original local weak harmonic equation outside the smaller disk; apply actual interior regularity. The existing compact exterior extension then yields a globally smooth scalar harmonic near the target exterior.
3. Prove the radial Sobolev trace estimate and approximation as the smaller disk tends to the target circle. This must establish density in **real-valued** boundary L² first. Our current real trace range, viewed inside complex L², cannot be dense in the entire complex space. Complexify only after the real result.
4. Construct and identify the actual exterior DtN/normal trace on its genuine domain. Derive Proposition 3.5, attach the trace-class bounds, and proceed to the actual determinant limit in Corollary 3.6.

The inward continuation `E` is unbounded and has a proper continuation domain; do not turn its informal all-L² notation into an everywhere-defined map. The bounded inverse-direction restriction `E^-1` is the object being realized. None of these implementation steps is assigned an invented paper theorem number.

## Verification and publication boundaries

Every claimed new theorem must carry a final source-matched Lean check and recursive axiom report permitting only `propext`, `Classical.choice`, and `Quot.sound`. Focused source checks are not a whole-repository build. Work uses the pinned Lean 4.28.0/Mathlib runtime, one compiler thread, the shared exclusive lane, 6500 MB and 180 seconds per source. No hosted CI is requested. Publication is limited to the canonical Wentworth branch and the exact required, source-matched dependency slice; unrelated main-branch packages are excluded.
