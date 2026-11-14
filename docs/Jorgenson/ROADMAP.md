# Jorgenson 2019 / Deligne 11.4: roadmap of what remains (2026-10-30)

**Ownership (2026-10-30):** Codex is out of tokens, so the Claude session has taken over the whole
branch, including `Degeneration/` (D1b, D2, D4, D5, D6 and the spin part of D3). In the table in §6,
"Codex" in the Owner column now means "Claude (formerly Codex)". Item 0 is resolved. The Faltings and
Mumford collaborators keep their branches.

This file is a scoping report produced from the paper (read in full) and spot checks of the Lean
source. ## M0 status (2026-10-31)

**Use `jorgenson_theorem_3_13_M0_noP1` / `jorgenson_theorem_3_13_M0'_noP1`**, in
`ForwardJorgensonM0P1.lean`. The original `jorgenson_theorem_3_13_M0`, in
`ForwardJorgensonM0.lean`, takes a `P1Normalization` hypothesis that is contradictory
(`not_P1Normalization`). Its `conformal` field equates whole metric structures, which fails off the
chart targets. So that theorem is vacuous.

The `_noP1` versions prove the P¹ step outright, through `P1NormalizationOnTargets`. Their
remaining hypotheses are: `SupplyOfPairs`, `FayBaseData`, `LowGenusModels`, `CitedDeligne`,
`CitedJoLu`, `CitedTheta`, and `GluingC4` or `GluingGate`. A consistency critic of these remaining
hypotheses is running.

## Progress log (2026-10-31)

All items below are committed, with receipts. Every audit shows only `propext`, `Classical.choice`
and `Quot.sound`.

**Phase 0 and normalization**
- Curve-dependent genus law (`ForwardJorgensonGenusLawCurves`). It includes the B3 counterexample
  and the R-a closure.
- `paperJ` with the explicit factor 4 (`Surface/PaperJ*`).
- J(flat torus) = 0 and J(P¹) = a(0), both unconditional (`PaperJTorusSpectrum*`,
  `PaperJP1Spectrum*`).
- Cited inputs C3/C4 stated as concrete Props (`ForwardJorgensonCitedInputs`).
- Misprints recorded.

**Analytic tools on `LineAtlas`**
- Atlas, partition and biholomorphism independence of the ζ-invariants (`Surface/AtlasIndependence*`).
- Spin Polyakov (`Surface/SpinPolyakov*`) with the Hodge-star step proved (`Surface/HodgeStar*`).
- Metric independence of J.
- Zero-mode invariance: zero modes = holomorphic sections (`Surface/ZeroModeInvariance*`).
- ζ(0) normalization bridge by locality, plus the Laplacian chain rule (`Surface/ZetaZeroGenus*`).

**C1′ (genus-1 vanishing) is DONE for the Tate fibres** (`tate_plumbingPaperJ_eq_zero_uncond`).
It is built from:
- the Tate biholomorphism (`Degeneration/TatePlumbing*`);
- the spin identification (`TateSpin*`);
- `TateGenusOne*`.

**D6 anti-vacuity skeleton**
- `GeometricOneNodePair` / `toOneNodePair` (`Degeneration/GeometricPairOneNode`).
- `toThetaOneNodePair` (`ForwardJorgensonThetaBridge`).

**C2 (genus-2 constancy), iterated plumbing.** Fibres can serve as bases, and the closure clause
`hclose` is proved (`Degeneration/IteratedPlumbingBase`).

**C5 (theta package)** vendored from the Faltings session (`RequestProject/Theta/**`), with bridge
lemmas.

**Gluing route for C3/C4**
- G0 complete:
  - NS-cylinder DtN blocks;
  - double-difference ζ identity;
  - flat necks and capped bases;
  - pair-Polyakov gates.
- A convex replacement cap (the original cap is not convex), with new gates (`Gluing/GateCleanup*`).
- Krein formula and nuclear-operator library (`Gluing/KreinForm`, `NuclearOperators`).
- Krein on the AtlasPort form, the circle trace space, and Tr(G − G_D) = Laplace transform of
  θ − θ_D (`Gluing/KreinAtlas*`, `KreinHeat`).
- In progress:
  - the AtlasPort neck trace map γ;
  - the cap Lichnerowicz bound b_ν ≥ 0;
  - h⁰(S) = 0 on fibres via θ (Thm 2.4 + SpinThetaVanishing).

**Remaining on the critical path to M0 / C4:**
- the trace map γ, then the Dirichlet operator and its spectrum on ker γ;
- the DtN analysis giving the double-difference limit `hdd` (B6);
- the fibre and base Fay data (hpos/htheta, marking/characteristic identification);
- the Faltings T2+ proofs (`SpinThetaVanishing`, `GenusEqMarkingCard`).

## Joint decisions (2026-10-30)

Agreed with the Deligne–Mumford session (`codex/mumford-branch`) and the Faltings/FRR session
(`claude/gifted-allen-66nogn`), at the user's direction. They supersede the parts of the plan below
that conflict with them.

1. **Thm 3.13 is proved for the analytic invariant J** of Thm 1.2:

       J(X) = 4[log det Δ_S + ½ c_Δ(X) − log‖θ‖²(0,Ω)],

   on `FiniteHolAtlas`/`LineAtlas` surfaces, i.e. plumbing fibres.

   - "Deligne's a(X_σ) = J(X_σ)" is a separate **bridge track** on X_σ (Track C), and it is not on
     the ★ path. It runs from `MumfordNormData` with actual quantities to
     `theorem_11_4_constant`.
   - Φ is **not** ported to abstract surfaces.
   - The Mumford isomorphism for g ≥ 2 is a permanent named hypothesis on the Mumford branch. Our
     hypotheses import its published interface once it is pushed, so the two sides do not diverge.
2. **Cited inputs are stated as named Props about concrete objects.** The first target is an
   honest conditional Thm 3.13, milestone M0 of `ROADMAP_REVIEW.md` §5. The cited inputs are:
   - **C1:** Deligne 11.3, constancy of a on M_g for g ≥ 3, together with Thm 1.2 and Riemann
     existence.
   - **C2:** genus-2 constancy, a separate flagged hypothesis. The printed argument leaves it open
     (review B3).
   - **C1′:** genus-1 vanishing on genus-1 plumbing fibres, unless review M1 is done.
   - **C3:** Jorgenson–Lundelius O-relative theory (Thm 3.11), in compact-endpoint form.
   - **C5:** classical facts on the bases: the bilinear relations, Riemann vanishing and the genus.

   Whether the Faltings branch takes on any of C5 is pending its user's decision. Its detailed
   infrastructure inventory (`Archimedean/ThetaFamily`) is expected.
3. **Anti-vacuity rule (review B1).** No milestone may be met by inhabiting `OneNodeDegeneration`
   or `MumfordNormData` with free data. D6 is accepted only through a `GeometricOneNodePair` whose
   map `toOneNodeDegeneration` has every analytic field `rfl`-equal to a named concrete
   definition.
4. **Normalization (review M8).** The factor between the branch's operators and the paper's is
   exactly 4. `paperJ` carries the explicit `4 •`. The numeric tests J(flat torus) =
   `jorgensonGenusOneA` and J(P¹) = Def 1.3 come before any D4 work.

### Adopted plan for the cited inputs (2026-10-31)

Adopted by the user from `FEASIBILITY_CITED_INPUTS.md`. It refines decision 2 above.

| Input | Decision | Route | Est. size |
|---|---|---|---|
| C1 (Deligne 11.3) | **Cite permanently** | None cheaper exists. It needs pluriharmonicity of J, H¹(M_g,ℝ) = 0 and a compactification of M_g | — |
| C3 (Jorgenson–Lundelius, Thm 3.11) | **Cite for M0** (`CitedInputs.Theorem311Compact`) | Build only via the compact gluing route (see below), and only if that stack is also chosen for C4 | 6–12 person-months |
| C2 (genus-2 constancy) | **Flagged hypothesis now; build second** | Iterated-plumbing closure. The Lean side is proved (`genusTwo_of_closure`, `c2_of_closure`, `genus_law_of_closure`); the producer side is missing | 2–3 person-months |
| C1′ (genus-1 vanishing on fibres) | **Build first** | Tate presentation plus the existing `theorem_8_2` | 1–2 person-months |

**Order:**

1. M0 with C1 and C3 cited and C2 flagged.
2. Build C1′.
3. Build C2 via the closure.
4. Continue C4 (the S side).
5. Build C3 only via the gluing route, and only if C4 uses the same stack.

**C1′ work items.** These are reused by C2, by S r-independence and by the P¹ test.

- An explicit biholomorphism from the P¹-plumbing fibre to ℂ/(ℤ+τ′ℤ), with τ′ = log τ/2πi.
- **Atlas independence** of the AtlasPort ζ-determinant under biholomorphism and change of atlas. This is the hidden cost; no lemma exists yet.
- Spin (j = ½) Polyakov on `LineAtlas`. The scalar version, `polyakov_scalar_atlas`, exists.
- The AtlasPort flat-torus determinant equals the explicit Fourier/Kronecker one (the normalization test).
- Matching the period τ′ and the spin characteristic with the `theorem_8_2` kinds.

**C2 prerequisites.**

- A `GeometricOneNodePair` producer.
- C5 on fibres (the Faltings theta package).
- Spin data on fibres.
- Spin Polyakov.
- Plumbing an arbitrary genus-2 surface into genus 3 at the same rate as a fixed (2,1) pair.
- Fibres usable as bases (review M6).

Before building C2, check whether the later literature (Gillet–Soulé, Wentworth) proves genus-2 constancy on its own. If it does, cite it instead.

**The C3/C4 gluing route** (no cusps, no continuous spectrum):

1. Use Polyakov to replace the hyperbolic collar by a flat cylinder. The change cancels between the two members of a pair.
2. Cut along the neck with the Burghelea–Friedlander–Kappeler gluing formula.
3. The Dirichlet-to-Neumann map is conformally invariant in 2D, so the long neck contributes only a rank-one term of order 1/log(1/|τ|).
4. Its divergence is identical for both members and cancels.

The route needs a new stack for surfaces with boundary: Dirichlet problems, the gluing formula, and heat asymptotics with boundary terms. That stack also proves C4 for S.

**Action before D4 work proper:** a 1–2 day design spike comparing this gluing stack with the cusped-S route (D3-S, D4, Thm 4.3, a minimal cusped S-operator, Thm 4.2, r-independence). The spin S-spectrum on cusps is discrete (Track A spike), which removes Def 4.4, Thm 4.5(a) and the continuous spectrum for S.

**Additional statements.**

- State the C1-free *pair-relation theorem*, lim[J(X_{ℓ,1}) − J(X_{ℓ,0})] = J(X′₁) − J(X′₀). It is the paper's actual analytic contribution, and is a natural intermediate milestone.
- Consider citing the bosonization statement directly (Fay [F1], Alvarez-Gaumé–Bost–Moore–Nelson–Vafa, Bost) in C1, which would remove the hidden dependence on Thm 1.2 and on Riemann existence. Which source proves it rigorously is unverified.

**Unverified.** These need arxiv.org and math.umd.edu, which the environment's network policy currently blocks:

- the exact content of JoLu1/JoLu2, Lundelius, Fay [F1] and Wentworth's gluing papers;
- the small-eigenvalue continuity needed for C3;
- S r-independence.

### C3/C4 route decision (2026-10-31, design spike `DESIGN_SPIKE_C3C4.md`)

**Gluing route (B) is adopted, in its "double-difference" form.**

What it does:
1. Polyakov makes the fibre necks flat and puts a flat-cylinder-plus-convex-cap metric on the base marked disks. Both conformal changes cancel in the pair difference, because the same-rate pairs have matched disks and a common τ.
2. C4 is then the statement that [fib₁ − fib₀] − [cap₁ − cap₀] of log det(Δ_S) → 0.
3. At fixed τ, the two-term heat coefficients cancel and the Krein formula G − G_D = P R⁻¹ P* applies. This leaves T(λ) = Σ ± Tr(R⁻¹ R′) of summed Dirichlet-to-Neumann maps.
4. The limit uses explicit Fourier formulas on the flat NS cylinder:
   - annulus blocks are O(κ e^{−κL}) per mode;
   - the cap reflection is ≤ e^{−2κT}, by a Lichnerowicz positivity bound;
   - uniform invertibility comes from h⁰(X, S) = 0.

What it avoids: Dirichlet ζ-determinants, the DtN determinant, BFK constants, boundary heat asymptotics and uniform-in-ℓ heat-kernel bounds.

**Size.** C4 is about 6–9 person-months. C3 (scalar) is +1–1.5 person-months, so C3 can also be built. No research-level gaps were found.

**Corrections to the gluing paragraph above:**
- DtN conformal invariance holds for the scalar Laplacian only. For S, the Polyakov step to a flat neck is essential.
- For NS spin there is no zero mode, so the neck correction is O(L e^{−L/2}) rather than rank-one 1/log.
- For S the half-cylinder DtN is not the disk DtN, hence the capped-cylinder comparison.

**Status of earlier work:**
- The cusp route (A) is frozen.
- D3-S/D4 and `ModelHeat/Spin*` are kept as fallback H2 (comparison with the separating plumbing of Xᵢ to two spheres).
- The main risk named in the spike, `SpinHodgeStar`, is now proved for spin lines (`Surface/HodgeStar*.lean`, 4a826ad0c).

**First milestone G0** (new directory `RequestProject/Jorgenson/Gluing/`; exact signatures in the spike, §6):
- `NSCylinderDtN.lean`: explicit annulus and cap DtN blocks and their bounds, plus the scalar ν = 0 block.
- `DoubleDifferenceZeta.lean`: the double difference of `twoTermZetaDerivativeValue` equals ∫ D(t)/t when the coefficients cancel.
- `FlatNeckMetric.lean`: the flat-neck and capped-base metrics and their spin log-dets, with identical neck data under `MatchedMarkedDisks`.
- `PairPolyakov.lean`: locality of `spinLocal`, and the gate theorem `theorem312Compact_of_flatCapDoubleDifference`.

**After G0:**
- the abstract Krein lemma;
- a minimal nuclear-operator library (Mathlib has none);
- collar Fourier/Dirichlet-operator analysis;
- transport of AtlasPort objects between `Fiber B τ` and X.

### Cross-branch interfaces (agreed 2026-10-30, after the external audit)

These were agreed with both other sessions after the external audit.

- **Determinant line and canonical maps.**
  - Producer: the Deligne–Mumford session (`codex/mumford-branch`).
  - After its drr merge lands, it will publish the Mumford interface in Faltings' form on
    `LCIProjectiveFlatRelativeCurve`, with fixed O(Δ)/δ_p signs, plus the relative-duality Prop for
    omegaAdj.
  - Our M0 Mumford/RR hypotheses must import that interface rather than restate it.
  - The DRR field a_g = (1−g)a₀ stays open, documented as "Jorgenson Thm 3.13 (pending)", for our
    Thm 3.13 to discharge.
- **Dualizing line and pairing metrics.**
  - Producer: the Faltings/FRR session (`claude/gifted-allen-66nogn`), via `ArakelovOmegaMetric`
    and `OmegaAdmissible` (`rr/FaltingsIfaceOmegaMetric.lean`) and `ArakelovPairingSpec`
    (`rr/FaltingsIfacePairing.lean`).
  - μ_Ar on X_σ is their milestone M3 (`Archimedean/ComplexFibreArakelovAreaDensity.lean`, as a
    `ComplexFibreSmoothAreaDensity`), not yet started.
  - Our Track C consumers code against these names.
- **Quillen normalization and the universal defect.**
  - Producer: this branch. The convention is ‖·‖_{L²}·det′^{−1/2} on det H⁰ ⊗ (det H¹)⁻¹, and the
    conversion to det′^{+1/2} is `deligneTorsionNorm_eq_spectralNorm_mul`.
- **Normalization acceptance test (audit §5.4).**
  - One neutral, non-module test file owned by the Deligne session.
  - Each branch contributes a proved conversion lemma from its own convention:
    - ours: det′^{−1/2} and the factor 4;
    - Deligne's: algebraic Res without 2πi, and `detSESK` Koszul signs;
    - Faltings': (i/2)∫ω∧η̄ versus 1/2π, deg Ô_K = 0, and ½ log|d_K|.
  - No constant may absorb a mismatch.
- **Faltings infrastructure inventory (2026-10-30).** Everything below is on X_σ only, and most of
  it is unbuilt source.
  - **Exists:**
    - the period lattice (rank 2g);
    - a holomorphic Abel map into a compact torus;
    - the Bergman density (mass 1; positivity not proved);
    - analytic genus, i.e. dim H¹(O) = dim H⁰(Ω¹);
    - analytic Serre duality;
    - the Green function for any area density (built);
    - connectedness of X_σ (built).
  - **Exists nowhere on any branch:** a g×g period matrix Ω, a symplectic basis, the bilinear
    relations, θ(z,Ω), the theta divisor, Riemann vanishing, Riemann existence/GAGA, and Faltings'
    λ-metric and δ.
  - **Consequence for C5:** our closest source of Ω is Codex's D1b sewing on plumbing fibres. The
    agreed direction is to state abstract results on `FiniteHolAtlas` and have the Faltings session
    instantiate them on X_σ via `FiniteHolAtlas.ofComplexFibre`, rather than porting its files.
- **C5 statement names: theta T0, built on `claude/gifted-allen-66nogn` (2026-10-31).**
  - Namespace `ArithCoh.Theta`, in `RequestProject/Theta/Core/{Sections,Marking,Statements}.lean`.
  - The six interface files are vendored byte-identically from `8d3760cf7`.
  - Sections:
    - `LineCocycle.h0` and `LineAtlas.h0`: junk-free ker ∂̄.
    - `holForms` and `genus`.
    - `holForms_eq_inf`, which equals our `differentialSpace` ⊓ junk-free.
  - Marking:
    - `EmbeddedLoop`: immersed, C¹ and injective.
    - `SymplecticMarking S κ`.
    - `periodMatrix`.
  - Statements:
    - `RiemannBilinear`, `GenusEqMarkingCard`.
    - `SpinData`, `IsSpinCharacteristic` and `SpinThetaVanishing` (h⁰ = 0 ↔ θ[ε](0, Ω) ≠ 0).
  - These are statements only; the proofs start at T2. T1 (θ itself) is proved.
  - Our side, at the next integration:
    - vendor these files;
    - instantiate `GenusLawCurves.genus` with `ArithCoh.Theta.genus`;
    - restate C5 with these exact Props;
    - smooth Codex's B_{g+1} crossing cycle into an `EmbeddedLoop`.
- **ChainMarking layer (Faltings session, `claude/gifted-allen-66nogn`, b569b3363).**
  - File: `Theta/Surface/MarkingChainCompat.lean`. It adds `ChainMarking`, `toChainMarking`, and
    equivalence lemmas for periodMatrix, RiemannBilinear, GenusEqMarkingCard, IsSpinCharacteristic
    and SpinThetaVanishing.
  - Caveat 1: the chain spin Props need an embedded representative of each loop
    (`ChartLoop.IsEmbedded`). So the fibre spin characteristic still needs B_{g+1} embedded.
  - Caveat 2: card = genus needs `NondegChainMarking` or `GenusEqMarkingCard`, because bare
    marking axioms admit null loops.
  - To do: re-vendor this file.
- `codex/faltings-branch` is frozen. The Faltings/FRR session is the single Faltings owner.

**Read `ROADMAP_REVIEW.md` first.** An independent critic review (2026-10-30) confirmed 21 of 23 factual
claims below. It found three blockers in the plan:

- **B1.** `OneNodeDegeneration` and `MumfordNormData` can be inhabited by constants, so "inhabit them"
  is not a meaningful milestone.
- **B2.** For G8, restate Thm 3.13 for the analytic invariant J of Thm 1.2 instead of porting Φ.
- **B3.** The g = 2 repair below leaves a free constant.

It also proposes a revised critical path, with Phase 0 and the conditional milestone M0. Where the
two documents disagree, the review takes precedence until this file is revised.

Worktree `/home/user/jorgenson`, branch `jorgenson/branch` @ `64ad23dcc`. Read-only review.
Primary source: the 30 May 2019 PDF (49 pp.), read in full. Lean was spot-checked by grep and by reading the source.
Codex delta since `71793201`: 135 commits (all by Pencilbard), +2961 files, of which 499 are in `Degeneration/`.
The same delta also integrates collaborator packets: `OmegaAdjKaehler/` (55 files), `Faltings/Calculus/Actual*`,
`RelativeCanonical/*` and `Vasiu/ModuleLocalHom*`.

## 0. Headline findings

1. **Every top-level theorem is an implication between real numbers with an abstract constant.**
   - `GenusLaw.theorem_3_13 (A : ℕ → ℝ)`, `Deligne11.theorem_11_4_constant (aJ : ℕ → ℝ)`, `Theorem12.MumfordNormData`,
     `ZetaContinuity.theorem_3_11/3_12` and `Section7.*` take their quantities as free reals or functions.
   - **No Lean term is Deligne's a(g).** Nothing links `A` to the Riemann–Roch isometry defect Φ. The closest object is
     `ActualLineData.phi` in `ForwardDeligneMetricIndependence.lean`, and it is defined only on X_σ, the complex fibre of an
     arithmetic curve.
   - The A-side and the analytic side meet only through fields of `OneNodeDegeneration`.
   - Nothing on the branch inhabits `OneNodeDegeneration`, `MumfordNormData` or `ZetaContinuity.UniformControl`
     (grep: the only uses are in `ForwardJorgensonGenusLaw.lean`, `ForwardDeligneTheorem11.lean` and the audit).
2. **The X_σ versus plumbing-fibre split is the deepest structural gap.**
   - Deligne's Φ, Thm 1.2 inputs (Faltings, Moret-Bailly, the Mumford isomorphism) and the omegaAdj/Kähler isomorphism all
     live on X_σ. X_σ is the complex fibre of `C : ProjectiveFlatRelativeCurve K` over a number field.
   - The degenerating families are Codex's `Plumbing.Fiber B τ`. These are analytic surfaces glued from an arbitrary
     charted base, and in general they are not X_σ of anything.
   - Thm 3.13 needs Thm 1.2 to hold on every member of the family and on its normalization. So either Φ and Thm 1.2 must be
     ported to `LineAtlas`/`FiniteHolAtlas` surfaces, or a GAGA-type bridge to algebraic curves over ℂ is needed. Neither has
     been started.
3. **Constancy of a(X) over M_g has no Lean counterpart and has not been started.**
   - This is Deligne 11.3: H¹(M_g,ℝ)=0, plus a normal compactification whose boundary has codimension ≥2.
   - Typing `A : ℕ → ℝ` silently assumes constancy. Deligne proves it only for **g ≠ 1, 2**.
   - g = 1 is covered pointwise by `theorem_8_2`.
   - g = 2 is a genuine hole in the printed proof as formalized. It can be repaired with a small lemma: run
     `adjacent_difference` with a curve-dependent a, fix a genus-2 family degenerating to a nodal genus-1 curve, and pair it
     with arbitrary genus-2 normalizations X₁′ of genus-3 families. That gives a(X₁′) = a(3) − lim a(X₀,ℓ), which is
     independent of X₁′.
4. **Codex's analytic work is large and real, but none of it reaches a consumer of Thm 3.11/3.12 yet.**
   - Done: D1, conditional D1b (`OneNodePeriods`), and D2/D3 on the infinite model cylinder plus the compact plumbing spin
     operator and heat semigroup.
   - Missing: D4 (compact relative heat trace and `UniformControl`), D5 (cusp/relative spectral theory, Props 3.4/3.5/3.8/3.10,
     Thms 4.2/4.5) and D6. These are the bulk of the work.
5. **CODEX_STATUS.md line ~1498 claims a "Full Jorgenson takeover".**
   - It says Codex "now owns the entire Jorgenson branch, including the former Claude-owned D3 and analytic Deligne lanes",
     citing a user instruction.
   - This conflicts with the split in the caller's prompt and in `CODEX_ASSIGNMENT.md`. It needs to be reconciled with the
     user before more work is assigned.
6. **(4.13)/(4.14) mismatch** (§5 below). `conjKernel_sub_le` is not (4.14). It is a near-diagonal small-time estimate
   against the free kernel, which is close to the paper's unnumbered O(e^{-a/t}) statement. Both ModelHeat results are
   scalar, while the paper's kernels are for S.

---

## 1. Paper inventory and Lean status (every numbered item)

Classes: **a** = proved and matching; **b** = partial or conditional; **c** = not started or no counterpart;
**d** = another branch or party; **n/n** = not needed for Thm 3.13.

| Paper item | Lean | Cl. | Notes |
|---|---|---|---|
| (0.1)–(0.3) det H, ⟨L,M⟩, IC₂ | Mumford/Deligne branch; `ForwardDeligneIC2*` (analytic §10) | b/d | |
| (0.4) Deligne isomorphism | `codex/mumford-branch` (RR iso 9.9) | d | |
| (0.5)–(0.8) ζ, det*, Quillen norm | X_σ: `complexFibreIntegrated{SpectralZeta,ZetaDeterminant}`; any `LineAtlas`: `Surface/AtlasPort/*`; plumbing scalar: `plumbingZetaDeterminant` (`Surface/AtlasPlumbing.lean`) | a (scalar), b (spin on plumbing: not instantiated) | Quillen-norm convention: the spectral norm ‖·‖_{L²}·det′^{-1/2} (PAPER_STATUS). Codex's "convention gate" (CODEX_STATUS 2026-10-29) disputes that the two norms are dual. |
| (0.9) exp(r a + b deg), b = 0 | `Deligne11.deligne_11_2`, `deligne_11_2_actual`; Codex `DelignePicardRankReduction.rank_only` (strictly stronger: whole Pic, no degree factorization) | b | Duplicate: Codex's version supersedes the Claude one in scope |
| Thm 3.13 (stated in intro) | `GenusLaw.theorem_3_13` | b | §2 below |
| (0.10)–(0.11), Thm 6.3 | `theorem_6_3_unconditional`, `jorgensonA0_unconditional`, `a0_eq_six_cDeltaC_Ar_unconditional` | a | |
| (1.1)–(1.5) | inner product, θ-norm `Theta.thetaNormSq`, structure constant | a | |
| Prop 1.1 Polyakov | X_σ: `polyakov_surface_curvature_unconditional`, `polyakov_scalar_unconditional` (needs X_σ connected); plumbing scalar: `plumbing_polyakov_scalar` (`Surface/AtlasPlumbingPolyakov.lean`) | a/b | The j = ½ spin case on plumbing fibres is not instantiated. The curvature form holds for any (L,H), so this is an S-sized task. |
| Thm 1.2, (1.6)–(1.14) | `Theorem12.MumfordNormData.theorem_1_2` (all inputs are fields) | b/d | No inhabitant. (1.7)–(1.10) Faltings and Moret-Bailly belong to the Faltings branch; the Deligne factor to Mumford plus Claude §11. The printed (1.13) exponent is corrected to −1/2. The extension to h⁰(S) > 0 ([Sa] pp. 463–464) is not formalized. |
| Def 1.3 | `deligneA0Jorgenson` (round-sphere model) | a | Model operator; it is not the AtlasPort operator on a P¹ atlas (normalization glue, §4) |
| §2 degenerating family, (2.1)–(2.3) | D1 `Plumbing.Fiber`, `PlumbingTotalFamily` | a (nonseparating); c (separating (2.1)/(2.2)) | Only the nonseparating case (2.3) is needed. Identifying the whole fibre of `PlumbingTotalFamily` with `Fiber` is open (its own header says so). |
| Prop 2.1 (separating) | none | c, n/n | |
| Prop 2.2 (Fay) | `FayActualOneNodePeriods.oneNodePeriods : Theta.OneNodePeriods ι` | b | Conditional on fixed-base `NormalizedSeedCollection` and `FixedBPeriodData`; holds only along a sequence; no symplectic marking (§3.1) |
| Cor 2.3, Thm 2.4 | `Theta.OneNodePeriods.corollary_2_3`, `.theorem_2_4`; actual: `actual_inverse_imaginary_det_limit`, `actual_theta_norm_limit` | a (given periods) | One node only (the printed Thm 2.4 is multi-node; one node suffices). Printed log 2 corrected to ½ log 2. |
| (2.4) volume bound, "hyperbolic near nodes", compact limit | Codex `exists_normalization_area_comparison`, `PlumbingCuspGlobalMetric`, `PlumbingGraftedCuspLimit`, `PlumbingActualMetricFamilyLimit` | b | Printed ε/2 vs ε convention: Codex proves a concrete obstruction (`PlumbingPrintedCutoffObstruction`); the construction uses disjoint regions. Open as a convention-alignment question. |
| (3.1)–(3.4) heat kernel and zeta | AtlasPort heat trace and Mellin | a (compact) | |
| Defs 3.1–3.3 (cusp metric, small eigenvalue, relative trace) | none | c | Def 3.1's local cusp density is in `PlumbingSmoothCuspModel`/`PlumbingCuspLimit` (geometry only) |
| Prop 3.4, Prop 3.5 | none (only implicit in `theorem_3_11`) | c | |
| Lemma 3.6 | `Collar.lemma_3_6_ratio`; actual: `Plumbing.graftedCoreLength_lemma_3_6` | a (grafted metric) | Exact shape of `OneNodeDegeneration.lemma36₁`. For the grafted metric, not the uniformizing one (accepted per the HOSTILE audit). |
| Def 3.7 same rate | implicit (common ℓ in `OneNodeDegeneration`) | b | |
| Prop 3.8 | hypothesis `prop38` of `ZetaContinuity.theorem_3_11` | c | |
| Def 3.9 cusp erasing; Prop 3.10 | hypothesis `prop310`; no μ_ncpt^{(r)} family anywhere (grep "eras" finds nothing) | c | |
| Thm 3.11 | `ZetaContinuity.theorem_3_11` (deduction) | b | Output shape differs from the consumer (§4, G1) |
| Thm 3.12 | `ZetaContinuity.theorem_3_12` (deduction from `UniformControl`) | b | §4, G2 |
| (3.5), (3.6), Thm 3.13 proof | `theta_difference_tendsto`, `adjacent_difference`, `linear_of_second_difference`, `theorem_3_13` | a (as deduction) | Printed (3.5) is missing "=" |
| (4.1) compact kernel on X′ | AtlasPort heat kernel on any `LineAtlas` (not instantiated for spin on the normalization) | b | |
| (4.2) K_hyp,h,S | none for S. Scalar: `ModelHeat.heatKernel` (McKean) with `heatKernel_le` | b (scalar) / c (S) | Codex's `spinPeriodization` takes a supplied h-kernel; its header says "does not construct that kernel" |
| (4.3) A_ℓ ≅ h/Γ_ℓ | Codex `HyperbolicCylinderQuotientHomeomorph`, `HyperbolicCylinderDeckQuotient`, `HyperbolicCylinderDistance` | a | |
| (4.4) K_hyp,A_ℓ,S | Codex: the genuine spin heat kernel on the infinite cylinder by mode separation (`SpinCylinderPhysicalHeatKernel`, `SpinRadialCanonicalKernel*`, moving-collar Gaussian `C(W,t)·e^{-(r−s)²/16t}`). Scalar: `ModelHeat.hypKernel` | b | Codex's kernel is an operator kernel on the cylinder, not a Γ_ℓ-periodization; the two constructions have not been compared. Gaussian constant is 16, not 4. |
| (4.5) K on X_ℓ; (4.6) heat operator | Codex compact plumbing spin semigroup: `PlumbingSpinHeatEquation`, `PlumbingSpinHeatInitial`, `PlumbingSpinGlobalModeHeat` (operator level; no pointwise kernel or trace) | b | |
| (4.7) cutoffs Φ, Ψ | Codex `SpinCentralSmoothCutoff`, `SpinRadialCenteredCutoff`, `SpinRadialWindowCutoff` (radial) | b | |
| (4.8) parametrix H_{R,ℓ} | none on the compact surface | c | Codex's 2026-10-30 packets (cutoff commutator, global cutoff heat) are the first steps |
| (4.9)–(4.12) Volterra series | none for degeneration. Template: AtlasPort `FrozenCorrected*`/`Cutoff*` (X_σ, one surface); Codex radial `SpinRadialPositiveDyson*`, `SpinRadialVolterra*` (model only) | c | |
| Thm 4.1, (4.13)–(4.18) | ModelHeat scalar (4.13)-type: `tendstoUniformlyOn_conjKernel`; `conjKernel_sub_le` ≠ (4.14) (§5) | b/c | |
| Thm 4.2, (4.19) | none | c | |
| Thm 4.3, (4.20) | none (uniform λ₁ lower bound for S along the family: none) | c | |
| Def 4.4, Thm 4.5, Def 4.6, (4.21) | none | c | Codex's localized positive-square diagonal and basis-square identities on the model cylinder are ingredients for 4.5(a), not 4.5 itself |
| §5: Thm 5.1, Lemmas 5.2/5.3 | `theorem_5_1_unconditional`; lemmas superseded | a | |
| §6: Prop 6.1, Lemma 6.2, (6.3), (6.4) | `proposition_6_1_unconditional`, `lemma_6_2`, `Lemma62Surface.lemma_6_2`, `plumbing_lemma_6_2` | a | Printed constant 1 for µ_ca should be 3 |
| §7: Prop 7.1 | none (Faltings branch) | d | |
| Thm 7.2 | `Section7.theorem_7_2` (hyp `hconst`, `thm12`) | b | |
| Thm 7.3 | `Section7.theorem_7_3`, `summary_theorem_7_3` (hyps (7.13)/(7.14)) | b/d | |
| Thm 7.4 | `Section7.theorem_7_4` | b/d | |
| §8: Prop 8.1 | none | n/n | Avoided |
| (8.1)–(8.3), Thm 8.2, (8.4)–(8.9) | `equation_8_3`, `theorem_8_2`, `equations_8_8_8_9` | a | The (8.5)–(8.7) route is replaced by the triple product. Thm 8.2 is proved for the three even spin kinds `SpinDoubleCoverKind`. |
| §9: Def 9.1, Thm 9.2–9.3, Cor 9.4, (9.6)–(9.8) | `theorem_9_2` (sign −2r·a), `theorem_9_3`, `corollary_9_4_O`, `equation_9_6_genus_{zero,one}`, `equation_9_7_genus_zero` | a/b | (9.6) for general g needs Thm 7.3; (9.8) is not stated. The O(1) part of Cor 9.4 and the final remark are printed slips. |

**Numbered items with no Lean counterpart at all:** Prop 2.1; Defs 3.1–3.3; Prop 3.4; Prop 3.5; Def 3.9; Prop 3.10 (it
appears only as hypothesis `prop310`); Prop 3.8 (only as `prop38`); (4.8)–(4.12); Thms 4.1, 4.2 and 4.3; (4.15)–(4.20);
Def 4.4; Thm 4.5; Def 4.6; Prop 7.1; Prop 8.1 (not needed); (9.8). (4.2) for S has no counterpart either; only its
scalar analogue exists.

---

## 2. Dependency tree from the final theorem

```
Deligne 11.4 with constant: Deligne11.theorem_11_4_constant (aJ : ℕ → ℝ) (hdeg) (ha1)
├─ [implicit] aJ is a real invariant: a(X) = −aJ(g)     ── deligne_a_eq_neg_jorgenson (hyps jorgenson_9_1, phi_def: free reals)   c
│    ├─ Φ(X,E) defined on actual curves (all of K⁰)      ── ActualLineData.phi on X_σ, line bundles only                        b
│    ├─ §11.2 metric independence + additivity + Serre  ── deligne_11_2_actual (hyps: ActualLineData{FibreFormsRealization,
│    │                                                      DeligneRHSPairings, glue : ConformalL2Glue}, serreInput, reach,
│    │                                                      additive, serre, link)                                             b
│    └─ constancy in g (Deligne 11.3; g = 2 repair)     ── none                                                               c
└─ GenusLaw.theorem_3_13 A (hdeg : ∀ g ≥ 2, Nonempty (OneNodeDegeneration A g (g−1))) (ha1 : A 1 = 0)
   ├─ ha1 ── theorem_8_2 : jorgensonGenusOneA a b hb c = 0                                                                   b
   │        missing: A 1 = jorgensonGenusOneA (Thm 1.2 at g = 1 for Deligne's a), which spin kind is S of §1,
   │        and a normalization ledger (§4, G6)
   └─ hdeg: an inhabitant of OneNodeDegeneration A g (g−1) for each g ≥ 2                                                    c
        fields (per family i ∈ {1,0}):
        α, F, neBot, ℓ, ℓ_pos ── ℕ/atTop sequence; ℓ := graftedCoreLength                                                   a/b
        logDetSᵢ(t)          ── spin ζ-det on Fiber: NOT DEFINED (glue: AtlasPort det on plumbingSpinLineAtlas)              b
        cᵢ(t)                ── log plumbingZetaDeterminant − log vol                                                       a
        thetaᵢ(t)            ── −log thetaNormSq (bPeriodMatrix n)                                                           b
        logDetSᵢ', cᵢ', thetaᵢ'  ── same objects on the base X (genus gᵢ−1); for g = 2 base₀ = P¹, theta' = 0                b
        thm12_familyᵢ / thm12_normalᵢ ── Thm 1.2 on Fiber B τ and on X: MumfordNormData on non-arithmetic surfaces          c/d
        thm312 ── ZetaContinuity.theorem_3_12 needs UniformControl (D4) + pointwise limit (D4/D5) + compact identification   c
        thm311 ── ZetaContinuity.theorem_3_11 needs prop38/prop310/polyakov (D5) + sev glue                                  c
        x_i, thm24ᵢ ── FayActualOneNodePeriods.actual_theta_norm_limit (exact shape) given hpos, htheta on fixed data          b
        lemma36ᵢ ── Plumbing.graftedCoreLength_lemma_3_6 (exact shape for own ℓ; other family needs a ratio lemma)          a/b
```

### 2.1 Top-level declarations and hypotheses

- **`GenusLaw.theorem_3_13`** (`ForwardJorgensonGenusLaw.lean:164`):
  `(A : ℕ → ℝ) (hdeg : ∀ g, 2 ≤ g → Nonempty (OneNodeDegeneration A g (g-1))) (ha1 : A 1 = 0) : ∀ g, A g = (1 - g) * A 0`.
  - hdeg: c.
  - ha1: b. `theorem_8_2` is about `jorgensonGenusOneA a b hb c`, a concrete expression, not about `A 1`.
- **`OneNodeDegeneration`** fields: listed in the tree above.
  - The fields `thm12_*`, `thm311`, `thm312`, `thm24`, `lemma36` match the paper's proof exactly.
  - Sign check: `theta = −log‖θ‖²` and `A/4 = logDetS + c/2 + theta` agree with `MumfordNormData.theorem_1_2`, where
    `a/4 = logDetS + (logDetO − logVol)/2 − logTheta`.
- **`Theorem12.MumfordNormData g a`**: fields `eq_1_7` (Moret-Bailly), `eq_1_8`, `eq_1_9`, `eq_1_10` (Faltings), `eq_1_12`
  (Serre/L²) and `deligne` (Mumford map scales Quillen by e^{-a/4}).
  - Status: d (Faltings branch); d plus Claude §11 for `deligne`; b for `eq_1_12`, since analytic Serre duality exists on X_σ.
  - No inhabitant anywhere.
- **`ZetaContinuity.theorem_3_12`**: `(U : UniformControl l F b c) (h₁ h₀ : IntegrableOn remainder…) (hF : pointwise F n t → F₁ t − F₀ t) (hb, hc : coefficient limits)`.
  - Every hypothesis is c.
- **`ZetaContinuity.theorem_3_11`**: `(prop38) (polyakov : ∀ᶠ c₁−c₀ = cRel + pol) (polyakov_lim) (prop310)`.
  - Every hypothesis is c.
- **`Deligne11.theorem_11_4_constant`**: the same hypotheses as 3.13, plus the normalization lemma.
- **`deligne_11_2_actual`**: needs every one of `serreInput`, `reach`, `additive`, `serre` and `link`, plus
  `ActualLineData` fields. Only line bundles on X_σ are covered. Open per PAPER_STATUS item 4.

---

## 3. Codex's work since 71793201

### 3.1 D1b: conditional, but the target type is reached
`Fay*` and `Surface*` files (about 60 modules). Codex proves the following without varying-family inputs:

- analytic sewing (`FayRegularKernelSewing`, `FaySewingInverse`);
- the whole-surface coefficient equation (`FayArbitrarySewingEquation`);
- completeness of the normalized basis (`SurfaceNormalizedBasisCompleteness`, `FayCompletePlumbingForms.geometricBasis`);
- closed B-cycles (`PlumbingCrossingChartChains`, `FayBPeriodMatrix`);
- block limits and the first-order bound (`FayBPeriodLimits`, `FayBPeriodFirstOrder.period_matrix_uniform_first_order`).

**`FayActualOneNodePeriods.oneNodePeriods : Theta.OneNodePeriods ι` inhabits the Claude-side interface.**
`actual_theta_norm_limit` is exactly `thm24`.

Remaining inputs and limits:

- **Fixed-base data structures, with no inhabitants:**
  - `NormalizedSeedCollection` (normalized first- and third-kind seeds, A-periods, residues);
  - `FixedBPeriodData` (closed old B-cycles, crossing arc, Riemann-bilinear coupling);
  - `FixedNormalizedFirstKindBasis`.
  These encode the classical theory of the base curve: existence of normalized differentials and the bilinear relations.
- **Positivity and nonvanishing at the base:** `hpos` (Im Ω₀ > 0) and `htheta` (θ(0,Ω₀) ≠ 0) are still hypotheses.
- **Sequence only:** τ_n = 1/(n + N₀(data)), via `commonParameter`/`sequenceParameter`. This is harmless for Thm 3.13,
  since a filter argument suffices.
- **Not done:**
  - genus;
  - a symplectic marking and intersection matrix;
  - symmetry of Ω;
  - an identification with the genuine Riemann period matrix;
  - the spin characteristic tied to the marking (HOSTILE audit row "Fixed Fay data").

### 3.2 D1: complete for the grafted metric
- Compact connected fibres, holomorphic atlas and grafted metric: `PlumbingGraftedMetric.graftedMetric`.
- Core geodesic and exact length: `graftedCoreLength_exact`, giving ℓ = 2π²/(−log|τ|).
- `graftedCoreLength_lemma_3_6` discharges `hwolpert`; the ratio is identically 1.
- Total family `PlumbingTotalFamily` including the node.
- Cusp-limit metric (`PlumbingCuspGlobalMetric`) and C^∞ compact-uniform family limit (`PlumbingActualMetricFamilyLimit`).
- (2.4) via `exists_normalization_area_comparison`.
- **Open:**
  - the printed ε/2-vs-ε convention;
  - identifying the whole fibre of the total family with `Fiber`;
  - numeric genus.

### 3.3 D2: model complete; compact operator built, attachment ongoing
- **Infinite cylinder:**
  - spin frame, connection and energy;
  - half-mode Fourier completeness;
  - self-adjoint radial and full-cylinder operators (`SpinCylinderSelfAdjoint`, `SpinRadialSelfAdjoint`);
  - the radial barrier V ≥ k²/(2f²) − ½ (`SpinRadialBarrier`). The scalar 1/4 is not claimed for spin.
- **Compact plumbing fibres:**
  - clutched holomorphic spin line with canonical-square law (`PlumbingSpinBundle`, `PlumbingHolomorphicSpin`, `PlumbingSpinSquare`);
  - intrinsic metric and native L²;
  - compact positive resolvent and self-adjoint ∂̄*∂̄ (`PlumbingSpinResolvent`, `PlumbingSpinLaplacianDomain`);
  - heat semigroup, heat equation and strong initial value (`PlumbingSpinHeat*`);
  - a `LineAtlas` for the spin line (`PlumbingSpinAnalyticData.plumbingSpinLineAtlas` plus partition, area and metric).
- **Last 10 commits (2026-10-30):** cutoff transfer from cylinder modes to the compact Laplacian graph (domain and action
  produced), the global cutoff heat, and the cutoff commutator [L, φ]. These are the first D4 gluing steps.

### 3.4 D3 (spin, Codex)
- **Done:**
  - full-cylinder spin heat kernel identified with the operator semigroup;
  - radial per-mode Gaussian `exp(t/2)/√(4πt)·e^{-(s−r)²/4t}`, uniform in ℓ and mode;
  - full-cylinder moving-collar bound `C(W,t)·e^{-(r−s)²/16t}`, uniform in ℓ under bounded warp;
  - separated-strip square integrals with O(t⁴) bounds;
  - localized basis-square and positive-square diagonal identities;
  - derivative bounds.
- **Not done:**
  - the ℓ → 0 limit to A₀ (spin (4.13));
  - an intrinsic hyperbolic-distance (4.14);
  - the h-kernel K_hyp,h,S. Its periodization is only an interface over a supplied kernel.

### 3.5 D4, D5, D6
- No `UniformControl`, relative trace, cusp spectral theory, small-eigenvalue theory or `OneNodeDegeneration` inhabitant.
- Grep for `UniformControl`, `theorem_3_1[12]` and `OneNodeDegeneration` in `Degeneration/` returns nothing.
- Grep for `zeta` or `ZetaDeterminant` in `Degeneration/` also returns nothing: no spin determinant on fibres.

### 3.6 Claude-side items done or duplicated by Codex and collaborators
- **Done:** PAPER_STATUS open item 3 (`DerivativeFrameAtlas`). `OmegaAdjKaehler.omegaAdjDerivativeFrameAtlas C σ hSmooth`
  and `omegaAdjKaehlerIso` exist for `C : LCIProjectiveFlatRelativeCurve K`. **Not yet consumed:** no
  `ForwardDeligneDualLine*` theorem is instantiated with it; only `OriginalIsoFrameData` uses it.
- **Duplicated:** Codex's `DelignePicardRankReduction.rank_only` subsumes `Deligne11.deligne_11_2`.
- **Parallel:**
  - Codex's spin cylinder kernel overlaps the Claude D3 item "spinor kernel on h". The paper's (4.13)/(4.14) for S can be
    built from Codex's cylinder kernel instead.
  - ModelHeat imports Codex's `Degeneration.HyperbolicCylinder`, which is good reuse.
  - Two spin Laplacians may exist on `Fiber`: Codex's native `PlumbingSpinResolvent` operator, and the AtlasPort operator on
    `plumbingSpinLineAtlas`. Their equality must be proved, or one must be chosen. `PlumbingSpinResolvent` imports
    `AtlasPort.IntegratedWeakAdjoint`, so they may already coincide.
- **Not done by Codex** (still Claude items, PAPER_STATUS 1, 2, 4, 5):
  - `hconf`/`hline` (Hodge conjugation and eigenspace multiplicities);
  - the Laplacian chain rule (`curv`/`lap`/`lineLog`);
  - §11 inputs (`FibreFormsRealization`, `DeligneRHSPairings`, `LineSerreInput`, `reach`, `additive`, `serre`, `link`);
  - §10 leftovers;
  - scalar K_h heat equation.

---

## 4. Gaps between the halves (glue)

- **G1. Thm 3.11 shape.**
  - `theorem_3_11` concludes `Tendsto ((c₁−c₀) − sev) → (c₁'−c₀') − sevLim`.
  - The consumer `OneNodeDegeneration.thm311` wants `c₁−c₀ → c₁'−c₀'`.
  - Glue: prove `sev n → sevLim` (convergence of the small scalar eigenvalues), or prove there are none for irreducible
    nonseparating limits. The paper asserts this but it needs an eigenvalue-continuity lemma for the grafted family.
  - Note: for compact grafted metrics, `prop38`/`prop310` are about hyperbolic-cusp relative determinants. They must be
    re-derived for grafted metrics: either D5 directly, or Polyakov from hyperbolic metrics, which needs uniformization
    (avoid).
- **G2. Thm 3.12 shape.**
  - `theorem_3_12` concludes about `−derivValue (F n)` of one relative function.
  - The consumer needs `logDetS₁ t − logDetS₀ t`, where each is the AtlasPort ζ-determinant.
  - Glue:
    - `twoTermZetaDerivativeValue_eq_derivValue` (exists in `AtlasPort/ForwardJorgensonPolyakovSurface.lean`) per surface;
    - `derivValue_sub`;
    - F_ℓ := Θ_{X_{ℓ,1},S} − Θ_{X_{ℓ,0},S}, with h⁰ = 0 on the fibres. The family's h⁰ needs a lower-semicontinuity or
      λ₁ argument (Thm 4.3).
  - The limit side must equal the compact normalizations with the compact metric μ′. That is Thm 4.2 / Prop 3.10 for S
    (D5) and is not avoidable: the collars become cusps.
  - Size M once D4/D5 exist.
- **G3. Spin determinant on fibres is not defined.**
  - Add `plumbingSpinZetaDeterminant := complexFibreIntegratedZetaDeterminant (plumbingSpinLineAtlas …) (plumbingSpinAnalyticPartition …) (plumbingSpinAnalyticArea …) (plumbingSpinAnalyticMetric …)`,
    plus its zero-mode count. Size S.
  - Then identify it with Codex's native operator (G4).
- **G4. Two spin operators.** Prove Codex's `PlumbingSpinLaplacianDomain` operator equals the AtlasPort operator on
  `plumbingSpinLineAtlas` (same Hilbert space, same graph). The Codex header notes "paper factor 4". Size M.
- **G5. Same-rate pairs.**
  - Codex's two families (bases of genus g−1 and g−2) use different sequences, τ = 1/(n+N₀), and their collars are
    isometric only if τ₁ = τ₀ and the background weights agree in the marked disks.
  - Glue:
    - (i) one `commonParameter` over the union of both bases' `SewingRegion`s;
    - (ii) choose base `AtlasMetric`s flat or equal in the marked charts;
    - (iii) lemma: `x₀/ℓ₁ → 1/2π` when log|τ₀|/log|τ₁| → 1 (trivial if τ₁ = τ₀).
  - Size S/M.
- **G6. Normalization ledger (critical for `ha1`).**
  - The same convention must be used for:
    - `theorem_8_2` (`genusOneSpinDeterminant`, `structureConstFlat`);
    - Def 1.3 (`deligneA0Jorgenson`, round-sphere model);
    - the AtlasPort determinants on fibres (Wentworth ∂̄*∂̄ in dz normalization, about ¼ of d*d);
    - Codex's spin operator ("Δ = 2∂̄*∂̄", "4t" heat scaling);
    - the volume convention in c_Δ;
    - the Quillen-norm convention in `MumfordNormData.deligne`.
  - Why it matters: scaling both Δ_O and Δ_S by c shifts a(g)/4 by −½ log c (using ζ_S(0) = (g−1)/6 and
    ζ_O(0) = (1−g)/3 − 1). That is a g-independent shift, invisible to `adjacent_difference` but fatal to `ha1` and to a(0).
  - Also needed: the P¹ model operator must be identified with the AtlasPort operator on a P¹ atlas. The base of the
    genus-1 family in the g = 2 step is P¹.
  - Size M (bookkeeping plus a few identification lemmas).
- **G7. Theta and spin characteristic consistency.**
  - The Ω₀ in `thm24` (Codex's `P.oldPeriodMatrix`) and the θ′ in `thm12_normal` must be the same marked period matrix
    of the base.
  - The clutched spin line on `Fiber` must be the S of §1 (Riemann-constant characteristic) for the constructed marking,
    and must restrict to the base's S.
  - Neither is stated. This needs D1b marking plus a characteristic lemma. Size M/L.
  - Likewise, for genus 1, which of `SpinDoubleCoverKind` {x, y, diagonal} is S (for `ha1`). Size S.
- **G8. X_σ versus `Fiber`.** Thm 1.2 and Deligne's Φ live on arithmetic X_σ; families live on `Fiber B τ` over an abstract
  base. Options:
  - **(a)** port Φ, the Quillen/Deligne pairing metrics and MumfordNormData producers to `LineAtlas`. Faltings' and
    Moret-Bailly's inputs are about arbitrary compact Riemann surfaces anyway.
  - **(b)** prove that every `Fiber` is analytically isomorphic to an algebraic curve (Riemann existence / GAGA) and
    transport.
  - **(c)** use arithmetic bases X = X_σ (`FiniteHolAtlas.ofComplexFibre`). This helps the base data and normalizations,
    but the fibres are still not X_σ.
  - Size XL in every option. This is the main architectural decision.
- **G9. Constancy (Deligne 11.3) and the g = 2 repair.** See headline 3. Two parts:
  - The g = 2 lemma is S/M, once `OneNodeDegeneration` is generalized to a curve-dependent a.
  - 11.3 itself (pluriharmonic implies constant on M_g for g ≥ 3) is XL and not started; it could be listed as a
    cited input.
- **G10. Fixed-base classical data existence.**
  - Inhabitants of `NormalizedSeedCollection`, `FixedBPeriodData` and `FixedNormalizedFirstKindBasis`, with Im Ω₀ > 0
    and θ(0,Ω₀) ≠ 0.
  - Needed for one concrete base curve of each genus h ≥ 0 with two marked points.
  - Route: concrete hyperelliptic X_σ, using algebraic H⁰(K) and the Wentworth/analytic Serre infrastructure, or Hodge
    theory on `FiniteHolAtlas`. Size L.

---

## 5. Check of (4.13)/(4.14) against ModelHeat

- **Paper (4.13)** (p. 25): lim_{ℓ→0} K_hyp,A_ℓ,S(x,y,t) = K_hyp,A₀,S(x,y,t) on 𝒞_ℓ×𝒞_ℓ. The convergence is uniform and
  absolute on compact subsets of 𝒞₀×𝒞₀×[0,∞).
- **Paper, unnumbered statement** (p. 26): for compact B ⊂ 𝒞₀, K_ℓ − K₀ = O(e^{-a/t}) uniformly in ℓ, with "only one point
  required to be away from the cusp".
- **Paper (4.14)**: if x ∈ B compact and d_hyp,𝒞_ℓ(x,y) → ∞ as ℓ → 0, then K_hyp,A_ℓ,S(x,y,t) = O(e^{-d²/4t}), with the
  constant independent of ℓ.

**`tendstoUniformlyOn_conjKernel`** (`CollarLimit.lean:249`):
`TendstoUniformlyOn (ℓ ↦ conjKernel ℓ) parKernel (𝓝[≥] 0) (collarBox R η t₀ t₁)`, for t ∈ [t₀,t₁] with t₀ > 0,
|z| ≤ R and Im z ≥ η.

- Matches (4.13) in substance, through the conjugation Q_ℓ (`conjKernel_conjQ`), for the **scalar** kernel only.
- Uniformity excludes t → 0. The paper says compact subsets of [0,∞); near t = 0 that is the e^{-a/t} statement.
- Not S.

**`conjKernel_sub_le`** (`ConjugateFamily.lean:413`): for 0 ≤ ℓ, ℓR ≤ ¼, |z|,|w| ≤ R and **|z−w| ≤ ¼**,
`0 ≤ K_ℓ(t,z,w) − K_h(t,d(z,w)) ≤ offFactor t R · Σ_n w_R(n)`, with offFactor ≈ e^{-t/4}e^{2t}e^{-δ_R²/8t}/(4πt).

- This is **not (4.14)**. It bounds the difference from the *free* kernel near the diagonal and gives no Gaussian decay
  in d(x,y) as y runs up the collar.
- It does yield the unnumbered O(e^{-a/t}) statement for |z−w| ≤ ¼: apply it at ℓ and at 0 (uniform in ℓ ∈ [0,1/4R]) and
  subtract.
- Pairs with |z−w| > ¼ need `conjKernel_le` plus `heatKernel_le_split`.
- The docstring label "(4.14)" should be changed to "small-time near-diagonal uniformity (p. 26)".
- (4.14) proper is still open.

For S, Codex's full-cylinder spin bound C(W,t)·e^{-(r−s)²/16t} has the right shape for (4.14) in the radial direction,
with constant 16 instead of 4. It is uniform only under bounded warp, and is stated in Fermi r, not intrinsic d_hyp.
Constant 16 suffices for (4.15)–(4.18) after adjusting constants, but the paper's statements would need restating.

Convention: ModelHeat uses ∂_t = y²Δ, the geometric (d-)Laplacian on functions; the paper's Δ_O is d*d, so this
agrees. Wentworth's ∂̄*∂̄ = ¼ of that, so a time rescaling t ↦ t/4 is needed (G6).

---

## 6. Prioritized remaining work

Sizes: S ≲ 1 day; M = a few days; L = 1–3 weeks; XL = beyond that.
★ marks the critical path to a hypothesis-free Thm 3.13.

| # | Item | Size | Owner | Depends on | Files |
|---|---|---|---|---|---|
| 0 | ~~Reconcile ownership~~ — resolved 2026-10-30: Claude owns the whole branch | — | — | — | `docs/Jorgenson/CODEX_ASSIGNMENT.md`, `CODEX_STATUS.md` |
| 1★ | Architectural decision for G8 (X_σ vs Fiber). Proposal: port Φ and Thm 1.2 consumers to `LineAtlas`, and generalize `OneNodeDegeneration`/`theorem_3_13` to a curve-dependent `a : Surface → ℝ` with a constancy hypothesis | M (design) | Claude | — | new `ForwardJorgensonGenusLawCurves.lean` |
| 2★ | g = 2 constancy repair lemma (G9) and the curve-dependent genus law | S/M | Claude | 1 | same |
| 3★ | Deligne 11.3 constancy for g ≥ 3 (H¹(M_g)=0, Satake boundary), or explicitly retain it as a named cited input | XL | other/cited | — | — |
| 4★ | Thm 1.2 producers (`MumfordNormData`) on arbitrary compact Riemann surfaces: Faltings metric (1.8)–(1.10), Moret-Bailly (1.7), Mumford map (1.6) with Deligne scaling, Serre (1.12) | XL | Faltings branch + Mumford branch + Claude (1.12) | 1, §11 | `ForwardJorgensonTheorem12.lean` consumers |
| 5★ | Define Deligne's Φ / a(X) concretely and prove `deligne_11_2_actual`'s inputs (`FibreFormsRealization`, `DeligneRHSPairings`, `LineSerreInput`, `reach`, `additive`, `serre`, `link`; `ConformalL2Glue`). Use Codex's `rank_only` for the algebra. | L–XL | Claude (+ Mumford for the maps) | 1 | `ForwardDeligneMetricIndependence*.lean` |
| 6 | Consume `omegaAdjDerivativeFrameAtlas` in Lemma 1.3 (`ForwardDeligneDualLine*`): instantiate items 2(b) and 3 | S | Claude | — | new `ForwardDeligneDualLineActual.lean` |
| 7★ | G3: `plumbingSpinZetaDeterminant` and zero modes | S | Claude | — | `Surface/AtlasPlumbingSpin.lean` (new) |
| 8★ | G4: identify Codex's native spin Laplacian with the AtlasPort one on `plumbingSpinLineAtlas` | M | Codex | 7 | `Degeneration/PlumbingSpinAtlasPortBridge.lean` |
| 9★ | G6 normalization ledger: one convention for 8.2, Def 1.3, fibre determinants, vol and Quillen norm; P¹ model = AtlasPort P¹ | M | Claude | 7 | `ForwardJorgensonNormalizationLedger.lean` (new) |
| 10★ | D1b completion: genus, symplectic marking, symmetry and Im Ω > 0 via bilinear relations, characteristic of the clutched spin line equals S of §1 (G7) | L | Codex | — | `Degeneration/Fay*`, `PlumbingSpin*` |
| 11★ | G10: fixed-base data inhabitants for one base curve of each genus h ≥ 0 with θ(0,Ω₀) ≠ 0; base `AtlasMetric` flat in the marked disks (G5 ii) | L | Codex (+ Claude for X_σ algebra) | 10 | `Degeneration/FayFixed*` |
| 12★ | D3 for S: the ℓ → 0 limit (spin (4.13)) and (4.14) in d_hyp, from Codex's cylinder kernel; relabel `conjKernel_sub_le` | M/L | Codex (spin) / Claude (relabel, scalar heat equation) | — | `Degeneration/SpinCylinder*`, `ModelHeat/*` |
| 13★ | D4: compact parametrix (4.8)–(4.12) on `Fiber` for S **and** O; Thm 4.1; uniform (4.15)–(4.18); Thm 4.3 (uniform λ₁ lower bound); produce `UniformControl` for relative traces; pointwise limits | XL | Codex | 8, 12 | `Degeneration/` (new `Relative*`) |
| 14★ | D5: cusp metrics, relative trace and zeta (Defs 3.1–3.3/4.4/4.6, Prop 3.4/Thm 4.5, Prop 3.5); cusp erasing (Def 3.9, Thm 4.2, Prop 3.10); scalar Prop 3.8 for grafted metrics; small eigenvalues (G1) | XL | Codex | 13 | `Degeneration/` |
| 15★ | G1/G2 glue: sev convergence, derivValue ↔ ζ-det per surface, `theorem_3_11`/`3_12` outputs into `thm311`/`thm312` | M | Claude | 13, 14 | `ForwardJorgensonZetaContinuity.lean` (+ new bridge) |
| 16★ | G5 same-rate pair: common parameter over both bases, ratio lemma for `lemma36₀` | S/M | Codex | 10, 11 | `Degeneration/FayCommonParameters.lean` (new consumer) |
| 17★ | D6 assembly: `OneNodeDegeneration` inhabitant for each g ≥ 2 | M | Codex + Claude | 2, 4, 7–16 | `Degeneration/OneNodeAssembly.lean` |
| 18★ | `ha1`: Deligne's a for genus 1 equals `jorgensonGenusOneA` (Thm 1.2 at g = 1 plus spin-kind identification) | M | Claude | 4, 9 | `ForwardJorgensonGenusOne.lean` consumer |
| 19 | Remaining Claude analytic items (`hconf`/`hline` smoothness and domains, Laplacian chain rule, §10 leftovers, scalar K_h heat equation) | M each | Claude | — | per PAPER_STATUS |
| 20 | §7 inputs (Prop 7.1, (7.13), equal Chern forms) and Thm 7.2 `hconst` | L | Faltings branch / Claude | 4 | `ForwardJorgensonSection7.lean` |
| 21 | D1 printed ε/2-vs-ε convention: document the deviation (the obstruction is checked) | S | Codex | — | docs |

### Critical path to a hypothesis-free Thm 3.13

1 → (2, 3) → 4, 5 → [7 → 8 → 9] ∥ [10 → 11 → 16] ∥ [12 → 13 → 14] → 15 → 17, together with 18.

- **Longest analytic poles:** 13–14 (D4/D5, XL, Codex), with 10–11 (D1b marking and base data, L).
- **Longest non-analytic poles:** 4 (Thm 1.2 producers, XL, other branches) and 3 (Deligne 11.3, XL, not started).
- **Intermediate target:** a version of Thm 3.13 that keeps only {Thm 1.2, Deligne 11.3, fixed-base classical data} as
  named inputs and discharges every analytic field of `OneNodeDegeneration`. Its critical path is
  7 → 8 → 12 → 13 → 14 → 15 → 16 → 17 (D4/D5 dominate).

### Collar DtN: vacuity finding (2026-10-31)
`Gluing/CollarDtNAnnulusPieceObstruction.lean` proves no closed form has `R = c • annulusDtNOp`
(closed-form DtNs are coercive; `annulusModeQuad` is not, because of the boundary twist term
(ν/4)·diag(1,−1)). So `annulus_R_eq_smul_annulusDtNOp` and
`ClosedSplitting.R_eq_add_smul_annulusDtNOp` are vacuous and must not be used. Repair: weaken
`FormData` coercivity to `ker γ` (preferred), or move the twist term to the outside piece.

### Genus-2 fibre marking of the (2,1) pair (2026-10-31)
`pairZeroSyncFayCore_I₀Prop` is proved. `I₁Prop` reduces (`pairZeroSyncFayCore_I₁Prop_of_fay`) to
Fay period symmetry, the area identity on the Fay basis and lattice periods, and further
(`pairZeroSyncFayCore_I₁Prop_of_hodge_basis`) to a Hodge decomposition on the plumbed fibre plus
Codex's loops being a symplectic ℤ-basis. The theta package does not derive the bilinear relations
for prescribed loops, and porting the X_σ Hodge theory to an abstract atlas is ~100k+ lines of
elliptic theory. Preferred route: a direct Stokes computation on the plumbed surface (torus
exterior + neck), using `formWedge_dForm_eq_zero` and a Hodge-free `formWedge_Jform`.

### Path to `hdd` (B6), 2026-10-31
Done: NS two-circle splitting with no hypotheses (`nsTwoCircle_R_eq_add_annulus''`); annulus Poisson
operator Hilbert–Schmidt (`annulus_massSq_ne_top`); P(t) HS on the NS fibre reduced to the outside
diagonal sum (`nsTwoCircle_isHilbertSchmidt_P_of_outside`). Remaining, with rough sizes:
T1 outside HS on the NS fibre via flat collars (0.6–1k); T2 the same on capped bases (0.4–0.8k);
T3 trace-norm library (0.5–0.8k); T4 spectral inputs on the four surfaces (2–4k); T5 Dirichlet
cancellation `hδ` (2–3k); T6 convergence of the double difference (2–3k); T7 assembly (0.3k).
Critical path T1 → T2 → T3 → T6, with T4, T5 in parallel.

### C5 after Riemann's theorem (2026-10-31)
`jorgenson_theorem_3_13_M0v3` uses `CitedThetaEvV3`: the four Riemann-vanishing fields are replaced
by `BaseSpinPointOffW` (bases) and `SpinPicNoSection` (fibres). Both follow from (i) the spin bundle
↔ theta-characteristic point of Pic_{g−1}, and (ii) Abel for line cocycles: h⁰(L) ≥ 1 ⇔ L ≅ O(D),
D ≥ 0. Available pieces (Faltings branch, per their session): analytic L(D)/Ω(D) and RR for all
genera on X_σ (`Faltings/Support/RRAllGenera.lean`, `ComplexFibreAnalyticRR*`), the algebraic
"every line bundle is O(D)" on the arithmetic surface, and jacobian-claude's
`exists_meromorphic_of_oneChain` as a blueprint for Abel ⇐. Neither (i) nor (ii) exists for
analytic line cocycles, and the plumbed fibres are not X_σ.

### T5 finding: capped-base metric mismatch (2026-10-31)
`Gluing/DirichletCancelMetric.lean`: the fibre's `flatNeckDensity` and the capped base's
`cappedDensity'` use different cutoffs (`endCutoff ∘ log` vs `outerCut`) on the band 1/4 < |z| < 1/2,
so X° in the fibre is not isometric to X° in the capped base and the Dirichlet terms would not
cancel. Fix: rebuild `cappedBaseWeight'` from `matchedCappedDensity` (proved to match the fibre
density and to be the convex cap on |z| ≤ 1/4) and re-prove the convex-cap gate for it.

### Fay data at every genus: remaining analytic core (2026-10-31)
`kernelSewing` is proved. `SeedLift` now follows from `ChainDeformation` (local, in progress) and
`LiftBilinearChosen`; the latter needs the classical reciprocity laws (second/first, second/third,
third/third kind) for normalized differentials, either on each level surface (induction) or on
the fibre directly. `MarkingLift` needs the genus-(g+1) bilinear relations and H₁ generation.
Common tool to build: Stokes with cutoffs around poles and local Abel–Jacobi lifts on an abstract
compact atlas with a chain marking (the technique of `Theta/Support/RiemannStokes.lean` and
`RiemannDegree*`, which avoids cutting along a polygon), giving all reciprocity laws at once.

### Tower analytic core after reciprocity (2026-10-31)
Third/second-kind reciprocity are proved for every NondegChainMarking, but the tower's analytic
residual `LevelAnalytic2` is equivalent (`levelAnalytic_iff`) to the existence of a PeriodMarking on
the fibre with Codex's period functionals, i.e. to the intersection matrix of Codex's loops being
standard. This is topological: reciprocity presupposes a marking, so it cannot supply one.
Candidate routes: (i) an inductive cut-surface Stokes computation generalizing pair 0's explicit
cut cover (`PairZeroFibreMarking1Stokes*`, `…Area*`, `…Lattice*`); (ii) Hodge on the fibre plus
asymptotics (as `pz1_intersection_eq_of_near`). `LiftBilinearMarked` additionally needs the exact
(not mod-lattice) third-kind identity.

### Decision: route D for the tower intersection matrix (2026-10-31)
Adopted `docs/Jorgenson/TOWER_INTERSECTION_DESIGN.md` route D: carry the smooth exactness relation
(S1) / `HodgeDecompositionExistsSmooth` up the tower by gluing (annulus Poincaré lemma, cut-off,
transfer to the base), compute the intersection pairing with a Poincaré-dual basis (base dual
forms, neck form dλ(|z|), chord-loop Jform for the core), and get `LiftBilinearMarked` exactly via
chord paths. Prerequisite: add radial-segment avoidance for loops and arcs (otherwise
`LevelAnalytic2`/`LiftBilinearMarked` can fail). `TowerIntersectionSpike1` proves (S1) ⇒ Hodge.
Estimate ~7.6k lines.

### Uniform gap: status (2026-11-13)
- Proved: cap-side Poincaré with gap 1/64 uniform in cap length (`capCyl_poincare_tip`, `Gluing/CappedUniformGapCyl.lean`).
- Finding: bounding the exterior gap by IMS against a fixed reference base L₀ is circular. With fixed cutoffs the error K/c² is fixed and must beat δ₀(c), which may shrink as fast as the gap being bounded; with growing cutoffs no fixed reference fits. Two options: a uniform exterior + Dirichlet half-collar estimate via the NS mode/DtN comparison at a fixed circle (`CollarDtN`/`CapDtN`/`nsCap_sum_le`), or compactness against the limit surface with infinite NS ends.
- Open: chart link for `cappedForm` (generalise `FlatCollar` to `capProfile'`), `htip` from smoothness, closure, two-ended IMS; fibre transplant needs the exterior section transfer.

### Tower Fay data: status (2026-11-13)
- `LiftBilinearMarked` is very likely FALSE as stated: a keyhole detour of a B-loop around q₁ inside 1/4<|z|<r keeps it exterior and keeps its holomorphic periods, but shifts ∫_B ω₃ by ±1. Replaced by `LiftBilinearMarkedR` (adds radial avoidance and fibre Hodge), which is what route D §5 proves.
- Proved: `nonempty_towerFayBaseDataEv_of_R`, `eventualFibreMarkings3_proved`, `jorgenson_theorem_3_13_M0v5` (hyps: hL, hF₀ = tate21F₀, h32 = tate32B₀, hD, Jo, T, hG).
- Open, estimated 2–4k lines: proving `LiftBilinearMarkedR`, which needs open chord paths F_c, ω₃ extended into the disks, the smooth bilinear relation (W) for a SymplecticMarking, and the final ∂̄/radial matching.

### Scope decision (2026-11-13, user)
Deligne-related work is out of scope and treated as done: `CitedDeligne` (hD) and the Deligne bridge stay as cited inputs. The remaining targets are `LiftBilinearMarkedR`, the genus-1 models, the gluing gate, C2 and C5.

### M0v6 (2026-11-13)
`jorgenson_theorem_3_13_M0v6 (hL : LiftBilinearMarkedR) hD Jo T hG`. The low-genus models are fully supplied. The flat-torus clause h32 was false for the 8-chart torus level (`not_flatTorusModel_towerPairOne_base₀`), so it was replaced by `TorusRModel` with `J = 0` (`GenusOneModelR`). Remaining: hL (route D §5 pieces 1, 2, 4), C2 (Jo), C5 (T), the gluing gate (hG); hD is cited (out of scope).

### Uniform gap reduced (2026-11-13)
`fibreForm_uniformGap_of_residual`: the fibre's uniform gap follows from `CapCutResidual` at a fixed cut radius r₀, uniformly in L ≥ L₀. Its three fields:
- `ext`: coercivity of the exterior with NS-DtN boundary energy D, equivalent to no L² holomorphic sections on the base with infinite NS ends (h⁰ = 0).
- `capD`: cap DtN ≥ D (sign of cutDtN).
- `extension`: trace extension into the caps with a constant uniform in L.
Also open: a `TraceIso` making `matchedCapOutside` independent of L.

### Gluing gate assembled (2026-11-13)
`gluingGateMatched_of_residualsEv S F T hr₀ hr₀' (R : GateResiduals S r₀) : GluingGateMatched S`. Each surface still needs four residuals (`MatchedGluingResiduals`): FibreUniformGapMatched, CappedUniformGap, FibreUniformTraceMatched (fibre radii ρ₂ = r₀, ρ₁ = |τ|/r₀) and FibreUniformOutsideHSMatched.

### M0v7: tower Fay data unconditional (2026-11-13)
`liftBilinearMarkedR_proved`, `towerFayBaseDataEv_uncond`. The M0v7 statement is `jorgenson_theorem_3_13_M0v7 hD Jo T hG` on `towerSupply7`, and `jorgenson_theorem_3_13_M0v7_residuals hD Gs T R`, where R gives the four uniform estimates per surface. Remaining: hD (cited, out of scope), Jo (scalar gate, see C2_PLAN.md), T (C5), GateResiduals.

### Uniform gaps reduced to BaseExteriorCoercive (2026-11-13)
`fibreForm_uniformGap` and `gluingAssembly_cappedUniformGap` now follow from `BaseExteriorCoercive`: the fixed exterior at one cap length is coercive with boundary energy `nsHalfD`. Its kernel is H⁰(X, S), so the residual is a quantitative form of `BaseSpinNoHarmonic` (h⁰ = 0), and the step still needs a compactness argument.

### M0v8: spin gluing gate discharged (2026-11-13)
`baseExteriorCoercive_of_noHarmonic`, `cappedGapResiduals_of_theta`. The genus law is now `jorgenson_theorem_3_13_M0v8 (hD) (Gs : GluingGateScalarMatched towerSupply7) (T : CitedThetaEvV3 …)`: X.J = (1 − g)·a0 on M0ClassV2. The spin gate (C4) is fully proved. Remaining: Gs ⇔ Jo (C3, scalar gate: C2_PLAN.md) and T (C5); hD is cited and out of scope.

### M0v11: theta input C5 discharged (2026-11-14)
The refined tower `towerSupplyR` chooses each step index where the fibre theta-null ≠ 0 and the fibre h⁰ = 0, so both pass up the tower by induction from the torus. `refinedThetaEvV3` proves every C5 field. The genus law is `jorgenson_theorem_3_13_M0v11 (hD : CitedDeligne) (Gs : GluingGateScalarMatched towerSupplyR)`, and `jorgenson_theorem_3_13_of_supply` holds for any supply. Remaining: Gs (scalar gate, C3); hD is cited.

### CitedDeligne split with the Deligne/Mumford branch (2026-11-14, user chose A)
The Deligne/Mumford session hosts `ArithCoh.Archimedean.XSigmaDeligneConstant g a` (Deligne 11.3 on number-field X_σ, with the canonical Mumford map). It also hosts the Thm 1.2 inputs on `XSigmaSpinMumfordData`, the X_σ → atlas transport, and the marking bridge. Our side owns continuity of J in moduli and the density of number-field curves, which give `CitedDeligne.c1` for all admissible surfaces, and c2 via `c2_of_closure`. We also own the operator-normalization conversion (factor 4 / ζ(0) shift).

### Shared cited input landed (2026-11-14)
`XSigmaAnalyticJConstant g` is on codex/mumford-branch @ 458824c33. It is C1 for number-field X_σ with analytic spin, quantified over SpectralControl + TwoTermExpansion, with `J_indep`. The 46 vendored AtlasPort files are listed in `VENDORED_TO_MUMFORD.txt`. They are byte-identical (checked), and the agreement is that we do not change them without notifying that session. Our side still owes:
- the identification of their S log-det/ζ(0) with `Lemma62Surface.logDet`/`zetaZero` (via `logDetS_eq`, `zetaZeroS_eq`);
- SpinData → SpinAtlas;
- continuity of J in moduli plus density of number-field curves;
- c2 via `c2_of_closure`.

### C1 route decision (2026-11-14, user)
C1 is cited over ℂ directly, as `AnalyticJConstant g` (requested to be hosted on codex/mumford-branch). It is the same statement for any compact connected Riemann surface given by a FiniteHolAtlas with analytic spin data. Density and continuity of J are dropped; the scoping estimate for them was 15–20k lines.
Our side keeps: the bridge GeometricSurface → that data (J1/J2 patches: det identification and SpinData → SpinAtlas), and c2 via `c2_of_closure`.
Scalar gate status: every field is proved except `ScalarConstNeckResidual`, which has a worker on it. The remaining step is to assemble the gate.

### AnalyticJConstant landed (2026-11-14)
`AnalyticJConstant g` (C1 over ℂ, on `AnalyticSurfaceData`) is on codex/mumford-branch @ 4264ab8b7. It is cited, not proved. 8 more vendored files were frozen (the list in VENDORED_TO_MUMFORD.txt is now 54 files; blob hashes checked identical).
Possible source for c2 (genus 2): Wentworth's CAG addendum, Prop. 3.3, gives a(g) + c_g + 4(g+1) log 2π = 0 for all g ≥ 1, via Faltings insertion. Constancy of c_g comes from Fay's bosonization theory, not from Deligne's M_g argument. Only the addendum and *Precise constants* were read; Fay was not checked.

### M0v13 (2026-11-14): the only hypothesis is CitedDeligne
`ArithCoh.Jorgenson.ForwardJorgensonM0v13.jorgenson_theorem_3_13_M0v13 (hD : CitedDeligne) (X) (hX : M0ClassV2 X) : X.J = (1 - thetaGenus X) * a0`. The axiom audit shows only propext, Classical.choice and Quot.sound. The spin gate, the scalar (Jo/Lu) gate, the theta input C5, the Fay data and the low-genus models are all proved.
Remaining:
- c1: bridge GeometricSurface → `AnalyticSurfaceData` and `AnalyticJConstant` (Deligne branch), at merge.
- c2: genus-2 constancy; keep as a citation (original argument) or cite via Wentworth's addendum, Prop. 3.3.

### Deligne-branch bridge patches complete (2026-11-14)
The consumer patches are on codex/mumford-branch @ fe1be9603 under docs/consumer_patches/jorgenson/: 7 earlier files plus 17 new ones (Theta/SpinRefine/*, Archimedean/AnalyticPaperJ{Bridge,Refine}). Main results: `J_eq_refined_paperJ`, `J_eq_refined_marked` and `exists_refined_spin_marking`.
To do at merge:
- apply the patches;
- check `(D.J_eq_refined_paperJ R …).trans rfl` against `surfacePaperJ`;
- prove `spinCocycle (spinAtlasOfSpinData hc) = gauge` via `Q.eq_gauge_of_coeff`;
- supply SpectralControl/TwoTermExpansion from our AtlasPort heat stack;
- write the GeometricSurface → AnalyticSurfaceData transport, which gives c1 from `AnalyticJConstant`.
