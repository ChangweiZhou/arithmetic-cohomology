# Roadmap: from Faltings–Riemann–Roch to Noether's formula (Faltings 1984, §§1–7, zeta part excluded)

Date 2026-10-30. Branch `claude/gifted-allen-66nogn` (HEAD `f9ed2eec9`). This is a read-only survey. Nothing was
compiled. Evidence tags:
- **[built]**: `.olean` newer than the source in `/home/user/falt/.lake`, and grep finds no `sorry`.
- **[src]**: the source was read, but there is no local olean. The branch receipt is not re-run.
- **[hyp]**: the item exists only as a hypothesis or structure field.
- **[conj]**: my guess, not checked.
- **[paper?]**: a paper detail that I could not check against the PDF (it is not in the repo). Transcribe it from
  the paper before coding.

Section and page numbers follow the repo's own source audit
(`origin/codex/mumford-branch:docs/FALTINGS_1984_SOURCE_AUDIT_PIVOT_2026-10-10.md`).

## 0. Decisions in one screen

1. **Noether does not need §5.** Thm 6 needs Thm 3 at L = ω̂ and ω̂², Thm 1 (the λ-metric and its
   normalization), the definition of δ, Mumford's isomorphism with discriminant orders, and one archimedean
   identity (AN, §(a) N12). Hodge index and positivity (Thms 4–5) form a separate lane, off the critical path.
2. **Make Noether conditional first.** Prove `faltingsNoether_of_inputs` in which every input that cannot yet be
   discharged is a typed, named Prop, then discharge the inputs one by one. Never write a bulk uncompiled draft
   of a discharge.
3. **Owners.**
   - The Mumford isomorphism belongs to the Deligne session, with `codex/mumford-branch` as its canonical branch.
   - The Faltings δ, the λ-metric, ω̂ and the pairing belong to this branch, with one file per interface.
   - Every other definition of δ, of a metric or of a pairing becomes a *theorem about* the owner's object
     (section (c)).
4. **Use the Faltings form of Mumford for Noether:** λ(ω²) ≅ λ(ω)^{⊗13} ⊗ O(−Δ). Combined with our Thm 3 it gives
   ω·ω directly, so no Deligne-pairing metric or degree bridge is needed. The Deligne form
   λ(O)^{12} ≅ ⟨ω,ω⟩⊗O(Δ) is accepted as an alternative producer only.
5. **Discharge omega_rel by existence of a Cartier divisor for ω, not by rewriting FRR.** The endpoint is already
   ∀ (omega_rel, eOmega). Constructing one pair instantiates it, and Noether needs D = K + Σ c_σ F_σ anyway.

## (a) Mathematical dependency chain (paper notation; X → B = Spec O_K regular, generic fibre smooth of genus g)

| node | § / pp. | statement |
|---|---|---|
| N1 | §1 | **Green function.** For a smooth positive volume form μ on X_σ: g_μ(P,Q) satisfies ∂∂̄/πi log g(·,Q) = μ − δ_Q, ∫ log g(·,Q) μ = 0, and g(P,Q) = g(Q,P). The metric on O(P) is ‖1‖(Q) = g(P,Q). Admissible means c₁(L̂) = deg(L)·μ. |
| N2 | §1 | **Canonical form** μ_Ar = (i/2g) Σ_j ω_j∧ω̄_j, for an L²-orthonormal basis of H⁰(X_σ,Ω). It is positive for g ≥ 1. |
| N3 | §1 | **Arakelov ω-metric.** ‖dz‖(P) = lim_{Q→P} \|z(Q)−z(P)\| / g(P,Q). For μ = μ_Ar this metric is admissible (Arakelov). |
| N4 | §2, 389–392 | **Arakelov divisors** D = D_fin + Σ_σ r_σ F_σ. **Pairing** (D,E) = Σ_p (D,E)_p log Np + Σ_σ −ε_σ log g_σ(D_σ,E_σ), with (D,F_σ) = deg D_K and (F_σ,F_τ) = 0. **Principal divisors:** (div f, D) = 0. |
| N5 | §2/§4 | **Arakelov adjunction.** For a horizontal prime E: (E, E + ω̂) = log N(𝔇_{E/O_K}) [paper? the exact conductor correction for non-normal E]. For a section P: (P,P) = −(P,ω̂). |
| N6 | §3, 392–400 | **Theorem 1.** For admissible L there is a metric on λ(L) = det RΓ(X_σ, L) with: (i) isometries induce isometries; (ii) scaling the metric by a gives scaling by a^{χ(L)}; (iii) λ(L(−P)) ≅ λ(L) ⊗ L[P]^{−1} is an isometry; (iv) on λ(Ω) it is the L² metric on H⁰(Ω), with H¹(Ω) ≅ ℂ by trace. The metric is unique. |
| N7 | §3, ~p.402 | **δ(X_σ)** is defined by comparing the Thm 1 metric on λ(L)^{−1} ≅ O(Θ)\|_{[L]}, for deg L = g−1, with ‖θ‖ [paper?: the factor exp(±δ/8) and the ‖θ‖ normalization]. |
| N8 | §4, 404–406 | **Theorem 3 (RR).** χ(L) = ½ (L, L − ω̂) + χ(O). Corollary: χ(ω̂) = χ(O). |
| N9 | §5, 407–409 | **Theorem 4 (Hodge index).** (a) The fibre components C_i of F_v = Σ a_i C_i span a negative-semidefinite form with radical ℝ·F_v. (c) For D ⊥ all components and deg D_K = 0: (D,D) = −2[K:ℚ]·ĥ_NT(D_K). (d) Signature. |
| N10 | §5, 410 | **Theorem 5.** ω̂ is nef on horizontal divisors, (ω̂,ω̂) ≥ 0 (g ≥ 2) [paper?: the hypotheses, semistable or minimal]. |
| N11 | §6 | **Faltings height** h(X) = deg(det π_*ω, L² metric (i/2)∫ω∧ω̄) [paper?: placement, §6 or Faltings 1983]. |
| N12 | §6, 411–416 | **Theorem 6 (Noether)**, X semistable: 12 deg det π_*ω = (ω̂,ω̂) + Σ_p δ_p log Np + Σ_σ δ(X_σ) − 4g[K:ℚ] log 2π. Here δ_p is the number of singular points of X_{p̄}. [paper?: Faltings proves this with an unspecified constant a(g); the value −4g log 2π is Moret-Bailly 1989.] |
| N13 | §7, 417–420 | Thm 7 (elliptic curves). Out of scope; usable as a g = 1 regression check. |

**Proof of N12 from the nodes** (the route this roadmap follows):
1. Mumford, integrally and in Faltings' form: μ ∈ λ(ω²) ⊗ λ(ω)^{−13} is a generic section with ord_p μ = δ_p. Then
   χ(ω̂²) = 13 χ(ω̂) − Σ_p δ_p log Np − Σ_σ log‖μ‖_σ.
2. N8 at D = K̂ := K + Σ c_σ F_σ ≅ ω̂ and at 2K̂ gives χ(ω̂²) − χ(ω̂) = (ω̂,ω̂).
   This needs N3 admissibility, so that ω̂ is O(K) up to constants c_σ.
3. Normalization N6(iv) together with H¹(X,ω) ≅ O_K (trace) gives χ(ω̂) = deg det π_*ω.
4. **AN** (archimedean Mumford norm): −log‖μ‖_σ = δ(X_σ) − 4g log 2π, with Faltings metrics on both λ's.
   This is the only deep analytic input. Its proof in Faltings is the moduli argument, with Moret-Bailly for the
   constant.

g ≥ 2 is needed for λ(ω²) = det H⁰(ω²). The case g = 1 needs the Deligne form (N13).

## (b) What exists for each node

| node | existing objects (path : decl) | status |
|---|---|---|
| N1 | `RequestProject/Archimedean/ComplexFibreMultiplicativeGreen.lean:46` `complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q` (for every smooth positive area density A) | [built] |
| N1 | reciprocity: `ComplexFibreGreenReciprocity.lean:225` `complexFibreMultiplicativeGreen_reciprocity` | [built] |
| N1 | **depends on the frame partition P**: no `_partition_independent` lemma exists for the Green function (one exists for form pairings, `ComplexFibreScalarFormPartitionIndependence.lean:172`) | open [conj] |
| N1 | duplicates: Jorgenson spectral `ForwardArakelovGreen.lean` `IsArakelovGreen`/`arakelovGreen` (abstract `LaplaceSpectrum`), `M5ArakelovGreenData` (HEAD `Archimedean/M5ArakelovGreen.lean:65`) | [src]; not used by FRR |
| N2 | `Archimedean/ComplexFibreCanonicalBergmanDensity.lean:39` `complexFibreCanonicalBergmanDensity`: `_integral_one`, `_smooth`, `_pos_iff` (positive iff some form ≠ 0). No base-point-freeness, and no `ComplexFibreSmoothAreaDensity` instance | [src], no olean here |
| N3 | Codex native core, ported: `rr/FaltingsRRActualOriginalOmegaPointMetric.lean:71` `actualOriginalOmegaPointCore` = ‖coord(omegaAdjKaehlerIso v)‖·exp(Re g_reg) | [built] |
| N3 | `rr/FaltingsRRActualGlobalIso.lean:28` `omegaAdjKaehlerIso` (Codex copy of Jorgenson's) | [built] |
| N3 | our chosen-chart metric `rr/FaltingsRRResidueMetric.lean` | [built] but off path (FRR_ARCH_HALF_PLAN §2) |
| N3 | limit characterization ‖dz‖ = lim \|Δz\|/g | not stated anywhere [conj: follows from the Green regular part, `Calculus/GreenDiagonalAsymptotic.lean`] |
| N3 | admissibility for μ_Ar | absent |
| N4 | divisors: `Calculus/FormalArakelovDivisor.lean`; `rr/FaltingsRRActualSignedDivisorLines.lean:542` `actualRRDivisor := FormalArakelovDivisor (actualRRPrime C) (InfinitePlace K)` (private) | [built] |
| N4 | pairing: `rr/FaltingsRRActualIntersection.lean:188` `actualRRIntersection : AdditiveIntersection …`; interface `RequestProject/Faltings/RRVariation.lean:27` | [built] |
| N4 | (div f, D) = 0 | absent geometrically; number-field product formula only: `Calculus/ArakelovPrincipalProductFormula.lean` [src] |
| N4 | (D,F_σ) = deg as a named theorem | not found [conj: it holds by construction] |
| N5 | `rr/FaltingsRRHorizontalTraceRestrictionIntersection.lean:243` `actualRRHorizontalConstant_trace_intersection`: 2 b_E + (E,E) + κ_ω(E) = 0, conditional on `ActualRRTraceAdjunctionIdentity` (now produced from R3) | [built] |
| N5 | b_E is `rr/FaltingsRRHorizontalUnitConstant.lean:101`; b_E = −½ log N(𝔇) is not proved | [conj] |
| N6 | concrete fold metric `rr/FaltingsRRActualNumericalInfinity.lean` `actualRRGreenLambdaNorm`, `_infinite_action` (this is (ii)), `actualRRGreenHaarChi`; `rr/FaltingsRRActualFiniteSignedNorm.lean:257` (insertion fold over `d.support.toList` from a FREE ν0 on λ(O)) | [built] |
| N6 | (iii) holds only along the fixed word. (i) and order independence are open; Codex lists "presentation independence" as OPEN | |
| N6 | complex-fibre-only pieces: `Calculus/Theorem1*.lean` (`Theorem1ThetaCurvatureAlgebra`, `…OriginalGreenFrameInsertion`, `…CanonicalBergmanEvaluation`) | [src] |
| N6 | abstract `Calculus/DetCohomologyDefs.lean` `DetSystem`/`FaltingsTheorem1` | [hyp] |
| N7 | none on Faltings' definition | |
| N7 | `Archimedean/M5DeltaDefect.lean:66` `m5DeltaF` (δ := Mumford norm defect) | [src] |
| N7 | `Archimedean/WentworthConstants_Bosonization.lean:31` field `faltingsDelta` | [hyp] |
| N7 | `Faltings/Degenerating/DeltaAsymptotics_Defs.lean` (Faltings 2021 δ(C_s), a different object) | [src] |
| N7 | theta: Jorgenson `ForwardActualThetaMetric`, `ForwardOriginalJacobiThetaMetricDescent` (model or elliptic only) | [src] |
| N8 | `rr/FaltingsRRHorizontalTraceFramePointNorms.lean:511` `actualFaltingsRiemannRoch_of_cartierFactors`: χ'(D) = ((D,D) − κ_ω(D))/2 + χ'(0) for divisor D, conditional on `ActualRRTraceFrameCartierFactors` (R3, being finished by another agent) and on supplied `omega_rel`, `eOmega`, ν0, P, A | [built] (axioms standard per commit `fce61334a`) |
| N8 | κ_ω: `rr/FaltingsRRLineBundleFinalAssembly.lean:80` `actualRRLineBundleCanonicalPairing` = (D, omega_rel) + Σ d_p δ(E_p) | [built] |
| N8 | old draft `rr/FaltingsRRActualFinalAssembly03.lean` | uncompiled, retire |
| N8 | abstract versions: `Calculus/ArithmeticRiemannRoch_Defs.lean`, `NoetherToRRReverse.lean` | [hyp] |
| N9 | (a), numeric: `Calculus/WeightedFibreHodge.lean`, `Faltings/IntersectionMatrix{,Radical}.lean` | [src] |
| N9 | (c), conditional: `Faltings/RRToHodgeReverse.lean:151,205` (inputs `hRR`, `hThetaDegree`, `hThetaGrowth`); muse-branch `Calculus/HodgeIndex_*.lean` (4c/4d with `NeronTateInput` fields) | [hyp] |
| N9 | geometric fibre matrix | absent |
| N10 | `Calculus/CanonicalSquareNonnegativeReverse.lean:41` (from `hEffectiveCanonicalBound`) | [hyp] |
| N11 | L² pairing on H⁰(Ω): `Archimedean/ComplexFibreIntrinsicHolomorphicFormPairing.lean:107` (`_partition_independent`) | [src] |
| N11 | `M5HodgeMetric.lean` (its P/H choices are pinned elsewhere) | [src] |
| N11 | (i/2) normalization | [conj] |
| N11 | integral H¹(X,ω) ≅ O_K | absent; it is relative duality, DRR lane |
| N12 | numeric ledgers only: `Archimedean/MumfordNoetherLedger.lean`, `DRR/Noether/{Boundary,Comparison,PoweredComparison}.lean` (local node boundary line, with both defects exposed), `Calculus/NoetherReverse.lean`, `Calculus/ReverseNodeNoetherToRR.lean`; Parshin uses `noether g h e Δ δ` as a hypothesis predicate | [src]/[hyp] |
| N12 | mumford-branch `DRR/Noether/MumfordIntegralNodeDescent.lean`, `MumfordSectionBridge.lean` (section orders → integral map; geometric section open) | [src], receipts per branch |
| Mumford | mumford-branch ledger `docs/DELIGNE_NUMBERED_PAPER_LEDGER.md:31,129`: "independent canonical Mumford12 (9.9iii) OPEN"; drr-branch `docs/BRANCH_STATUS.md` critical path 1 "λ(ω²) ≃ λ(O)^13" OPEN; HEAD `Moduli/MumfordRigidity.lean` (`MumfordData`, moduli interface), `DRR/MumfordAbsoluteBridge.lean` (class level, three identification hypotheses) | [hyp] |
| semistable | no `Semistable…` structure in HEAD or mumford-branch (grep) | absent |
| Deligne ⟨,⟩ | `RequestProject/Mumford/DelignePairingGeom.lean:172` (`DelignePairing`); mumford-branch `Deligne/ArithmeticPairing*.lean`; Jorgenson `ForwardDelignePairingMetric.lean` (chart model) | [src] |

Copies of `DRR/Noether/*` and `Mumford/Node*` also sit on zhang, muse, Aristotle and parshin. Treat them as stale
mirrors.

## (c) Duplications and conflicts, with one owner each

| concept | competing objects | owner (reason) | others become |
|---|---|---|---|
| Arakelov pairing | `AdditiveIntersection` (RRVariation) + `actualRRIntersection`; `Calculus/CalcPairing.CalcPairing`; `Calculus/ArithmeticRiemannRoch_Defs.ArakelovData`; muse `ArakelovPairing` | **this branch: `actualRRIntersection` via `AdditiveIntersection`** (built, and FRR is stated in it) | adapters `CalcPairing.ofAdditive` etc. only when a consumer is ported; muse Hodge files are not ported until N9 starts |
| Green function | HEAD `complexFibreMultiplicativeGreen`; Jorgenson `arakelovGreen`; `M5ArakelovGreenData` | **HEAD** (constructed on the actual fibre; FRR uses it) | no bridge unless a consumer needs one |
| ω metric | `actualOriginalOmegaPointCore` (Codex, ported); `FaltingsRRResidueMetric` (chosen chart); M5 "Arakelov metric from Green data"; Jorgenson `h_A` dual to A\|dz\|² in `ForwardDeligneAnomalyNoether` (**a different metric**: area-dual, not residue) | **`actualOriginalOmegaPointCore`**, wrapped by a new all-points def (N7 of the arch plan) | `FaltingsRRResidueMetric` frozen; any use of h_A in the Deligne session must state its ratio to ours as a theorem |
| λ metric | fold `actualRRGreenLambdaNorm`; `DetSystem` (abstract); Quillen (Deligne §1.2–1.5 / Jorgenson); M5 L² | **fold** (it is FRR's χ) | Quillen enters only through AN or Faltings–Quillen comparison theorems; `DetSystem` instantiated from the fold |
| Faltings δ | `m5DeltaF`; Wentworth field; any Deligne §11 or Quillen definition | **this branch, new `faltingsDelta` (theta characterization, N7)**. The paper defines δ through Thm 1, which we own; defining δ := Mumford defect would make Noether a tautology | `m5DeltaF`, the Wentworth field and Quillen definitions are restated as theorems `… = faltingsDelta …` (AN is exactly one of these) |
| Mumford iso | mumford-branch (Deligne/, Mumford/, DRR/Noether/); drr-branch (same DRR/Noether + Mumford node files, older); HEAD Moduli/Mumford*, DRR/Mumford* | **Deligne session, canonical `codex/mumford-branch`**: most recent and active; its ledger owns §9.9(iii); drr-branch is listed by the same session | **we never write a Mumford proof.** We own one interface file (d4) and consume their result by `import` of their module after it lands in HEAD |
| canonical divisor | mumford `MumfordCanonicalDivisor*` (divisor given as data); HEAD `actualRRCanonicalDivisorPresentation` (a Prop) | **this branch, new `rr/FaltingsCanonicalCartier*.lean`** (FRR needs it first) | the Deligne session imports ours |
| semistability, δ_p | none yet; node local algebra on mumford-branch (`DRR/Noether/NodeDiscriminantLine.lean`) | **Deligne session** (they own the node charts) | we import the predicate; fallback: we draft only a 20-line `structure` and hand it over |
| OmegaAdjKaehler | Jorgenson originals; Codex copies `rr/FaltingsRRActualGlobal*`; mumford `Jorgenson/OmegaAdjKaehler/TensorAdjunction*` | **HEAD's ported Codex copies** (already built) | never also import Jorgenson's `OmegaAdjKaehler/*` (clash on `omegaAdjKaehlerIso`) |
| Noether ledgers | `MumfordNoetherLedger`, `DRR/Noether/Comparison.noether_degree_ledger`, `NoetherReverse`, Parshin `noether` | **final theorem `faltingsNoether` (this branch)** | ledgers stay as lemmas; Parshin later consumes `faltingsNoether` |

**How the Deligne session's work plugs in.** It is imported, not copied.
1. We publish `rr/FaltingsIfaceMumford.lean`: a `structure` with only original objects (λ, δ_p and AN are kept
   separate).
2. The Deligne session builds `def mumfordFaltingsForm : FaltingsMumfordInput C …` in *their* module.
3. When it lands in HEAD, we `import` it. If its import closure is too heavy, the declaration is moved once into a
   `…Core` module that the original file `public import`s (coordination rule 1). It is never re-proved.
4. Until it lands, `faltingsNoether_of_inputs` takes the structure as an argument.

## (d) Interface-first design

These are sketches (signatures abbreviated). Each lives in its own file, has exactly one owner, and records its
instance in the same file once the instance exists. Downstream proofs may use **only the fields**. Unfolding a
concrete definition outside the instance file is forbidden.

**d1. Pairing** (`rr/FaltingsIfacePairing.lean`, owner: Noether lane)
```
structure ArakelovPairingSpec (C) (Div := actualRRDivisor C) extends AdditiveIntersection Div where
  fibre_right   : ∀ D σ, pair D (F σ) = genericDegree D        -- (D,F_σ) = deg D_K
  fibre_fibre   : ∀ σ τ, pair (F σ) (F τ) = 0
  horiz_kernel  : ∀ p q, p ≠ q → pair p q = finiteLength p q + Σ_σ ε_σ·(−log g_σ(p,q))
  principal     : ∀ f : K(X)ˣ, ∀ D, pair (arakelovDiv f) D = 0   -- §2, OPEN (M5)
```
Instance: `actualRRIntersection`. The first three fields are [conj] provable by unfolding. `principal` stays a
separate Prop until M5.

**d2. ω metric** (`rr/FaltingsIfaceOmegaMetric.lean`, owner: arch lane)
```
structure ArakelovOmegaMetric (C σ hSmooth P A) where
  norm      : ∀ p : ComplexRationalPoint, pointFibre (omegaAdj C) p → ℝ   (homogeneous, positive)
  residue   : ∀ p (z : local coordinate at p), norm p (dz p) = lim_{q→p} ‖z q − z p‖ / G_A(p,q)
-- separate Prop, only for A = μ_Ar:
def OmegaAdmissible : Prop := c₁(ω̂) = (2g−2)·μ_Ar
```
Instance: `actualOriginalOmegaPointCore`, extended to every p. The `residue` law is an M1 deliverable;
`OmegaAdmissible` is M4. Downstream code uses `residue` only, and uses it for every metric comparison. This rule
retires the need for chart-family bridges.

**d3. λ metric** (`rr/FaltingsIfaceLambdaMetric.lean`, owner: Λ lane)
```
structure FaltingsLambdaMetric (C σ …) where
  N         : ∀ D : Div, pointLambda (complexLine (O D)) → ℝ  (homogeneous, positive)
  scale     : N (D + t•F σ') = exp(−[σ=σ']·t·χgeom D) · N D               -- Thm 1(ii)
  insert    : ∀ horizontal prime E, N (D+E) = transport (insertion iso) (N D ⊗ ‖·‖_{O(D+E)|E})  -- (iii), ANY order
  isometry  : ∀ f, N (D + arakelovDiv f) = transport (·f) (N D)            -- (i), OPEN
theorem FaltingsLambdaMetric.unique : two such with equal N 0 are equal     -- easy from scale+insert
def normalized (M) : Prop := M.N K̂ = L²Hodge ⊗ trace                      -- (iv), needs d5 and K̂
```
Instance: `actualRRGreenLambdaNorm`. `scale` comes from `_infinite_action`. `insert` holds for the fixed word, and
any-order needs swap lemmas (M5a). Every later χ is `haarChi (M.N D)`. Only the instance file unfolds the fold.

**d4. Mumford input** (`rr/FaltingsIfaceMumford.lean`, owner: Noether lane; producer: Deligne session)
```
structure FaltingsMumfordInput (C) [Semistable C] where
  μ          : generic nonzero section of λ(ω^{⊗2}) ⊗ λ(ω)^{⊗−13}     -- original determinant lines
  ord        : ∀ p, ordAt p μ = nodeCount C p                             -- δ_p
def MumfordNormFormula (M : FaltingsLambdaMetric) (I : FaltingsMumfordInput) : Prop :=
  ∀ σ, −log ‖I.μ‖_{σ, M} = faltingsDelta σ − 4g·log(2π)                  -- AN (Faltings §6 + Moret-Bailly)
```
No instance yet. The producer is the Deligne session: either directly (drr critical path 1) or by deriving it from
the Deligne form plus their algebraic DRR λ(ω²) ≅ λ(O)⊗⟨ω,ω⟩.

**d5. δ and height** (`rr/FaltingsIfaceDelta.lean`, owner: Noether lane)
```
structure FaltingsDeltaSpec (M : FaltingsLambdaMetric) where
  δ      : InfinitePlace K → ℝ
  theta  : ∀ σ L (deg L = g−1, generic), M.N_σ(λ(L)^{-1} ≅ O(Θ)[L]) = exp(−δ σ/8)·‖θ‖(L)   -- [paper?] sign
def faltingsHeight (C) : ℝ := arakelovDegree (det H⁰(X,ω), L² pairing (i/2)∫ω∧η̄)
```
The `theta` field needs N6 for line bundles that are not of the form O(D_arith). Until Thm 1 exists at the
complex-fibre level, `faltingsDelta` is a field of `FaltingsDeltaSpec`, and Noether is stated for every spec. This
is honest, because AN is then a statement about the same δ.

## (e) Work plan

Sizes are in Lean lines, with order-of-magnitude uncertainty. P = parallelizable. Each listed file has one owner,
and its declarations use the owner's prefix.

### Leftovers of FRR in our tree (feed M1–M3)
1. R3 `ActualRRTraceFrameCartierFactors`. Another agent is on it (`…CartierFactorInstance.lean`, and the
   `Scratch_*` files are theirs). Do not touch.
2. `omega_rel`/`eOmega` are still parameters of the endpoint, and κ_ω uses them. Discharge them by M2
   (existence), not by rewriting the endpoint.
3. ν0 is free. The formula holds for every ν0. Noether fixes ν0 by the normalization (M6).
4. The Green function, and hence χ', depends on the frame partition P. Prove `…_partition_independent` for
   `complexFibreNormalizedLogPotential` (M1). Without it, "intrinsic" claims are false as stated.
5. "For every area density": the endpoint is already ∀ A at the variable level. What is missing:
   - a single explicitly typed corollary `faltingsRiemannRoch (A)`, with hCon from hGI;
   - the instance A := μ_Ar (M3).
6. Presentation and line-bundle independence (χ' depends only on the isometry class of Ô(D)): this is d3.isometry
   (M5). Until then, every statement stays divisor-indexed.
7. b_E = −½ log N(𝔇): needed to state N5 in the paper's form (M1, optional for Noether).
8. Retire `FaltingsRRActualFinalAssembly03.lean`. Note the speed debt (`VerticalFixedPowerChi`, 565 s).

### Milestones

**M0. Interfaces and the owner map** (0.5–1k; 1 agent; 2 days).
- Files d1–d5: `rr/FaltingsIface{Pairing,OmegaMetric,LambdaMetric,Mumford,Delta}.lean`. Fields only, plus the
  instances that are easy.
- Add the owner table (section (c)) to FRR_COORDINATION.md §4.
- Risk: designing a field that later cannot be proved. Mitigation: each field is checked against an existing lemma,
  or marked OPEN with a milestone.

**M1. FRR closure and packaging** (1.5–4k; P: 3 pieces).
- (a) Lane F: R3, then the typed corollary in `rr/FaltingsRRFinal.lean`, theorem `faltingsRiemannRoch`.
- (b) Arch lane: `RequestProject/Archimedean/ComplexFibreGreenPartitionIndependence.lean` (P-independence).
- (c) Arch lane: `rr/FaltingsOmegaResidueLimit.lean`, the `residue` law of d2 for `actualOriginalOmegaPointCore`.
- Risk: P-independence may require reworking the normalized potential's definition. Do a 1-day probe first.

**M2. Cartier divisor for ω** (3–8k; Lane K).
- Files: `rr/FaltingsCanonicalCartier{Section,Divisor,Iso}.lean`.
- Content: a nonzero rational section s of `omegaAdj` (generic fibre integral, ω invertible); div s as an
  `actualRRDivisor` with finite support; `O(div s) ≅ omegaAdj` (S2/normality: a section regular at all
  codimension-one points is regular).
- Reuse `actualRRPrimeIdeal_locallyRankOne`, `Calculus/RegularLocalHeightOneGenerator.lean`,
  `Calculus/ForwardReverseS2Glue.lean`.
- Output: an instance of the endpoint's `omega_rel`/`eOmega`.
- Risk (high): no UFD/Hartogs in Mathlib v4.28 [conj]. Probe the S2 glue files before committing to it. Fallback:
  intrinsic κ_ω (vertical adjunction deg ω\|_V), at 2–5k, which does not remove the need for K in Noether.

**M3. μ_Ar as an area density** (2–6k; arch lane).
- File: `RequestProject/Archimedean/ComplexFibreArakelovAreaDensity.lean`.
- Content: base-point-freeness of \|K\| for g ≥ 1 (analytic RR on X_σ, h⁰(Ω(−P)) = g−1), then
  `ComplexFibreSmoothAreaDensity` from `complexFibreCanonicalBergmanDensity`.
- Risk: whether analytic RR or GAGA exists for X_σ is unchecked; `Calculus/Theorem1ActualAnalyticSerreGaga.lean` is
  the first place to look.

**M4. Arakelov admissibility of ω̂ for μ_Ar** (5–15k; arch lane; the main analytic risk before AN).
- Files: `RequestProject/Archimedean/ArakelovOmegaAdmissible*.lean`.
- Content: c₁(‖·‖_res) = (2g−2)μ_Ar, via the mixed derivative ∂_z∂̄_w log G and the Bergman kernel.
- Consequence: ω̂ ≅ Ô(K) ⊗ O(Σ c_σ F_σ) isometrically, so FRR applies at L = ω̂, ω̂².
- Risk: needs Hodge theory of L² one-forms on X_σ. If the Jorgenson spectral Green function is used, it needs an
  explicit bridge theorem to the HEAD Green function first.

**M5. Theorem 1 characterization** (10–40k; Λ lane; P: (a)–(c)).
- (a) `rr/FaltingsLambdaSwap.lean`: insertion order independence (swap: Green reciprocity, already [built]).
  2–5k.
- (b) `rr/FaltingsLambdaPrincipal.lean`: (div f, D) = 0 and d3.isometry. 5–15k. Hard: needs Weil reciprocity on
  X_σ and a finite-part principal-divisor theorem.
- (c) `rr/FaltingsLambdaComplexFibre*.lean`: Thm 1 for all admissible L on X_σ, as input to δ. 10–30k (theta,
  Jacobian, Θ = W_{g−1}).
- Risk: (c) is research-scale in Lean. Noether does **not** wait for it: N12 is proved for every
  `FaltingsDeltaSpec`.

**M6. Normalization and height** (2–5k; Noether lane + Deligne session).
- Files: `rr/FaltingsLambdaNormalization.lean` (ν0 fixed by (iv) at K̂) and `rr/FaltingsHeight.lean` (d5 height;
  χ(ω̂) = deg det π_*ω).
- Input from the Deligne session: integral trace H¹(X,ω) ≅ O_K (relative duality). We consume it by import.
- Risk: the (i/2) vs 1/(2π) conventions move the 4g log 2π term. Pin them once, in this file's header.

**M7. Conditional Noether** (1–2k; Noether lane; can start right after M0).
- File: `rr/FaltingsNoether.lean`.
- Theorem `faltingsNoether_of_inputs`. Inputs (all typed):
  - `faltingsRiemannRoch`;
  - the M2 instance (or an `omega_rel` argument);
  - `OmegaAdmissible`;
  - normalization;
  - `I : FaltingsMumfordInput`;
  - `MumfordNormFormula M I`;
  - `S : FaltingsDeltaSpec M`.
- Conclusion: 12·faltingsHeight·[K:ℚ] = (ω̂,ω̂) + Σ δ_p log Np + Σ_σ S.δ σ − 4g[K:ℚ] log 2π.
- Proof: the four-step chain in (a). It is linear arithmetic once FRR has been instantiated at K̂ and 2K̂.
- Risk: low. Its value is that it fixes the exact input types for everyone else.

**M8. Deligne-session deliverables** (theirs).
- `FaltingsMumfordInput` (Mumford in Faltings form, node orders); `Semistable` and `nodeCount`; relative duality.
- We review their statement against d4 and do not re-prove it.
- Risk: §9.9(iii) is open on their side, with no date.

**M9. AN, the archimedean Mumford norm** (research-scale, ≥20k; arch lane + Deligne session, decided at M7).
- Route F: Faltings §6. Pluriharmonicity of the norm ratio on M_g, then boundary growth.
- Route Q: Deligne §11 (Quillen) plus the Faltings–Quillen comparison (Bost / Gillet–Soulé), which identifies δ.
- The constant comes from Moret-Bailly 1989 in either route.
- Risk: largest in the project. Neither route has a checked lemma on any branch [checked by grep].

**M10. §5 off path** (parallel and optional; Hodge lane).
- Thm 4(a), geometric: build the fibre matrix from `actualRRIntersection` and feed `WeightedFibreHodge` (2–5k).
- Thm 4(c): needs Néron–Tate heights and theta (very large).
- Thm 5 depends on 4.

Order: M0 → {M1, M2, M3, M7} in parallel → M4 → M6 → M5(a,b) → M9. M5(c) and M10 run in parallel when staffed.
The first sorry-free Noether is M7 (conditional). It becomes unconditional only after M2, M4, M6, M8 and M9.

## (f) Coordination rules

1. **One owner per file and per full name.** Owner prefixes:
   - Noether lane: `faltingsNoether…`, `faltingsHeight…`, `faltingsDelta…`, and the `FaltingsIface*` files.
   - Λ lane: `faltingsLambda…`.
   - K lane: `frrCanonical…`.
   - Arch lane: `arakelov…` and `complexFibre…Arakelov…`.
   - Lane F keeps `actualRR…`.
   - Namespaces: `ArithCoh.Faltings.<Lane>`.
   Before creating a declaration, run `git grep -n "def <name>\|theorem <name>\|structure <name>"` over HEAD and
   over mumford, drr, faltings and jorgenson.
2. **Re-export, never copy** (FRR_COORDINATION.md §5 rule 1). Cross-branch reuse is by `import` once the module is
   in HEAD. A port must be byte-identical or recorded in the port log with its source commit. Never take two copies
   of the same packet (OmegaAdjKaehler).
3. **Interfaces before constructions.** A concrete def may be unfolded only inside its instance file. Every
   consumer takes the structure. A second construction of an existing concept must arrive with an equality or
   isometry theorem to the owner's object, in the same commit, or it is not merged.
4. **Compile as you go.**
   - No file over 400 lines without a green `lake build <module>`.
   - Commit only built files, plus WIP commits labeled "not yet verified".
   - Never more than one unbuilt file per agent.
   - Every theorem has a written type (no `def … := by exact h`).
   - `#print axioms` (standard three only) goes in the paired Audit file, not in the producer.
5. **Budgets.**
   - Per declaration: ≤ 60 s elaboration, else split it.
   - Per file: ≤ 300 s (the 565 s `VerticalFixedPowerChi` is the counterexample).
   - Per theorem attempt: ½ day. After 2 failed attempts, write a 10-line obstacle note in this file and re-plan;
     do not push through.
   - Per milestone: re-estimate when 50% of the size estimate is spent.
6. **Statements are frozen at M0.** Changing an interface field needs a note here and a check of every consumer.
   Hypotheses are never weakened silently, and a `Prop` field may never contain its own conclusion.
7. **Status words.** "built" means a local olean plus no sorry. "checked" means a receipt that was actually re-run.
   Everything else is "src", "hyp" or "conj".

## Addendum: reply from the Deligne session (2026-10-30)

- **Mumford / Theorem 9.9:** owned by the Deligne session, on codex/mumford-branch.
  - Entry point: `ArithCoh.Deligne.drr_curve` (RequestProject/Deligne/DRRCurve.lean). The interface names are listed in docs/DELIGNE_FORMALIZATION_STATUS.md, under "Interface for the analytic side".
  - Mumford's isomorphism for genus ≥ 2 is **not proved** and has no date; they call it research-level. Proved are:
    - genus 0 and genus 1, unconditionally (up to sign);
    - hyperelliptic curves, conditional on μ.
  - Decision: M7 (Noether) stays conditional on a named hypothesis with the shape of Mumford's isomorphism. We do not wait for it.
- **Semistability:** UNOWNED. Their curves are smooth P1Covers, and nothing on their side handles semistable fibres, ω on singular fibres, or O(Δ). The Deligne session will raise this with the user.
- **Relative duality:** theirs is Čech Serre/trace duality on P1Covers, not duality on LCI arithmetic surfaces. The LCI case stays on our side.
- **m5DeltaF:** shared infrastructure that neither session owns (RequestProject/Archimedean/M5DeltaDefect.lean). Our theta-based δ is primary, and m5DeltaF becomes a theorem about it. **Keep the name stable or re-export it**, because drr's ArithmeticDRRIsometry and the audits refer to it.
- **Pairing:** ours, with adapters. They advise building the arithmetic-degree bridge natively on our arithmetic surface, not through P1Cover, because a P1Cover over 𝓞_K fails when the class group is nontrivial.
