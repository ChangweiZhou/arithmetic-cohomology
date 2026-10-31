# M9m-probe: moduli feasibility for N05, N06 (context N07, N12, N14)

2026-10-31. Read-only probe for milestone **M9m-probe** of FRR_ROADMAP_NOETHER.md (rev 3). No git changes.
One compile check was run (rr/Scratch_M9mProbe_1.lean, `#check` of Mathlib names, EXIT 0, 14 s); the file was
deleted afterwards.

Tags used below:
- **[pdf]**: read on the paper, journal pp. 411–416 (PDF pp. 26–31).
- **[chk]**: checked in the tree, on a branch, or by the compile check.
- **[lit]**: standard literature fact, recalled and not re-verified here.
- **[conj]**: my own assessment or estimate.

## 0. Verdict

1. **The analytic part of the moduli input could be pointwise. The global part could not.**
   - Faltings uses moduli for one thing only: to show that a certain function F of a Riemann surface is
     *globally constant*. F is "Mumford defect minus δ".
   - Every *local* or pointwise ingredient can be stated and proved without A_g or M̄_g: the θ isometry, the
     transformation law, Riemann's theorem for theta characteristics, and the one-node asymptotics.
   - No local argument can give the universal constant. A connectedness-plus-Liouville statement on M_g is
     irreducible. It needs one of:
     - the properness of M̄_g;
     - Satake–Baily–Borel codim ≥ 2 together with Hartogs;
     - an equivalent Teichmüller-theoretic substitute.
   - [conj, argued in §2]
2. **None of the foundations exist.** Mathlib and every branch I checked lack all of the following [chk]:
   - stacks;
   - A_g, M_g and M̄_g;
   - Siegel space as a complex manifold with its Sp(2g,ℤ) action;
   - Siegel modular forms;
   - Hartogs, Koecher and GAGA in several variables;
   - Satake compactification.
3. **The roadmap's M9m size, 60–120k, is too low by a large factor.** A faithful Faltings route is ≥ 400k lines,
   with a research-level tail. The tail is properness of M̄_g, the independence of Δ₀ in Pic(M̄_g)⊗ℚ, and
   stacks over ℤ[1/2]. [conj]
4. **Recommendation: the fallback (Route C, §4).**
   - Turn N05, N06, N07 (global part) and N12 into one permanent named hypothesis,
     `FaltingsModuliInput g`. It is stated in the *summed-over-places* form (§5).
   - N14 then becomes a short theorem: N03 + the hypothesis, about 1–3k.
   - The pointwise content (N07-pt, N08–N10, N13, D04) stays as proved Θ-lane work.
   - By decision 0.7, only the user can authorize this. **Escalate.**

## 1. What Faltings uses from moduli, step by step [pdf]

| step | page | what is done | moduli input actually used |
|---|---|---|---|
| S1 | 411 | Mumford: λ(p_*ω)^{⊗13} ≅ λ(p_*ω^{⊗2}) ⊗ O(Δ) on M̄_g. With Theorem-1 metrics normalized by T1-N, it is an isometry for *some* (singular) metric on O(Δ) | M̄_g and its boundary Δ₀ … Δ_r. Faltings says explicitly that he computes "as if we had a fine moduli space", i.e. powers of line bundles on the stack |
| S2 = Thm 6 | 412 | evaluate at X/O_K. δ_v = log q_v·#nodes for finite v, and ε_v·(invariant of X_v) at ∞ | only that s is canonical, i.e. the global Mumford section is unique up to ±1 (Moret-Bailly). This is **d4**. No A_g |
| S3 = N05 | 412 | for g > 1, A_g(ℂ) is compactified by adding an analytic set of codim g | Satake–Baily–Borel compactification (normal and projective) [lit] |
| S4 = N06 | 412 | an analytic iso of (algebraic) line bundles on A_g, or on its finite covers, is a constant times an algebraic one | N05 + Hartogs on a normal space + GAGA on the projective compactification. **Content actually consumed:** a nowhere-zero holomorphic function on each component of Q(ℂ) is constant. This is a Koecher principle |
| S5 = N07 | 412–413 | Q → A_g (symmetric theta divisors) and P → M_g (theta characteristics), both of degree 2^{2g}; a cartesian square over ℤ[1/2], horizontal maps = Jacobian | algebraic stacks Q and P, and the Torelli map. The pointwise content is Riemann's theorem Θ = W_{g−1} + κ |
| S6 = N08, N09 | 413–414 | the analytic isometry (O(Θ+½(a+Zb))[0])^{⊗2} ≅ Ω^g_A[0], equivariant under Sp(2g,ℤ) up to μ₄. **By S4** it is a constant times an algebraic iso s*Ω^g ≅ s*O(Θ)^{⊗2} on each component of Q | S4 applied on Q |
| S7 = N10, N11 | 414–415 | on the universal curve over P: λ(Rp_*𝓛) = pullback of s*O(−Θ), with norm factor exp(δ/8); family RR ("the technique can be generalized"). The result is an iso λ(ω)^{13} ≅ λ(ω^{⊗2}) over P/ℤ[1/2] whose norm is C·exp(δ). It descends to M_g/ℤ[1/2] | P, M_g, and descent along P → M_g |
| S8 = N12 | 415–416 | extend to M̄_g: λ^{13} ≅ λ(ω²) ⊗ O(Σ c_jΔ_j) with c_j ∈ ℚ; the F₂-fibre contributes only a constant. **c_j = 1**: (a) for j ≥ 1, a separating one-node degeneration, with the theta characteristic of bidegree (j−1, g−j), Y² = Z² = −1, Y·Z = 1, 𝓛² ≅ ω ⊗ O(Y), and generic vanishing of the cohomology of the spin bundle; (b) j = 0 by **GRR on M̄_g**: Σc_jΔ_j ~ ΣΔ_j, and Δ₀ is not torsion | M̄_g, Pic(M̄_g)⊗ℚ, and GRR on M̄_g |
| S9 = N14 | 416 | compare with Mumford's iso. With c_j = 1 the two differ by a unit on M̄_g, which is constant. So the invariant at ∞ is δ(X_v) + const | properness and connectedness of M̄_g, or H⁰(M̄_g, O^×) = ±1 |

**Where moduli is essential.** S1, S2, S6 and S7 are per-curve statements plus *holomorphic dependence in
families*. Only S4, S8(b) and S9 are global. They have one purpose: to show that

  F(X) := −log‖s_Mum‖(X) − δ(X) is independent of X.

S8(a) is local. It is used only because S9 needs the extended iso to have no boundary divisor.

## 2. Is there a moduli-free route? (Question 1)

**(a) "δ_v is an invariant of X_v" (N03, printed Theorem 6).** *Yes, it is moduli-free* [conj, but the reasoning is
short].
- It needs d4 (Mumford, already a permanent hypothesis), T1-i (the Theorem-1 metric is canonical) and T1-N.
- One caveat:
  - Per place, −log‖s‖_w is an invariant of X_w only if s is *the* universal Mumford section (±1). That rigidity
    statement is moduli input.
  - RequestProject/Moduli/MumfordRigidity.lean already has the rigidity machine, with "units = ±1" as a
    hypothesis [chk].
  - If d4 pins s only by `ord_p s = nodeCount`, then s is fixed only up to O_K^×. Then only the *sum*
    Σ_w ε_w(−log‖s‖_w) is well defined, by the product formula. **The d4 field `isMumford` must state which
    of the two holds.** Flag this for M16.

**(b) "c_i = 1 by a local degeneration argument".** *Only partly.*
- Without M̄_g, c_i has no meaning. Its moduli-free counterpart is the leading asymptotics of F along a one-node
  family X_τ → X₀, for |τ| → 0. "c_i = 1" becomes "F(X_τ) = O(1)", with no log|τ| term.
- For a separating node (Δ_j, j ≥ 1), Faltings's own argument (S8(a)) is local:
  - it is an intersection computation on a family over a disc or DVR;
  - but it presupposes that his iso Φ is *algebraic*, or at least meromorphic, across the node. That is exactly
    what S4/N06 supplies.
  - Done analytically instead, one needs three asymptotics:
    - of the Theorem-1 metrics on λ(ω) and λ(ω²) (the singular metric on O(Δ), p.411);
    - of δ (Jorgenson 1990 and Wentworth 1991 [lit]; Faltings 2021, Theorem 7, which the tree has only as the
      hypothesis `Theorem7Data` [chk]);
    - of the Mumford section on an *analytic* plumbing family. d4 is arithmetic only, so a complex-family
      Mumford iso is needed in addition.
- For Δ₀ (non-separating), Faltings does **not** argue locally. He uses GRR on M̄_g and the fact that Δ₀ is not
  torsion in Pic(M̄_g)⊗ℚ. A local analytic replacement exists in principle: the nonseparating asymptotics with
  the −6 log det Y loglog term. It is research-level [conj].

**(c) The global step cannot be avoided** [conj, argued].
- Even with all the local information, F is only known to be a function on M_g(ℂ) that is pluriharmonic in
  families (from S6–S7) and bounded near the boundary (from (b)).
- Concluding that F is constant needs both of the following:
  - (G1) M_g(ℂ) is connected;
  - (G2) a Liouville theorem: a bounded pluriharmonic function on M_g is constant. This follows from:
    - compactness and normality of M̄_g; or, **for g ≥ 3**,
    - the Satake closure of the Torelli image having boundary of codim ≥ 2, plus Hartogs. In that case the
      boundedness from (b), and hence N12, is not even needed [lit/conj: the boundary of J(M_g)⁻ is the image of
      Δ_j, j ≥ 1, of codim 2, and of Δ₀ inside A_{g−1}*, of codim 3].
- Both (G1) and (G2) are global moduli theorems. No per-curve or per-family identity implies them: F could a
  priori be any pluriharmonic function.

**Conclusion.** No moduli-free route to N14 exists. The smallest global input is (G1)+(G2) for the function F. In
Lean it is cheapest to state it directly as "F is constant" (§5).

## 3. Inventory (Question 2) [chk]

**Mathlib** (v4.28.0, in .lake/packages/mathlib):
- **Absent**, by grep over Mathlib/:
  - stacks or moduli of curves (the only hit, "Moduli", is in EllipticCurve/Weierstrass.lean);
  - abelian varieties, Siegel space, Siegel modular forms;
  - Hartogs, Koecher, GAGA, Satake;
  - Teichmüller space (in the complex-analytic sense);
  - several-complex-variables extension theorems.
- **Present** (the `#check` compiled):
  - `Matrix.symplecticGroup`, as a Submonoid of `Matrix (l⊕l) (l⊕l) R`; no action on a Siegel space;
  - one-variable removable singularities, `Complex.differentiableOn_update_limUnder_of_bddAbove`;
  - `ModularFormClass.levelOne_weight_zero_const`. This is the genus-1 analogue of the N06 content: weight-0
    level-one forms are constant;
  - `jacobiTheta₂`, `ModularForm.eta`, `UpperHalfPlane`;
  - `AlgebraicGeometry.IsProper`, `CommRing.Pic`.

**Branches** (git ls-tree and git grep on origin/main ebf5dd541, codex/mumford-branch 7458cab68, codex/drr-branch
d8bde1b3f, jorgenson/branch 8d3760cf7, codex/faltings-branch 339be6407, and HEAD 2c761bdc8):

| item | where | what it is | use for N05–N07/N12 |
|---|---|---|---|
| `Moduli/ModuliProblem.lean` (all branches) | `StableFamily`, `PreModuli`, `IsStack`, `ModuliProblem` | an *abstract* moduli problem over affine bases. The pullback is axiomatized as structure data. There is no existence of M̄_g, no properness and no boundary | it can state "units are ±1" style rigidity, but proves nothing about M̄_g |
| `Moduli/MumfordRigidity`, `MumfordGlue*`, `MumfordCanonical`, `DetCohomology` | all branches | rigidity: two trivializations differ by a unit, so they agree up to ±1 if the units are ±1 (a hypothesis) | the right shape for the d4 normalization in §2(a). Not N05–N07 |
| `Moduli/Weierstrass*` | all branches | the universal Weierstrass family over ℤ[a_i], conditional on H1–H6 | genus 1 only |
| `Theta/Core/Theta.lean` (HEAD) | `IsSiegel Ω` (symmetric with positive definite Im), `riemannTheta`, `thetaChar`, `HalfChar` | θ as a function of a single Ω. No Sp(2g,ℤ) action and no modularity | the base for N08 and N09 |
| `Theta/Core/Statements.lean` (HEAD) | `SpinThetaVanishing` (a Prop, not proved) | the pointwise N13 spin part (T10/T11) | the pointwise half of N07 |
| `Theta/Analytic/Holomorphic.lean` (HEAD) | its docstring says "Mathlib has no Hartogs theorem" | separate holomorphy only | — |
| `Faltings/Degenerating/{Setup,GraphGreen,DeltaAsymptotics_Defs,DefectBridge}` (faltings-branch, HEAD) | the dual graph, `DegenerationInput`, and Faltings 2021 Theorem 7 as the **hypothesis** `Theorem7Data` | combinatorics plus named hypotheses. No geometry | the target shape for δ asymptotics, not a proof |
| Jorgenson `Degeneration/PlumbingFamily.lean` (+ Compactness, Charts) | `BaseCharts X`, `Fiber B τ`: an actual Hausdorff quotient, *non-separating* one-node plumbing of a fixed compact X | real construction. Holomorphic compatibility and metrics are "separate" | a model for Δ₀ families. A separating version (X = X₁ ⊔ X₂) looks like a small generalization [conj] |
| Jorgenson `Degeneration/Fay*.lean` (~50 files, no `sorry` found by grep) | one-node period-matrix block limits from actual plumbing-cycle integrals (`FayActualOneNodePeriods`, `FayBPeriodMatrix`, `FayBPeriodLimits`) | Fay Prop. 2.2 in o(1) form. "Identifying this cycle system with a topological symplectic marking remains a separate task" | the input for the asymptotics of θ and δ along Δ₀ |
| Jorgenson `ForwardRiemannThetaDegeneration.lean` | θ(0,Ω_τ) → θ(0,Ω₀); Jorgenson Cor. 2.3 and Thm 2.4, with `OneNodePeriods` as input | proved from that input | the ‖θ‖ asymptotics |
| Jorgenson `ForwardFiniteThetaOneNode`, `ForwardTateThetaOneNode`, `ForwardPlumbing*`, `ForwardBiellipticModuli` | self-described "uncompiled source drafts" | not built | — |
| Jorgenson `ForwardDeligneAnomaly*`, `ForwardDeligneQuillenMetric` | the Deligne/Quillen conformal anomaly, 12·Δh_Q(O) = Δ log‖⟨ω,ω⟩‖ | analytic pluriharmonicity-type input for *one* curve under a conformal change, not under moduli variation | not directly usable |

I did **not** check whether the Jorgenson Degeneration files have `.olean` files on that branch. I only grepped
for `sorry` and `axiom`.

## 4. Routes, milestones, sizes and risks (Question 3)

### Route A: Faltings as printed (full moduli)

| milestone | content | size [conj] | risk |
|---|---|---|---|
| A1 Siegel space | H_g as a complex manifold, the Sp(2g,ℤ) action, Γ(2) and the theta group, the θ multiplier | 10–25k | moderate. Mathlib has only the symplectic Submonoid |
| A2 reduction theory | Minkowski/Siegel fundamental domain, finiteness | 25–60k | high. Nothing exists, even for GL_n(ℤ) |
| A3 = N05 | the Satake compactification as a normal complex space; boundary codim g | 80–200k | **research-scale.** Needs normal complex spaces, which Mathlib lacks entirely |
| A4 = N06 | Hartogs on normal spaces, and GAGA (or Koecher) | 40–150k | very high. GAGA is a project in itself |
| A5 = N07 | the stacks Q, P, M_g over ℤ[1/2], the Torelli map, the cartesian square | ≥150k | **research-scale.** No stacks in Mathlib |
| A6 = N12 + S9 | M̄_g proper, GRR on M̄_g, Δ₀ non-torsion, H⁰(M̄_g, O^×) = ±1 | ≥200k | **research-scale.** Deformation theory and properness of M̄_g |
| total | | **≥ 500k** | not feasible within this project [conj] |

### Route B: a Koecher shortcut on the analytic side only (no stacks)

- **Plan.**
  - Replace N06 by "a nowhere-zero holomorphic function on H_g, invariant under Γ up to a finite character, is
    constant". For g ≥ 2 this follows from Koecher via Fourier–Jacobi expansions, with no compactification needed
    [lit].
  - Replace N07 by its pointwise analogue (characteristics ↔ theta characteristics; 2^{2g} of them, even/odd
    counts).
- **Gap.**
  - This proves S6, the θ/Ω isometry being "algebraic up to a constant", only in the weak sense that its norm
    ratio to *any* other Γ-equivariant iso is constant.
  - S9 still needs F constant on M_g. That is (G1)+(G2) from §2(c), which this route does not reach. It would
    need Teichmüller space, the holomorphy of the period map, and the codim-2 Satake boundary of the Torelli
    closure (g ≥ 3), plus a separate argument for g = 2.
- **Sizes.** Koecher 30–60k [conj]. The (G1)+(G2) part is research-scale.
- **Verdict.** It removes A3 and A5 but not the global wall. Not recommended.

### Route C: fallback, named hypothesis (recommended)

| milestone | content | size [conj] | risk |
|---|---|---|---|
| C1 (in M16) | write `FaltingsModuliInput g` in rr/FaltingsIfaceModuli.lean (N lane) as interface **d8**. Its docstring maps N05, N06, N07 (global), N12 and S9 onto it | 0.2–0.5k | low. It needs the d4 and d5 *names* |
| C2 (after M7, M8c) | `faltingsNoether_delta`, N14 as printed (statement in §5), from N03 + d8 | 0.5–2k | low. Linear arithmetic over places. Needs `faltingsDelta` to be the **concrete** D04 instance, not a `FaltingsDeltaSpec` variable (§4, d5 rule) |
| C3 (Θ lane, optional but in scope) | N07-pt: theta characteristics of X ↔ half-integer characteristics. There are 2^{2g} of them, 2^{g−1}(2^g+1) even. It follows from T10/T11 | 3–8k | moderate. Rides on M8b |
| C4 (not recommended now) | a local consistency check of d8: F(X_τ) = O(1) along `Fiber B τ` | 60–150k | high. Needs the Mumford iso on analytic families and Theorem7Data discharged. Value: only a sanity test of the hypothesis |

**Risks specific to Route C.**
- **(R1) Strength.** N14 becomes N03 + d8, which is nearly tautological. That is honest only if d8 is stated in
  the paper's weakest form: some constant c_g, uniform in K, X and the place.
  - This complies with rule (f)3: the conclusion re-quantifies `∃ c` and does not expose a field.
  - The status words must say "hypothesis" for N05–N07 and N12, and "built from a hypothesis" for N14.
- **(R2) Unit ambiguity.** A per-place form needs d4 to pin s to the universal section (±1). The summed form does
  not. Use the summed form unless M16 makes `isMumford` pin s.
- **(R3) Normalization drift.** c_g absorbs every constant: T1-N, the 2^{−g/2} of D02, the μ₄ ambiguity of N09,
  and the "constant on each connected component of P". Do **not** assert a specific c_g, such as Moret-Bailly's
  −4g log 2π, unless it is separately proved.
- **(R4) Consumers.** With Route C, N08–N10 (M9θ) lose their only consumer, N14. They remain in-scope rows with
  their own statements. M9θ stays scheduled, but it leaves N14's critical path.

## 5. The fallback precisely

**Status of the rows.**
- N05, N06, N07 (the stack and cartesian-square half) and N12 → **hypothesis**. All are absorbed into d8.
- N07-pt (pointwise characteristics) → Θ lane (C3).
- N14 → **built from d8 + d4** once M7 and M8c are done.
- M9m (60–120k) is retired. M9 shrinks to C2 (0.5–2k).

**d8** (sketch; the names follow the roadmap's prefixes, and the types are those of d4, d5 and M16):

```lean
/-- Faltings 1984 pp.412–416 (N05, N06, N07 global part, N12, and the final comparison), packaged.
For genus g ≥ 2 there is ONE real constant c such that for every number field K, every semistable
regular X/𝓞_K of genus g, and every Mumford input M for X, the archimedean Mumford defect equals
Faltings's δ up to c, summed over the infinite places with weights ε_w = w.mult.
Permanent named hypothesis (user decision required), like `FaltingsMumfordInput`. -/
structure FaltingsModuliInput (g : ℕ) : Prop where
  two_le : 2 ≤ g
  arch_defect : ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : SemistableArithSurface K)
      (hg : X.genus = g) (M : FaltingsMumfordInput X),
      ∑ w : InfinitePlace K, (w.mult : ℝ) * mumfordNormDefect M w
        = ∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsDelta (X.complexFibre w) + c)
```

- `SemistableArithSurface`, `FaltingsMumfordInput`, `mumfordNormDefect` and `faltingsDelta` are the
  d4/d5/Deligne-session types. None exists yet (no rr/FaltingsIfaceMumford.lean and no `faltingsDelta` on HEAD
  [chk]).
- `faltingsDelta` must be the D04 definition (M8c).
- If M16 makes d4 pin s to ±(universal section), add a per-place field. Its statement is
  `∀ w, mumfordNormDefect M w = faltingsDelta (X.complexFibre w) + c`, with the same c.

**N14 becomes:**

```lean
theorem faltingsNoether_delta {g : ℕ} (hmod : FaltingsModuliInput g) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : SemistableArithSurface K)
      (hg : X.genus = g) (M : FaltingsMumfordInput X),
      faltingsChi X.omegaHat = (1/12) * (X.omegaPair + ∑ p ∈ X.badPrimes, (X.nodeCount p : ℝ) * Real.log (p.absNorm)
        + ∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsDelta (X.complexFibre w) + c))
```

- Proof: the M7 form of N03, with the archimedean term Σ ε_w·mumfordNormDefect, rewritten by `hmod.arch_defect`.
- The hypotheses are d4, d8, and the M7 inputs (the R00 instances).
- This is exactly the p.416 claim: "the invariant of X_v differs only by some fixed constant from δ(X_v)".

## 6. Ledger: checked vs conjectured

- **[chk]**
  - Every statement in §3.
  - The paper content in §1 (journal pp. 411–416, read).
  - No d4/d5 files on HEAD.
  - HEAD is 2c761bdc8, not the roadmap's 971789ac7.
- **[lit]**
  - Satake–Baily–Borel codim g.
  - Koecher's principle for g ≥ 2.
  - The Jorgenson and Wentworth δ asymptotics.
  - Moret-Bailly's units ±1.
  - The codim of the Torelli-closure boundary.
- **[conj]**
  - All sizes.
  - "No moduli-free route" (§2(c)). This is an argument, not a theorem.
  - That the separating plumbing is a small generalization of `Fiber B τ`.
  - That N12 is unnecessary for g ≥ 3 via Satake + Hartogs on M_g.
