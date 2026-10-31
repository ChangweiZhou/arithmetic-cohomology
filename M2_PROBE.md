# M2 probe (Lane K, prefix `frrCanonical…`): a Cartier divisor for ω

Date 2026-10-31. Goal: `∃ D : RR.Divisor C, Nonempty (RR.divisorSheaf C hregular hdim D ≅ omegaAdj C)`.

## What O(D) is (rr/FaltingsRRActualSignedDivisorLines.lean)
- `O(-p)` = `immersionIdealSheaf` of the reduced closure of `p`. It is locally free of rank one
  (`actualRRPrimeIdeal_locallyRankOne`, private, via `local_heightOne_regularGenerator_of_regular_dim_le_two`).
- `O(p)` = `(commonFrames I_p I_p …).invG`, the chart module of the inverse frame cocycle (chosen by `choice`).
- `O(n·p)` is the n-fold `sheafTensor` power of `O(±p)`. `O(D)` is the tensor product over
  `D.1.support.toList` (ordered by `Classical`). The infinite part is ignored (definitionally).

## Candidate routes
- **(ii), hyperplane/twist: rejected.** `omegaAdj C = det N ⊗ ι^*ω_{ℙⁿ}`. Only the second factor is a twist
  `O(−n−1)`. `det N` is a determinant-cocycle line with no presentation by ideal sheaves in the tree.
- **(iii), "every line bundle is some O(D)" in the tree: absent.** I searched HEAD and the faltings, drr,
  mumford and jorgenson branches. There is no Weil/Cartier, Hartogs or UFD-of-stalks result, and no rational
  section → divisor construction. ForwardReverseS2Glue is about §1→§2 of the paper, not S2/Hartogs.
- **(i), rational section + local factoriality: chosen.** Mathlib has Kaplansky's criterion
  (`UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime`) and Krull's PIT. The tree has
  height-one ⇒ principal in regular local rings of dim ≤ 2. So "stalks are UFDs" costs about 100 lines,
  with no Auslander–Buchsbaum. The tree also has full chart/cocycle machinery:
  - `chartModule`, `lineFrameIso` (L ≅ chart module of its frame cocycle);
  - `chartTensorIso`;
  - `tensorAssocLineIso`, `tensorCommLineIso`, `inverseLineIso`.
  So the global comparison can be done with cocycles instead of S2.

## Built (all `lake build` green, no sorry/axiom, standard axioms only)
| file | lines | content |
|---|---|---|
| rr/FaltingsCanonicalCartierLocal.lean | 187 | regular local dim ≤ 2 domain is a UFD; height-one ⇔ `(t)`, `t` prime; dim 1 ⇒ DVR; stalks of `C.X` are UFDs / DVRs at codim-1 points; local factorization `f·∏b = u·∏a` of rational functions |
| rr/FaltingsCanonicalCartierGauge.lean | 108 | `frrCanonicalGaugeIso`: cocycles differing by a unit coboundary give isomorphic chart modules |
| rr/FaltingsCanonicalCartierDivisor.lean | 144 | isolated step `FrrCanonicalEveryLineIsDivisorial`; M2 from it (`frrCanonical_omegaCartier`, `_finite` with infinite part 0); `frrCanonicalOmegaRel`, `frrCanonicalEOmega`; `frrCanonical_riemannRoch` (RR with omega_rel/eOmega instantiated) |
| rr/FaltingsCanonicalCartierAudit.lean | 26 | `#print axioms` |

## Remaining obstruction (one named statement)
`FrrCanonicalEveryLineIsDivisorial C hregular hdim :=
  ∀ L : C.X.Modules, LocallyRankOne L → ∃ D : RR.Divisor C, Nonempty (RR.divisorSheaf C hregular hdim D ≅ L)`.

Plan for its proof, with size estimates:
- **G1** (~150 lines). Frames `A_x` on neighbourhoods `U_x` (`localFrames_of_locallyRankOne`), so
  `L ≅ chartModule U g` (`lineFrameIso`). Germs at the generic point give `f_x ∈ K(X)^×` with
  `germ(g_xy) = f_x / f_y`.
- **G2** (~250 lines). `ord_p : K(X)^× → ℤ` is the valuation of the DVR `O_{X,p}` (`frrCanonical_stalk_dvr`).
  Define `D_L := Σ_p ord_p(f_{x(p)})`; it does not depend on the chart because `f_x/f_y` is a unit at `p`.
  Finite support: finitely many affine charts, `f = a/b` on each, and the relevant `p` are minimal primes of
  `(ab)` (`Ideal.finite_minimalPrimes`-type lemma).
- **G3** (~300 lines). At each `x`, the height-one primes of `O_{X,x}` correspond to the `p ∈ RR.Prime C`
  with `p ⤳ x`, and `O_{X,p} = (O_{X,x})_q`. So the factorization of `f_x` in `O_{X,x}`
  (`frrCanonical_functionField_factorization`) is `u_x · ∏ t_{p,x}^{ord_p}`. Spread `u_x` and the
  generators `t_{p,x}` to a neighbourhood `V_x`.
- **G4** (~600–1000 lines, hardest). Express `O(D)` as `chartModule V (∏_p (t_{p,x}/t_{p,y})^{n_p})`:
  - frames of `I_p` from a generator on `V_x`;
  - frames of `invG I_p` from `inverseLineIso`;
  - the tensor powers and the `toList` product via `chartTensorIso`.
  This needs Lane F to publish unfolding lemmas for `RR.divisorSheaf` (the list/power structure and
  `O(±p)` are private): about 100 lines in `FaltingsRRPublicNames`. It must not use `mkPrivateNameCore`
  from Lane K.
- **G5** (~200 lines). Refine L's cocycle to `V`. Check `g_xy = (u_x/u_y)·∏(t_{p,x}/t_{p,y})^{n_p}` by
  germ injectivity (X integral). Conclude with `frrCanonicalGaugeIso`.

Total remaining work is about 1.5–2k lines, within the roadmap's 3–8k for M2. The risk is concentrated in G4:
private carriers and sheafTensor/sheafification coherence.

Build times (lake, one slot): Local 10 s, Gauge 8 s, Divisor 23 s; the Divisor+Audit rebuild took 72 s
(including the import load of FaltingsRRPublicNames). Every declaration takes under 5 s.

## Status 2026-10-31: M2 proved (G1–G5 done)
`frrCanonical_everyLineIsDivisorial : FrrCanonicalEveryLineIsDivisorial C hregular hdim` is proved, and
`frrCanonical_riemannRoch` (rr/FaltingsCanonicalCartierRiemannRoch.lean) is unconditional. `#print axioms`
shows only propext, Classical.choice, Quot.sound. The conditional versions in FaltingsCanonicalCartierDivisor
were renamed `…_of_divisorial` / `…Of`.

| file | lines | content | tl.sh |
|---|---|---|---|
| FaltingsCanonicalCartierKrull | 228 | DVR order hom `frrCanonicalOrd`; Krull unit criterion in a UFD | 5 s |
| FaltingsCanonicalCartierPoints | 220 | germs to K(X); height-one primes of stalks ↔ codim-1 points; finite non-unit locus | 5 s |
| FaltingsCanonicalCartierIdeal | 157 | frame generators of immersion ideals: uniformizer at p, unit off Z, transitions | 5 s |
| FaltingsCanonicalCartierCocycle | 125 | `FrrCanonicalRep` (chart line bundles with rational cocycles): unit, tensor, inverse, gauge | 9 s |
| FaltingsRRPublicNamesUnfold | 125 | the single bridge: public names and `rfl` unfoldings of `RR.divisorSheaf`, O(±p), prime ideals | 10 s |
| FaltingsCanonicalCartierDivisorChart | 147 | O(-p), O(p), O(n p), O(D) as represented chart modules | 9 s |
| FaltingsCanonicalCartierOrder | 154 | orders at codim-1 points; unit spreading; line-frame rational functions | 10 s |
| FaltingsCanonicalCartierKrullStep | 115 | local step: f/∏τ^n is a unit of O_x | 9 s |
| FaltingsCanonicalCartierProof | 179 | the assembly (G1–G5) | 10 s |
| FaltingsCanonicalCartierRiemannRoch | 92 | unconditional M2 and RR | 8 s |
