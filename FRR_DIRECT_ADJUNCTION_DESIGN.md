# Direct route for the horizontal adjunction identity (design, read-only, not compiled)

I've designed the direct route. The main finding: it is much smaller than the 175-module route, but it is not as short as "residue isomorphism plus Mathlib's different". The finite residue duality ω_X(E)|_E ≅ Hom_{O_K}(O_E, O_K) has no counterpart in the repo, and Mathlib only covers the single-generator case. That duality is the one large new piece. Everything archimedean is essentially already written (sorry-free, not yet compiled) or follows quickly from it.

How I measured: "built" means the `.olean` is newer than its source. I did not run lean or lake, and I did not touch `/home/user/falt`.

## 1. What the definitions are

**b_E is not defined through the Serre trace, so it does not need restating.**
- b_E (`rr/FaltingsRRActualHorizontalFullInsertion.lean:120`) = the degree of the line det H⁰(E, O_E), metrised by the unit frame, minus Σ_w mult_w · log V_w.
  - The lattice is DB, the determinant of H⁰(E, O_E) with B = Γ(E.D, ⊤) and L = K ⊗ B (`FaltingsPrimeHorizontalField.lean:53`).
  - The frame norm is QB_w = √det Gram of the unit point basis. The unit metric has coefficient 1 (`FaltingsRRActualFiniteSignedPointGreenNorm.lean:87-93`), so QB_w = |det(evaluations at the points of E_σ)|.
  - V_w is the ordered off-diagonal Green product over the points of E_σ (`FaltingsRRActualUnitOrderedGreenFactor.lean:37`).
  - The module is sorry-free but unbuilt.
- **The pairing** (`FaltingsRRActualIntersection.lean:165,188`):
  - Off the diagonal, the kernel is the Cartier-length finite part plus Σ mult · (Green potentials).
  - On the diagonal, P·P is the degree of O(P)|_P (`FaltingsRRActualRestrictionGreenFrame.lean:184`).
  - The archimedean fibre part is deg p · Σ mult · D.2(w) (`CanonicalRestrictionIntersection.lean:66`).
- **P·(P+ω)** is already identified with deg Norm_E(SI), where SI = omegaAdj ⊗ I_E⁻¹ = ω(E). Its lattice is DW·DB⁻¹ and its log scale is log QW − log QB (`actualRRCanonicalResidueRestrictionLine_degree_intersection`, `:135`). The finite Cartier lengths and Green terms live there and are untouched by either route.
- **What hcanonical gives** (`FaltingsRRActualCanonicalPresentationCore.lean:96`): at each complex point, the Green metric on O(ω_rel) times e^{−2ω_rel.2} equals the residue metric |s/dz|·e^{−g_can}. It is used only on the archimedean frame half:
  - QW = V⁻² · |det Res| (`FaltingsRRActualCanonicalResidueEvaluation.lean:156`).
  - ‖η_j‖ = G_j, where η_j = dt/t at the point (`…CanonicalResidueRepresentative.lean:169,188`).
  - These sit in the 6-module residue group listed under "Existing pieces" below; sorry-free, unbuilt.

## 2. The proof, and the exact gap

The current proof (`FaltingsRRHorizontalAdjunctionProductFormula.lean:72`) needs two facts about some scalar c ∈ K:
- **(F)** span{c}·DB·DW = 1.
- **(A)** ‖σ_w c‖ = |det Res_w| · QB_w for every place w.

Given (F) and (A), the existing linear-arithmetic proof closes 2b_E + deg Norm(SI) = 0 verbatim.

Today c is the global-Serre scalar (`FaltingsRRActualAdjunctionUnitCoordinates.lean:87`). Its (F) is built (`FaltingsRRHorizontalAdjunctionFiniteLog.lean:115`), but its (A) is the open `sorry` (`FaltingsRRActualCanonicalResidueDeterminant.lean:105`) that needs the cluster.

**Direct route:** replace it with c′ = det(Tr_{L/K}(β_i · ρ(ω_k))), where β is the unit frame, ω is the canonical frame of H⁰(E, SI), and ρ: K ⊗ H⁰(E, SI|_E) → L is the generic residue.
- **(F) for c′** follows from N1: ρ(H⁰(E, SI|_E)) = traceDual_{O_K}(B) inside L. The built `detIdeal_dual_mul` (`RequestProject/DRR/Duality.lean:39`), `exists_dual_family` (`:90`) and `detIdeal_map_basis` then give span{c′}·DB·DW = 1.
- **(A) for c′:** σ(Tr_{L/K} x) = Σ_j σ_j(x) (the points are indexed by MaximalSpectrum(ℂ⊗L), `FaltingsPrimeHorizontalSplit.lean:36`). So σ(c′) is the determinant of Σ_j ev_j · res_j, which is exactly `actualRRCanonicalResiduePairingMatrix`. Its norm is already proved to be |det Res|·QB (`rr/FaltingsRRActualResiduePairingMatrix.lean:199`; sorry-free, unbuilt, and its only extra dependency, `FaltingsRRActualDualRowDeterminant`, is built).
- **Normalizations:** everything is relative to O_K, so NumberField.discr, mixed-embedding covolume, Haar measures and r₂ never appear. The relative discriminant cancels inside DB·DW. Complex places use one embedding with weight mult = 2, and |σ̄c| = |σc|. The factor 2 comes only from V⁻². Signs are the existing −log N convention, and the sum checks to 0.
- **Phase only up to modulus:** the residue vector η_j is chosen by `Classical` choice, but a unit-modulus factor per point multiplies one row and does not change |det|. So the pointwise compatibility is only needed up to modulus.

## 3. Lean lemmas for the direct route

| # | Statement (sketch) | Uses | New? / size |
|---|---|---|---|
| L1 | H⁰(E, O_E) ≃ B = Γ(E.D, ⊤), compatible with L = K⊗B | `OriginalSupportedUnitH0.lean:29` (built) | readback, 100–200 lines |
| L2 | generic residue ρ: K⊗H⁰(E, SI\|_E) ≃ L, via a local equation t of E_K, ρ(α⊗t⁻¹) = α/dt (or the Jacobian formula on an LCI chart) | omegaAdj frames (`OriginalRelativeAdjunctionLineCore.lean:64`, built) | **new**, 0.8–1.5k |
| L3a | Tate / Scheja–Storch: if B = A[x₁..x_n]/(f) is finite free and generically étale, then traceDual_A(B) = J⁻¹·B | Mathlib has only n = 1 (`traceForm_dualSubmodule_adjoin`, `Different.lean:587`) | **new, the hard core**, 2.5–5k |
| L3b | patching: lattice equality is local at primes 𝔭 of O_K; build a presentation of B_𝔭 from LCI charts (free conormal over a semilocal ring) | LCI atlas (built) | **new**, 1–2k |
| L3c | ρ of the chart generator (dx∧…)⊗(g∧)^∨⊗h⁻¹ equals 1/J(g,h) | conormal and ordered-differential frames | **new**, 0.5–1.5k |
| L4 | c′ := det(Tr(β_i·ρω_k)), c′ ≠ 0, span{c′}·DB·DW = 1 | L1–L3, `detIdeal_dual_mul`, `exists_dual_family` | 200–400 |
| L5 | log N(DB) + log N(DW) = −Σ mult · log\|σc′\| | copy of `FiniteLog.lean:115` | ~60 |
| L6a | the unit evaluation at point j equals σ_j(β) | point split readback | 150–300 |
| L6b | \|res_j(s)\| = \|σ_j(ρ s)\|, i.e. the generic residue base-changed to the complex chart matches the residue vector η_j | `…GreenResidueVector.lean:534`, `actualSectionDifferentialEquiv` | **new**, 1–2.5k; **risk:** chart independence of the complex adjunction map, already flagged as the main open risk in `FRR_HCANONICAL_ANALYSIS.md` (item 3) |
| L7 | ‖σc′‖·V⁻² = QW·QB | L6, `ResiduePairingMatrix:199`, `Evaluation:156` | ~40 |
| L8 | product formula with c′; the target theorem unchanged (exact statement, hcanonical included) | text of `ProductFormula.lean:72` | ~120 |

**Total new work:** about 5–11k lines in roughly 20–45 modules. On top of that comes building the existing sorry-free unbuilt closure: 24 modules (~4.8k lines) that either route needs, plus `ResiduePairingMatrix` (292 lines).

**Comparison:** the abandoned route's closure is 169 unbuilt modules, about 51.5k source lines (sorry-free source, never compiled).

## 4. Where the direct route could go wrong

1. **The finite duality cannot use Mathlib's different.** E is in general a non-normal order, not O_L. And at points where the fibre is singular, B is not monogenic over O_K. Example: X: uv = p, E: u² = v³ gives B⊗𝔽_p = 𝔽_p[u,v]/(uv, u²−v³), embedding dimension 2. So the Mathlib n = 1 Euler lemma covers only the locally monogenic case.
   - A restricted milestone under that extra hypothesis would be cheap, but it would not be the exact statement you asked for.
   - In general L3a must be multivariable Tate. There is nothing like it in the repo, Mathlib, or the jorgenson branch. That branch adds 1,655 files, all Jorgenson/analytic; none are about trace, residue or the different.
2. **The integral half of the duality cannot be taken from the built global Serre scalar.** Combining integrality of the trace-residue pairing with the built (F) for c only shows c′/c ∈ O_K. Proving it is a unit is the same as the cluster's theorem.
3. **Nothing else forces the cluster.**
   - The DW lattice abbreviation sits in `FaltingsRRActualAdjunctionDeterminant`, which is reachable from built modules.
   - The module defining b_E is unbuilt but independent of the Serre trace. It shares one dependency with the cluster, `FaltingsRROriginalOrderedRetainedGenerator`, which is not specific to the Serre trace.
   - `FaltingsRRActualCanonicalResidueDeterminant` and its `sorry` drop out of the build path once L7 replaces `actualRRAdjunctionCanonicalScalar_metric`.

**Existing pieces the direct route reuses:**
- the residue group `FaltingsRRActualCanonical{GreenResidueVector, ResiduePointNorm, ResidueFrame, ResidueRepresentative, ResidueEvaluation}` and `FaltingsRRActualResiduePairingMatrix` (sorry-free, unbuilt);
- `RequestProject/DRR/Duality.lean`, `RequestProject/DRR/Lattice.lean` and the complex-fibre adjunction modules `ComplexFibreOriginalPrincipalAdjunction` and `ComplexFibreOmegaAdjunctionAssembly` (built).

Helper scripts I used, in `/tmp/claude-0/-home-user/439dba46-ea27-5371-8799-7c0ca3c27f90/scratchpad/adj/`:
- `built.sh` checks build status.
- `closure.py` computes the unbuilt import closure.
- `cluster.txt` and `target.txt` hold the two module lists.