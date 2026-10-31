# Deligne, "Le déterminant de la cohomologie": formalization map

Reference: `docs/references/deligne_determinant_cohomology_en.tex`.

## Merge of drr-branch (2026-10-31)

`origin/codex/drr-branch` at d8bde1b3f was merged into `codex/mumford-branch` at f37d4a427
(merge base 24a9d656a). What this means for the Deligne formalization:

- **Headline results unchanged.** `ArithCoh.Deligne.drr_curve` and its corollaries
  (`drr_curve_rk`, `_i`, `_ii`, `_theta`, `_P1`, `_hyp`, `_weierstrass`) rebuild in the merged tree,
  and `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`.
- **Infra layout.** Shared infra (BaseLinear, ClosedImmersion, Curves, PNCohomology,
  SerreLambda, SheafCohomology, TwistGeneration) now uses drr's Core/facade split. Every facade
  `public import`s its Core, so full names and import paths are unchanged. That includes the
  names FRR consumes (DRR/Duality, DRR/Lattice, Deligne/Norm, ArithmeticQuasicoherentAmplitude,
  SerreTargetFrames*, ExternalTensor*, omegaAdj, arithmeticSerreTarget, complexFibre).
- **New drr material.** drr's DRR sources (OriginalTwoOrder* determinant chain, HorizontalCube,
  Noether, InsertionMaps, PairingMaps Cores) are in the tree. Some drr sources were never compiled on
  drr; they are recorded as pre-existing failures in the receipt, and their dependents (including
  the OriginalTwoOrder* determinant theorems) are not yet verified.
- **Post-merge fixes.** Two local `maxHeartbeats 400000` bounds in SerreLambda;
  `IsometryDegreeBridgeCounterexample` is now a `module`; three kernel audits now select Core modules.
- **Receipt:** `verification/merge-drr-2026-10-30/RECEIPT.txt`. It lists the waves, exit codes,
  axiom reports, the source scan (0 hits) and the 25 pre-existing failures.

## A06 (Claude worker A06): relative duality / rank Serre duality for FRR — handoff 2026-10-31

**Proved (M1, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M1_p1cover_serre_rank.txt`).**
Target 1 is done: `RR.P1C.p1Cover_finrank_h1_eq_h0_omega` / `_h0_eq_h1_omega` and the `𝒪`/`ω`
forms `_h1_unit_eq_h0_omega` / `_h0_unit_eq_h1_omega` (`Deligne/P1CoverSerreRank.lean`), via the
general `SerreData.finrank_h0_dual_eq_h1` / `_h1_dual_eq_h0` (`Deligne/SerreRank.lean`) and
`IsQIso.cohH0Equiv` / `cohH1Equiv` (`Deligne/QIsoCohomology.lean`). The proof uses
`p1Bundle_isSerreDuality` (via `(sD C t).duality`) transported along `traceDualOf`.

**Proved (M2, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M2_two_chart_hr.txt`).**
Item 2(ii) and the `𝒪` half of 2(i) are done. `A06.twoChartHR1` / `twoChartHR0` / `hr1Equiv` /
`hr0Equiv` (`Deligne/TwoChartHR.lean`) give the `R`-linear `HR = Čech` comparison for two opens
with vanishing `H¹`, through restriction-compatible section identifications (`ChartSections`).
`A06.complexUnitFrame` (`Deligne/ComplexFibreChartModel.lean`) is a local frame of `𝒪` on every
open of `X_σ`. `A06.arakelovAlgebraicSerreDualityRank_of_chartModel` proves FRR's statement from
`ComplexFibreChartModel C σ`. That structure holds only section-level data: a `P1Cover ℂ`,
`OmegaData`, affine `U ⊔ V = ⊤`, and `ChartSections` for `𝒪` and `omegaAdj C`.
**Proved (M3, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M3_scheme_p1_chart.txt`).**
`A06.arakelovAlgebraicSerreDualityRank_of_omegaChart` (`Deligne/ComplexFibreOmegaChart.lean`)
proves FRR's statement from exactly two inputs.
(a) `Ch : SchemeP1Chart (baseHom (complexFibreMap C₀ σ))` with
`[Module.Finite ℂ[X] Ch.A0] [Module.IsTorsionFree ℂ[X] Ch.A0]` and the same for `A1`. Concretely:
affine `U ⊔ V = ⊤`, `U ⊓ V = D(x) = D(y)`, `xy = 1`, and `Γ(U)` finite torsion-free over `ℂ[x]`.
(b) `ComplexFibreOmegaChart C σ Ch`: `Ω : OmegaData Ch.cover` together with frames of
`complexLine (omegaAdj C)` on `U` and `V` whose overlap transition is `Ω.w`.
From these, the `P1Cover` (`SchemeP1Chart.cover`, via `P1Cover.ofField`) and all `𝒪` data are
constructed (`Deligne/SchemeP1Chart.lean`).
**Proved (M4, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M4_dual_chart.txt`).**
`A06.arakelovAlgebraicSerreDualityRank_of_traceDualChart` (`Deligne/ComplexFibreTraceDualChart.lean`)
and `_of_dualChart` (`Deligne/ComplexFibreDualChart.lean`) prove FRR's statement from (a) as above
and a weaker (b). The new (b) is `ComplexFibreTraceDualChart C σ Ch`: ℂ-linear isomorphisms
`Γ(U, omegaAdj) ≃ Hom_{ℂ[x]}(Γ(U), ℂ[x])` (`trD x₀`), `Γ(V, omegaAdj) ≃ Hom_{ℂ[y]}(Γ(V), ℂ[y])` and
`Γ(U ⊓ V, omegaAdj) ≃ Hom_{ℂ[x^±]}(Γ(U ⊓ V), ℂ[x^±])` (`TDH.hom01`). They must be compatible with restriction by values:
`Θ(ρ₀ a) = η₀(a)` and `Θ(ρ₁ c) = x⁻² η₁(c)(x⁻¹)`. **No frame of `omegaAdj` on the charts is needed.**
Why this matters: M3's (b) asked for frames of `omegaAdj` on both `D₊(ℓ₀)` and `D₊(ℓ₁)`. For forms of the ambient `ℙᴺ`
that is false in general, since `K_X` need not be equivalent to a divisor supported on a hyperplane
section. Do not pursue chart triviality of `ω`. `PrincipalTraceDual`/`OmegaData.ofPrincipal` remain
available for the special charts where it holds.
**Proved (M5, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M5_kaehler_trace_chart.txt`).**
`A06.arakelovAlgebraicSerreDualityRank_of_kaehlerTraceChart` (`Deligne/ComplexFibreKaehlerTraceChart.lean`)
proves FRR's statement from three arguments.
1. `e : complexLine C₀ σ (omegaAdj C) ≅ (complexFibreMap C₀ σ).kaehler`. FRR already has this as
   `ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso C σ hSmooth`, a proved theorem in
   `rr/FaltingsRRActualGlobalIso.lean` (ported from `jorgenson/branch`). It is taken as an argument,
   not imported. Porting the jorgenson closure into mumford under `RequestProject/Jorgenson/...`
   would put a second copy of the same fully-qualified names into FRR's import graph.
2. `Ch` with finite torsion-free charts, as (a) below.
3. `KT : KaehlerTraceChart C σ Ch`. This is pure algebra on the chart rings: ℂ-linear isomorphisms
   `Ω_{A₀/ℂ} ≃ trD x₀`, `Ω_{A₁/ℂ} ≃ trD y₁` and `Ω_{A₀₁/ℂ} ≃ TDH.hom01`. They must satisfy
   `b01(ρ₀b • d(ρ₀a))(ρ₀c) = b0(b • da)(c)` and `b01(ρ₁b • d(ρ₁a))(ρ₁c) = x⁻² b1(b • da)(c)(x⁻¹)`.
   The intended maps are `ω ↦ (c ↦ Tr(c·ω/dx))`, and `ω ↦ (c ↦ −Tr(c·ω/dy))` on `V` (the sign absorbs `dy = −x⁻²dx`).
The sheaf plumbing is done here: `isoRSec` and `affineKaehlerRSec` (from
`kaehlerToSections_bijective_of_isAffineOpen`), with restriction compatibility.
**Proved (M6, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M6_monogenic_kaehler_dual.txt`).**
This is (b') in the monogenic case, over any commutative rings (`Deligne/MonogenicKaehler.lean`, `MonogenicKaehlerDual.lean`).
Hypotheses: `A` a `k`-algebra with a derivation `d`, `d x = 1`, `Ω_{A/k} = A dx`; `B = A[X]/(f)`, `f` monic; and the
Jacobian condition `α f'(θ) + β f^d(θ) = 1`. Then `A06.MK.kaehlerDual : Ω_{B/k} ≃ₗ[k] Hom_A(B, A)`, with
`Φ(ω)(c) = ℓ(ψ(ω) c)`, `ψ(b • da) = b δ(a)`, `δ = f'(θ) d/dx` (`kaehlerDual_D`), and
`Φ(ω)(f'(θ) c) = Tr_{B/A}(c ψ(ω))` (`trace_eq_kaehlerDual`), i.e. `Φ(ω) = Tr(· ω/dx)`.
`polynomial_D_eq` supplies `Ω_{k[X]/k} = k[X] dX`. This **avoids the different ideal and the tame exponent
entirely**: the Jacobian condition (from smoothness: `Ω ⊗ κ(P)` is 1-dimensional, so `f'(θ)` and
`f^d(θ)` cannot both lie in `P`) replaces `v_P(𝔇) = e − 1`.
**Proved (M7, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M7_jacobian_loc_kaehler_dual.txt`).**
Step (ii) below is done abstractly, and so is `hΩ` for localizations of `k[X]`.
`A06.MK.jacobian_of_cyclic` (`Deligne/MonogenicJacobian.lean`): if `Ω_{B/k}/PΩ` is cyclic for every maximal `P`, then
the Jacobian condition holds. `A06.MK.kaehlerDualLoc` (`Deligne/LocKaehlerDual.lean`): for `T` any localization of `k[X]` (`IsLocalization S T`),
`B = T[X]/(f)` with `f` monic and `Ω_{B/k}/PΩ` cyclic everywhere, we get `Ω_{B/k} ≃ₗ[k] Hom_T(B, T)`, with
`trace_eq_kaehlerDualLoc`: `Φ(ω)(f'(θ)c) = Tr_{B/T}(c ψ(ω))`. To use it on a chart ring, two inputs are still needed:
cyclicity of `Ω/PΩ`, which follows from `hSmooth` via `Algebra.IsStandardSmoothOfRelativeDimension` (`Ω` free of rank 1 on a
basic-open cover), and the iso `B_𝔪 ≅ T[X]/(f)` of step (i).
**Proved (M8, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M8_loccyc_smooth.txt`).**
Handoff item 1 (`hcyc`) is done. `A06.LC.LocCyc k A` (`Deligne/LocCycKaehler.lean`) says `Ω_{A/k}` is cyclic on a
basic open around every prime. It transfers along quotients, isomorphisms and localizations (`LocCyc.of_surjective`,
`of_isLocalization`, `of_span`), and `LocCyc.cyc` is exactly M7's `hcyc`. `locCyc_of_locally` derives it from
`RingHom.Locally (IsStandardSmoothOfRelativeDimension 1)`. `A06.LC.complexFibre_locCyc` / `locCyc0/1/01`
(`Deligne/ComplexFibreLocCyc.lean`) give `LocCyc ℂ Γ(U)` on every affine `U ⊆ X_σ` from FRR's `hSmooth`.
So for `B ≅ A_𝔪` (a chart ring localized), `hcyc` is `(locCyc0 … ).of_isLocalization … |>.of_surjective … |>.cyc`.
**Proved (M9, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M9_local_monogenic.txt`).**
Handoff item 2 (local monogenicity) is done, by the route "special fibre is `∏ k[t]/tᵉ`, CRT generator, Nakayama,
characteristic polynomial". For `A` finite free over `k[X]` (`k` algebraically closed) with `LocCyc k A`:
`A06.LC.exists_gen_bloc` / `blocEquiv` (`Deligne/ChartLocalMonogenic.lean`) give
`Tloc a [X]/(cp θ) ≃ₐ[Tloc a] Bloc A a` (`Tloc a = k[X]_{(X−a)}`, `Bloc A a = A_{(X−a)}`, `cp θ` monic), and
`locCyc_adjoinRoot` gives `hcyc` for that model. Ingredients: `exists_adjoin_eq_top_local` (`ArtinMonogenicLocal`),
`exists_adjoin_eq_top` (`ArtinMonogenic`), `adjoin_eq_top_of_mod` / `monoEquiv` / `exists_gen_loc` (`MonogenicNakayama`).
So `kaehlerDualLoc` applies at every point: `Ω_{AdjoinRoot (cp θ)/k} ≃ₗ[k] Hom_{Tloc a}(AdjoinRoot (cp θ), Tloc a)`
(needs `natDegree (cp θ) = n+1`, i.e. `finrank > 0`; `cp_natDegree` = `LinearMap.charpoly_natDegree`).
**Proved (M10, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M10_chart_kaehler_dual.txt`).**
Handoff item 3 (gluing) is done. `A06.LC.chartKaehlerDual` (`Deligne/ChartKaehlerDual.lean`): for `k` algebraically
closed of characteristic 0 and `A` finite free over `k[X]` with `LocCyc k A` (and `Nontrivial A`;
`exists_chartKaehlerDual` covers `A = 0`), there is `Ω_{A/k} ≃ₗ[k] Module.Dual k[X] A` with
`chartKaehlerDual_apply : algebraMap k[X] k(X) (e ω c) = Tr_{L/k(X)}(c · nu hA ω)`, where `L = Lf k A = A ⊗ k(X)` and
`nu hA : Ω_{A/k} →ₗ[A] L` has `nu_dx : nu (dx) = 1`. Route:
`sepP` (generic étaleness: the Jacobian condition forces `f` squarefree over `k(X)`, so `v f'(θ) = s ≠ 0`; `Deligne/LocSep`),
`isUnit_fP'` (`f'(θ)` a unit in `L`), `fP'_mul_eq` (uniqueness of `ω/dx`: any `A`-linear `ν` with `ν(dx) = 1` has
`f'(θ) ν = ψ` on every local model), `algebraMap_PsiP` (local duality `PsiP` at `P` equals `Tr(c · ω/dx)`), `Phi0_mem`
(values in `k[X]` via `MaximalSpectrum.iInf_localization_eq_bot`), `Phi_bijective` (`bijective_of_isLocalized_maximal`).
The local model at any maximal `P` is `AdjoinRoot (fP P hA)` with `algA`, `isLoc_model` (`Deligne/ChartModel`).
Free from finite + torsion-free: Mathlib's `Module.free_of_finite_type_torsion_free'` (instance).
**Proved (M11, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M11_kaehler_trace_chart.txt`).**
Handoff item 4 is done: `KT` is constructed, with no hypotheses beyond the chart and `hSmooth`.
`A06.kaehlerTraceChart C σ hSmooth Ch : KaehlerTraceChart C σ Ch` (`Deligne/ChartKaehlerTrace.lean`) works for every
`SchemeP1Chart` of `X_σ` with finite torsion-free chart rings. Consequently
**`A06.arakelovAlgebraicSerreDualityRank_of_chart C σ hSmooth Ch e`** gives FRR's exact conclusion from three inputs:
`e` (FRR's `omegaAdjKaehlerIso`, in FRR's shape), `hSmooth`, and the chart `Ch`. Route:
(i) `LC.dualTrD : Module.Dual k[X] A ≃ₗ[k] trD x` and `LC.kdualX` (M10's dual, `k[X]`-linear, including `A = 0`;
`Deligne/ChartDualTrD`). From these, `KTC.b0` is `Tr(· ω/dx)` and `KTC.b1` is `−Tr(· ω/dy)`.
(ii) `KTC.b01` is `IsLocalizedModule.linearEquiv` of `f0 : Ω_{A₀} → Ω_{A₀₁}` against `k[x]^d → k[x^±]^d`
(`Deligne/ChartOverlapDual`), so `b01_h0` holds by construction. `lmap_b01` shows `b01(ω)(z) = Tr_{L₀/k(X)}(z · ν₀₁ ω)` in `k(X)`.
(iii) `b01_h1` is proved by combining four facts:
`nu_unique` and `nu01` (`Deligne/ChartOverlapSide`);
`betaL : L₁ ≃+* L₀`, which is `ι`-semilinear for `ι : X ↦ 1/X` on `k(X)`;
`trace_betaL` (`Algebra.trace_eq_of_equiv_equiv`);
`nu01_map1 : ν₀₁(ω) = −β(y)² β(ω/dy)`, from uniqueness of `ω/dy` and `d(xy) = 0` (`Deligne/ChartOverlapCross`).
These are then put through `lmap_twist` (`lmap (x⁻² q(x⁻¹)) = X⁻² ι q`; `Deligne/ChartIota`).
**Proved (M12, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M12_chart_finite_torsionfree.txt`).**
Handoff item 5 (c) and (d) are done, for every `SchemeP1Chart`. `A06.SchemeP1Chart.finite0/1`
(`Deligne/ChartFiniteTorsionFree.lean`): if `f : X → Spec k` is universally closed and locally of finite type, the
chart rings are finite over `k[x]`, `k[y]`. Route: `A06.CF.finite_of_cover` (`Deligne/ChartFinite.lean`), valuative
criterion for `Spec Γ(U) → 𝔸¹` (`CF.existence`; core `CF.preimage_eq_top`: the lift `Spec R → X` from properness of
`X` lands in `U`, since otherwise `y · x = 1` with `x` integral makes `y` a unit), then integral + finite type.
`A06.SchemeP1Chart.torsionFree0/1`: if moreover `f` is smooth of relative dimension one (`k` algebraically closed,
char 0), they are torsion-free. Route: `A06.TF.isTorsionFree_of_locally` (`Deligne/ChartTorsionFree.lean`): an
associated prime `P = Ann(b)` containing `p(x) ≠ 0` has residue field `k` (`res_const`); `Ω_{A_P}` is free of rank one,
which gives `D` and `t ∈ 𝔪` with `D t` a unit (`exists_der_unit`); `TF.eq_zero_of_mul_eq_zero`
(`Deligne/DerivNonZeroDivisor.lean`; `J = t J` for the `t`-power torsion, Nakayama) gives `b = 0` in `A_P`.
Consequently **`A06.arakelovAlgebraicSerreDualityRank_of_schemeChart C σ hSmooth Ch e`** gives FRR's exact
conclusion from `e`, `hSmooth` and **any** `Ch : SchemeP1Chart (baseHom (complexFibreMap C₀ σ))` (no instances).
**Proved (M13, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06M13_chart_xsigma_serre_rank_proof.txt`).**
Item 5' is done, so **target 2 is proved**:
**`A06.arakelovAlgebraicSerreDualityRank_proof C σ hSmooth e`** (`Deligne/ChartXSigma.lean`) has exactly FRR's
conclusion. Its inputs are `hSmooth` and FRR's `e = omegaAdjKaehlerIso C σ hSmooth`; FRR closes its Prop with
`arakelovAlgebraicSerreDualityRank_proof C σ hSmooth (omegaAdjKaehlerIso C σ hSmooth)`. The chart is
`A06.XC.chart = PC.chartOfForms … (embσ C σ) …` (`Deligne/ProjChart.lean`). There `U = X_σ ∩ D₊(ℓ₀)`,
`V = X_σ ∩ D₊(ℓ₁)` and `x = ℓ₁/ℓ₀`, where `ℓ₀ = Σ cⱼXⱼ` and `ℓ₁ = Σ dⱼXⱼ` have integer coefficients
(`XC.exists_forms`). The coefficients come from `AV.exists_cover` (`Deligne/FormAvoid.lean`): use
`c = (1, n, …, nᴺ)`, so that `ℓ₀/Xᵢ` avoids the minimal primes of every `Γ(Wᵢ)`, and `ℓ₁` avoids `V(ℓ₀/Xᵢ)`.
`V(ℓ₀/Xᵢ)` is finite by `D1.finite_primes` (`Deligne/DimOne.lean`; `LocCyc` makes `Q/Q²` cyclic, and Krull's
principal ideal theorem then gives `ht Q ≤ 1`). Finiteness and torsion-freeness of the chart rings are from M12.
**Proved (T3, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A06T3_h0_rank_reduction.txt`).**
Target 3, version (3a), is **stated** and **reduced**, not proved. Namespace `ArithCoh.Deligne.A06.T3`.
FRR had no Lean Prop for target 3. **`H1OmegaDualTarget C`** (`Deligne/A06T3Reduction.lean`) is the exact (3a) shape:
`Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) 𝒪 1) → Nonempty (HR (baseHom C.f) (omegaAdj C) 1 ≃ₗ[𝓞 K]
Module.Dual (𝓞 K) (HR (baseHom C.f) 𝒪 0)) ∧ Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1)`.
Proved pieces:
* `h0UnitEquiv C hGI : H⁰(X, 𝒪) ≃ₗ[𝓞_K] 𝓞_K`, `h0UnitDualEquiv : H⁰(X, 𝒪)^∨ ≃ₗ 𝓞_K` (`Deligne/A06T3H0.lean`;
  `X` integral and `GeometricallyIrreducible (genericFibreMap C)`, FRR's `X.integral`, `X.geomIrred`). The route is
  N13's `Noether.exists_injective_global_toFrac` (`Γ(X, 𝒪) ↪ K`) plus integral closedness of `𝓞_K`.
* `h1Omega_finite`; `h1Omega_isTorsionFree_of_equiv` (the torsion-free half follows from the iso);
  **`h1OmegaDual_iff_trace`**: the target conclusion holds iff `finrank_{𝓞_K} H¹(X, ω) = 1`, `H¹(X, ω)` is
  torsion-free, and some `t : H¹(X, ω) →ₗ[𝓞_K] 𝓞_K` is surjective (`bijective_of_surjective_of_finrank_eq_one`,
  `Deligne/A06T3Lattice.lean`). `surjective_iff_forall_maximal`: surjectivity of `t` is `t ≢ 0 mod v` for every `v`.
* `finrank_h0_unit_eq_h1_omega_proof C σ hSmooth e` (`Deligne/A06T3XSigma.lean`): `h⁰(X_σ, 𝒪) = h¹(X_σ, ω)`, the
  other degree of M13. On the M13 chart, `hr0Equiv` handles `𝒪`. For `ω`, `hr1Equiv` uses `omega_affine_H1`
  (quasicoherent, so `H¹` vanishes on affines) and then `SerreData.finrank_h1_dual_eq_h0`.
* **`h1Omega_finrank_eq_one C σ hGI hSmooth e b0 b1`** (`Deligne/A06T3Rank.lean`): `finrank_{𝓞_K} H¹(X, ω) = 1`.
  Here `b0`, `b1` are FRR's `arithmeticPointH0/H1 C₀ σ L hL` (exact types match, with
  `Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra`), and `e = omegaAdjKaehlerIso C σ hSmooth`.
  **`h1OmegaDualTarget_of_surjectiveTrace C σ hGI hSmooth e b0 b1 htr : H1OmegaDualTarget C`**.
**T3 closed modulo a named classical input (2026-10-31, FRR decision).** `htr` is now the named `Prop` `A06.T3.RelativeDualityTrace C` (RequestProject/Deligne/A06T3Classical.lean): classical Grothendieck relative duality over `𝓞_K` in degree one, kept as a classical input in the same way as Tate/Ogg. `h1OmegaDualTarget_of_relativeDuality C σ hGI hSmooth e b0 b1 hRD : H1OmegaDualTarget C`. FRR does not want (a)–(d) below funded. Receipt RECEIPT_2026-10-31_A06T3C_relative_duality_input.txt.

**Handoff after T3 (open items, exact).**
7. The **one missing theorem** is the argument `htr` of `h1OmegaDualTarget_of_surjectiveTrace`:
   `Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) 𝒪 1) → Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1) ∧
   ∃ t : HR (baseHom C.f) (omegaAdj C) 1 →ₗ[𝓞 K] 𝓞 K, Function.Surjective t`.
   This is relative duality over `𝓞_K` in degree one, and it is research-scale. It is the only content left: rank,
   finiteness, `H⁰ = 𝓞_K` and the lattice algebra are done. Route, per prime `v` of `𝓞_K` with residue field `k(v)`:
   (a) `H¹(X, ω) ⊗ k(v) ≅ H¹(X_v, ω_v)`. This holds because `H²` vanishes on the fibres, so top cohomology commutes
   with base change. Not in the repo.
   (b) Duality on the Gorenstein fibre `X_v` over the finite field `k(v)`: `h¹(X_v, ω_v) = h⁰(X_v, 𝒪)`. The M3–M13
   chart route needs `k` algebraically closed of char 0 (`TF`, `D1`, `res_const`), so a new route is needed. Base
   change to `k(v)‾` may work.
   (c) `H¹(X, 𝒪)` torsion-free ⇔ `H⁰(X, 𝒪) ⊗ k(v) ≅ H⁰(X_v, 𝒪)` for all `v`, by cohomology and base change; with
   `h0UnitEquiv` this gives `h⁰(X_v, 𝒪) = 1`. With (a) and (b), `dim H¹(X, ω) ⊗ k(v) = 1 =` generic rank, so
   `H¹(X, ω)` is projective of rank one, hence torsion-free.
   (d) A trace `t` that is nonzero mod every `v`. One option: the generic trace `H¹(X_K, ω_K) → K` (from the X_K
   duality in `FRR/ZDual*`, worker wt-frr1), shown integral and compatible with the fibre traces of (b). Without
   `t`, (a)–(c) only give an invertible module, whose class in `Pic 𝓞_K` need not be trivial.
   FRR consumption is unchanged: X02/N11/`hlam1` and E09 step 4 need `H¹(X, ω) ≅ 𝓞_K`. By `h1OmegaDual_iff_trace` and
   `h0UnitDualEquiv`, that is equivalent to the target.
**Handoff after M13 (superseded by T3 for target 3: (3a) chosen, statement fixed, all but `htr` done).**
6. Target 3 over `𝓞_K`: `H¹(X, omegaAdj) ≅ H⁰(X, 𝒪)^∨` together with torsion-freeness. Not started.
   **Warning: the statement is false in general and needs a hypothesis.** `𝓞_K` is a Dedekind domain, so
   `Rf_*𝒪 ≅ H⁰ ⊕ H¹[−1]`. Duality `Rf_*ω[1] ≅ RHom(Rf_*𝒪, 𝓞_K)` then gives
   `H¹(X, ω) ≅ H⁰(X, 𝒪)^∨ ⊕ Ext¹(H¹(X, 𝒪), 𝓞_K)`, and `Ext¹(H¹(𝒪), 𝓞_K) ≅ Ext¹(H¹(𝒪)_tors, 𝓞_K)`, which is
   finite and nonzero exactly when `H¹(X, 𝒪)` has torsion. So the following are equivalent: the iso holds;
   `H¹(X, ω)` is torsion-free; `H¹(X, 𝒪)` is torsion-free. The last is cohomological flatness in degree 0. It can
   fail for proper flat regular arithmetic surfaces with geometrically integral generic fibre (Raynaud: fibres
   with multiple components). A correct target is one of:
   (3a) assume `H¹(X, 𝒪)` torsion-free (equivalently `h⁰(X_s, 𝒪) = h⁰(X_K, 𝒪)` for all `s`) and prove the iso; or
   (3b) prove `H¹(ω) ≅ H⁰(𝒪)^∨ ⊕ Ext¹(H¹(𝒪), 𝓞_K)` unconditionally.
   Either way, relative duality over `𝓞_K` is needed. The `ℂ` route of M3–M13 does not transfer as it stands:
   over the finite residue fields of `𝓞_K`, integer linear forms can all vanish at one closed point, and `ℙ¹`-charts
   over `𝓞_K` need forms of higher degree; also `TF`/`D1`/`res_const` use `k` algebraically closed. Hence this
   is research-scale. Choose (3a) or (3b) before starting.
**Handoff after M12 (superseded by M13: item 5' done).**
5'. **Construct a `SchemeP1Chart` of `X_σ`** (items 5 (a), (b); (c), (d) are done). Let
   `g := complexFibreι C₀ σ ≫ C₀.embedding : X_σ → ℙᴺ_{𝓞K} = Proj (grading (𝓞 K) N)`. `g` is affine (closed immersion
   after two base changes of `Spec` maps), so `g⁻¹ D₊(ℓ)` is affine (`IsAffineOpen.preimage`).
   (b1) Proj lemma: for `f, ℓ ∈ grading 1`, `(Proj).basicOpen (awayToSection f (ℓ/f)) = D₊(f) ⊓ D₊(ℓ)`
   (from `Proj.awayι_preimage_basicOpen`), and the restrictions of `ℓ₁/ℓ₀` and `ℓ₀/ℓ₁` to `D₊(ℓ₀ℓ₁)` multiply to `1`
   (`Proj.awayMap_awayToSection`). Pull back along `g` (`Scheme.preimage_basicOpen`) for `infx`, `infy`, `xy`.
   (a1) Dimension: on an affine open `W ⊆ X_σ` with ring `R`, every prime containing an `a` that avoids all minimal
   primes is maximal, so `V(a)` is finite. Route: at a maximal `𝔪`, `𝔪/𝔪²` is cyclic (M9's `cotDer` + `LocCyc.cyc`),
   so `spanFinrank 𝔪R_𝔪 ≤ 1`, and `Ideal.height_le_spanFinrank` (Krull) gives `ht 𝔪 ≤ 1`.
   (a2) Avoidance: for finitely many nonzero additive maps `ℤ^{N+1} → Dᵢ` (domains of char 0), some
   `c = (1, n, …, nᴺ)` avoids all kernels (`Σ nʲ uⱼ` is a nonzero polynomial in `n`).
   (a3) Use the charts `Wᵢ = g⁻¹D₊(Xᵢ)` (they cover). Choose `ℓ₀ = Σ cⱼXⱼ` with `ℓ₀/Xᵢ` outside every minimal prime of
   every `Γ(Wᵢ)` (`uᵢᵢ = 1`, so the maps are nonzero). Then choose `ℓ₁` nonvanishing at the finitely many primes of
   `V(ℓ₀/Xᵢ)` (a1). This gives `U ⊔ V = ⊤`.
   Then `arakelovAlgebraicSerreDualityRank_proof := arakelovAlgebraicSerreDualityRank_of_schemeChart C σ hSmooth Ch e`.
6. Target 3 over `𝓞_K`: `H¹(ω) ≅ H⁰(𝒪)^∨` together with torsion-freeness. Not started.
`arakelovAlgebraicSerreDualityRank_proof` is **not** proved. What it still needs is item 5'.
**Handoff after M11 (superseded by the M12 handoff above; items 5 (c), (d) done in M12).**
5. **The chart `Ch`.** This needs a `SchemeP1Chart (baseHom (complexFibreMap C₀ σ))` together with the instances
   `[Module.Finite ℂ[X] Ch.A0] [Module.IsTorsionFree ℂ[X] Ch.A0]` and the same for `A1`. That is the only input left
   besides FRR's `e`. Steps:
   (a) Find linear forms `ℓ₀, ℓ₁` on `ℙᴺ_ℂ` with no common zero on `X_σ`. `X_σ ↪ ℙᴺ_ℂ` is the base change of
   `C.embedding`. Since `dim X_σ = 1`, a general codimension-2 linear subspace misses `X_σ`; this uses that ℂ is
   infinite and avoids the finitely many points of `X_σ ∩ {ℓ₀ = 0}`.
   (b) Set `U = X_σ ∩ D₊(ℓ₀)`, `V = X_σ ∩ D₊(ℓ₁)` (affine, being closed in affine space), `x = ℓ₁/ℓ₀` and `y = ℓ₀/ℓ₁`.
   Then `infx`/`infy`/`xy` hold.
   (c) Show that `Γ(U)` is finite over `ℂ[x]`. The map `U → 𝔸¹` is proper (it is the restriction of the projection
   from `ℓ₀ = ℓ₁ = 0`, which is a morphism on `X_σ` by (a)) and quasi-finite (its fibres are `X_σ ∩ {ℓ₁ = t ℓ₀}`,
   which are finite because no component of `X_σ` lies in a hyperplane through the centre).
   Mathlib has `IsFinite.of_isProper_of_locallyQuasiFinite` (`AlgebraicGeometry/ZariskisMainTheorem.lean`).
   (d) Torsion-freeness. `X_σ` is reduced (smooth, from `hSmooth`), and no component of `U` maps to a point, so
   no nonzero `p(x)` is a zero divisor.
6. Target 3 over `𝓞_K`: `H¹(ω) ≅ H⁰(𝒪)^∨` together with torsion-freeness. Not started.
`arakelovAlgebraicSerreDualityRank_proof` (with `Ch` constructed) is **not** proved. What it still needs is item 5.
**Handoff after M10 (superseded by the M11 handoff above; item 4 done in M11).**
4. `KT : KaehlerTraceChart C σ Ch`. (i) `Module.Dual ℂ[X] A ≃ₗ[ℂ] trD x` (restrict scalars; `p • a = p(x) a`);
   take `b0`, `b1` = `chartKaehlerDual` for `Ch.A0` (over `ℂ[x]`) and `Ch.A1` (over `ℂ[y]`, with sign: `−Tr(c ω/dy)`).
   (ii) `b01`: localize `b0` at `x` (`Ω_{A01} = Ω_{A0}[1/x]`: `KaehlerDifferential.isLocalizedModule_map` +
   `Ch.hloc0`; `hom01 = Hom(A0, ℂ[x])[1/x]`, `Module.FinitePresentation.isLocalizedModule_map`), so `h0` holds by
   construction. (iii) `h1`: `L0 = A0 ⊗ ℂ(x)` and `L1 = A1 ⊗ ℂ(y)` are both the localization of `A01` at the nonzero
   elements of `ℂ[x^±]`, with `ℂ(x) = ℂ(y)` (`y = x⁻¹`); by uniqueness (`fP'_mul_eq`-style, or `nu` characterised by
   `nu(dx) = 1`), `ω/dy = −x² · ω/dx` in `L01`; `Algebra.trace_localization` for both, and `invert` on Laurent
   polynomials for `T(−2) * invert(...)`.
5. The chart `Ch` (finite torsion-free chart rings over `ℂ[x]`, `ℂ[y]`), then target 3 over `𝓞_K`.
**Handoff after M9 (superseded by the M10 handoff above).**
3. Gluing. Chart ring `A` (`k[X]`-finite free; free from finite + torsion-free over the PID `k[X]`). Let `L = A ⊗ k(X)`.
   Define `D : A → L`, the unique `k`-derivation with `D(x) = 1` (`L/k(X)` étale in char 0, so `Ω_{L/k} = L dx`).
   Set `Φ(ω)(c) = Tr_{L/k(X)}(c·ω/dx)`. Show that its values lie in `k[X]`, and that it is bijective onto `Hom_{k[X]}(A, k[X])`.
   Both are local over `k[X]`: use the maximal ideals `(X − a)` (`k` algebraically closed) and
   `Bloc A a ≅ AdjoinRoot (cp θ)` (M9), transporting `kaehlerDualLoc` / `trace_eq_kaehlerDualLoc` (M7) along
   `blocEquiv`. Note `trace_eq_kaehlerDualLoc` gives `Φ(ω)(f'(θ)c) = Tr(c ψ(ω))`, where `ψ(ω) = f'(θ)·ω/dx`.
   So `Φ_loc(ω)(c) = Tr(c ω/dx)` after cancelling the unit `f'(θ)` in `L`.
4. `h0` / `h1` of `KaehlerTraceChart`: compatibility of `Tr` and `D` with `A → A[1/x]`, and `dy = −x⁻²dx`.
5. (a) the chart `Ch` (finite torsion-free charts over `ℂ[x]`), then (c), target 3.
**Planned route for the rest of (b') (M7+).**
(i) For a maximal ideal `𝔪 = (x − a)` of `ℂ[x]`, `B_𝔪` is monogenic over `ℂ[x]_𝔪`. Each local factor of `B/𝔪B` has a
principal maximal ideal, because `P/P² ≅ Ω ⊗ κ(P)` has dimension 1. So `B/𝔪B ≅ ∏ ℂ[t]/tᵉ` is generated by one element
(CRT), and Nakayama lifts the generator; the power basis comes from freeness of rank `n`.
(ii) Jacobian condition as above. (iii) Define `Φ` globally as `c ↦ Tr_{L/K}(c ω/dx)`; its values lie in
`ℂ[x]` and it is bijective after localizing at every `𝔪`, by (i), (ii) and M6. (iv) `h0`, `h1`: trace
commutes with the localization at `x`, and `dy = −x⁻² dx`. A hypothesis `hΩ` for `ℂ[x]_𝔪` and `ℂ[x^±]` is needed (localization of `polynomial_D_eq`).
**Handoff after M7 (open items, exact; item 1 closed by M8).** Scaffolding hypotheses that are still open:
`hcyc` in `kaehlerDualLoc` (now dischargeable by M8 once `B ≅ A_𝔪` exists), and the arguments `Ch` and `KT` of
`arakelovAlgebraicSerreDualityRank_of_kaehlerTraceChart`. `e` is supplied by FRR.
Next actions, in order:
1. `hcyc` from `Ω_{B_s}` free of rank 1 for `s ∉ P`. Use Mathlib's
   `Algebra.IsStandardSmoothOfRelativeDimension` (rank of `Ω`) and `KaehlerDifferential.isLocalizedModule_map`.
2. Step (i), local monogenicity (`B_𝔪 ≅ T[X]/(f)`, `T = ℂ[x]_𝔪`). The largest piece.
3. Step (iii), gluing: the intrinsic `D : B → L` with `D x = 1` (unique because `f'(θ)` is a unit in `L`),
   `Φ(ω)(c) = Tr_{L/K}(c Dω)`, and `Algebra.trace` commuting with localization.
4. Step (iv), `h0`/`h1` for `KaehlerTraceChart`.
5. (a) the chart; then (c).
**Remaining open after M5:** (a) as below, and (b') `KaehlerTraceChart` for that chart, i.e.
`Ω_B = 𝔇_{B/ℂ[x]}⁻¹ dx` for each chart ring and its localization. (b) below is now reduced to (b').
Route notes for (b'). Mathlib has `pow_sub_one_dvd_differentIdeal` (`P^{e−1} ∣ 𝔇`) and
`traceForm_dualSubmodule_adjoin` / `conductor_mul_differentIdeal` (monogenic case) in
`RingTheory/DedekindDomain/Different.lean`. Its unramified criteria (`not_dvd_differentIdeal_of_isCoprime`)
assume a finite residue field, so they do not apply over `ℂ`. The exact tame exponent `v_P(𝔇) = e − 1` is not in Mathlib.
What remains is `v_P(dx/dπ) = e − 1` for a local parameter `π`, together with the fact that `Ω_{B_P}` is free
on `dπ` (smoothness).
**Remaining open before M5, precisely.** (a) The choice of two linear forms `ℓ₀`, `ℓ₁` with no common zero
on `X_σ` makes `U = D₊(ℓ₀)`, `V = D₊(ℓ₁)` and `x = ℓ₁/ℓ₀`. What must still be proved is that
`Γ(X_σ ∩ D₊(ℓ₀))` is finite over `ℂ[x]`, i.e. that the projection is finite (proper +
quasi-finite), and that it is torsion-free, which follows from reducedness under `hSmooth` when
no component lies in a fibre. (b) `ComplexFibreTraceDualChart` for that chart: the trace/residue
map `Γ(U, omegaAdj) → Hom_{ℂ[x]}(Γ(U), ℂ[x])` and its bijectivity. Route notes:
* `omegaAdjKaehlerIso C σ hSmooth : complexLine (omegaAdj C) ≅ kaehler` exists only on
  `origin/jorgenson/branch` (`Jorgenson/OmegaAdjKaehler/GlobalIso.lean`). Its import closure has
  40 files (about 4000 lines) absent from mumford-branch, plus about 35 files that differ. It did NOT
  arrive with the drr merge.
* With it, (b) is `Ω¹_{B/ℂ} ≅ Hom_{ℂ[x]}(B, ℂ[x]) dx` for the Dedekind chart ring `B`. In other words,
  `Ω_B = 𝔇_{B/ℂ[x]}⁻¹ dx` (Mathlib has `traceDual`/`FractionalIdeal.dual`,
  `traceForm_dualSubmodule_adjoin` and `conductor_mul_differentIdeal`, but no Kähler link).
* FRR's `traceDual_eq_jacobian_inv_of_completeIntersection` (`rr/FaltingsRRResidueDualityCompleteIntersection.lean`) is stated over a
  DVR `A` with a square complete-intersection presentation. It would apply after localizing `ℂ[x]`
  at each point, then gluing.

**Scope (coordinator, 2026-10-31).** FRR's consumers have `hSmooth`, so the final theorem may
assume `hSmooth` (and geometric irreducibility). It still has to be *algebraic* Serre duality.
FRR uses it to prove GAGA in degree 1, so the analytic duality route is circular.

**Target 2 (FRR `ArakelovAlgebraicSerreDualityRank`): conditional only.**
`A06.arakelovAlgebraicSerreDualityRank_of_serreModel` and `_of_p1CoverModel`
(`Deligne/ArakelovSerreRankBridge.lean`) have exactly FRR's conclusion
`finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1) =
 finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0)`.
Each takes one structure argument, `ComplexFibreSerreModel C σ` or `ComplexFibreP1CoverModel C σ`.
That argument is the open input (temporary scaffolding, not a proof). FRR can close their Prop
with `exact arakelovAlgebraicSerreDualityRank_of_p1CoverModel C σ M` once an `M` exists.
No unconditional `arakelovAlgebraicSerreDualityRank_proof` exists (still true after M10).

**What is missing for an unconditional proof (route analysis).**
1. FRR's Prop has **no smoothness hypothesis**. So `X_σ` is an arbitrary projective LCI curve over
   `ℂ`: flat, fibres of dimension 1, possibly singular, non-reduced or disconnected.
   `omegaAdj C = det(conormal)^∨ ⊗ ω_{ℙᴺ}` is the adjunction line. The needed theorem is duality for
   a Gorenstein (LCI) curve, with `ω` the adjunction dualizing line. The analytic and Kähler routes
   (`omegaAdjKaehlerIso`, `ComplexFibreAnalyticSerre*`) need `hSmooth`, so they cannot prove FRR's
   Prop as stated.
2. Čech side, partly available. `SheafCoh.H1_union_equiv` / `H0_union_equiv`
   (MayerVietorisSections) and `H1_subsingleton_of_trivialOn_affine` (SchemeCech) give
   `H' j ⊤ ≃+` two-open Čech for two affine opens on which the sheaf is trivial. Three pieces are
   missing: (i) the existence of two such affine opens on `X_σ` trivializing both `𝒪` and
   `omegaAdj C` (hyperplane sections avoiding a finite set in `ℙᴺ_ℂ`); (ii) upgrading `≃+` to
   `≃ₗ[ℂ]` for the `baseAction` structure (naturality of MV in the sheaf, cf.
   `MayerVietorisNaturality`); (iii) section identifications `Γ(U_i)` with explicit rings.
   `Mumford/UniversalWeierstrass/SchemeCohomology.lean` does (ii)–(iii) for the glued Weierstrass
   curve and is the template.
3. Duality side, the research-scale core. Choose a finite flat `π : X_σ → ℙ¹` compatible with the
   cover (for a `P1Cover`, `π_*𝒪` free on both charts is automatic over the PID `ℂ[x]`). Then prove
   `omegaAdj C|_{X_σ} ≅ Hom(π_*𝒪, ω_{ℙ¹})` chart-wise, i.e. produce `OmegaData`. This is the
   fundamental local isomorphism for an LCI finite cover (Euler/Tate trace `Tr(·/Jacobian)`).
   `Deligne/MonogenicOmega`, `MonogenicEta` treat monogenic charts only, against the trace-dual
   `ω`, not `omegaAdj`.
4. Alternative to 3: Serre duality on `ℙᴺ_ℂ` (`PNSerreDuality`, Laurent/Čech models) plus
   `Ext^{N-1}_{ℙᴺ}(𝒪_X, ω_ℙᴺ) ≅ omegaAdj` via the Koszul resolution of the regular immersion atlas
   (Hartshorne III.7). This is also research-scale here.

**Target 3 (relative `H¹(X, omegaAdj) ≅ H⁰(X, 𝒪)^∨` over `𝓞_K`, torsion-freeness)**: not
started; as stated it needs `H¹(X, 𝒪)` torsion-free (see handoff item 6 after M13). It needs the same item 3 over `𝓞_K` charts.

**Next step (after M3).** Build the two inputs of `arakelovAlgebraicSerreDualityRank_of_omegaChart`.
The final theorem may assume `hSmooth` and GI.
(a) `SchemeP1Chart` of `X_σ`. Take `U`, `V` to be the preimages of `D₊(ℓ₀)`, `D₊(ℓ₁)` under the
embedding, and `x = ℓ₁/ℓ₀`. The section rings are quotients of polynomial rings: compare
`Archimedean/Affine*` and `ComplexFibreChartTensor` for the affine base change of the charts.
Finiteness over `ℂ[x]` follows from properness of `X_σ` plus quasi-finiteness. Torsion-freeness
follows from reducedness, given that no component is contracted.
(b) `ComplexFibreOmegaChart`. Use `OmegaData.ofPrincipal` (`Deligne/OmegaPrincipal.lean`) from
`PrincipalTraceDual`, and identify `η₀` with the trace image of a local generator of `omegaAdj`.
That needs the residue/Jacobian lemma (FRR's `traceDual_eq_jacobian_inv_of_completeIntersection`,
to be ported under a new name) and the adjunction frames of `omegaAdj`.
Then target 3.

## Deligne paper formalization — ACTIVE (full paper)

The authoritative current obligations are in `DELIGNE_NUMBERED_PAPER_LEDGER.md`.
The earlier claim that “the algebraic parts D1–D6 are done” was incorrect:
it conflated checked algebra and supplied-model constructions with the actual
geometric canonical maps. The full paper remains an active deliverable.
This branch owns its algebraic statements and required arithmetic-surface glue;
the Jorgenson lane owns the analytic comparisons. Preserve the paper's smoothness,
properness and base hypotheses statement by statement. No bad-reduction extension
is inferred from a smooth-family theorem.




### Worker J MT7f: comparison data for `sDiv`; `stepW_bc` for a step along `div σ` (2026-10-30)

Module `Deligne/BCSDiv.lean` (namespace `ArithCoh.Deligne.BC.SDivBC`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT7f_sdiv_bc_data.txt`; audit
`Verification/DeligneMT7fAudit.lean` (21 reports, `[propext, Classical.choice, Quot.sound]`).
**General** (connected nontrivial `R`, `S`, every `P1Cover`). No limits raised.

| Declaration | Statement | Status |
|---|---|---|
| `cL0`, `cL1`, `hcL` | `c₀ = prodRight`, `c₁ = refl` intertwine the Čech differentials of `L_u` and `L_{1⊗u}` | **general**, proved |
| `hvBC`, `GR`, `GSS` | `1⊗v = (1⊗y)(1⊗w)`; `G = sDiv y v w σ`, `G_S = sDiv (1⊗y) (1⊗v) (1⊗w) (movBC σ)` | **general** |
| `hι1`, `hι0` | `ι` compatibility (multiplication by `ρ₀ s₀`, by `(s₀, 1 + y c)`) | **general**, proved |
| `eVs`, `dK_mk`, `dKS_mk`, **`heVs`** | `eV = sV_S⁻¹ ∘ qBC ∘ (S ⊗ sV)`; it is compatible with `π₀` (MT7c's `heV`) | **general**, proved |
| `hfL`, `finFpL`, `projFpL`, `hrL`, `finFpS`, `projFpS`, `hrLS` | the window `u₁` of `L_y`: it spans, and its fibre-product model is finite projective of rank `p₀`, over `R` and (via `e0'`) over `S` | **general**, proved |
| **`sStepW_bc`** | MT7e's `stepW_bc` for `G`, `G_S` and the window `u₁` (the statement is the instance, `type_of%`) | **general**, proved |

**Open, with the exact blocker (handoff).** The next step is to identify the cast-form sides of
`sStepW_bc` with C's `lamBCEquiv` (MT6c):
`lamBCModel (bcDet X) = modelIso (hBc …) BS.model … (bcDet (castLam X))`.
The two sides are definitionally equal, but `rfl` and `with_reducible_and_instances rfl` (after
`unfold lamBCModel castLam`) time out. `cmpGoal` (scratch,
`docs/handoff_J/lamBC_junction_wip.lean.txt`) shows the cause: on `detCx (S ⊗ (C.L u).P0) …`,
`lamBCModel` was elaborated through the `abbrev`s `L`/`bun`. Its instances are
`(fpP0 …).addCommMonoid`, `(fpP0 …).module` and `LieAlgebra.ofAssociativeAlgebra.toModule`. The
generic `CBun` side has `(C.L u).iP0.toAddCommMonoid`, `(C.L u).mP0` and `Algebra.toModule`.
Suggested routes:
(a) Do not use `lamBCEquiv` in the base change of `presElt`. Define the base change of `λ(L_u)` as
the cast-form map (`modelIso (hBc …) … ∘ bcDet`) in a generic `CBun` section. Then restate
`prBC` (MT6d) with it, or prove the two equal once by `LinearEquiv.ext` + `modelIso_eq`, with
the instance arguments generalized (a lemma over a `CBun` `B` with `hB : B = C.L u`).
(b) State everything downstream for a variable bundle `B` with `hB : B = C.L u`, as D3d-3 did
for `fstep` with `hX`. Statements then only mention `CBun` field instances.

After that the plan is unchanged:
1. `fstep0 = stepN = (−1)^{kv} stepW u₁` on both sides (`stepN_eq_stepW`, same `k = (C.L y).n`, same
   `v = σ.d`), so the signs cancel.
2. `fframe` base change: `extE (sV_S) ∘ ⋀(eVs) = extE (qBC) ∘ extBCR ∘ extE (sV)`.
3. `presElt`, `presBiadd`, `canonBiadd` through `canonBiadd_eq` over `S` with `(n, unitBC W, movBC ξ)`.
4. `p1Mumford` uniqueness over every `R` (`rigid_bc` from `ℤ`), then the 9.9 assembly.

### Worker K handoff (2026-10-30): after K1–K3; Step 1 proper and Step 2 not done (context limit)

**Done (receipted, pushed):** K1 (canonical rows), K2 (disjoint pairs after twisting), K3 (G's
rescaling lemma; necessity of tied Serre inputs). See those sections.

**Open, in order, with what is known.**
1. *Involutivity of `serreOfTrace`* (H's target, unchanged): for `Ω : OmegaData C`,
   `t' = Ω.w * t⁻¹`, `∃ ε, ε² = 1 ∧ serreOfTrace C (traceDualOf Ω t') =
   ((C.lamOfEq h).trans (serreOfTrace C (traceDualOf Ω t)).symm).trans (smulOfUnit ε)`.
   `serreOfTrace = lamQ ≫ (sD t).det ≫ lamP`, `(sD t).det = serreDet' = detQ (hv.comp hS) ≫ detDual`
   (`TwoChartDuality`, `DualRank`). Suggested pieces, none started:
   (a) the flipped data `(N, M, β.flip)` is Serre duality data when `(M, N, β)` is and the models are
   perfect (the flipped `Φ` is `Φ^∨` composed with the double-dual map, up to the sign of `dualD`);
   (b) for a quasi-isomorphism `f : Q → P^∨[−1]` of two-term perfect complexes,
   `detQ (f^∨) = (detQ f)^∨` through `detDual`, with an explicit sign `(−1)^{…}` from `detDual`;
   (c) `traceDualOf Ω t'` against the flip of `traceDualOf Ω t`: `p1BundleData (bm t')` versus
   `dualM (bm' t)` in the frames `Ω.c0`, `Ω.c1`, `Ω.δe`.
   K3's `resp762_rescale` shows the involutivity hypothesis is necessary for `Resp762`.
2. *Multiplicativity*: define the Serre-side `mulLine` analogue (no definition exists), then
   compatibility of `serreOfTrace (T (ab))` with `T a`, `T b`; `resp761_rescale` shows it is
   necessary for `Resp761`.
3. *Step 2, `ε² = 1`* in `Resp761`/`Resp762`: needs 1, 2 and the slot coherence of `canonBiadd`
   with `prBiadd2` (S76a item 2). With K1, `ε` for the `prSymmDeg` versions differs by the explicit
   signs of `mDetMulDeg_P1`/`mPrDualDeg_eq'`.
4. *From K2:* uniqueness of Deligne's symmetry for untwisted `(w, t)` needs a characterization that
   includes compatibility with `canonBiadd` in the twist `L_{t xᵐ} = L_t ⊗ L_{xᵐ}`.

### Worker K K3: G's rescaling lemma; `Resp761`/`Resp762` need tied Serre inputs (2026-10-30)

Module `Deligne/SerreInvRescale`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_K3_serre_rescale.txt`; audit
`Verification/DeligneK3Audit.lean` (10 reports, all `[propext, Classical.choice, Quot.sound]`).

| Declaration | Statement | Status |
|---|---|---|
| `prSerre_trans_smul`, **`var2Pr_trans_smul`** | `var2Pr (sL ≫ c) sO = var2Pr sL sO ≫ c⁻¹` (S76a's informal rescaling claim) | **general** (`P1Cover`) |
| `mDetDual_trans_smul` | `mDetDual (s ≫ c) = mDetDual s ≫ c²` | **general** (two-chart) |
| **`resp762_rescale`** | `Resp762 t sL sD sO ∧ Resp762 t (sL ≫ c) sD sO ⇒ c² = 1` | **general** |
| **`resp761_rescale`** | `Resp761 a b sA sB sAB sO ∧ Resp761 a b (sA ≫ c) sB sAB sO ⇒ c² = 1` | **general** |
| `unit_eq_of_trans_smul`, `unit_eq_of_comp`, `arrowCongr_trans_smul_left/right`, `smulOfUnit_trans_smulOfUnit` | line algebra | **general** |

So over any ring with a unit `c`, `c² ≠ 1` (e.g. `2 ∈ ℚ`), `Resp761`/`Resp762` are false for some
choice of independent inputs: Step 1 (involutivity, multiplicativity of `serreOfTrace`) is a
necessary hypothesis, not only a sufficient one. Not done: Step 1 itself, Step 2 (`ε² = 1`).

### Worker K K2: disjoint moving sections after twisting; Deligne's symmetry unique (2026-10-30)

Module `Deligne/SymmAvoid`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_K2_disjoint_pairs.txt`; audit
`Verification/DeligneK2Audit.lean` (7 reports, all `[propext, Classical.choice, Quot.sound]`).
Every `P1Cover` over a connected base; **any** commutative ring (no residue-field condition, no
finite étale or flat base change).

| Declaration | Statement | Status |
|---|---|---|
| `avoid_eq` | section equation of `τ₀ = 1 + s₀(σ)a`, `τ₁ = 1 + y(c(1−c') + (1+yc)g)` (ring identity) | **general** |
| **`exists_disjoint_mov σ t`** | `σ : MovSec w`, any `t`: `∃ N, ∀ m > N, ∃ τ : MovSec (t xᵐ), a s₀(σ) + b s₀(τ) = 1`. Proof: `surj_mod` (`A₁/(1+yc) ≅ A₀₁/(1+yc)`) gives a `U₁`-lift equal to `1` on `E` and to `T⁻¹` on `div σ` (CRT, `(1+yc) − yc = 1`); the error is `(1+yc)·z`, removed by `H¹(L_{tw⁻¹}((m−1)E)) = 0` (`h1_twist_vanish`) | **general** |
| `exists_mov_twist`, **`exists_disjoint_pair w t`** | `MovSec (w xⁿ)` for `n > N₁` (D3c `exists_section`); disjoint pairs for `(w xⁿ, t xᵐ)`, `n > N₁`, `m > N₂(n)` | **general** |
| **`isDeligneSymm_unique_of_mov`**, **`isDeligneSymm_eq_prSymmDeg`** | uniqueness without the disjoint-pair hypothesis on `⟨L_w, L_{t xᵐ}⟩` (`σ` given) and on `⟨L_{w xⁿ}, L_{t xᵐ}⟩`; there every isomorphism with the symbol property **equals** `prSymmDeg` | **general** |
| `isEmpty_movSec_of_degL_neg` | `deg L_w < 0 ⇒ MovSec w = ∅` | **general** |

**What is not true / not proved, exactly.** `isDeligneSymm_unique` cannot be made unconditional
for **every** `(w, t)` with the present definition `IsDeligneSymm` (a condition on moving sections
of `L_w`, `L_t` themselves): if `deg L_w < 0` there are no moving sections and every `f`
satisfies `IsDeligneSymm w t f` (`isEmpty_movSec_of_degL_neg`); informally, for `L_w = L_t = 𝒪(P)`
on a curve of genus `≥ 1` the unique normalized section is shared, so no disjoint pair exists. The
twist by `E` (`xᵐ`) is therefore needed. Extending uniqueness to all `(w, t)` requires a
characterization that also asks compatibility with `canonBiadd` in the twist (`L_{t xᵐ} = L_t ⊗ L_{xᵐ}`);
not stated.

### Worker K K1: the "canonical up to sign" rows restated with Deligne's symmetry (2026-10-30)

Modules `Deligne/SymmCanonGen`, `SymmCanonGDiv`, `SymmCanonP1` (new files; no old file edited).
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_K1_symm_canon.txt`; audit
`Verification/DeligneK1Audit.lean` (20 reports, all `[propext, Classical.choice, Quot.sound]`).
No heartbeat or recursion-depth options.

| Declaration | Statement | Status |
|---|---|---|
| `CBun.degRel O B`, `pairDetCommDeg` | `deg B := χ(B) − χ(O)`; graded swap `(−1)^{deg L deg M}·pairDetComm` | **general** (two-chart curves) definitions |
| `pairDetCommDeg_P1` | on `L_a`, `L_b` of a `P1Cover`: `pairDetCommDeg = prSymmDeg a b` (`rfl`), i.e. Deligne's symmetry (H3b) | **general** (`P1Cover`) |
| `mDetMulDeg`, **`mDetMulDeg_eq`**, **`mDetMulDeg_P1`** | (7.6.1) det. side with the graded cross term; `= mDetMul ≫ (−1)^{deg L deg N}`; on `P1Cover` `(−1)^{deg a deg b}` | **general** |
| `pairDetDiffDeg`, **`pairDetDiffDeg_eq`** | D3b-1 `⟨M,𝒪(D−E)⟩`; `= pairDetDiff ≫ (−1)^{deg M deg 𝒪(D) + deg M deg 𝒪(E)}` | **general** (two-chart) |
| `degRel_step`, `pairDetDiffGenDeg`, **`pairDetDiffGenDeg_eq`**, `pairDetDiffGenDeg_eq'` | a rank-`v` divisor step has `deg = v`; D3b-2 general difference form; `= pairDetDiffGen ≫ (−1)^{deg x (d + e)}` | **general** (two-chart) |
| `RR.thetaVar2_trans_smul` | `thetaVar2 νS (β ≫ c) = thetaVar2 νS β ≫ c` | **general** (line algebra) |
| `thetaBetaDeg`, **`thetaBetaDeg_eq`**; `thetaVar2P1Deg`, **`thetaVar2P1Deg_eq`** | with `prSymmDeg`; both `= old ≫ (−1)^{deg S}` (`degL_inv`) | **general** (`P1Cover`) |
| `mPrDualDeg`, **`mPrDualDeg_eq`**, **`mPrDualDeg_eq'`** | (7.6.2) pairing side with `prSymmDeg`; `= mPrDual ≫ (−1)^{deg(ωL⁻¹) deg L⁻¹} = mPrDual ≫ (−1)^{deg L (deg ω + 1)}` | **general** (`P1Cover`) |

**Caveat (exact).** On general two-chart curves `pairDetCommDeg` is the swap graded by the
`χ`-degrees; that it is Deligne's symmetry (`IsDeligneSymm`) is proved only for bundles `L_u` on
`P1Cover`s. The `pairDetDiff`/`pairDetDiffGen` restatements are therefore canonical relative to
that identification. Not done: `Resp761`/`Resp762` restated with `mDetMulDeg`/`mPrDualDeg` (it
changes `ε` by an explicit sign and leaves `ε² = 1` unchanged).
### Worker J MT7e: `stepW_bc`, the base change of a divisor step (2026-10-30)

Modules `Deligne/BCStepW0.lean`, `Deligne/BCStepW.lean`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT7e_stepW_bc.txt`; audit
`Verification/DeligneMT7eAudit.lean` (17 reports, `[propext, Classical.choice, Quot.sound]`).
**General.** No `maxHeartbeats`, `maxRecDepth` or `synthInstance` option is set.

| Declaration | Statement | Status |
|---|---|---|
| `projBCJ`, `finBCJ`, `freeSelfJ`, `projPiJ`, `finPiJ` | `Projective`/`Finite` of `S ⊗ X`, `Free A A`, `Projective`/`Finite` of `Fin n → A` (used as `local instance` shortcuts) | **general**, proved |
| `extApp ν e` | `⋀ᵛ e ν` with `ν` first | **general**, definition |
| `gStep_trE` | `gStep_tr` with `extApp` | **general**, proved |
| `GDivBC.bcStepW_cast`, `bcStepW_gStep`, `bcStepW_compIso`, `bcStepW_changeB` | the `R` side, from `bcDet (castLam (stepW⁻¹ (φ' ⊗ ν)))` to `stepBC'⁻¹ (bcDet φ' ⊗ extBCR ν)` | **general**, proved |
| `GDivBC.stepS_cast`, `stepS_changeB'`, `stepS'_tr` | the `S` side, from `castLam (stepW_S(fS)⁻¹ (…))` to `stepBC'⁻¹ (…)` (`gStep_trE` with `e0'`, `piScalarRight`, `e0`, `eV`, `eT`, `hi0`, `hπ0`) | **general**, proved |
| `GDivBC.stepW_bc_left`, `stepW_bc_right`, **`GDivBC.stepW_bc`** | `modelIso (hBc) BS.model (bcDet (castLam B (stepW_R⁻¹ (φ' ⊗ ν)))) = castLam BS (stepW_S(fS)⁻¹ ((castLam B'S)⁻¹ (modelIso (hB'c) B'S.model (bcDet (castLam B' φ'))) ⊗ extApp (extBCR ν) eV))` | **general**, proved |

What made it elaborate (strategy 1 of the MT7d handoff, and three findings):
1. `attribute [local irreducible] gStep`. With it, `bcStepW_gStep` and `bcStepW_compIso`
   (E's `L1b`, `L1c`) close as terms. Without it they hit `maxRecDepth` or time out.
2. The bound arguments are left to unification (`(x : _)`, `(β : _)`). Writing
   `detCx … ⊗[S] ⋀[S]^v (S ⊗[R] G.V)` by hand costs a `whnf` timeout.
3. `extApp ν e`, with `ν` first. With `map v eV.toLinearMap x`, the type `S ⊗[R] G.V` was taken
   from `eV`'s declared type. That type carries `Submodule.addCommMonoid` and the `Module S S` found
   by search, through `LieAlgebra.ofAssociativeAlgebra`. The step's own type comes from
   `ShortExact.baseChange`, with `AddCommGroup.toAddCommMonoid` and `Algebra.toModule`. Both are
   the same up to definitional unfolding, but comparing them inside `⋀`/`CliffordAlgebra` timed
   out. I found this with a syntactic expression-diff tactic in scratch.
4. The final assembly uses `Eq.trans` chains, not `rw`. Each `rw` runs `kabstract` over many
   `DFunLike.coe` subterms and timed out. The instance shortcuts cut type-class time. The search for
   `Module.Free S S` otherwise runs through the Dedekind, Artinian and `Pic` instances.

Next: steps 1–5 of the MT7c list: `sDiv` instance of the comparison data
(`eV = sV_S⁻¹ ∘ qBC ∘ (S ⊗ sV)`, `heV`, `c₀ = prodRight`, `c₁ = refl`), `fframe`, `fstep`,
`presElt`, `canonBiadd` base change, then `p1Mumford` and the 9.9 assembly.

### Worker E MT7d: the `castLam` bridge; named steps; handoff for `stepW_bc` (2026-10-30)

Module `Deligne/BCStepCast.lean`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT7d_steps_cast.txt`; audit
`Verification/DeligneMT7dAudit.lean` (11 reports, `[propext, Classical.choice, Quot.sound]`).
**General.**

| Declaration | Statement | Status |
|---|---|---|
| `castLam`, `castLamT`, `castLamT_tmul` | `λ(B) ≃ detCx …`, `λ(B) ⊗ W ≃ detCx … ⊗ W` (identities); `castLamT (φ ⊗ₜ w) = castLam φ ⊗ₜ w` (`rfl`) | **general** |
| `GDivStep.stepW_cast` | `stepW = castLam ≪≫ gStep ≪≫ castLamT⁻¹` (`LinearEquiv.ext fun _ => rfl`) | **general**, proved |
| `GDivStep.stepW_symm_cast` | `castLam (stepW⁻¹ (φ ⊗ₜ ν)) = gStep⁻¹ (castLam φ ⊗ₜ ν)` | **general**, proved |
| `GDivBC.hBc`, `hB'c` | base-changed window models, as models of the Čech complexes over `S` | **general**, proved |
| `GDivBC.stepBC`, `stepBC'`, `stepS'`, `stepS` | the four generic steps of the comparison | **general**, definitions |

The bridge works: the coordinator's option 2 needed the cast on the tensor product itself
(`castLamT`), because `TensorProduct.congr (castLam⁻¹) refl` is not pointwise `rfl`. With
`stepW_symm_cast` both `stepW` rewrites in one goal elaborate quickly.

**Handoff: `stepW_bc` (open).** Its statement, in cast form, elaborates:
`modelIso hBc BS.model … (bcDet S (castLam B (stepW_R⁻¹ (φ' ⊗ₜ ν)))) =
castLam BS (stepW_S(fS)⁻¹ ((castLam B'S)⁻¹ (modelIso hB'c B'S.model … (bcDet S (castLam B' φ'))) ⊗ₜ
⋀(eV) (extBCR ν)))`. The remaining obstacle is the **per-declaration** `maxHeartbeats 200000`.
Each instantiation of `gStep_bc`/`gStep_compIso`/`gStep_symm_changeB` (about 30 explicit
arguments) costs a large share of it. Two in one declaration exceed it, and the timeout is
reported at the declaration (`whnf`). `rw` with an instantiated `gStep_bc` times out where
`simp only [e1]` (with `e1` a `have`) succeeds. Planned split, one declaration per arrow; all
statements are on the `detCx` side through the named steps:
1. `L1`: `bcDet (castLam B (stepW_R⁻¹ (φ'⊗ν))) = stepBC⁻¹ (bcDet (castLam B' φ') ⊗ extBCR ν)`:
   `stepW_symm_cast`, then `gStep_bc` (via `have`/`simp only`), then `(gStep_compIso …).symm`.
   This single lemma also hit the budget. Split it further: `L1a` = `stepW_symm_cast` under
   `congrArg (bcDet S)`; `L1b` = `gStep_bc` as stated; `L1c` = `gStep_compIso`.
2. `L3`: `modelIso hBc BS (stepBC⁻¹ x) = stepBC'⁻¹ x` (`(gStep_symm_changeB …).symm`).
3. `L4`: `castLam BS (stepW_S⁻¹ ((castLam B'S)⁻¹ β ⊗ w)) = stepS⁻¹ (β ⊗ w)` (`stepW_symm_cast`,
   `LinearEquiv.apply_symm_apply` via `simp only`).
4. `L5`: `stepS⁻¹ (modelIso hB'c B'S β ⊗ w) = stepS'⁻¹ (β ⊗ w)` (`gStep_symm_changeB'`).
5. `L6`: `stepS'⁻¹ (β ⊗ ⋀eV x) = stepBC'⁻¹ (β ⊗ x)` (`gStep_tr` with `e0'`, `piScalarRight`, `e0`,
   `piScalarRight`, `eV`, `eT`; the hypotheses are `fpEquivOf_D`, `fpEquivOf_U0`, `fS_comp`,
   `fS_comp2`, `hi0`, `hπ0`, and two subsingleton or `baseChange_id` facts).
6. `stepW_bc` by `rw [L1a, L1b, L1c, L3, L4, L5, L6]` (all named).

**Update (worker E, after MT7d).** The split was tried as separate declarations
(`docs/handoff_E/stepW_bc_L1_wip.lean.txt`):
* `L1a` (`congrArg (bcDet S) (stepW_symm_cast …)`) **elaborates**.
* `L1b` (`gStep_bc S _ …` against an explicitly written statement with `haveI` instances) hits
  `maxRecDepth` while elaborating.
* `L1c` (`(gStep_compIso … x).symm` against `stepBC … x`) times out at `whnf` (200000).

So even one heavy lemma per declaration fails when it is matched against a statement written out
by hand. It succeeded only when the instantiated lemma was used through `have e := …; simp only [e]`
inside a goal produced by rewriting. Suggested next attempts:
(a) state `L1b`/`L1c` with the right-hand side left to unification (`∃ y, … = y`, or a `def`
whose body is the lemma's right-hand side read off by `#check`), never re-elaborating the long
`gStep` argument lists;
(b) pass every `HasRank`/instance argument of the named steps as section variables, so that the
statements contain only variables;
(c) make `gStep` `@[irreducible]` after `gStep_symm_tmul`, so that unification cannot unfold it.

Worker E's scratch, with the statement and the start of `L1`, is
`docs/handoff_E/stepW_bc_wip.lean.txt` (not a module). After `stepW_bc`, the remaining steps are
1–5 of the MT7c section (`sDiv` instance via `eV = sV_S⁻¹ ∘ qBC ∘ (S ⊗ sV)` and `c₀ = prodRight`,
`fframe`, `pairOf`, `presBiadd`/`canonBiadd`, then `p1Mumford` and the 9.9 assembly).
### Worker I I1: `OmegaData` from a principal trace dual; the top-level theorem `drr_curve` (2026-10-30)

Modules `Deligne/OmegaPrincipalChart`, `OmegaPrincipalLoc`, `OmegaPrincipal`, `OmegaPrincipalInst`,
`DRRCurve`. Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_I1_drr_curve.txt`; audit
`Verification/DeligneI1Audit.lean` (39 reports, all `[propext, Classical.choice, Quot.sound]`).

| Declaration | Statement | Status |
|---|---|---|
| `OP.trD x`, `trD_expand`, `trDEv` | `Hom_{R[x]}(A, R[x])` for `A` free over `R[x]` (coordinates `e`, `e(xa) = X·e a`); `φ(a) = Σⱼ (e a)ⱼ φ(bⱼ)`; `Hom_{R[x]}(A,R[x]) ≅ R[x]^d` | **general**, proved |
| `OP.trDualMap x η hη`, `cdual e η`, **`principal_iff`** | `a ↦ η(a·)`, `A → Hom_{R[x]}(A, R[x])`; bijective (trace dual principal with generator `η`) **iff** the dual coordinates `a ↦ (η(a bᵢ))ᵢ` are bijective | **general**, proved |
| `OP.loc0`, `loc0_rho0`, `loc0_unique` | the `R[x^±]`-linear extension of `η₀` to `A₀₁`, unique | **general**, proved |
| **`OP.dco_bijective`** | perfectness on the overlap from principality on chart 0 and the freeness of `A₀`: the matrix of `δ ∘ e₀₁⁻¹` is the image of an invertible matrix over `R[x]` | **general**, proved |
| `OP.dco_g`, **`OP.dco_w_rho1`** | `(gᵀ δ z)ⱼ = Θ(z ρ₁ b¹ⱼ)`; the chart-1 lattice `δ(w ρ₁ c) = rB (dualM g′) (δ₁ c)` from the ratio | **general**, proved |
| **`PrincipalTraceDual C`** | `η₀ ∈ Hom_{R[x]}(A₀,R[x])`, `η₁ ∈ Hom_{R[y]}(A₁,R[y])`, both generating freely (`prin0`, `prin1`: `trDualMap` bijective), `w : A₀₁ˣ` with `ratio : loc0 η₀ (w ρ₁ c) = x⁻² η₁(c)(x⁻¹)` (`η₁ dy = w η₀ dx`, D4d-1's `dy ↦ x⁻² dx`, sign dropped as in `dualM`) | definition (the hypothesis) |
| **`OmegaData.ofPrincipal P`** | `OmegaData C` with `Θ = loc0 η₀`, `w = P.w`, `c₀ = δ₀⁻¹`, `c₁ = δ₁⁻¹` | **general**, proved |
| `OmegaData.ext_of` | `OmegaData` is determined by `w, Θ, c₀, c₁` | **general** |
| `MonoData.prin`, **`ofPrincipal_prin`** | monogenic covers: `η = ℓ₀, ℓ₁` (Euler; `= Tr(·/∂F)` by MG3), `w = x^{mn−2}`; **`ofPrincipal (D.prin w hw) = D.omega w hw`** (MG1's `omega` is an instance) | **general** (all monogenic covers), proved |
| `selfPrin`, `ofPrincipal_selfPrin` | `ℙ¹_R`: `η = id`, `w = x⁻²`; `= selfOmega` (RR7) | instance, proved |
| `Mgc.wPrin`, `ofPrincipal_wPrin`; `Mgc.hypPrin`, `ofPrincipal_hypPrin` | Weierstrass (`= wOmega`, MG2); hyperelliptic every genus (`= hypOmega`, MG6) | instances, proved |
| **`drr_curve C P μ G G' hGG hG'G`** | Theorem 9.9(iii), see "Interface" below | **general** on `P1Cover` with principal trace dual; **hypotheses `P` and Mumford `μ`** |
| `drr_curve_rk` | `rk E_G = n` | **general** |
| `drr_curve_ii C P t` | 9.9(ii) (RR1's `rr2`): `λ(v)^{⊗2} ⊗ Ic²(v)^{⊗2} ≃ ⟨L_t, L_t ω⁻¹⟩`, rank-0 `v`, `λ(v)` any line; input `P` only | **general** |
| `drr_curve_i C` | 9.9(i) (RR1's `rr1`, `det v = 𝒪`): `λ(v) ⊗ Ic²(v) ≃ R`; line algebra, no geometric input | **general** |
| `drr_curve_theta C P hs μ` | theta form `⨂^4((λS⊗λS)⊗λ𝒪) ≃ R`, `S = L_s`, `s² = w` | **general**; hypotheses `P`, `μ` |
| **`drr_curve_P1 R G …`**, **`drr_curve_weierstrass W G …`** | `drr_curve` with `P` and `μ` constructed (`selfPrin`/`p1Mumford`; `wPrin`/`wMumMono`), any rank | **instances, no hypotheses** |
| **`drr_curve_hyp g f hf μ G …`** | hyperelliptic of every genus, any rank, `P = hypPrin` constructed | instance family; **Mumford `μ` the only hypothesis** |

**What the principal-trace-dual hypothesis is.** On `U₀ = Spec R[x]`, `ω_X|_{U₀} = Hom_{R[x]}(A₀, R[x]) dx`;
`prin0` says it is a free `A₀`-module of rank one on `η₀`. Likewise on `U₁`. `ratio` says the two
generators differ by the unit `w` on the overlap, so `ω_X ≅ L_w` is chart-trivial. For a smooth
curve the trace dual is an invertible `𝒪_X`-module (it is `π_*ω_X`), but an invertible module on
an affine chart need not be free: the hypothesis is exactly that it is trivial on each of the two
charts, the chart-triviality restriction RR4 already makes (coordinator's scope decision). It is
not derived from smoothness here. The sign of `dy = −x⁻² dx` is not tracked (D4d-1's convention); replacing it
would replace `w` by `−w`.

**Not done.** `drr_curve` is not compared, as an isomorphism, with `rr12VecP1`/`wRR12Vec` (the
types differ only through `(ofPrincipal P).w` vs `(selfOmega R).w`, which are defeq; the
`OmegaData` equalities `ofPrincipal_selfPrin`, `ofPrincipal_wPrin` are proved). Base change of
`drr_curve` (needs worker E/F's `canonBiadd`/`Ic²` base change), Mumford for `g ≥ 2`, canonicity
of `μ`, and covers that are not chart-trivial remain open.

### Worker E MT7c (partial): comparison data for base change of a divisor step; the open assembly (2026-10-30)

Module `Deligne/BCStepData.lean` (namespace `ArithCoh.Deligne.BC.GDivBC`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT7c_step_bc_data.txt`; audit
`Verification/DeligneMT7cAudit.lean` (11 reports, `[propext, Classical.choice, Quot.sound]`).
**General**: `G : GDiv B' B` over `R`, `GS : GDiv B'_S B_S` over `S`, isomorphisms
`c₀ : S ⊗ (M₀ × M₁) ≃ M₀_S × M₁_S`, `c₁ : S ⊗ M₀₁ ≃ M₀₁_S` (and primed) intertwining the Čech
differentials, flat `M₀₁`, `ι` compatible (`hι0`, `hι1`), a window `f` of `B'`.

| Declaration | Statement | Status |
|---|---|---|
| `fS`, `fS_comp` | base-changed window `c₁' ∘ f_S ∘ piScalarRight⁻¹` | **general**, definition |
| `hF'bc`, `hFbc` | `S ⊗` fibre-product models are models of `C(B'_S)`, `C(B_S)` | **general**, proved |
| `e0'`, `e0`, `hfS` | `S ⊗ fpP0 ≃ fpP0_S` for `B'` and for `B`; the window `fS` spans | **general**, proved |
| `hi0`, `hπ0` | compatibility with `mInclW`, and with `mProjW` given `eV : S ⊗ V ≃ V_S` with `heV` | **general**, proved |
| `eT` | `S ⊗ PUnit ≃ PUnit` | **general** |

These are all hypotheses of `gStep_tr` (MT7a) for the comparison
`modelIso(S⊗model_B → model_{B_S}) (bcDet (stepW_R⁻¹ (φ' ⊗ ν))) =
stepW_S(fS)⁻¹ (lamBC φ' ⊗ ⋀(eV) (extBCR ν))`.

**Open, with the exact blocker.** The assembled statement `stepW_bc` (stated and type-checked in
worker E's scratch, proof not closed) did not close under the default limits:
* `GDiv.stepW` has type `B.lam ≃ B'.lam ⊗ ⋀V`, where `CBun.lam` is a `def` with `inferInstanceAs`
  instances. `gStep` (MT7a) is elaborated at `detCx … ⊗ ⋀V` with directly synthesized `detCx`
  instances. `stepW = gStep` holds by `rfl` (`stepW_eq_gStep`), but no rewrite of
  `(stepW).symm (φ ⊗ₜ ν)` by a `gStep` lemma matches (`rw`/`simp` fail; `erw` succeeds once and
  times out when applied on both sides; `rfl`/`congrArg` bridges hit `maxRecDepth`).
* Working instead from D3d-2a's `GDiv.stepW_symm_tmul` (the `B.lam`-world unfolding, proved there
  with `maxHeartbeats 4000000`), the `R` side rewrites cleanly through `modelIso_baseChange`,
  `modelIso_compIso`, `modelIso_trans`, `detSES_baseChange`, `bcDet_detConcT` (`rw`/`simp only`).
  But the result is not closed by `rfl` against the same expression written out by hand (`midBC`):
  `rfl` hits `maxRecDepth`, `congr` times out at `whnf`. Rewriting `stepW_symm_tmul` on both sides
  of one goal times out (200000) at the declaration.
* Not tried, and the suggested next steps: (i) state `midBC` as the literal output of the rewrite
  chain via `exact`-free `Eq.trans` of the component lemmas (`(modelIso_baseChange …).trans …`),
  never re-elaborating it; (ii) make `CBun.lam`-typed copies of `gStep_bc`/`gStep_tr` by
  restating `gStep` with an explicit `L ≃ₗ detCx` cast argument (identity) so that no
  instance-world change happens inside a rewrite; (iii) `irreducible_def` wrappers for
  `modelIso`/`detSES` applications to keep `whnf` from unfolding them.

Consequently `fstep`, `presElt`, `presBiadd`, `canonBiadd` base change, the `p1Mumford`
canonicity over every `R`, and the base change of `rr12`/`rr12Omega`/`rr12Vec` are **not done**.
What remains after `stepW_bc`: (1) `eV := sV_S⁻¹ ∘ qBC ∘ (S ⊗ sV)` for `sDiv` (`heV` is the
first-projection computation) and `c₀ = prodRight`, `c₁ = refl` (`cech_L_baseChange`);
(2) `fframe` by `extBCR_map`, `ΔBC = extE qBC ∘ extBCEquiv`; (3) `pairOf` base change (line algebra)
for `presElt`; (4) `presBiadd`/`canonBiadd` via `canonBiadd_eq` over `S` with the presentation
`(n, unitBC W, movBC ξ)`, transporting along `unitBC (a b) = unitBC a * unitBC b` by stating
everything for variables `X` with `hX : X = …` (as `fstep` already does).
### Worker H handoff (2026-10-30): after H3a/H3b; Steps 1–2 not started (context limit)

**Done (receipted):** 3a degree (H3a), 3b Deligne's symmetry (H3b). See those sections.

**Next steps, in order.**
1. *Restate the "canonical up to sign" rows with `prSymmDeg`* (cheap, uses only H3a/H3b):
   `thetaBeta` (factor `(−1)^{deg s}`, `degL_inv`), `thetaVar2P1`, `mDetMul` (cross term
   `prComm a b` ↦ `prSymmDeg a b`), `mPrDual`, `pairDetDiff`/`GDiv` difference form (two-chart
   curves: needs a two-chart degree, or restrict to `P1Cover`). Each restated row becomes
   "canonical" in the audit table.
2. *Step 1, Serre inputs* (`RRSerre`/`RROmega`; not started). Precise target, for
   `Ω : OmegaData C`, `T t := traceDualOf Ω t`, `t' := Ω.w * t⁻¹`:
   - involutivity: `∃ ε, ε² = 1 ∧ serreOfTrace C (T t') =
     ((C.lamOfEq h).trans (serreOfTrace C (T t)).symm).trans (smulOfUnit ε)` with
     `h : Ω.w * t'⁻¹ = t`;
   - multiplicativity: compatibility of `serreOfTrace (T (ab))` with `serreOfTrace (T a)`,
     `serreOfTrace (T b)` through `mDetMul`/`mPrMul` (no `mulLine` exists on the Serre side yet; it
     has to be defined first).
   Missing infrastructure (grep found none): double duality for D4d-1's `SerreData`
   (`p1BundleData (bm t)` vs `p1BundleData (bm t')` through `dualM (bm' t)` and the frames
   `Ω.c0`, `Ω.c1`, `Ω.δe`); symmetry of the determinant of a perfect pairing of two-term
   complexes, with its sign. Also G's rescaling lemma `var2Pr (c • sL) = c⁻¹ • var2Pr sL`.
3. *Step 2, `ε² = 1`* in `Resp761`/`Resp762`: needs Step 1 and the slot coherence of
   `canonBiadd` with `prBiadd2` (S76a handoff, item 2).
4. *Open from H3b:* a disjoint pair of moving sections of `L_w`, `L_t` for every `(w, t)` (moving
   lemma with avoidance; then `isDeligneSymm_unique` makes Deligne's symmetry unconditional);
   `χ(f) = N_{div}(f)` for D3d-2c's character (not needed for H3b).

### Worker H H3b: Weil reciprocity on `P1Cover`s; `prSymm` with true degrees is Deligne's symmetry (2026-10-30)

Modules `Deligne/SymmLocal`, `Deligne/SymmSwap`, `Deligne/SymmDeligne`, `Deligne/SymmP1`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_H3b_deligne_symmetry.txt`; audit
`Verification/DeligneH3bAudit.lean` (20 reports, `[propext, Classical.choice, Quot.sound]`).

| Declaration | Statement | Status |
|---|---|---|
| **`localSymbol`** | coprime regular `a`, `b` (`u a + v b = 1`), `A/(a)`, `A/(b)` of ranks `p`, `q`: the two filtrations of `A/(ab)` give `N_{(b)}(a)·(α∧β) = (−1)^{pq} N_{(a)}(b)·(β∧α)` (CRT sections, graded commutativity) | **general** (any commutative ring) |
| **`commΔ_coprime`** | D3d-2c's commutation constant for disjoint moving sections: `N_τ(σ₀)·commΔ σ τ (α⊗β) = (−1)^{deg σ deg τ} N_σ(τ₀)·(β⊗α)` | **general** (`P1Cover`) |
| `symbE`, `dSymb` | unit symbol `⟨σ,1⟩` from the **normalized** steps `fstep`; `⟨σ,m⟩ = N_{div σ}(m)·⟨σ,1⟩` | definitions |
| **`prComm_dSymb`** | disjoint `div σ`, `div τ`: `prComm ⟨σ, τ₀⟩ = (−1)^{deg σ·deg τ} ⟨τ, σ₀⟩` (from `fstep_commute` and `commΔ_coprime`) | **general** |
| `IsDeligneSymm`, `prSymmDeg` | Deligne's symmetry characterized by `⟨σ,τ⟩ ↦ ⟨τ,σ⟩` on disjoint pairs; `prSymmDeg = (−1)^{deg L_w deg L_t}·prComm` | definitions |
| **`prSymmDeg_isDeligneSymm`**, `prSymm_eq_prSymmDeg`, **`prSymm_isDeligneSymm`** | S8a's `prSymm w t m n` with `m = deg L_w`, `n = deg L_t` is Deligne's symmetry | **general** |
| `isDeligneSymm_unique` | two isomorphisms with the symbol property agree, given one disjoint pair | **general** |
| `p1_prComm_symbE` | regression vs D3: on `ℙ¹_R`, for coprime monic `f`, `g`, plain `prComm` swaps the unit symbols, i.e. the sign of `prComm_dSymb` is D3's `weil_reciprocity` sign (`Nm_monicSec`: symbol norms = `EffDiv.nm`) | instance (`ℙ¹_R`) |
| `p1_prSymmDeg_O1`, `secLin_coprime` | on `⟨𝒪(1),𝒪(1)⟩`: Deligne's symmetry is `−1 = (−1)^{deg 𝒪(1)}` (D3's `symmetry_sign`), `prComm = id`; `x`, `x+1` disjoint | instance |

**Notes.**
- *Normalization.* The symbols use D3d-2a's normalized `stepN` (via `fstep`), which is
  model-independent. S8a's `prSymb` uses the un-normalized `GDiv.step`; it differs from `dSymb` by
  the model-dependent sign of D3d-2a (`stepN = (−1)^{n v} step`), so it is not used here.
- *Not needed.* D3d-2c's character `χ` is not computed: the comparison goes directly through
  `fstep_commute` and the local symbol. Identifying `χ(f) = N_{div}(f)` remains unstated.
- *Open.* Existence of a pair of moving sections of `L_w`, `L_t` with disjoint divisors for every
  `(w, t)` (moving lemma with avoidance); on `ℙ¹_R` for `𝒪(1)`: `secLin`. Elaboration needed
  `maxRecDepth 8000` (as D3d-2c) on four lemmas; no heartbeat options.

### Worker H H3a: the degree `deg L_u = χ(L_u) − χ(𝒪)` on `P1Cover`s (2026-10-30)

Modules `Deligne/Degree`, `Deligne/DegreeHyp`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_H3a_degree.txt`; audit
`Verification/DeligneH3aAudit.lean` (14 reports, `[propext, Classical.choice, Quot.sound]`).

| Declaration | Statement | Status |
|---|---|---|
| `model_euler_eq` | two perfect models of one two-term complex have the same `p₀ − p₁` (a lift is a quasi-isomorphism, then `IsQIso.euler`) | **general** (any nontrivial ring) |
| `CBun.eulerChar`, `eulerChar_eq_of_model` | `χ(B) = p₀ − n` of the window model; equal to `q₀ − q₁` for **any** perfect model of `B`'s Čech complex | **general** |
| `GDiv.eulerChar_step` | a divisor step `B' → B` with `rk Γ(D, B\|_D) = v` gives `χ(B) = χ(B') + v` | **general** |
| `P1Cover.degL u` | `deg L_u := χ(L_u) − χ(𝒪)` | **general** (every `P1Cover`, connected base) |
| `degL_mul_mov`, `degL_mov` | `deg(L_y L_w) = deg L_y + rk 𝒪_{div σ}`; `deg L_w = rk 𝒪_{div σ}` for a moving section `σ` | **general** |
| **`degL_mul`**, `degL_inv`, `degL_zpow` | `deg(ab) = deg a + deg b` (through a presentation `L_b = 𝒪(div ξ − div eₙ)`, `exists_pres`) | **general** |
| `quotX`, `eSec_one_d`, **`degL_xU_zpow`** | `A₀/(x₀) ≃ R^d`; `deg L_{xᵏ} = k·d`, `k ∈ ℤ` (sign: D4d-1's `L_{u xⁿ} = L_u(nE)`, `E = π^*∞`, so `+`) | **general** |
| `degL_self` | regression, `ℙ¹_R` (`P1Cover.self`): `deg L_{xᵏ} = k` | instance |
| `hypOmega_w`, **`hyp_degL_omega`** | regression, hyperelliptic of every genus: MG6's `ω = L_{x^{g−1}}`, `deg ω = 2g − 2` | instance family (all `g`) |

### Worker G: audit of the ungraded symmetry `prComm`/`pairDetComm` in downstream results (2026-10-30; status column updated by worker H)

**Status of the assumption behind every row (updated by worker H, 2026-10-30).** G wrote this
table assuming Deligne's symmetry is `(−1)^{deg L·deg M}·prComm` and assuming the degree identities.
Both are now **proved** on every `P1Cover` (connected base):
- `degL`, `degL_mul` (H3a): `deg L_a + deg L_b = deg L_{ab}`; `deg ω = 2g − 2` only for MG6's
  hyperelliptic `ω` (`hyp_degL_omega`) and `deg 𝒪(k) = k` on `ℙ¹_R` (`degL_self`);
- `prSymmDeg_isDeligneSymm`, `prSymm_isDeligneSymm` (H3b): `(−1)^{deg L_w deg L_t}·prComm` is
  Deligne's symmetry, characterized as `⟨σ, τ⟩ ↦ ⟨τ, σ⟩` on symbols of disjoint moving sections
  (`IsDeligneSymm`; unique once a disjoint pair exists, `isDeligneSymm_unique`).

So the "Sign" column is now a theorem-backed statement wherever it only uses `degL_mul`. A row
marked "canonical up to sign" becomes "canonical" only when its statement is restated with
`prSymmDeg` in place of `prComm`. **Worker K (K1) restated all of them**; see the status column.

**What the sign column means.** "Sign" is the factor by which a result changes if every swap in
it is replaced by Deligne's symmetry. Every result below is a correct isomorphism either way. The
question is only whether it is Deligne's canonical one. A change by a sign never affects
"up to sign" statements, such as `ε² = 1` in `Resp76x`.

| Result | Swaps used | Sign | Status (H, 2026-10-30) |
|---|---|---|---|
| D3b-1 `pairDetDiff` | `⟨M,𝒪(E)⟩`, `⟨M,𝒪(D)⟩` | `(−1)^{deg M (deg D + deg E)}` | **restated (K1)**: `pairDetDiffDeg` (graded swap `pairDetCommDeg`, `χ`-degrees `degRel`), `pairDetDiffDeg_eq`: `= pairDetDiff ≫ (−1)^{deg M deg 𝒪(D) + deg M deg 𝒪(E)}`. Canonical as far as `pairDetCommDeg` is Deligne's symmetry; that is proved for `L_u` on `P1Cover`s (`pairDetCommDeg_P1`), not for the general two-chart bundles here |
| D3b-1 `pairDetTwoCharts` | `D`, `D₀`, `D₁` with `deg D = deg D₀ + deg D₁` | `+1` | unaffected (G's sign computation; two-chart curves, no `degL` there) |
| D3b-1 `pairDetAddLeft` | `⟨bE,a⟩`, `⟨a,b⟩`, `⟨a,𝒪(E)⟩` | `+1` | unaffected (G's sign computation) |
| D3b-2 `GDiv` difference form (`GenDivisor` l. 371–372) | `⟨x,𝒪(E)⟩`, `⟨x,𝒪(D)⟩`, `c = 𝒪(D − E)` | `(−1)^{deg x · deg c}` | **restated (K1)**: `pairDetDiffGenDeg`, `pairDetDiffGenDeg_eq'`: `= pairDetDiffGen ≫ (−1)^{deg x · (d + e)}` (`d`, `e` the step ranks, `degRel_step`; `deg c = d − e`). Same caveat as `pairDetDiff` |
| RR4 `prPairTriv` (`a b = 1`) | `⟨t,a⟩`, `⟨t,b⟩` | `(−1)^{deg t (deg a + deg b)} = +1` | **canonical**: `deg a + deg b = deg(ab) = 0` is now `degL_mul`, `degL_one` |
| RR4–RR7, VB4, MG2, MG6 `var2Pr`, `var2Trace`, `rr12P1`, `rr12Trace`, `rr12Omega`, `rr12Vec`, `wRR12Mono`, `wRR12Vec`, `hypRR12` | only through `prPairTriv` | `+1` | **canonical** with respect to the symmetry (as `prPairTriv`): the 9.9(iii) assemblies are unaffected |
| MT1 `thetaSω` (`w = s²`), `thetaGamma`; MT2 `p1Mumford` (via `thetaGamma`) | `⟨s,w⟩` (twice in `thetaGamma`) | `(−1)^{deg s · 2 deg s} = +1` | **canonical** (`deg w = 2 deg s` by `degL_mul`) |
| MT1 `thetaBeta` | `⟨s,s⁻¹⟩` | `(−1)^{deg S}`, `deg S = −deg s⁻¹` (`degL_inv`); `= (−1)^{g−1}` when `deg ω = 2g − 2` | **canonical (K1)**: `thetaBetaDeg` (with `prSymmDeg`), `thetaBetaDeg_eq`: `= thetaBeta ≫ (−1)^{deg S}`, every `P1Cover` |
| MT1 `thetaVar2P1` | `thetaBeta` once | `(−1)^{g−1}` | **canonical (K1)**: `thetaVar2P1Deg`, `thetaVar2P1Deg_eq`: `= thetaVar2P1 ≫ (−1)^{deg S}` |
| MT1/RR1 `thetaMumfordP1`, `thetaMumfordSerre`, `thetaTrace`, `thetaOmega`, `hypTheta`, `wThetaMono`, `thetaP1Line` | `thetaBeta` inside `thetaVar2`, raised to the 4th power (`theta8`) | `(±1)^4 = +1` | **canonical** with respect to the symmetry |
| D4f-1 `mDetMul` | `⟨L,N⟩ → ⟨N,L⟩` (cross term) | `(−1)^{deg L deg N}` | **restated (K1)**: `mDetMulDeg`, `mDetMulDeg_eq` (two-chart, `χ`-degrees); **canonical on `P1Cover`s**: `mDetMulDeg_P1` (cross term is `prSymmDeg a b`, `= mDetMul ≫ (−1)^{deg a deg b}`) |
| S76a `prBiadd2`, `mPrMul` | `⟨x,yz⟩`, `⟨y,x⟩`, `⟨z,x⟩` | `+1` | **canonical** (`deg(yz) = deg y + deg z`, `degL_mul`) |
| S76a `mPrDual` | `⟨wt⁻¹, t⁻¹⟩` | `(−1)^{(deg ω − d)(−d)} = (−1)^d` if `deg ω` is even, `d = deg L` | **canonical (K1)**: `mPrDualDeg`, `mPrDualDeg_eq'`: `= mPrDual ≫ (−1)^{deg L (deg ω + 1)}` (any `P1Cover`, no parity assumption on `deg ω`); `Resp761`/`Resp762` still use `mDetMul`/`mPrDual`, which changes `ε` by a sign and not `ε² = 1` |

**Handoff for the coordinator's step order (3, then 1, then 2). Not started; context limit.**
- **3a. Degree.** Define `deg u := χ(L_u) − χ(𝒪)`. Here `χ(B)` is the Euler characteristic of
  `B`'s window model, `p₀` minus the number of `P¹` columns. Then prove:
  - `χ` is model-independent (from D1c `modelIso` / D3d-2a window growth `stepW_extend`);
  - `deg(ab) = deg a + deg b`, via a presentation `L_t = 𝒪(div ξ − div eₙ)`, which should give
    `deg L_t = ξ.d − n·C.d` (to be proved), and the rank additivity in D3d-2b `fstep_comp`.
- **3b. Comparing `prSymm` with Deligne's symmetry.** There is no definition of Deligne's
  symmetry on the branch to compare against.
  - Natural characterization: on symbols `⟨σ,τ⟩` (S8a `prSymb`) for disjoint moving sections,
    `⟨σ,τ⟩ ↦ ⟨τ,σ⟩`.
  - Proving that `prSymm` does this is Weil reciprocity on `P1Cover`: D3d-2c's character `χ`
    must be computed as `f ↦ f(div ·)`, with the `(−1)^{deg·deg}` sign of D3's
    `weil_reciprocity`.
  - This is the main open step. Regression test: `P1Cover.self` against D3's `symmetry_sign`.
- **1. Serre inputs.** Prove involutivity and multiplicativity of `serreOfTrace (traceDualOf Ω t)`.
- **2. `ε² = 1`.** See the S76a handoff above.

### Paper-level ledger, curves only (worker G, 2026-10-30)

Scope: relative curves (`N = 1`), by user decision; statements that exist only for relative
dimension `≥ 2` are **out of scope (curves only)**.

**Status labels.**
- **general**: proved for the general class the branch formalizes (two-chart curves, or
  `P1Cover`s, i.e. curves finite and locally free over `ℙ¹_R`, over a connected base, with
  chart-trivial line bundles), with the hypotheses listed.
- **instances**: proved only on `ℙ¹_R`, the Weierstrass family, or hyperelliptic covers.
- **open**: not proved.
- **analytic (Jorgenson)**: owned by the Jorgenson lane.
- **heuristic**: the section has no formal statement.

None of this is the paper's original setting (proper smooth curves over arbitrary bases) except
where explicitly said. The authoritative obligations remain in `DELIGNE_NUMBERED_PAPER_LEDGER.md`.

| § | Content | Status |
|---|---|---|
| 1.1 | `det` of perfect complexes, models, base change | **general** (D1a–D1e; any commutative ring, constant ranks); geometric input only for two-open covers; derived-`RΓ` attachment for arbitrary proper curves **open** |
| 1.2–1.6 | analytic torsion, Quillen metric, the main theorem's statement | **analytic (Jorgenson)** |
| 2.1–2.2 | Problems 2.1.2, 2.2.2 and requirements | problems for general `N`: **open** (posed, not solved, by Deligne); curve parts: see "Problems 2.1–2.2 ledger" below |
| 2.3–2.4 | metrics (Problem 2.4.1, 2.4.2) | **analytic (Jorgenson)**; for `N ≥ 2` **out of scope (curves only)** |
| 3 | analogies (arithmetic/Arakelov) | **heuristic**; nothing formalized |
| 4 | virtual objects, Picard categories, `det` as a determinant functor, Lemma 4.8 | **general** for the constant-rank algebraic category (D2, D2b); topological description 4.2 and geometric attachment **open** |
| 5 | metrized virtual bundles | **analytic (Jorgenson)** |
| 6.1–6.2 | `⟨L,M⟩`, (6.1.3), biadditivity, symmetry with sign `(−1)^{deg L}` | construction, (6.1.3)/(7.2.1), canonical biadditivity: **general** on `P1Cover` (D3b-1/2, D3c, D3d-3 `canonBiadd`); (6.1.2a) in `C.pr` form **general** (S8a `prSymb_mul`); Weil reciprocity in determinant form (`localSymbol`, `commΔ_coprime`) and the symmetry on symbols of disjoint moving sections (`prComm_dSymb`): **general** on `P1Cover` (H3b); Deligne's symmetry = `prSymmDeg = (−1)^{deg·deg}·prComm` (`prSymmDeg_isDeligneSymm`, unique given a disjoint pair): **general**; existence of a disjoint pair: **general after twisting** (`(w xⁿ, t xᵐ)`, K2 `exists_disjoint_pair`; uniqueness there unconditional, `isDeligneSymm_eq_prSymmDeg`); for untwisted `(w,t)` false in general with the present `IsDeligneSymm` (K2 section); (6.1.2b) as D3d-2c's `χ = N_{div}`: not separately stated |
| 6.3–6.7 | metric on `⟨L,M⟩`, (6.6.1), admissible metrics | **analytic (Jorgenson)** |
| 7.1–7.4 | norms of virtual bundles, (7.2.1), (7.3.1), cube (7.4.1) | (7.1)–(7.3): **general** on two-chart curves (D4a, D3b); (7.4.1) when a factor is `𝒪(E)` **general**; fully symmetric (7.4.1) coherence **open** (Codex `ArithmeticNegative*Cube*` track) |
| 7.5 | (7.5.1) | **general** on `P1Cover` (`var2Pr`, Serre inputs supplied; `var2Trace`/`rr12Omega` with Serre duality from `OmegaData`); **instances** with `OmegaData` built: `ℙ¹_R`, Weierstrass, monogenic/hyperelliptic covers (MG1–MG6) |
| 7.6 | (7.6.1), (7.6.2), compatibility with (7.5.1) | both structures on both sides: **general** (D4f-1, S76a), with Deligne's symmetry (K1 `mDetMulDeg`, `mPrDualDeg`); compatibility up to sign: **open** (stated as `Resp761`/`Resp762`); false for independent Serre inputs (K3 `resp761_rescale`, `resp762_rescale`) |
| 8 | general relative dimension (sketch) | `N = 1` reductions: see §8 ledger (8.1.1 in `C.pr` form **general**; 8.4 sign derived, `prSymm` with true degrees is Deligne's symmetry **general** (H3b `prSymm_isDeligneSymm`); 8.3, 8.5 **analytic**); `N ≥ 2`: **out of scope (curves only)** |
| 9.1 | (9.1.3), (9.1.4) | (9.1.3) `ic2LineTriv` **general**; (9.1.4) `SES.ic2Add` (VB3) **general** for chart bundles (sign convention `detSESK`) |
| 9.2–9.6 | uniqueness, first existence proof via torsion sheaves | **open** (not formalized) |
| 9.7–9.8 | second existence proof, (9.7.2), (9.7.4)–(9.7.9), (9.8.1) | (9.7.2), (9.8.1): **general** line algebra (RR1); (9.7.9) on chart bundles via VB3; coherence (9.7.4)–(9.7.8) on actual bundles **open** |
| 9.9 | Theorem 9.9 (i)–(iii) | **entry point `drr_curve`** (I1, `Deligne/DRRCurve`): (iii) **general** on `P1Cover` (connected base) for actual rank-`n` chart bundles `E_G`, with `ω`, `det E`, `Ic²`, `⟨,⟩` constructed; **hypotheses: principal trace dual (`PrincipalTraceDual`, from which `OmegaData` is now constructed, `OmegaData.ofPrincipal`) and Mumford `μ`**; (i), (ii) in RR1 forms (`drr_curve_i`, `drr_curve_ii`), theta form `drr_curve_theta`. Unconditional **instances**: `ℙ¹_R` (`drr_curve_P1`; `p1Mumford` unique up to sign only over bases with `Rˣ = ±1`), Weierstrass genus 1 (`drr_curve_weierstrass`; `wMumford` canonical up to sign, MT4); hyperelliptic every genus **conditional on Mumford** (`drr_curve_hyp`); principal trace dual **proved** for all monogenic covers (`MonoData.prin`). Mumford for `g ≥ 2`, canonicity, base change of `drr_curve`, and 9.9 for arbitrary proper smooth curves: **open** |
| 10 | metrizing `Ic²` | **analytic (Jorgenson)** |
| 11 | the theorem, `Φ`, (11.1.2)–(11.1.4) | **analytic (Jorgenson)**; its algebraic input (11.1.4), compatibility with Serre duality, is the open `Resp762`-type statement |

### Problems 2.1–2.2 ledger (worker G, 2026-10-30)

Source: §2, lines 523–767 of the translation. Deligne poses these as **problems**, for general
relative dimension `N`; the paper solves only the curve case of the instances used (§6–§9).
Nothing below claims a solution of the problems; it records which curve parts the branch proves.

| Item | What Deligne asks | What the branch proves for curves (`N = 1`) |
|---|---|---|
| **Problem 2.1.2** | for proper flat `f`, relative dimension `N`, `P` isobaric of weight `N + 1`: construct "functorially" a line bundle `I_{X/S}P(Vᵢ)` with `c¹ = ∫_{X/S} P(c(Vᵢ))` | general `P`: **open**. Weight-2 building blocks: `P = c¹c¹` is `⟨det Vᵢ, det Vⱼ⟩` (**general** on `P1Cover`, chart-trivial); `P = c²` is `Ic²` by (9.7.2) (**general** line algebra, `ic2`). No functor `I_{X/S}P` for arbitrary `P` is defined |
| (2.1.3) | functor on isomorphisms of bundles; compatible with base change | naturality in isomorphisms: `modelIso`, `ic2Map`, `rr12_nat` (**general**). Base change: `λ` (MT5, MT6c), pairing lines (MT6d), `SES.lamAdd` (F2) **general**; `canonBiadd` base change in progress (`stepW_bc` done, MT7e, worker J); `ic2Add` base change **open** |
| (2.1.4) | `λ ∈ 𝒪_S^*` acting on `V_j` acts by `λ^{n_j}` | **open** (not stated on the branch) |
| (2.1.5) | additivity in `P` | **open** as a statement (no `I_{X/S}P` for general `P`) |
| (2.1.6) | additivity for exact sequences | `λ`: `SES.lamAdd` (VB2; Koszul-corrected `detSESK`); `Ic²`: `SES.ic2Add` with the factor `⟨det E', det E''⟩` (VB3); `⟨,⟩` of line bundles: biadditivity. All **general** for chart bundles on two-chart curves / `P1Cover`. Deligne's sign problems: handled only through the `detSESK` convention |
| (2.1.7) | invariance under semisimplification; factorization through virtual bundles | constant-rank virtual category (D2, D2b) **general**; associativity of `lamAdd` on 3-step filtrations (VB5, F1) **general**; factorization of `I_{X/S}P` through virtual bundles **open** |
| (2.1.8) | lift the Chern-class identities (tensor, dual, exterior powers) | **open** |
| **Problem 2.2.2** | integer `M` with `M·RR_{N+1}` integral and a canonical `(det Rf_*V)^{⊗M} ≃ I_{X/S}(M·RR_{N+1})(V, T_{X/S})` | for `N = 1`, `M = 12` this is Theorem 9.9 (9.9.1). **Proved for curves only as follows**: 9.9(iii) on `P1Cover`s with `OmegaData`, conditional on Mumford (`rr12Omega`, `rr12Vec`); unconditional on `ℙ¹_R` and the Weierstrass family (genus 0, 1); hyperelliptic of every genus conditional on Mumford (MG6). **Canonicity** is not proved (instances: unique up to sign, MT4). The general proper smooth curve case is **open**. General `N`: **out of scope (curves only)** |
| (2.2.3) (first) | the additivity of the right side compatible with that of `det Rf_*` | **open** (naturality `rr12_nat` is proved; compatibility with `lamAdd`/`ic2Add` is not) |
| 2.2.3 (second) | for rank-0 virtual `Vᵢ`, `i ≤ N + 2`: canonical trivialization of `det Rf_*(⊗Vᵢ)` | for `N = 1` this is (7.4.1): **general** when a factor is `𝒪(E)` (biadditivity); fully symmetric trivialization **open** |
| theta form (Jorgenson (1.6) input) | — (used in 9.9 applications) | `(λ(S)^{⊗2} ⊗ λ𝒪)^{⊗4}` trivial: `thetaOmega` (conditional on Mumford), `hypTheta`/`hypThetaOdd` (conditional on Mumford), `wThetaMono`, `thetaP1Line` (unconditional instances). Fourth power only |

### Worker G S76a: (7.6) on the pairing side in `C.pr` form; the compatibility statements (2026-10-30)

Module `Deligne/Sec76Pair` (namespace `ArithCoh.Deligne.RR.P1C`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_S76a_pairing_76.txt`; audit
`Verification/DeligneS76aAudit.lean` (8 reports, `[propext, Classical.choice, Quot.sound]`).
Every `P1Cover`, connected base, `ω = L_w` chart-trivial. Pairing side: `M(L_t) = C.pr t (t w⁻¹)`,
the target of `var2Pr`/`var2Trace`.

| Declaration | Statement | Status |
|---|---|---|
| `prBiadd2 x y z` | second-slot biadditivity `⟨L_x, L_yL_z⟩ ≃ ⟨L_x,L_y⟩ ⊗ ⟨L_x,L_z⟩` (`prComm`, `canonBiadd`, `prComm`) | **general** |
| **`mPrMul a b`** | **(7.6.1), pairing side, all `L_a`, `L_b`**: `M(L_aL_b) ≃ M(L_a) ⊗ M(L_b) ⊗ (⟨L_a,L_b⟩ ⊗ ⟨L_b,L_a⟩)`; the cross factor is literally `mDetMul`'s | **general**; supersedes D4f-1's `mPairMul` (`L = 𝒪(D)`, `N = 𝒪(E)` only) |
| **`mPrDual t`** | **(7.6.2), pairing side, all `L_t`**: `M(ωL^{-1}) ≃ M(L)` (`prComm`, `prInvTriv`, `prPairTriv`) | **general** |
| `Resp761 a b sA sB sAB sO`, `Resp762 t sL sD sO` | "(7.5.1) respects (7.6.1)/(7.6.2) up to sign": `∃ ε, ε² = 1 ∧ var2Pr ≫ mPr… = (mDet… ≫ var2Pr…) ≫ ε` | **statements only (`Prop`), not proved** |
| `s76_equiv_eq_unit`, `resp761_unit`, `resp762_unit` | the squares commute up to **some** unit `ε ∈ Rˣ` (equivalence-level form of MT4's `iso_eq_unit_smul`) | **general**, proved |

**What is open in (7.6), and why.**
- The open content of Deligne's "respects both structures, up to sign" is exactly `ε² = 1` in
  `Resp761`/`Resp762`.
- **First obstruction: the Serre inputs are independent.** `var2Pr` takes its Serre duality
  isomorphisms (`serreL` for each `t`, and `serreO`) as independent inputs.
  - *Expected effect of rescaling (informal, not formalized).* Rescale `sL` by `c ∈ Rˣ`. Then
    `mDetDual` scales by `c²`, and `var2Pr` by `c^{-1}` through `prSerre`'s `arrowCongr` and
    `dualMap`. The right side of `Resp762` therefore moves by `c` while the left side is fixed.
  - So `Resp762` cannot hold for all inputs. It needs the inputs tied together: `sD` determined
    by `sL` (Serre duality involutive). For `Resp761`, `sAB` must be determined by `sA`, `sB`
    (Serre duality multiplicative, i.e. compatible with `mulLine`).
  - For the canonical inputs `serreOfTrace (traceDualOf Ω t)` (RR5/RR6) neither property is
    proved.
- **Second obstruction: biadditivity coherence.** Both squares mix first-slot `canonBiadd` with
  second-slot `prBiadd2`, at different third arguments. Their compatibility (the symmetry of the
  cube (7.4.1) between the slots) is not proved on the branch. D3d-3 computes `canonBiadd` only
  through the generators of one presentation of the fixed second argument (`canonBiadd_elt`).
- **Sign of the symmetry.** `prComm` is the ungraded swap (S8a `prComm_self`), so the sign in any
  such compatibility is relative to that convention, not Deligne's.
- **Typo in the translation.** The translation's (7.6.1) has a single `⟨L, N⟩`. Since `M(L)` is a
  square, both sides carry `⟨L,N⟩ ⊗ ⟨N,L⟩`, which is `⟨L,N⟩^{⊗2}` under symmetry; the
  declarations use that.

**Handoff / next steps (worker G, 2026-10-30).**
1. *Serre inputs.* Prove the compatibility hypotheses that `Resp761`/`Resp762` need, for the
   canonical Serre duality `serreOfTrace (traceDualOf Ω t)`:
   - involutivity, `sD = serreL⁻¹` up to sign;
   - multiplicativity, compatibility with `mulLine`.
   Formalize the rescaling lemma `var2Pr (c·sL) = c^{-1}·var2Pr sL`, which shows the hypotheses
   are necessary.
2. *Slot coherence.* Prove the slot-coherence of biadditivity on `P1Cover`: `canonBiadd` against
   `prBiadd2`, the (7.4.1) symmetry. With 1 and 2, prove `ε² = 1`.
3. *Symmetry sign.* Add a degree function on `L_u` and Weil reciprocity on `P1Cover` (identify
   D3d-2c's `χ`), then show `prSymm` with the true degrees is Deligne's symmetry.

### Worker G S8a: §8 for curves (`N = 1`): the 8.4 sign and (8.1.1) in `C.pr` form (2026-10-30)

Module `Deligne/Sec8Curve` (namespace `ArithCoh.Deligne.P1Cover`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_S8a_sec8_curves.txt`; audit
`Verification/DeligneS8aAudit.lean` (7 reports, `[propext, Classical.choice, Quot.sound]`).
Every `P1Cover`, connected nontrivial base.

| Declaration | Statement | Status |
|---|---|---|
| `pairDetComm_self_refl` | D3b-1's `pairDetComm O L L LL LL refl` is the identity (any two-chart bundles) | **general**, proved |
| **`prComm_self`** | `C.prComm t t = refl` on `⟨L_t, L_t⟩` | **general**, proved |
| `prComm_trans_prComm` | `prComm t a ∘ prComm a t = refl` | **general**, proved |
| `prSymm a t m n`, **`prSymm_self`** | `(−1)^{mn}·prComm`; on the diagonal `(−1)^n` | **general**; `m`, `n` are caller-supplied (no degree function on `P1Cover`) |
| **`prDiv σ t`** | `⟨L_w, L_t⟩ ≃ N_{D/S}(L_t|_D) = Hom(det 𝒪_D, det 𝒪_D)`, `D = div σ` (`pairDetGDiv` along `sDiv`, chart frames `sV`) | **general** |
| `prSymb σ t m`, **`prSymb_mul`**, `prSymb_one` | symbol `⟨σ, m⟩`; **(8.1.1)/(6.1.2a)**: `⟨σ, f m⟩ = N_D(f)·⟨σ, m⟩`; `⟨σ, 1⟩ ↦ id` (6.1.3) | **general**, proved |

**The exponent in 8.4 (derived, since the translation garbles it).** The translated formula
contains `½∫c¹(Lᵢ)² ∏_{k≠i,j} c¹(L_k)`. That integrand has cohomological degree `N + 1`, not
`N`. The formula also has an overall factor `½`, which for `N = 1` would give `deg L / 2`, not an
integer when `deg L` is odd. Both are impossible. The exponent consistent with §6.2 is
`n = ∫_{X/S} c¹(Lᵢ) ∏_{k ≠ i,j} c¹(L_k)`. Reason: by multilinearity, restrict to the curve
`Y = ⋂_{k≠i,j} D_k`, where the swap is the §6.2 symmetry of `⟨L|_Y, L|_Y⟩`, i.e.
`(−1)^{deg L|_Y}`. For `N = 1` this gives `n = deg L`. On `ℙ¹_S` the symbol-side sign is D3's
`symmetry_sign` (`(−1)^{d²} = (−1)^d`, from `weil_reciprocity`'s `(−1)^{deg f · deg g}`).

**Comparison.**
- *With D3d-4a.* D3d-4a's sign `(−1)^{(a+b)·deg D}` is a different sign: it is the
  window/model normalization of the two divisor steps in (7.5.1), not a symmetry. It is `+1` on the
  instances.
- *With `prComm`.* `prComm` is the ungraded swap on `Hom(λL ⊗ λM, λ(LM) ⊗ λ𝒪)`, and
  `prComm_self` shows it is trivial on the diagonal. So **`prComm` is not Deligne's symmetry when
  `deg L` is odd.**
- *Expected form of Deligne's symmetry.* In Deligne's graded `λ`, the virtual objects `L − 𝒪` and
  `M − 𝒪` have degrees `deg L` and `deg M`, and the Koszul rule predicts Deligne's symmetry to be
  `(−1)^{deg L · deg M}·prComm`, i.e. `prSymm` with the true degrees.
- *Still open.* This identification is **not proved**. The remaining steps are:
  1. a degree function on `L_u`;
  2. the comparison of `prSymm` with the symbol swap under `prDiv` for two disjoint moving
     sections, which is Weil reciprocity on a general `P1Cover`. That reciprocity is open: D3d-2c's
     `reciprocity` gives only an uncomputed character `χ`.
- *Consequence for MT1/MG6.* `thetaBeta`, `thetaSω` and `thetaGamma` use the unsigned `prComm`.
  They are isomorphisms, but their canonicity is up to these signs.

### §8 ledger (worker D draft; completed by worker G, 2026-10-30): "The integral of a product of first Chern classes: general case (sketch)"

Source: `docs/references/deligne_determinant_cohomology_en.tex`, lines 3035–3127. §8 is the
relative-dimension-`N` generalization of §6. **Scope: curves only (user decision, 2026-10-30).**
Every `N ≥ 2` statement is **out of scope (curves only)**, not open. It would need a
higher-dimensional chart framework (`N`-fold intersections of divisors, norms of virtual finite
flat covers of `N`-fold intersections). No such framework exists on this branch, and none is
being built.

| Statement | Content | `N = 1` status | `N ≥ 2` |
|---|---|---|---|
| 8.1, (8.1.1) | `⟨ℓ₀,…,fℓᵢ,…,ℓ_N⟩ = f(Zᵢ)⟨ℓ₀,…,ℓ_N⟩`; chain independence by Weil reciprocity | (8.1.1) in `C.pr` form, slot of the second section: **proved** (`prSymb_mul`, S8a). Slot of the first section: D3d-2c `reciprocity` (uncomputed character `χ`); `χ = f(div ·)` and Weil reciprocity on general `P1Cover`s: **open**; on `ℙ¹_S` **proved** (D3 `weil_reciprocity`, `effTrans_symbol`). Canonicity of `⟨,⟩` independent of choices: `canonBiadd`/`presBiadd_indep` (D3d-3) | out of scope (curves only) |
| 8.2 | auxiliary very ample `A`, `ℓᵢ = ℓᵢ′/ℓᵢ″`, regularity, `f(Zᵢ)` as a norm | the moving lemma D3c-1/2, D3d-3 presentations (`exists_section`, `MovSec`, `Pres`, regular `1 + yc`, flatness of `A₀/s₀`): **proved** on `P1Cover` | out of scope (curves only) |
| 8.3, (8.3.1), (8.3.2) | metric by integrals over `D(J)` | `N = 1` is (6.3.1): analytic, Jorgenson side | out of scope (curves only) |
| 8.4 | symmetry `α(σ)`; `(−1)^n` when `Lᵢ = Lⱼ`, `n = ∫c¹(Lᵢ)∏_{k≠i,j}c¹(L_k)` (derived above) | `n = deg L`. `prComm_self` (the ungraded swap is `+1`), `prSymm_self` (`(−1)^n` with supplied `n`): **proved**. `prSymm` = Deligne's symmetry: **proved** (H3a `degL`, H3b `prSymm_isDeligneSymm`). `ℙ¹_S` symbol side: **proved** (`symmetry_sign`) | out of scope (curves only) |
| Prop. 8.5, (8.5.1) | `c¹⟨L₀,…,L_N⟩ = ∫ Π c¹(Lᵢ)` | `N = 1` is (6.6.1): analytic, Jorgenson side | out of scope (curves only) |

### Worker E MT7b: fibre-product models of isomorphic windows; principal quotients; moving sections on `C_S` (2026-10-30)

Modules `Deligne/BCFp.lean`, `Deligne/BCMov.lean`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT7b_fp_quot_movsec.txt`; audit
`Verification/DeligneMT7bAudit.lean` (12 reports, standard axioms or fewer). Steps 2 and 4 (first
half) of MT6d's route.

| Declaration | Statement | Status |
|---|---|---|
| `fpEquivOf`, `fpEquivOf_D`, `fpEquivOf_U0`, `fpEquivOf_apply`, `hf_of` | a model `P` with `e₁ : P¹ ≃ Rᵏ` is isomorphic to `fpP0 dC (u₁ ∘ e₁⁻¹)`, compatibly with all model maps; the window spans. With `IsQIso.baseChange_of_flat` this is `S ⊗ fpP0 ≃ fpP0_S` (flat `C¹`) | **general**, proved |
| `gStep_symm_changeB`, `gStep_symm_changeB'` | changing the end models of `gStep` composes with `modelIso` | **general**, proved |
| `gStep_compIso` | `gStep` is unchanged by isomorphisms of both target complexes | **general**, proved |
| `qBC`, `qBC_tmul` | `S ⊗ A/s ≃ₐ[S] (S ⊗ A)/(1 ⊗ s)` (right exactness, principal case) | **general**, proved |
| `P1CoverBC.inc0/1/01`, `hs_bc`, **`movBC`** | a moving section `(s₀, c)` of `L_w` on `C` gives `(1⊗s₀, 1⊗c)` of `L_{1⊗w}` on `C_S`, same rank | **general** (connected nontrivial `R`, `S`), proved |

Not needed after all: a separate `GDiv.baseChange` (K-flatness). The step comparison only needs an
isomorphism `S ⊗ V ≃ V_S` compatible with the projections; for `sDiv` it is `sV_S⁻¹ ∘ qBC ∘ (S ⊗ sV)`.
Next (MT7c): `stepW` base change for a pair of divisor steps with isomorphic Čech complexes
(from `gStep_bc`, `gStep_compIso`, `gStep_symm_changeB/'`, `gStep_tr`), then `fstep` of `sDiv`.

### Worker D MG7: isomorphisms of `P1Cover`s; transport of `L_u`, `λ`, `⟨,⟩` (2026-10-30)

Module `Deligne/MonogenicCoverIso` (namespace `ArithCoh.Deligne.Mgc`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MG7_cover_iso.txt`; audit
`Verification/DeligneMG7Audit.lean` (5 reports, `[propext, Classical.choice, Quot.sound]`).

| Declaration | Statement | Status |
|---|---|---|
| `Mgc.CoverIso C C'` | `R`-algebra isos `φ₀, φ₁, φ₀₁` intertwining `ρ₀, ρ₁` (no coordinate condition) | definition |
| `CoverIso.unit`, `unit_mul`, `unit_one` | `u ↦ φ₀₁(u)` on transition units | **general** |
| `CoverIso.cech_comm` | `φ` is an isomorphism of the Čech complexes of `L_u` and `L_{φ(u)}` | **general**, proved |
| **`CoverIso.lamIso φ u`** | `λ(L_u) ≃ λ(L_{φ(u)})`: `modelIso` (canonical, lift-independent) | **general** |
| **`CoverIso.prIso φ a t`** | `C.pr a t ≃ C'.pr (φa) (φt)` (`pairDet`, via `lamIso`, `lamOfEq`) | **general** |
| **`MonoData.bcCoverIso D S`** | `CoverIso (D.cover.baseChange S) (D.bc S).cover` from MG5 | **general** |

For C/E: base-change results stated on `D.cover.baseChange S` (lines `L_u`, `λ`, `pr`) transfer to
`(D.bc S).cover` by `lamIso`/`prIso` of `bcCoverIso`. Not proved: `lamIso` of a composite is the
composite; compatibility of `prIso` with `canonBiadd`, `prComm`, `prOne`.

### Worker D MG6: hyperelliptic curves of every genus; 9.9(iii) with only Mumford (2026-10-30)

Module `Deligne/MonogenicHyperelliptic`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MG6_hyperelliptic.txt`; audit
`Verification/DeligneMG6Audit.lean` (9 reports, `[propext, Classical.choice, Quot.sound]`).
Any nontrivial commutative `R` (no smoothness, `2` not inverted).

| Declaration | Statement | Status |
|---|---|---|
| `Mgc.toLaurent_reflect` | `toLaurent (reflect N f) = x^N f(x⁻¹)`, `deg f ≤ N` | **general**, proved |
| **`Mgc.hyp g f hf : MonoData R`** | `y² = f(x)`, `deg f ≤ 2g+2`; chart at infinity `y'² = f̃(x')`, `f̃ = reflect (2g+2) f`, `y' = x^{-(g+1)} y` (`m = g+1`, `n = 1`) | **general** (all `g`, `f`), proved |
| `MonoData.xPow`, `xPow_hw` | `xᵏ` as an overlap unit; `x^{mn−2}` is `omega`'s `w` | **general** |
| `hypOmega g f hf` | `OmegaData` with `Θ = Tr(·/2y)` (MG4), `ω = L_{x^{g−1}}` (degree `2g−2`) | **general**, proved |
| **`hypRR12 g f hf t r μ`**, **`hypTheta g f hf hs μ`** | Theorem 9.9(iii) and the theta form | **general**; **only hypothesis: Mumford `μ`** |
| `hyp_theta_odd`, `hypThetaOdd h f hf μ` | `g = 2h+1`: `S = L_{x^h}` has `S² = ω`; theta form for it | **general** in `h`; hypothesis `μ` |

**Mumford for `g ≥ 2` stays a hypothesis.** `MumfordIso` is constructed on this branch only for
`g = 0` (`p1Mumford`, MT2) and `g = 1` (`wMumford`, MT1; `wMumMono`, MG2). For even `g` the
theta characteristic is not of the form `L_{xᵏ}` and `hs` is left to the caller.

### Worker D MG5: `MonoData.cover` commutes with `P1Cover.baseChange` (2026-10-30)

Modules `Deligne/MonogenicBCData`, `MonogenicBCPoly`, `MonogenicBCOverlap`, `MonogenicBC`.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MG5_monogenic_basechange.txt`;
audit `Verification/DeligneMG5Audit.lean` (18 reports, `[propext, Classical.choice, Quot.sound]`).
Any `R → S`, `S` nontrivial.

| Declaration | Statement | Status |
|---|---|---|
| `Mgc.coord_lift`, `lift_bijective` | a lift out of `B[X]/(f)` read in semilinear coordinates sending `ζⁱ ↦ eᵢ` is the power-basis coordinate map (bijective if the coordinates are) | **general**, proved |
| `MonoData.bc D S` | `D_S`: `F₀`, `F₁` mapped coefficientwise; `hrel` transported through MG4's `subst_F0` | **general**, definition |
| `isoP`, `isoP_coord`; `isoO`, `isoO_coord` | `S ⊗_R R[x][r]/(F) ≃ₐ[S] S[x][r]/(F_S)`; `S ⊗_R R[y^±][r]/(F₁) ≃ₐ[S] S[y^±][r]/(F₁_S)`, carrying C's coordinates to the power-basis ones | **general**, proved |
| `MonoData.bcIso0`, `bcIso1`, `bcIso01` (+ `_coord`) | the three isomorphisms `(D.cover.baseChange S).Aᵢ ≃ₐ[S] (D.bc S).cover.Aᵢ`; coordinates `eBC0/1/01 = e0/1/01 ∘ iso` | **general**, proved |
| `MonoData.bc_g`, **`bc_rho0`**, **`bc_rho1`**, `bc_x0`, `bc_y1` | transition matrices agree; the isomorphisms intertwine `ρ₀`, `ρ₁` and send `x₀ ↦ x₀`, `y₁ ↦ y₁` | **general**, proved |

So the base change of a monogenic cover is the monogenic cover of the base-changed polynomials,
compatibly with all `P1Cover` data. For worker E (coordination through this doc): the lines `L_u`,
`λ`, `⟨,⟩` are not transported along `bcIso*` here; C's `baseChange` results apply to
`D.cover.baseChange S` directly, and `bcIso*` identify it with `(D.bc S).cover`.
### Worker E MT7a: the generic divisor step; naturality and base change (2026-10-30)

Modules `Deligne/BCStepNat.lean`, `Deligne/BCStep.lean`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT7a_generic_step_bc.txt`; audit
`Verification/DeligneMT7aAudit.lean` (14 reports, `[propext, Classical.choice, Quot.sound]`).
Step 1 of MT6d's route. No `maxHeartbeats` option is used.

| Declaration | Statement | Status |
|---|---|---|
| `trDet`, `detConcT`, `detConcT_punit` | transport of `detCx` along isomorphisms; `det(Q → T) ≃ ⋀ᶜQ` for any `T` (`= detConc0` for `PUnit`, `rfl`) | **general**, definitions |
| `detSES_tr` | `detSES` is natural for an isomorphism of pairs of short exact sequences | **general**, proved (from `detMulEquiv_natural`) |
| `modelIso_tr`, `modelIso_tr'`, `detConcT_tr` | `modelIso` into/out of an isomorphic model, and `detConcT`, commute with `trDet` | **general**, proved |
| `bcDet_detConcT`, `zeroEquiv_extBCR` | `detConcT` commutes with `bcDet` | **general**, proved |
| `gStep`, `gStep_symm_tmul` | the generic step `det Q ≃ det P' ⊗ ⋀ᵛV` of compatible models `F' ↪ F ↠ (V, T)` | **general**, definition |
| `GDivStep.stepW_eq_gStep` | `GDiv.stepW` is `gStep` of the fibre-product models (`rfl`) | **general** |
| **`gStep_tr`** | naturality of `gStep` under an isomorphism of `(F', F, V, T)` compatible with model maps and sequences | **general**, proved |
| **`gStep_bc`** | `bcDet (gStep⁻¹ (β ⊗ ν)) = gStep_S⁻¹ (bcDet β ⊗ extBCR ν)` for the base-changed data, given that the four models stay models | **general**, proved |

Reused: B's `modelIso_baseChange`, `detSES_baseChange`, `bcDet`, `extBCR_induction`; D1's
`modelIso_eq`, `modelIso_trans`, `detQ_iso`, `detMulEquiv_natural`. Next (MT7b): `S ⊗ fpP0 ≃ fpP0_S`
for flat Čech terms and `S ⊗ V ≃ V_S`, then `stepN` of `sDiv` base change via `stepN_eq_stepW`.

### Worker D MG4: the polynomial identity, literal `Θ = Tr(·/∂F₀)`, `Θ` vs. the invariant differential (2026-10-30)

Modules `Deligne/MonogenicDeriv`, `Deligne/MonogenicEta`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MG4_deriv_eta.txt`; audit
`Verification/DeligneMG4Audit.lean` (7 reports, `[propext, Classical.choice, Quot.sound]`).

| Declaration | Statement | Status |
|---|---|---|
| `MonoData.subst_F0` | `F₀(y⁻¹, y^{-m}Y) = y^{-m(n+1)} F₁(Y)` in `R[y^±][Y]`, i.e. `F₀(x, xᵐY) = x^{m(n+1)} F₁(Y)`; **derived** from `hrel` (degree `≤ n` difference vanishing at `r₁`), no new field | **general**, proved |
| `MonoData.rho0_mk`, `rho0_derivative` | `ρ₀(p(r₀)) = (subst p)(r₁)`; `ρ₀(∂F₀(r₀)) = x^{mn} ∂F₁(r₁)` | **general**, proved |
| **`MonoData.theta_trace0`** | `Θ(ρ₀(∂F₀(r₀)) · z) = Tr_{A₀₁/R[x^±]}(z)`: **`Θ = Tr(·/∂F₀)` literally** | **general**, proved |
| `coeffXi_eq_theta`, **`wRes_eq_theta`** | D4b-2b's residue pairing `wRes c c' = coeff_{x²y⁻¹}(cc')` (Čech data of `ω` in the frame of the invariant differential `η`) equals `Res_{z=0}(Θ(cc') dz)` | **instance** (Weierstrass), proved (`rfl`) |

So on the Weierstrass family `η` corresponds to `Θ·dz` with no sign or unit
(`η = dx/(2y+a₁x+a₃) = dy/∂ₓzPoly`), and MG2's trivialization `ω = L_1` is the one by `η`.
This closes MG2's caveat and MG3's "not formalized" item.

### Worker D MG3: Euler's trace formula; `Θ` is the trace-dual generator (2026-10-30)

Module `Deligne/MonogenicTrace`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MG3_euler_trace.txt`; audit
`Verification/DeligneMG3Audit.lean` (4 reports, `[propext, Classical.choice, Quot.sound]`).

| Declaration | Statement | Status |
|---|---|---|
| `Mgc.repr_eq_ell_mul_eps` | `coordⱼ(z) = ℓ(z εⱼ)` (Euler's dual basis computes coordinates) | **general**, proved |
| `Mgc.derivative_eq_sum` | `f′ = Σᵢ Xⁱ · divX^[i+1] f` | **general**, proved |
| **`Mgc.trace_eq_ell`** | `Algebra.trace B (B[X]/(f)) z = ℓ(f′(r) z)`, `f` monic, any commutative ring `B` | **general**, proved |
| `MonoData.theta_trace` | `Θ(∂F₁(r₁) z) = x^{-mn} · invert (Tr_{A₀₁/R[y^±]} z)` | **general**, proved |

So `theta` is `x^{-mn} Tr(·/∂F₁)`; the literal form `Θ = Tr(·/∂F₀)` is MG4's `theta_trace0`.

### Worker D MG2: the Weierstrass family as a monogenic `P1Cover`; unconditional 9.9(iii) (2026-10-30)

Module `Deligne/MonogenicWeierstrass` (namespace `ArithCoh.Deligne.Mgc`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MG2_weierstrass_monogenic.txt`; audit
`Verification/DeligneMG2Audit.lean` (10 reports, `[propext, Classical.choice, Quot.sound]`).
Any nontrivial commutative `k : Type`; connected `Spec k` from `wCover_cech` on.

| Declaration | Statement | Status |
|---|---|---|
| `wData W : MonoData k` | D4c-3's `y`-line projection: `F₀ = yPoly` over `k[z]`, `F₁ = zPoly` over `k[y]`, `x = z⁻¹x'` (`m = 1`, `n = 2`); `hrel = yPoly_eval₂_root` | **instance**, definition |
| `wData_rho0`, `wData_rho1` | the cover's restrictions **are** `resY W`, `resZ W` (`rfl`); its rings are `YRing`, `ZRing`, `OvRing` | **instance**, proved |
| `wOmega W` | `OmegaData` from MG1's `omega`, `ω = L_1` (`w = x^{mn−2} = 1`) | **instance**, proved |
| `wCover_cech`, `wLamMono W` | the Čech complex of `L_1` is `weierstrassData`'s; `λ(𝒪)_{cover} ≃ rrLamO (weierstrassData W)` by `modelIso` | **instance**, proved; canonical (model-independent) |
| `wMumMono W` | `MumfordIso k λ(𝒪) ⟨ω,ω⟩`: C's `wMumford` via `wLamMono` and `prOne 1` | **instance**, definition |
| **`wRR12Mono W t r`** | Theorem 9.9(iii), `rr12Omega (wOmega W) t r (wMumMono W)`: `λ(E)^{12} ⊗ Ic²(E)^{12} ≃ ⟨ω,ω⟩^r ⊗ ⟨L_t, L_t ω⁻¹⟩^6`, any line `λ(E)`, any chart-trivial `det E = L_t`, **no hypotheses** | **instance only** |
| **`wRR12Vec W G G' h h'`** | the same for B's actual rank-`n` bundle `E_G` (`rr12Vec`), `λ(E) = E_G.lam`, `det E = L_{det G}` constructed, **no hypotheses** | **instance only** |
| `wThetaMono W hs` | theta form `⨂^4((λS⊗λS)⊗λ𝒪) ≃ k`, `S = L_s`, `s² = 1` | **instance only** |

Compared with MT1's `wRR12` (`rr12Chart`, `L = 𝒪(3m·O)` only, `⟨𝒪(D), L ω⁻¹⟩` norm-line target):
`wRR12Mono`/`wRR12Vec` take every chart-trivial `det E`, actual bundles, and Deligne's pairing
`C.pr`, with Serre duality induced by `Res ∘ Tr` (`traceDualOf_pairing`).

Reused: MG1 (`MonoData`, `omega`); UniversalWeierstrass `yPoly`, `zPoly`, `resY`, `resZ`,
`yPoly_eval₂_root`; `weierstrassData`; `modelIso`; C's `wMumford`, `prOne`; A's `rr12Omega`,
`thetaOmega`; B's `rr12Vec`. New: the declarations above.

Caveats: `wMumford` is normalized by `Δ` (unique up to one global sign, MT4); `ω` is identified
with `L_1` through `Θ`; MG4's `wRes_eq_theta` shows this is the invariant differential's frame.
### Worker C MT6d: base change of the pairing lines; reduction of `canonBiadd` (2026-10-30)

Module `Deligne/PairBaseChange.lean`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT6d_pairing_basechange.txt`; audit
`Verification/DeligneMT6dAudit.lean` (3 reports, standard axioms). **General.**

- `BC.pairBC`, `pairBC_tmul`: `S ⊗ Hom(A ⊗ B, C ⊗ D) ≃ Hom_S(A' ⊗ B', C' ⊗ D')`.
- `P1Cover.prBC C S a t : S ⊗ ⟨L_a, L_t⟩ ≃ pairDet (L 1⊗1) (L 1⊗a) (L 1⊗t) (L 1⊗at)` on `C_S`.

**`canonBiadd` and base change: status (not done, no failing piece found).** The claim is
`prBC ∘ (S ⊗ canonBiadd_R) = (prBC ⊗ prBC) ∘ canonBiadd_S`. Reduction, with what exists:
1. `canonBiadd = presBiadd P` for every presentation (`canonBiadd_eq`), and `presBiadd` is
   `biaddOf` of the elements `presElt P x` (line algebra; base change of `biaddOf`/`pairOf` is
   formal). So it suffices that `prBC (1 ⊗ presElt_R P x) = presElt_S P_S x_S` for the base
   changed presentation `P_S`.
2. `P_S`: `MovSec` base changes by `s₀ ↦ 1 ⊗ s₀`, `c ↦ 1 ⊗ c` (the equation `hs` is preserved);
   `hd` needs `S ⊗ A₀/s₀ ≃ S ⊗ A₀ / (1 ⊗ s₀)` (right exactness, Mathlib
   `Algebra.TensorProduct.quotIdealMapEquivTensorQuot`) and `HasRank.baseChange`. **Not built.**
3. `presElt` is built from `fstep = stepN ∘ fframe`. `fframe` is `extE` along
   `V ≃ A₀/s₀`, compatible with `extBCEquiv` (naturality, `extBC_naturality`). **Not built.**
4. `stepN = (−1)^{n v} step`, model-independent (`stepN_eq_stepW`). `step` is `modelIso`
   (B's `modelIso_baseChange`, available), `detSES` of the fibre-product sequence
   (`detSES_baseChange`, available) and `detConc0`. **The first unproven input**: the base change
   of the general divisor step needs a `GDiv` over `S` from one over `R` — exactness of
   `0 → B' → B → K → 0` after `S ⊗` (true because `K = A₀/s₀ × A₁/s₁` is flat, MovingLemma's
   flatness) — and that the fibre-product model `fpP0` commutes with base change (`fpP0` is a
   kernel; flatness of the Čech terms makes it commute). Neither is built yet; no step is known
   to fail.

### Worker C MT6c: `λ(L_u)` commutes with base change on a `P1Cover` (2026-10-30)

Module `Deligne/LamBaseChange.lean`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT6c_lambda_basechange.txt`; audit
`Verification/DeligneMT6cAudit.lean` (8 reports, standard axioms). **General** (every `P1Cover`,
connected nontrivial `R` and `S`).

- `P1Cover.lamBCEquiv C S u : S ⊗ λ(L_u) ≃ λ(L_{1⊗u})` on `C_S`: B's `bcDet` (`BC.bcDetEquiv`)
  followed by `modelIso` (`lamBCModel`) from the base-changed window model, a model by flat Čech
  base change (`L_model_baseChange`, `cech_L_baseChange`, `flat_A01`). `lamBCEquiv_tmul`.
- Note on conventions: base change of a line is an `S`-equivalence `S ⊗[R] L ≃ L'` (`L'` has no
  `R`-module instance in general); MT5's `IsBaseChange` maps are used with `L' = S ⊗ L`.

### Worker D MG1: monogenic covers, Euler's dual basis, `OmegaData` with `Θ = Tr(·/∂F₀)` (2026-10-30)

Modules `Deligne/MonogenicAlg`, `Deligne/MonogenicCover`, `Deligne/MonogenicOmega` (namespace
`ArithCoh.Deligne.Mgc`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MG1_monogenic_omega.txt`; audit
`Verification/DeligneMG1Audit.lean` (14 reports, `[propext, Classical.choice, Quot.sound]`).

| Declaration | Statement | Status |
|---|---|---|
| `Mgc.pb hf hd`, `pb_repr_mk` | power basis `1, r, …, rⁿ` of `B[X]/(f)`, `f` monic of degree `n+1`; coordinates of `p` with `deg p ≤ n` are its coefficients | **general** (any comm. ring `B`), proved |
| `Mgc.ell`, `Mgc.eps j`, `ell_pow_mul_eps` | **Euler's lemma**: `ℓ = coeff_{rⁿ}`, `εⱼ = (divX^[j+1] f)(r)` (Horner), `ℓ(rⁱ εⱼ) = δᵢⱼ` | **general**, proved by coefficients |
| `Mgc.delta`, `delta_eps`, `delta_bijective`, `deltaE` | `δ(z) = (ℓ(z rⁱ))ᵢ` is bijective (perfectness of the trace form; Orzech) | **general**, proved |
| `Mgc.pb_repr_map` | a ring map that is `φ` on the base and sends `r ↦ s r'` multiplies coordinate `i` by `sⁱ` | **general**, proved |
| `Mgc.MonoData R` | `F₀ ∈ R[x][r₀]`, `F₁ ∈ R[y][r₁]` monic of degree `n+1`, gluing `r₁ = x^{-m} r₀` (`hrel : F₀(x, xᵐ r₁) = 0` in `R[y^±][r₁]/(F₁)`) | definition |
| `MonoData.cover D : P1Cover R` | charts `R[x][r₀]/(F₀)`, `R[y][r₁]/(F₁)`, overlap `R[y^±][r₁]/(F₁)`; power-basis coordinates; **transition matrix `gM = diag(x^{-mi})`** derived from `r₁ = x^{-m} r₀` (`hr1`), not supplied | **general** (any comm. ring `R`), proved |
| `MonoData.theta` | `Θ(z) = x^{-mn} ℓ(z)` on the overlap, `= Tr(·/∂F₀)` by Euler (`∂F₁ = x^{-mn} ∂F₀`; trace identity in MG3) | definition |
| `MonoData.theta_frame`, `theta_chart0`, `theta_chart1` | dual coordinates of `Θ` are `tw(mn−mi) ∘ δ` (perfect); chart 0: `Θ(ρ₀(a) bᵢ) = δ₀(a)ᵢ`; chart 1: `Θ(x^{mn−2} ρ₁(c) bᵢ) = (rB (dualM g′) δ₁(c))ᵢ` | **general**, proved |
| `MonoData.omega w hw` | `RR.P1C.OmegaData D.cover` with `Θ = theta`, `c₀ = δ₀⁻¹`, `c₁ = δ₁⁻¹` and `ω = L_w`, **`w = x^{mn−2}`** (forced by the chart-1 lattice) | **general**, proved |
| `MonoData.rr12Mono w hw t r μ`, `thetaMono w hw hs μ` | Theorem 9.9(iii) and the theta form on every monogenic cover; only Mumford `μ` remains | **general** (connected nontrivial base) |

Degree bookkeeping (chart 1). `g′ = diag(x^{mi})`, so `rB (dualM g′) n` has entries
`x^{-2} x^{mi} nᵢ(x⁻¹)`. With `bᵢ = x^{mi} ρ₁(r₁ⁱ)` and `ℓ(ρ₁ c) = ℓ₁(c)`, the left side is
`x^{-mn} · x^{k+mi} · δ₁(c)ᵢ(x⁻¹)` for `w = xᵏ`. Hence `k = mn − 2`. Checks: `n = 0` (`ℙ¹`) gives
`w = x^{-2}` (`selfOmega`); `n = 2, m = 1` (Weierstrass) gives `w = 1`.

Reused: Mathlib `AdjoinRoot.powerBasis'`, `powerBasisAux'_repr_apply_to_fun`, `divX`,
`OrzechProperty`; A's `OmegaData`, `rr12Omega`, `thetaOmega`; `P1Cover`, `iA`, `rB`, `dualM`.
D4c-3's `cubPhiE`/`cubPhi_eps` (`d = 3`) is the template; MG1 is the all-degree version and
does not import it. Codex's `ofFieldWithBases` is mirrored (explicit power bases over any `R`),
not reused. The FRR trace-dual files were surveyed; they are field-level and were not ported.

Euler's trace formula `Tr_{A/B}(z) = ℓ(f′(r) z)` is proved in MG3 (`trace_eq_ell`,
`MonoData.theta_trace`).
### Worker C MT6b: base change of a `P1Cover` (2026-10-30)

Module `Deligne/P1CoverBaseChange.lean`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT6b_p1cover_basechange.txt`; audit
`Verification/DeligneMT6bAudit.lean` (11 reports, standard axioms). **General** (any `R → S`).

- `P1Cover.baseChange C S : P1Cover S`: charts `S ⊗ Aᵢ`, restrictions `id ⊗ ρᵢ`, `x₀ = 1 ⊗ x₀`,
  `y₁ = 1 ⊗ y₁`, coordinates `eBC0/eBC1/eBC01` (`BC.eP`, `BC.eL`: Mathlib's `polyEquivTensor'`,
  `AddMonoidAlgebra.scalarTensorEquiv`), `g ↦ g.map lmap`. The axioms `heBC0`, `heBC1`, `heBC01`,
  `hrBC0`, `hrBC1` are proved (via `BC.iA_map`, `BC.rB_map`, `lmap_toLaurent`, `lmap_invert`).
- `P1Cover.unitBC`: `u ↦ 1 ⊗ u` on transition units.

### Worker C MT6a: `Hom` base change for projective sources; `bcDet` is a base change (2026-10-30)

Module `Deligne/BaseChangeHom.lean`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT6a_hom_bcdet.txt`; audit
`Verification/DeligneMT6aAudit.lean` (6 reports, standard axioms).

| Declaration | Statement | Status |
|---|---|---|
| `BC.isBaseChange_of_retract` | a compatible retract of a base change is a base change | **general**, proved |
| `BC.homMap_isBaseChange` | `M` finite projective: `S ⊗ Hom(M,N) ≃ Hom_S(M_S, N_S)` via `homMap` (Mathlib has only free `M`) | **general**, proved |
| `BC.extBCR_isBaseChange` | `⋀ⁿ M → ⋀ⁿ_S(S ⊗ M)` is a base change | **general**, proved |
| `BC.bcDetL`, `bcDetL_apply`, `bcDetL_isBaseChange` | B's `bcDet` as a linear map; it is a base change `S ⊗ det Cx ≃ det Cx_S` | **general**, proved |

Consequence: every line built from `λ`'s by `⊗`, `⨂ⁿ`, `Hom` has a base change in the
`IsBaseChange` sense (`tensorMap`, `powMap`, `homMap`), in particular `pairDet` lines.

### Worker C MT5: base change of lines and of Mumford's isomorphism (2026-10-30)

Worker C owns all base change (coordinator, 2026-10-30). Modules `Deligne/BaseChangeLines.lean`,
`Deligne/BaseChangeMumford.lean` (namespace `ArithCoh.Deligne.BC`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT5_basechange_lines.txt`; audit
`Verification/DeligneMT5Audit.lean` (18 reports, standard axioms or fewer). Convention: a base
change along `R → S` is a map `α : A →ₗ[R] A'` with Mathlib's `IsBaseChange S α`; B's `bcDet`
(`TwoTermBaseChange`) is the standard for determinant lines.

| Declaration | Statement | Status |
|---|---|---|
| `tensorMap α β`, `tensorMap_isBaseChange` | `a ⊗ b ↦ α a ⊗ β b`; `S ⊗ (A ⊗ B) ≃ A' ⊗_S B'` | **general**, proved |
| `powMap α n`, `powMap_tprod`, `powMap_isBaseChange` | `⊗ aᵢ ↦ ⊗ α aᵢ`; `S ⊗ A^{⊗n} ≃ A'^{⊗n}` | **general**, proved |
| `homMap hα β`, `homMap_apply` | `f ↦ f_S`, `f_S (α a) = β (f a)` | **general**; a base change for every finite projective `A` (`homMap_isBaseChange`, MT6a) |
| `Compat α β μ μ'`, `isoBC`, `isoBC_compat`, `compat_unique` | base change of an isomorphism exists and is the unique compatible one | **general**, proved |
| `compat_smul`, `rigid_bc` | `μ' = c·μ ⇒ μ'_S = c·μ_S`; over `R` with units `±1`, compatible base changes agree up to the same sign | **general**, proved |
| `mumfordBC hα hγ μ` (`MumfordIso.baseChange`), `MumfordCompat`, `mumfordBC_compat`, `mumfordBC_unique` | base change of `μ : λ(𝒪)^{⊗12} ≃ W` along base changes of `λ(𝒪)` and `W` | **general**, proved |

Next (MT6): base change of the `P1Cover.self` lines along `R → S` through `bcDet`/`modelIso`,
compatibility of the standard trivializations, and hence `p1Mumford`-type uniqueness up to sign
for every `R`. Then (MT7) base change of the 9.9 assembly.

### Worker C MT4: rigidity, Mumford's isomorphism unique up to sign on the instances (2026-10-30)

Module `Deligne/MumfordRigidity.lean`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT4_mumford_rigidity.txt`; audit
`Verification/DeligneMT4Audit.lean` (13 reports, `[propext, Classical.choice, Quot.sound]`).

| Declaration | Statement | Status |
|---|---|---|
| `RR.iso_eq_unit_smul e e'` | `e, e' : L ≃ M`, `L` invertible: `∃ c : Rˣ, ∀ x, e' x = c • e x` | **general**, proved |
| `RR.iso_eq_or_neg hR e e'` | if `Rˣ = {±1}`: `e' = e` or `e' = −e` (pointwise) | **general**, proved |
| `RR.univ_wMumford_unique μ` | over `RUniv = ℤ[a₁,a₂,a₃,a₄,a₆]`: every `MumfordIso RUniv λ(𝒪) RUniv` of `Wuniv` is `± wMumford Wuniv` | **instance** (universal Weierstrass), proved |
| `RR.wMumC2_unique_of_units hk hΔ μ` | over any `k` with `kˣ = ±1` (e.g. `RUniv`, `Wuniv_Δ_nzd`): every `λ(𝒪)^{⊗12} ≃ 𝒪(Δ)` is `± wMumC2` | **instance**, proved |
| `RR.mumford_family_rigid μ hμ` | a family `μ_W : lambdaPow12 W ≃ k` over all Weierstrass curves over all nontrivial `k : Type`, with `μ_{W_{k'}}(lambdaPow12BCIso (1 ⊗ x)) = algebraMap (μ_W x)` for all `k → k'`, is `ε · lambdaPow12Equiv` with one `ε = ±1` | **instance** (Weierstrass family), proved |
| `RR.wMumford_family_rigid μ hμ` | the same on Deligne's lines (base change transported by `wLamEquiv`): `μ = ± wMumford` | **instance**, proved |
| `RR.lambdaPow12Equiv_baseChange`, `RR.wMumford_baseChange` | `wMumford` satisfies `hμ` (so the hypothesis is not vacuous) | proved |
| `RR.p1Mumford_unique hR μ`, `RR.p1Mumford_unique_int μ` | on `ℙ¹_R`, `R` connected with `Rˣ = ±1` (e.g. `ℤ`): every `λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩` is `± p1Mumford` | **instance**, proved |

What this gives. For the Weierstrass family: **`wMumford` is canonical up to sign**, in the sense
that it is (up to one global sign) the only base-change-compatible family of trivializations of
`λ(𝒪)^{⊗12}`; the base change is the old-line `lambdaPow12BCIso` along arbitrary ring maps
`k → k'` between nontrivial rings, and every curve is a pullback of `Wuniv`
(`Wuniv_map_classify`). For `ℙ¹`: uniqueness up to sign over `ℤ` (and any connected base with
units `±1`) only. **Not proved:** base change of the `P1Cover` lines along `ℤ → R`, hence
canonicity of `p1Mumford` over a general `R` (only "up to a unit of `R`", by `iso_eq_unit_smul`);
base change of `MumfordIso` in the Deligne framework in general (item (3), coordinate with A).

### Worker C MT2: genus 0, `λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩` on `ℙ¹_R` (2026-10-30)

Module `Deligne/MumfordP1.lean`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT2_p1_mumford.txt`; audit
`Verification/DeligneMT2Audit.lean` (11 reports, `[propext, Classical.choice, Quot.sound]`).
Setting: `P1Cover.self` over a connected nontrivial `R`.

| Declaration | Statement | Status |
|---|---|---|
| `P1Cover.selfL_cech u n hu` | for `uL u = T n`, the Čech map of `L_u` is main's `cechP n` in coordinates `selfE0`, `selfE1` | **instance only** (`ℙ¹_R`), proved |
| `P1Cover.selfLam u n hu` | `λ(L_u) ≃ p1Det R n` (`modelIso` of the window model with `laurentP n`) | **instance only**, proved |
| `P1Cover.detCxStd`, `p1DetStd n hn` | `p1Det R n ≃ R` for `n ∈ {0,−1,−2}` (standard bases; `H⁰(𝒪) = R·1`, `H¹(𝒪(−2)) = R·[x⁻¹]`) | proved |
| `P1Cover.selfPrθ` | `⟨θ, θ⟩ ≃ R`, `θ = L_{x⁻¹} = 𝒪(−1)` (`sθ`) | **instance only**, proved |
| `P1Cover.p1Mumford` | `RR.MumfordIso R λ(𝒪) (pr (sθ·sθ) (sθ·sθ))`, i.e. `λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩`, `ω = L_{x⁻²}` | **instance only**, proved; built from the coordinate-dependent standard trivializations and `thetaGamma` |
| `P1Cover.p1ThetaMumford νS` | `thetaMumfordP1` on `ℙ¹_R` with `μ = p1Mumford` | **instance only**; hypothesis `νS` ((7.5.1) for `θ`) |

Not proved: that `p1Mumford` is Mumford's canonical isomorphism (up to sign). That needs
compatibility with base change and with `PGL₂`.
### §9 inputs (worker B): vector bundles of any rank, `λ`, additivity (2026-10-30)

Owner: Claude worker B. Consumer: the 9.9 assembly (`RRChart`, worker A). Namespace
`ArithCoh.Deligne` (bundle API under `ArithCoh.Deligne.RR.RRBunModel`).

**Reuse survey.** D1/D1c/D1d/D4b-1 (`cech2`, `IsQIso`, `modelIso`, `fpP0`, `fp_isQIso`,
`exists_universal_model`, `cech2_baseChange`, `modelIso_baseChange`) are stated for arbitrary
`R`-modules, so they apply to any rank unchanged. `DRR/InsertionMaps/ExtensionKernelDeterminant` and
`SerreLambda/CommonCechFiniteModel` work in the integral-lattice framework over a fraction field
(`IntegralDeterminantData`), not with `detCx`/`detQ`; not reused. The Codex `Arithmetic*` files are
line-bundle only. The rank-`r` bundle is A's `RR.RRBunModel` (no new bundle type for `λ`).

VB1 (receipt `RECEIPT_2026-10-30_VB1_vecbundle_detSES_naturality.txt`, audit
`Verification/DeligneVB1Audit.lean`). All **general**.

- `VecBundle`:
  - `RRBunModel.Model E` (another perfect model of `C(E)`), `withModel`, `Model.lam`.
  - `RRBunModel.cmp E m m' : m.lam ≃ₗ[R] m'.lam` (D1c `modelIso`);
    `remodel E m : E.lam ≃ₗ[R] (E.withModel m).lam`.
  - `cmp_self : E.cmp m m φ = φ`; `cmp_trans : E.cmp m' m'' (E.cmp m m' φ) = E.cmp m m'' φ`.
  - `RRBunModel.baseChange S E hS : RRBunModel S` (Čech data `S ⊗ E(Uᵢ)`, base-changed model;
    `hS` = the model stays a quasi-isomorphism), `baseChangeFlat` (flat `E(U₀₁)`),
    `lamBC S E hS : E.lam → (E.baseChange S hS).lam` (`bcDet`), `Model.bc`.
  - `cmp_baseChange : bcDet S (E.cmp m m' φ) = (E.baseChange S hS).cmp (m.bc hm) (m'.bc hm') (bcDet S φ)`;
    `cmp_baseChange_flat` (no hypotheses beyond flatness).
- `VecBundleChart`:
  - `VBun R A₀ A₁ extends RRBunModel R` with `fr0 : (Fin rk → A₀) ≃ₗ[A₀] E0`,
    `fr1 : (Fin rk → A₁) ≃ₗ[A₁] E1`.
  - `CBun.toVBun : VBun R A₀ A₁`; `CBun.lam_toVBun : B.toVBun.lam = B.lam` (`rfl`);
    `CBun.rk_toVBun : B.toVBun.rk = 1`.
  - `RRBunModel.ofCech rk r0 r1` (noetherian, connected spectrum, flat Čech data, finite `H⁰`,
    `H¹`); `ofCech_universal : ∀ S, IsQIso (… .baseChange S)`; `VBun.ofCech`.
- `VecBundleHorseshoe`: `exists_horseshoe (hI0 hI1 cI cK hu' hu'') : ∃ dH uH0 uH1,
  IsQIso dH dC uH0 uH1 ∧ dH ∘ inl = inl ∘ d' ∧ snd ∘ dH = d'' ∘ snd ∧ uH0 ∘ inl = I0 ∘ u'0 ∧
  K0 ∘ uH0 = u''0 ∘ snd ∧ uH1 ∘ inl = I1 ∘ u'1 ∧ K1 ∘ uH1 = u''1 ∘ snd`, on `P' ⊕ P''`, for any
  termwise short exact `0 → C' → C → C'' → 0` (only `P''` projective).
- `VecBundleSESAux`: `CxSES dA dB dC` (termwise short exact sequence of two-term complexes),
  `ShortExact.prodMap`, `eaMap_absorb`, `detMulEquiv_ea`, `pushQ_ea`, `exists_adapted_section`.
- `VecBundleSESNat`: `detSES_nat_key` (exterior-algebra core).
- `VecBundleSESPush`: **`pushQ_detSES`** :
  `pushQ hf hP0 hP1 hQ0 hQ1 (detSES SP.h0 SP.h1 … (φ' ⊗ₜ φ'')) =
   (-1)^(q''1 * p'0 + q'0 * p''1) • detSES SQ.h0 SQ.h1 … (pushQ hf' … φ' ⊗ₜ pushQ hf'' … φ'')`
  for `SP : CxSES dP' dP dP''`, `SQ : CxSES dQ' dQ dQ''`, quasi-isomorphisms `f', f, f''`
  commuting with the sequences.
- `VecBundleSESSign`: **Koszul convention made explicit.**
  `detSESK S … := detSES S.h0 S.h1 … ≪≫ₗ smulOfUnit ((-1)^(p'0 * (p''0 + p''1)))`
  (`detSESK_apply`). **`detQ_detSESK`** :
  `detQ hf hP0 hP1 hQ0 hQ1 (detSESK SP … x) = detSESK SQ … (TensorProduct.map (detQ hf' …) (detQ hf'' …) x)`.
  D4a's uncorrected `detSES` is not natural for `detQ` (counterexample `P' = (R → R)`, `Q' = 0`,
  `P'' = Q'' = (R → R)`). `detQ_sign_parity` is the parity identity (uses only `χ(f'')`).

VB2 (receipt `RECEIPT_2026-10-30_VB2_lambda_additivity.txt`, audit
`Verification/DeligneVB2Audit.lean`). All **general**. Namespace `ArithCoh.Deligne.RR.RRBunModel`.

- `VecBundleAdd`:
  - `SES E' E E''` (fields `i0 p0 i1 p1 i01 p01`, `ShortExact` on each chart and the overlap,
    compatibility with `r0`, `r1`); `SES.cech : CxSES (cech2 E'.r0 E'.r1) (cech2 E.r0 E.r1) (cech2 E''.r0 E''.r1)`.
  - `SES.Model SE m' m''`: model `P` of `C(E)` with `hP0 : HasRank P0 (m'.p0 + m''.p0)`,
    `hP1`, `S : CxSES m'.dP dP m''.dP`, compatibilities `cu0 cu0' cu1 cu1'`; `toModel : E.Model`.
  - `SES.Model.add σ : σ.toModel.lam ≃ₗ[R] m'.lam ⊗[R] m''.lam := (detSESK σ.S …).symm`.
  - `SES.exists_model SE m' m'' : Nonempty (SE.Model m' m'')`.
  - **`SES.lamAdd SE : E.lam ≃ₗ[R] E'.lam ⊗[R] E''.lam`** (Deligne (11.1.3); Koszul sign
    `(-1)^{p'₀ (p''₀ + p''₁)}` built in through `detSESK`).
  - `Model.Hom m n` (strict map: chain map with `u_n ∘ g = u_m`), `Model.Hom.cmp_eq`
    (`cmp = detQ g`), `SES.Model.Hom σ τ`, `SES.Model.add_natural (G : σ.Hom τ) φ :
    TensorProduct.map (E'.cmp m' n') (E''.cmp m'' n'') (σ.add φ) = τ.add (E.cmp σ.toModel τ.toModel φ)`.
- `VecBundleSum`: `kerM`, `ker_isQIso`; `Model.sum m n`, `Model.sumSES`, `Model.inlHom`,
  `Model.inrHom`.
- `VecBundleAddIndep`: `SES.Model.sum σ τ : SE.Model (m'.sum n') (m''.sum n'')`,
  `SES.Model.sum_ses`, `inlHom`, `inrHom`;
  **`SES.Model.add_indep σ τ φ : TensorProduct.map (E'.cmp m' n') (E''.cmp m'' n'') (σ.add φ) =
  τ.add (E.cmp σ.toModel τ.toModel φ)`** for arbitrary models;
  `SES.lamAdd_eq SE σ φ : SE.lamAdd φ = σ.add (E.cmp E.self σ.toModel φ)`.

VB3 (receipt `RECEIPT_2026-10-30_VB3_ic2_additivity.txt`, audit `Verification/DeligneVB3Audit.lean`).
All **general**. Namespace `ArithCoh.Deligne.RR`.

- `VecBundleIc2Lines`: `tH` (`= homTensorInv`) with `tH_tmul`, `tH_nat`; `cancO` (`f ↦ f ⊗ Λ`),
  `cancO_nat`; `compL : Hom(A,B) ⊗ Hom(B,C) ≃ Hom(A,C)`, `compL_tmul : compL (φ ⊗ₜ ψ) = ψ ∘ₗ φ`,
  `compL_nat`; `tP : Hom(A,B) ⊗ P ≃ Hom(A, B ⊗ P)`, `tP_tmul`, `tP_nat`.
- `VecBundleIc2`: `pairLine R LO LD LD' LD'' := LD' ⊗[R] LD'' →ₗ[R] LD ⊗[R] LO`, `pairMap`;
  `redAdd a : redLine R LE LO (r'+r'') ≃ redLine R LE' LO r' ⊗ redLine R LE'' LO r''`;
  `detAdd : detLine R LO LD ≃ (detLine R LO LD' ⊗ detLine R LO LD'') ⊗ pairLine R LO LD LD' LD''`;
  `homSplitP`; **`ic2Add (a : LE ≃ₗ[R] LE' ⊗[R] LE'') : ic2 R LE LO LD (r'+r'') ≃ₗ[R]
  (ic2 R LE' LO LD' r' ⊗[R] ic2 R LE'' LO LD'' r'') ⊗[R] pairLine R LO LD LD' LD''`**;
  **`ic2Add_nat a a2 fE fE' fE'' (ha : fE.trans a2 = a.trans (congr fE' fE'')) fD fD' fD'' :
  (ic2Map (r'+r'') fE fD).trans (ic2Add a2) = (ic2Add a).trans (congr (congr (ic2Map r' fE' fD')
  (ic2Map r'' fE'' fD'')) (pairMap fD fD' fD''))`**. Exponent of `⟨det E', det E''⟩`: `+1`
  (`Ic²(E) − Ic²(E') − Ic²(E'') = λ(det E) − λ(det E') − λ(det E'') + λO = ⟨det E', det E''⟩`,
  matching `c₂ = c₂' + c₂'' + c₁'c₁''` in 9.7); no sign beyond `detSESK`'s.
- `VecBundleIc2Bun` (`ArithCoh.Deligne.RR.RRBunModel`): `SES.Model.addW`, `SES.lamAdd_remodel`;
  **`SES.ic2Add SE O D D' D'' : ic2 R E.lam O.lam D.lam (E'.rk + E''.rk) ≃ₗ[R]
  (ic2 R E'.lam O.lam D'.lam E'.rk ⊗ ic2 R E''.lam O.lam D''.lam E''.rk) ⊗ pairLine R O.lam D.lam D'.lam D''.lam`**;
  **`SES.ic2Add_indep`** (any model `σ` of the sequence and any models of `D, D', D''`).
  For `CBun`s use `B.toVBun.toRRBunModel` (`lam` unchanged, `rfl`); `pairLine` is then `pairDet O D' D'' D`.

VB4 (receipt `RECEIPT_2026-10-30_VB4_vector_bundle_rr12.txt`, audit `Verification/DeligneVB4Audit.lean`).

- `VecBundleP1Mat` (namespace `ArithCoh.Deligne.P1Cover`, **general**, any ring, any `P1Cover`):
  `mulMat_add`, `mulMat_zero`, `mulMatHom`, `e01_mul_ρ1 : C.e01 (u * C.ρ1 c) = rB (C.mulMat u * C.g) (C.e1 c)`;
  `vbm G : Matrix (Fin (n * C.d)) (Fin (n * C.d)) R[T;T⁻¹]` (block matrix `(mulMat (G i j) * g)`, via
  `Matrix.comp` and `finProdFinEquiv`), `vbm'`; `vbm_mul (h : G * G' = 1) : C.vbm G * C.vbm' G' = 1`,
  `vbm'_mul`; `blockEquiv`; `vr0`, `vr1 G` (`c ↦ G · ρ₁ c`);
  `vco_r0 : C.blockEquiv n C.e01 (C.vr0 a) = iA R (n * C.d) (C.blockEquiv n C.e0 a)`,
  **`vco_r1 : C.blockEquiv n C.e01 (C.vr1 G c) = rB (C.vbm G) (C.blockEquiv n C.e1 c)`**
  (`π_* E_G` is the `ℙ¹_R`-bundle of transition `vbm G`; item 2 of the §9 inputs).
- `VecBundleP1`: `topWedge_transition (G : Matrix (Fin n) (Fin n) A) : ιMulti A n (fun i => G *ᵥ Pi.single i 1) =
  G.det • ιMulti A n (fun i => Pi.single i 1)` (**general**); `vbun G G' hGG hG'G : VBun R C.A0 C.A1`
  (connected base; `rk = n`, `vbun_rk`), `detUnit G G' hGG hG'G : C.A01ˣ` (`det G`),
  `detBun … := C.L (C.detUnit …)`.
- `VecBundleRR` (namespace `ArithCoh.Deligne.RR.P1C`): **`rr12Vec Ω G G' hGG hG'G μ`**:
  `⨂^12 (C.vbun …).lam ⊗ ⨂^12 (ic2 R (C.vbun …).lam (C.L 1).lam (C.detBun …).lam (C.vbun …).rk) ≃
  ⨂^n (C.pr Ω.w Ω.w) ⊗ ⨂^6 (C.pr (C.detUnit …) (C.detUnit … * Ω.w⁻¹))` (A's `rr12Omega`; **general** given
  `OmegaData` and Mumford); **`rr12VecP1 G G' hGG hG'G`** (`P1Cover.self`, `selfOmega`,
  `p1Mumford`): hypothesis-free (**instance**, `ℙ¹_R`).
- `VecBundleAddBC` (**general**): `CxSES.baseChange`; `detSESK_baseChange : bcDet S (detSESK P … (φ' ⊗ₜ φ'')) =
  detSESK (P.baseChange S) … (bcDet S φ' ⊗ₜ bcDet S φ'')`; `SES.Model.add_baseChange`.
  Packaging this as `SES.baseChange` of bundles (flat `E''`) is not done.

VB5 (receipt `RECEIPT_2026-10-30_VB5_assoc_filtrations.txt`, audit `Verification/DeligneVB5Audit.lean`).
All **general**.

- `VecBundleAssoc`: `detMul_assoc_ea` (one degree, adapted sections);
  `CxFilt3 dA dB dC dD dE dF` (fields `AB BD AD CF : CxSES …`, `i0 i1 p0 p1 c0 c1`);
  `castCx a0 a1 c0 c1 e0 e1 : detCx D0 D1 (a0 + (c0 + e0)) (a1 + (c1 + e1)) ≃ₗ[R] detCx D0 D1 (a0 + c0 + e0) (a1 + c1 + e1)`;
  **`detSES_assocFilt3 X … φa φc φe` (named `detSES_assoc` until F3) `: detSES X.BD.h0 X.BD.h1 … (detSES X.AB.h0 X.AB.h1 … (φa ⊗ₜ φc) ⊗ₜ φe) =
  castCx … (detSES X.AD.h0 X.AD.h1 … (φa ⊗ₜ detSES X.CF.h0 X.CF.h1 … (φc ⊗ₜ φe)))`**;
  **`detSESK_assoc`** (same shape for `detSESK`; signs agree exactly).
- `VecBundleFilt` (`ArithCoh.Deligne.RR.RRBunModel`): `lamList : List (RRBunModel R) → ModuleCat R`
  (`[] ↦ R`, `L :: Ls ↦ lamList Ls ⊗ L.lam`); `Filt E Ls` (`base L : Filt L [L]`,
  `step (SE : SES E' E L) (F : Filt E' Ls) : Filt E (L :: Ls)`); **`Filt.lam : Filt E Ls → (E.lam ≃ₗ[R] lamList Ls)`**,
  `Filt.lam_step` (`rfl`: each step is `SES.lamAdd`); `ModelFilt3 S12 S23 S13 SF m1 n2 n3`,
  `ModelFilt3.σ23`, `σ13`, `cx`; **`ModelFilt3.assoc_tmul : X.σ13.add (castCx….symm (X.σ23.add.symm
  (X.σ12.add.symm (φa ⊗ₜ φc) ⊗ₜ φe))) = φa ⊗ₜ X.σF.add.symm (φc ⊗ₜ φe)`**.

Open in §9 inputs: existence of `ModelFilt3` for every three-step filtration of bundles (a
`3 × 3` horseshoe; needs the five lemma for sub-models), hence associativity of `lamAdd` on the
given models and regrouping-independence of `Filt.lam`; `SES.baseChange` of bundles; iterated filtrations with associativity;
`π_*` of a rank-`r` bundle on `P1Cover`. (Superseded line below kept for VB1 history.)

Open after VB1: the bundle-level additivity `λ(E) ≅ λ(E') ⊗ λ(E'')` (packaging
`exists_horseshoe` + `detSESK`), its model independence along arbitrary pairs of models
(zigzag through sum models), its base change, iterated filtrations with associativity, and
`π_*` of a rank-`r` bundle on `P1Cover`.

#### §9 inputs: handoff after VB5 (worker B, 2026-10-30)

Stopped at the last receipted milestone (VB5, 91bf01d1b) because of context size. The two
open items and the planned proofs:

**1. `ModelFilt3` existence** (`VecBundleFilt.lean`). Target:
`theorem ModelFilt3.exists (S12 S23 S13 SF) (compat) (m1 n2 n3) : Nonempty (ModelFilt3 S12 S23 S13 SF m1 n2 n3)`.
The compatibility hypotheses between the four bundle sequences, chartwise, mirror `CxFilt3`'s
`i0 … c1` on `SES.cech`.
- Step a: `σF := (SF.exists_model n2 n3).some`, whose model is `n2 ⊕ n3` termwise
  (`exists_horseshoe`).
- Step b: a **relative horseshoe**, a variant of `exists_horseshoe`. It takes the models
  `P(E₁) = m1` and `P(F) = σF` of the outer terms of `S13`, and also `σ12 : S12.Model m1 n2`.
  It builds `P(E₃) = m1 ⊕ (n2 ⊕ n3)` so that `m1 ⊕ n2 ⊕ 0` is a subcomplex that is a model of
  `E₂` over `S23`.
  - Choose the lifts in `exists_horseshoe` adapted to the filtration. The lift `ℓ` of
    `u_F` on the `n2` summand must factor through `E₂ → E₃`: take `ℓ|_{n2} = I₂₃ ∘ (σ12's lift)`.
  - The defect correction `(h, k)` on `n2` must use `σ12`'s.
  - Concretely: lift `u_{L₃}` along `E₃ → L₃` instead of `F → L₃`, through `S23`.
- Step c: the qiso of `P(E₃)` is `exists_horseshoe`'s proof. The qiso of the sub-model `P(E₂)`
  is `σ12.model`, by choice. So no five lemma is needed if `P(E₃)` is built as the horseshoe of
  `S23` over `(σ12.toModel, n3)`, with the lifts chosen compatibly with `S13`/`SF`. Its
  quotient by `m1` is then `n2 ⊕ n3`, with differential and `u` induced, and must equal
  `σF`. So build `σF` from the same lift data (the `n3` lift and defect of the `S23` horseshoe,
  pushed to `F`) rather than taking `σF` arbitrary.
- Recommended order: prove a variant `exists_horseshoe_data` that returns its lift data
  `(ℓ0, ℓ1, h, k)` explicitly (the current proof's `obtain`s). Then define `σ23`, then `σF`
  as the image of that data under `S13`'s projection. Check `CxFilt3`'s six equations, which
  are all `inl`/`snd` bookkeeping on products.
- Corollary to then prove: `SES.lamAdd` associativity on the given models, from
  `ModelFilt3.assoc_tmul` + `SES.lamAdd_eq` + `SES.Model.add_indep` + `cmp_trans`.

**2. `SES.baseChange` of bundles** (new file, imports `VecBundleAddBC`, `VecBundle`).
- Define `SES.baseChange S SE hS hS' hS''` with `[Module.Flat R E''.E0]`, `[… E''.E1]`,
  `[… E''.E01]`.
- Charts `S ⊗ Eᵢ`; maps `.baseChange S`; `ShortExact.baseChange_of_flat` (UniversalModel).
  Compatibilities: `LinearMap.baseChange_comp`.
- `SES.Model.bc σ : (SE.baseChange …).Model (m'.bc …) (m''.bc …)`:
  - `P := S ⊗ σ.P`, `S := σ.S.baseChange S` (`CxSES.baseChange`);
  - `cu0` through `TensorProduct.prodRight` (the same pattern as `RRBunModel.Model.bc`);
  - the qiso hypothesis `hm` as in `cmp_baseChange`.
- Then `SES.lamAdd_baseChange`: `bcDet` intertwines `SE.lamAdd` with `(SE.baseChange).lamAdd`.
  It follows from `SES.Model.add_baseChange`, `cmp_baseChange`, `SES.lamAdd_eq` and `add_indep`.

**Not needed by A's 9.9 assembly:** VB4's `rr12Vec`/`rr12VecP1` do not use these items.

#### §9 inputs F1 (worker F, 2026-10-30): the `3 × 3` horseshoe and associativity on bundles

Receipt `RECEIPT_2026-10-30_F1_filt3_horseshoe_assoc.txt`, audit `Verification/DeligneF1Audit.lean`.
All **general** (any (nontrivial) commutative ring, any ranks). Closes item 1 of B's handoff.

- `VecBundleHorseshoeData` (`ArithCoh.Deligne`): `hsD d' d'' h`, `hsU0 I0 u'0 k ℓ0`, `hsU1 I1 u'1 ℓ1`
  (the explicit formulas of `exists_horseshoe`), the six structural identities (`hsD_inl`,
  `snd_hsD`, `hsU0_inl`, `K0_hsU0`, `hsU1_inl`, `K1_hsU1`), **`exists_hs_data`** (lift data exist,
  `P''` projective).
- `VecBundleHorseshoeQIso`: **`hs_isQIso`**: for any lift data with `K ∘ ℓ = u''` and
  `I₁(u'¹ h b − d k b) = d_C ℓ₀ b − ℓ₁ d'' b`, the horseshoe is a quasi-isomorphism (B's proof
  with the data as parameters; no projectivity).
- `VecBundleSESData` (`RR.RRBunModel`): `SES.HsData SE m' m''`, `SES.HsData.exists`,
  **`SES.Model.ofData`** (the horseshoe model on given data); `ShortExact.inl_comp_prodMap`.
- `VecBundleFilt3`: **`Filt3Compat S12 S23 S13 SF`** (nine chartwise equations: `E₁ → E₃` through
  `E₂`, `E₃ → L₃` through `F`, `E₂ → E₃ → F = E₂ → L₂ → F`, on `U₀, U₁, U₀₁`), `ci0`, `cp0`, `cc0`;
  `Filt3Compat.dataF` (the data of `S23` over `(σ12, n3)` pushed to `F`:
  `ℓ ↦ π₁₃ ∘ ℓ`, `h ↦ π(σ12) ∘ h`, `k ↦ π₁₂ ∘ k`); **`ModelFilt3.ofData hc σ12 hd`**
  (`P(E₃) = (m1 ⊕ n2) ⊕ n3` = `ofData hd`, `σF = ofData (dataF σ12 hd)`,
  `AD = (inl ∘ i(σ12), π(σ12) × id)`); **`ModelFilt3.exists hc m1 n2 n3`**.
  **Route:** B's plan, verified. No five lemma is needed: both quasi-isomorphisms are
  horseshoes (`hs_isQIso`), because `σF` is built from the pushed data instead of taken
  arbitrary. `σ12` is arbitrary (any `S12.Model m1 n2`).
- `VecBundleFilt3Assoc`: `modelIso_self_castExt`; `ModelFilt3.cmp_σ23_σ13 : E₃.cmp σ23 σ13 = castCx.symm`;
  **`ModelFilt3.assoc_equiv`** (`assoc_tmul` as an equality of equivalences); `toLam`, `ofLam`
  (`cmp` typed into `E.lam`), `cmp_refl`, `toLam_ofLam`;
  **`SES.lamAdd_eq_any SE σ : SE.lamAdd = (ofLam σ ≪≫ σ.add) ≪≫ congr (toLam m') (toLam m'')`**
  for `σ` over any models; `SES.cmp_lamAdd`; `congr_congr_lin`, `congr_assoc_lin`.
- `VecBundleFilt3Regroup`: **`SES.lamAdd_assoc hc : (S23.lamAdd ≪≫ congr S12.lamAdd refl) ≪≫ assoc =
  S13.lamAdd ≪≫ congr refl SF.lamAdd`** (as `E₃.lam ≃ₗ[R] E₁.lam ⊗ (L₂.lam ⊗ L₃.lam)`);
  **`Filt.lam_regroup hc G : (step S23 (step S12 G)).lam = (S13.lamAdd ≪≫ congr G.lam SF.lamAdd) ≪≫ assoc.symm`**.
- Elaboration note: `E.lam` (a `def`) and `E.self.lam` (`detCx`) are defeq but not reducibly
  so; mixing them in one `rw` goal times out in `whnf`. The proofs keep the types consistent
  (`toLam`/`ofLam`) and use explicit term-mode instantiation (`congr_congr_lin`).
- Found in F1, fixed in F3: `RequestProject.Deligne.StepComp` and B's `VecBundleAssoc` both
  declared `ArithCoh.Deligne.detSES_assoc`. B's copy is now `detSES_assocFilt3`.

#### §9 inputs F2 (worker F, 2026-10-30): base change of short exact sequences of bundles

Receipt `RECEIPT_2026-10-30_F2_ses_basechange.txt`, audit `Verification/DeligneF2Audit.lean`.
All **general** (nontrivial `R → S`, any ranks). Closes item 2 of B's handoff.

- `VecBundleSESBC` (`RR.RRBunModel`): `Model.BCQ S m` (the base change of `m` stays a
  quasi-isomorphism: the hypothesis of `baseChange`/`Model.bc`); `prodRight_comp_baseChange_prodMap`;
  **`SES.baseChange S SE hS' hS hS'' : SES (E'.baseChange S hS') (E.baseChange S hS) (E''.baseChange S hS'')`**
  for `[Module.Flat R E''.E0] [… E''.E1] [… E''.E01]` (maps `.baseChange S`,
  `ShortExact.baseChange_of_flat`, compatibilities by `LinearMap.baseChange_comp`);
  **`SES.Model.bc S σ hm' hm'' hσ : (SE.baseChange …).Model (Model.bc S m' hm') (Model.bc S m'' hm'')`**
  (`P := S ⊗ σ.P`, `S := σ.S.baseChange S`, `u` through `prodRight`, the pattern of `Model.bc`).
- `VecBundleSESBCLam`: `cmp_symm`; **`SES.lamAdd_symm_tmul SE σ`** (`lamAdd.symm (φ' ⊗ φ'') =
  cmp σ self (σ.add.symm (φ' ⊗ φ''))` for any `σ` over the given models);
  **`SES.lamAdd_baseChange S SE hS' hS hS'' σ hσ φ' φ'' : E.lamBC S hS (SE.lamAdd.symm (φ' ⊗ₜ φ'')) =
  (SE.baseChange S hS' hS hS'').lamAdd.symm (E'.lamBC S hS' φ' ⊗ₜ E''.lamBC S hS'' φ'')`**
  (from `SES.Model.add_baseChange`, `cmp_baseChange`, `SES.lamAdd_eq_any`);
  **`SES.lamAdd_baseChange_flat`** (`[Module.Flat R E.E01]` supplies `σ`, `hσ`).
  Stated on pure tensors (which span); the two `lamAdd`s live over different rings.
- Not done: `ic2Add` base change. There is no base change of `ic2`/`detLine`/`pairLine` yet;
  it would need base change of `Hom` and duals of invertible lines (C's MT6a covers `Hom` with a
  projective source) plus `redAdd`/`detAdd` naturality under it.

#### F3 (worker F, 2026-10-30): name clash fixed

Receipt `RECEIPT_2026-10-30_F3_detSES_assoc_rename.txt`, audit `Verification/DeligneF3Audit.lean`
(imports `StepComp` and `VecBundleAssoc` together). B's `ArithCoh.Deligne.detSES_assoc`
(`VecBundleAssoc`, `CxFilt3` form) is renamed **`detSES_assocFilt3`**. Its only consumer is
`detSESK_assoc` in the same file, and the VB5 audit is updated. `StepComp`'s `detSES_assoc` is
unchanged. The modules downstream of `VecBundleAssoc` were rebuilt in the receipt.

#### §9 inputs F4 (worker F, 2026-10-30): base change of `I c²` and of `ic2Add`

Receipt `RECEIPT_2026-10-30_F4_ic2Add_basechange.txt`, audit `Verification/DeligneF4Audit.lean`.
All **general** (any `R → S`; invertible lines; bundles over nontrivial rings, flat `E''` charts).
Built on C's `BC.homMap`, `tensorMap`, `powMap`, `Compat`, `isoBC`, `compat_unique`,
`homMap_isBaseChange`, `tensorMap_isBaseChange`, `powMap_isBaseChange`, `bcDetL_isBaseChange`.

- `Ic2BCLines` (`ArithCoh.Deligne.BC`): `compat_refl`, `compat_trans`, `compat_symm`, `compat_comm`,
  `compat_congr`, **`compat_arrowCongr`** (`homMap` on both sides), **`compat_tH`**, **`compat_cancO`**,
  **`compat_compL`**, **`compat_tP`**, **`compat_mulEquiv`** (`TensorPower.mulEquiv` along `powMap`).
- `Ic2BC`: `redBC`, `detBC`, `ic2BC`, `pairLineBC` (the base-change maps of `redLine`, `detLine`,
  `ic2`, `pairLine`; all `IsBaseChange`: `redBC_isBaseChange`, …); `compat_redAdd`,
  `compat_detAdd`, `compat_homSplitP`;
  **`compat_ic2Add hO hE hE' hE'' hD' hD'' (ha : Compat αE (tensorMap αE' αE'') a aS) :
  Compat (ic2BC …) (tensorMap (tensorMap ic2BC' ic2BC'') pairLineBC) (ic2Add a) (ic2Add aS)`**;
  **`ic2Add_isoBC`**: `ic2Add aS = isoBC … (ic2Add a)`, i.e. `ic2Add aS` is *the* base change.
- `VecBundleIc2BC` (`RR.RRBunModel`):
  - `lamBCL E hS : E.lam →ₗ[R] (E.baseChange S hS).lam`, with `λ(E_S)` an `R`-module through
    `R → S` (file-local `Module.compHom` instances); **`lamBCL_isBaseChange`**.
  - **`SES.compat_lamAdd`** (from F2's `SES.lamAdd_baseChange`).
  - **`SES.ic2Add_baseChange`** (one model `σ` with `σ.toModel.BCQ S`), `SES.ic2Add_baseChange_flat`
    (flat `E(U₀₁)`): `RR.ic2Add (SE.baseChange …).lamAdd` is compatible with `RR.ic2Add SE.lamAdd`.
  - These are `SES.ic2Add` of the base-changed and original data by definition. The statement
    uses `RR.ic2Add` because elaborating `SES.ic2Add`'s type against `Compat` times out: its
    `AddCommMonoid` instances on `ic2 ⊗ ic2` differ syntactically from the `AddCommGroup`-derived
    ones.
- Elaboration notes:
  - The triple tensor `(ic2 ⊗ ic2) ⊗ pairLine` exceeds the default instance-synthesis budget;
    file-local instance shortcuts for `ic2 ⊗ ic2` are used, with no heartbeat changes.
  - `compat_trans` across the middle `Hom` type also exceeds that budget, so `compat_ic2Add`
    composes pointwise.
- Name clash avoided: `ArithCoh.Deligne.BC.pairBC` is C's (`PairBaseChange`), so the line map is
  `pairLineBC`.

Open in §9 inputs: iterated filtrations beyond regrouping the top two
steps; `π_*` of a rank-`r` bundle on `P1Cover`.

### Worker C MT1: theta-characteristic inputs and genus-one Mumford on Deligne's lines (2026-10-30)

Modules `Deligne/MumfordTheta.lean`, `Deligne/MumfordWeierstrass.lean`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT1_theta_weierstrass_mumford.txt`;
audit `Verification/DeligneMT1Audit.lean` (21 reports, `[propext, Classical.choice, Quot.sound]`
or fewer).

| Declaration | Statement | Status |
|---|---|---|
| `RR.MumfordIso R λO W` | `⨂^12 λO ≃ W`: the type of A's `μ` (`rr12`, `rr12Chart`, `thetaMumford`) | definition; an inhabitant is a **hypothesis** unless it is an instance below |
| `P1Cover.pr C a t` | `⟨L_a, L_t⟩ := pairDet (L 1) (L a) (L t) (L (a t))` | definition |
| `P1Cover.prComm`, `prOne`, `prInvTriv` | symmetry (`pairDetComm`); `⟨𝒪, L_t⟩ ≃ R` (swap element); `⟨L_a,L_t⟩ ⊗ ⟨L_{a⁻¹},L_t⟩ ≃ R` (`canonBiadd`) | **general**, proved |
| `P1Cover.thetaBeta hw` | `⟨S, S ⊗ ω^{-1}⟩ ≃ ⟨S,S⟩^∨` for `S = L_s`, `ω = L_w`, `hw : s * s = w` | **general**, proved |
| `P1Cover.thetaGamma hw` | `⟨ω, ω⟩ ≃ ⨂^4 ⟨S,S⟩` (`canonBiadd` in both slots) | **general**, proved |
| `P1Cover.thetaVar2P1 hw νS` | `(λS ⊗ λS) ⊗ ⟨S,S⟩ ≃ λO ⊗ λO` | **general**; hypothesis `νS` |
| `P1Cover.thetaMumfordP1 hw νS μ` | `⨂^4 ((λS ⊗ λS) ⊗ λO) ≃ R` | **general**; hypotheses `νS : Hom(λO,λS)^{⊗2} ≃ ⟨S, S⊗ω^{-1}⟩` ((7.5.1) in the `pairDet` line) and `μ : MumfordIso R λO ⟨ω,ω⟩` |
| `RR.wLamEquiv W` | `rrLamO (weierstrassData W) ≃ lambdaO W` (`⋀¹`, `dualTensorHomEquiv`; no choices) | **instance only** (Weierstrass), proved |
| `RR.wMumford W`, `wMumford_section` | `MumfordIso k λO k`; Mumford section `Δ·ell^{⊗12}` (`= Δ·wGen^{⊗12}`, `wMumfordSection_eq`) ↦ `Δ` | **instance only**, proved |
| `RR.wMumC2 hΔ`, `wMumC2_section` | `MumfordIso k λO (c2Line W)`, section ↦ canonical section of `𝒪(Δ)` | **instance only** (`Δ` a non-zero-divisor), proved |
| `RR.wRR12 W m E` | `rr12Chart` with `L = 𝒪(3m·O)`, `μ = wMumford`: 9.9(iii) with no Mumford hypothesis | **instance only** |

Notes.
- D4c-2's `lam0Equiv` (`WeierstrassTwist.lean`) and `LambdaCompare.lean`'s `lam0Equiv` had the
  same full name `ArithCoh.UniversalWeierstrass.lam0Equiv`. **Fixed in MT3 (2026-10-30)**: the
  D4c-2 declaration is now `lam0EquivDeligne` (consumer `Verification/DeligneD4c2Audit.lean`
  updated; no other Lean consumer on this branch, and the name occurs on neither
  `codex/drr-branch` nor `codex/faltings-branch`). The two modules import together
  (`Verification/DeligneMT3Audit.lean`, receipt
  `verification/universal_weierstrass/RECEIPT_2026-10-30_MT3_lam0Equiv_rename.txt`, 19 reports).
  `wLamEquiv` is kept: it is the direct identification on the common model `H⁰ →0 H¹`.
- The `𝔾ₘ`/change-of-variables invariance, base change and the uniqueness up to sign over
  `ℤ[a]` (`universalWeierstrass_mumford_M1`) are stated on the old line; they transport along the
  fixed `wLamEquiv` and are not restated.
- **Exponent of the theta form.** Deligne §9.8 says only that `det Rf_*𝒪` is a twelfth root of
  `⟨ω,ω⟩` (Mumford) and that `det Rf_*(L − 𝒪)` is a square root of `⟨L, L⊗ω^{-1}⟩` (7.5).
  These give `λ(S)^{⊗2} ⊗ λ(𝒪)^{⊗-2} ≅ ⟨S,S⟩^{-1}` and `⟨S,S⟩^{⊗4} ≅ λ(𝒪)^{⊗12}`, so
  `(λ(S)^{⊗2} ⊗ λ(𝒪))^{⊗4} ≅ 𝒪`. 9.9(iii) for `L = S` gives nothing more: it is built from the
  same two inputs. A square root `λ(S)^{⊗2} ⊗ λ(𝒪) ≅ 𝒪` would need `⟨S,S⟩ ≅ λ(𝒪)^{⊗3}`, a
  cube root of Mumford, which the paper does not supply. It is not formalized.
- Open: `νS` in `pairDet` form (comparison of `var2OfSerreData`'s norm line
  with `pairDet` through `pairDetDivisor`).

### Chart track RR7: `OmegaData` for `ℙ¹_R`; hypothesis-free 9.9 on `ℙ¹_R` (2026-10-30)

New module `Deligne/RRSelf`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_RR7_p1_omega.txt` (3 reports, all
standard); audit `Verification/DeligneRR7Audit.lean`.

- `selfOmega`: `OmegaData` on `P1Cover.self`, with `Θ = id` and `ω = L_{x⁻²}`. This is the
  sanity instance: the structure is satisfiable.
- `rr12P1Line` — **instance only**. Theorem 9.9(iii) on `ℙ¹_R` (connected nontrivial `R`)
  with no hypotheses, using C's `p1Mumford`.
- `thetaP1Line` — **instance only**. The theta form on `ℙ¹_R`, with no hypotheses.

Caveat, inherited from C's MT2: `p1Mumford` is built from the standard trivializations and is
not proved to be Mumford's canonical isomorphism. In `rr12P1Line`, `λ(E)` is an arbitrary
invertible line; B's bundle `λ(E)` can be supplied.

Next: `OmegaData` for monogenic covers, with `Θ = Tr(·/F')` (Euler's dual-basis lemma). Then
the Weierstrass family packaged as a `P1Cover` and shown to be an instance.

### Chart track RR6: `ω` as the trace dual; canonical local trace duality for all `L_t` (2026-10-30)

New module `Deligne/RROmega` (namespace `RR.P1C`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_RR6_omega_trace_dual.txt` (9 reports, all
standard); audit `Verification/DeligneRR6Audit.lean`. This closes RR5's caveat.

- **Definition of `ω`.** `OmegaData C` **defines** `ω_X := Hom_{𝒪_{ℙ¹}}(π_*𝒪_X, ω_{ℙ¹})`,
  assumed chart-trivial, in coordinates. It consists of:
  - a generator functional `Θ : A₀₁ → R[x^±]`, i.e. `η`, which is `R[x^±]`-linear;
  - perfectness of the dual coordinates `δ(z)ᵢ = Θ(z bᵢ)`;
  - the chart lattices `ω|_{U₀} = A₀η` and `ω|_{U₁} = A₁wη`. These match the lattices of
    `(π_*𝒪)^∨ ⊗ ω_{ℙ¹}` in D4d-1's convention `dualM g' = x^{-2}g'ᵀ`.
- **(a) Pairing compatibility.** `traceDualOf_pairing` shows `β(e₀₁ z, n) = Res Θ(z · τ₁ n)`.
  Here `τ₁ = δ⁻¹` is forced by `Θ`, so the Serre duality used is the one induced by
  `Res ∘ Tr`, not an arbitrary isomorphism.
- **(b) Construction for `𝒪`.** `traceDualOf Ω 1`.
- **(c) All `t`.** `traceDualOf Ω t` uses the same chart maps and the same overlap map, via:
  - `δ_mul`: multiplication is self-adjoint for the trace form, `δ(uz) = (mulMat u)ᵀ δ(z)`;
  - `dualM_bm'`: `dualM(bm' t) = (mulMat t⁻¹)ᵀ dualM g'`.
- `rr12Omega` and `thetaOmega` give Theorem 9.9(iii) and the theta form. Their **only
  remaining input is Mumford**. They are **general** on `P1Cover` (connected base) whose trace
  dual is chart-trivial.

**Precise gap.** No `OmegaData` instance is built for a specific cover. That would need a
generator `η` of the trace dual on both charts, for example `Tr(·/F')` for monogenic chart
algebras (D4c-3's `cubPhiE` computes this for the Weierstrass cubic). It would also need its
chart lattices in D4d-1's coordinates. The Weierstrass family is not a `P1Cover` on this
branch, so that instance is not available either.

### Chart track RR5: Serre duality on `P1Cover` from local trace duality (2026-10-30)

New module `Deligne/RRSerre` (namespace `RR.P1C`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_RR5_serre_trace.txt` (7 reports, all
standard); audit `Verification/DeligneRR5Audit.lean`.

- `sD C t`: D4d-1's `p1BundleData` for `π_*L_t`. Its P-side is literally the window model of
  `C.L t`, so `lamP` is a `modelIso`.
- `TraceDual C w t`: local trace duality in coordinates. It identifies the Čech complex of
  `ω⊗L_t^{-1} = L_{wt⁻¹}` with the dual side of `sD C t`, i.e. with `(π_*L_t)^∨ ⊗ ω_{ℙ¹}`.
  The intended reading is that `ω_X` is **defined** as `Hom(π_*𝒪_X, ω_{ℙ¹})`, with residue
  pairing `Res ∘ Tr`, and that `ω_X = L_w` is chart-trivial.
- `serreOfTrace` / `serreOOfTrace` — **general**. They prove `λ(ω⊗L^{-1}) ≃ λ(L)` and
  `λ(ω) ≃ λ(𝒪)` from `TraceDual`, through D4d-1's Serre duality on `ℙ¹`.
- `var2Trace`, `rr12Trace`, `thetaTrace`: (7.5.1), Theorem 9.9(iii) and the theta form with
  both Serre inputs discharged. The **remaining inputs** are `TraceDual C w t`,
  `TraceDual C w 1` and Mumford.

**Open:**
- deriving `TraceDual C w t` for every `t` from `TraceDual C w 1`, which needs
  self-adjointness of multiplication for the trace form (`mulMat` against `dualM`);
- constructing `TraceDual C w 1` from a trace-dual generator, using D4c-3's `cubPhiE` as
  the template;
- pinning `τ` to the trace-dual frame. `TraceDual` accepts any Čech isomorphism, and
  `serreOfTrace` depends on that choice.

### Chart track RR4: (7.5.1) and Theorem 9.9 in Deligne's pairing, `ω` chart-trivial (2026-10-30)

New module `Deligne/RRPair` (namespace `ArithCoh.Deligne.RR.P1C`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_RR4_var2_pairing.txt` (8 reports, all
standard); audit `Verification/DeligneRR4Audit.lean`.

**Scope decision (coordinator, 2026-10-30).** `ω ≅ L_w` is taken to be chart-trivial, as part
of the cover data. This is the same choice as worker C's MT1. It is mathematically harmless:
- over a field, `P1Cover.ofField` lets one choose `f` so that the finitely many bundles
  involved (`ω` and `det E`) are trivial on both charts;
- over a general base, this holds locally on the base.

`⟨ , ⟩` is **not** built for bundles that are not chart-trivial.

- **`var2Pr`** — **general** on `P1Cover`. It gives (7.5.1) in Deligne's pairing,
  `λ(L−𝒪)^{⊗2} ≃ ⟨L, L⊗ω^{-1}⟩ = C.pr t (t * w⁻¹)` for `L = L_t`.
  - Serre duality alone reduces `⟨L, ωL^{-1}⟩` to `λ(L−𝒪)^{⊗-2}` (Deligne §7.5).
  - Second-slot biadditivity (`prPairTriv`: `canonBiadd` with C's `prComm` and `prOne`)
    inverts that pairing.
  - There is no norm-line step, so RR2's norm-line target is superseded for chart-trivial
    `ω`.
  - Explicit hypotheses: `serreL : λ(ω⊗L^{-1}) ≃ λ(L)` and `serreO : λ(ω) ≃ λ(𝒪)`. Local
    trace duality on `P1Cover` is not built.
- **`rr12P1`, `rr12P1'`** — Theorem 9.9(iii) with values in Deligne's lines:
  `λ(E)^{12} ⊗ Ic²(E)^{12} ≃ ⟨ω,ω⟩^{rk E} ⊗ ⟨det E, det E⊗ω^{-1}⟩^6`, with `det E = L_t`.
  The pairing lines are worker C's `C.pr`. Mumford is an input,
  `μ : MumfordIso R (C.L 1).lam (C.pr w w)`.
- **`thetaMumfordSerre`** — worker C's `thetaMumfordP1` with its (7.5.1) input `νS`
  discharged by `var2Pr`.

### Chart track RR3: Theorem 9.9(iii) is functorial in `E` (2026-10-30)

New modules: `Deligne/RRPowNat` (naturality of the tensor-power regroupings) and
`Deligne/RRNat`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_RR3_naturality.txt` (14 reports, all
within the standard set); audit `Verification/DeligneRR3Audit.lean`.

All of the following are **general**: any commutative ring, invertible lines, stated as
equalities of whole equivalences.
- `ic2Map fE fD` makes `I c²` functorial in `(λ(E), λ(det E))`.
- `ic2Factor_nat`: (9.8.1) is natural.
- `rr12_nat`: for `fE : λ(E) ≃ λ(E')` and `fD : λ(det E) ≃ λ(det E')` whose induced map
  on `λ(det − 𝒪)^{⊗2}` carries `ν` to `ν'`,
  `(fE^{⊗12} ⊗ ic2Map^{⊗12}) ≫ rr12 r μ ν' = rr12 r μ ν`.
- The naturality of evaluation needs no zig-zag identity. Evaluation is computed through
  the coevaluation `c_X` (`evalEquiv_eq`), and `coev_nat` shows that `c_X` is natural.

Open: base change of the assembly along `R → S`; base change of `P1Cover`.

### Chart track RR2: (7.5.1) and Theorem 9.9 for `det E = 𝒪(D − D')` (2026-10-30)

New module `Deligne/RRDiff`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_RR2_var2_difference.txt` (7 reports, all
standard); audit `Verification/DeligneRR2Audit.lean`.

- `var2Diff` (via `homComp`, `homComp2`) — **general** line algebra. It combines two
  (7.5.1) isomorphisms: one along `𝒪 → 𝒪(D)` and a relative one along `L → L(D') = 𝒪(D)`.
  The result is `λ(L−𝒪)^{⊗2} ≃ P_D ⊗ P_{D'}^∨`.
- `nuChartDiff` and `rr12ChartDiff` — **general** for two-chart curves with Serre data for
  `𝒪(D)`, `𝒪` and `L`, where `D` and `D'` are effective in the first chart. Both inputs come
  from `var2OfSerreData`; Mumford is still a hypothesis.
- `movSecEffDiv` and `presDivisors` — **general** on `P1Cover` (connected base). Every
  chart-trivial `L_t` is `𝒪(div ξ − div eₙ)` (`exists_pres`), and both divisors are proved
  to be genuine `EffDiv R A₀` in chart 0. So `rr12ChartDiff` covers every chart-trivial
  `det E`, provided Serre data and twist isomorphisms are supplied.

**Open.** The (7.5.1) target is still a product of norm lines `N_D(·)`. It has not been
identified with the single pairing `⟨det E, det E ⊗ ω^{-1}⟩`. `canonBiadd` cannot do this:
it applies only when all three line bundles are chart-trivial (`L_a`, `L_b`, `L_t`), and
`ω` is not chart-trivial in general. The step needs `⟨ , ⟩` and its biadditivity for bundles
that are not trivial on the charts. That item is already listed as open in the generality
table.

### Chart track RR1: Ic² by (9.7.2), (9.8.1), Theorem 9.9 as a line assembly (2026-10-30)

New modules (Claude, chart track): `Deligne/RRLinePow`, `RRIc2`, `RRTheta`, `RRChart`,
namespace `ArithCoh.Deligne.RR`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_RR1_ic2_theorem99.txt`;
audit `Verification/DeligneRR1Audit.lean`.

- **F1b was already done** by Codex (`FieldCover.lean`, `P1Cover.ofField`, d245eb039). Not
  redone. Its base change along `K → ℂ` is still open (see below).
- `RRLinePow` — **general**. Basis-free tensor powers of lines over any commutative ring.
  `Infrastructure/LinePowers.lean` (Weierstrass `drrAssemble`) needs bases, so it does not
  apply to non-free invertible modules.
- `RRIc2` — **general** (any commutative ring, arbitrary invertible lines). `ic2` is
  Deligne's (9.7.2) definition, `Hom(Hom(λ𝒪^{⊗r}, λE), Hom(λ𝒪, λ det E))`.
  - `ic2Factor`/`ic2Factor'` give (9.8.1).
  - `rr12`/`rr12'` give 9.9(iii) from two inputs: Mumford `μ : λ𝒪^{⊗12} ≃ W` and (7.5.1)
    for `det E`, `ν : λ(det E − 𝒪)^{⊗2} ≃ P`. Both are **explicit hypotheses**.
  - `rr2` gives 9.9(ii) and `rr1` gives 9.9(i).
  - `ic2LineTriv` is the rank-one trivialization.
- `RRTheta` — **general**, with these explicit inputs:
  - (7.5.1) for `S`;
  - `⟨S,S⊗ω⁻¹⟩ ≅ ⟨S,S⟩⁻¹`;
  - `⟨ω,ω⟩ ≅ ⟨S,S⟩^{⊗4}`;
  - Mumford.

  The output `thetaMumford` says that `(λ(S)^{⊗2} ⊗ λ(𝒪))^{⊗4}` is trivial. That is the
  **fourth power** of Jorgenson (1.6). The fourth root is not canonical from these inputs.
- `RRChart` — **general** over any two-chart curve with Serre data, for `det E = 𝒪(D)` with
  `D` effective in the first chart. `rr12Chart` is `rr12` with `ν = var2OfSerreData`.
  - Mumford is an explicit hypothesis.
  - `E` enters only through a perfect model of its Čech complex (`RRBunModel`) and its rank.
  - **The identification `det E ≅ L` is not checked**: it is the caller's responsibility.

**Not proved (open):**
- additivity (9.7.9) of `Ic²` on extensions and its sign;
- (11.1.3) for extensions;
- (9.7.4) on actual bundles;
- naturality of `rr12` in isomorphisms of `E`;
- base change of the assembly and of `P1Cover` along `σ : K → ℂ`;
- Mumford's isomorphism itself, which exists only as the Weierstrass instance `mumC2`;
- (7.5.1) for `det E` not of the form `𝒪(D)`, `D` in a chart.

What 9.9 contributes here is the definition (9.7.2). The assembly is formal; the
mathematical content of `Ic²` (9.7.9) remains open.

### Checked whole original CrossEffect cube five-model square (2026-10-30)

`ArithmeticNegativeCrossEffectCubeModelCoherence` proves the WHOLE actual
negative cube square on EVERY vector while the FIVE genuine determinant
models vary independently. Both sides use the SAME published actual cube;
source/target comparisons preserve EVERY forward/inverse vector of the
original tensor/dual model maps. Eight SAME-action equalities are PRODUCED
from actual scalar functions,not supplied. Receipt:
`verification/codex-deligne-cross-effect-cube-model-coherence-20261030/receipt.json`.

This closes the five-model §7.4 obligation with L/unit models and the original
negative factor fixed canonical. Next full graded/iteration/cover/base-change/
L-unit model and arbitrary-line coherence feeds Ic²9.7→9.8→original9.9.
Independent canonical Mumford12 remains required for9.9(iii); actual derived
RΓ determinant attachment,normalized Serre and SAME-map metrics remain OPEN.
Full Deligne paper §§1–11 ACTIVE,with original hypotheses retained.

### Checked actual CrossEffect cube carrier attachment (2026-10-30)

`ArithmeticNegativeCrossEffectCubeModels` now attaches the ORIGINAL pairing
carriers to the SAME published native Hom cube and canonical negative factor.
The actual cube and its WHOLE native-Hom square hold on EVERY CrossEffect
vector. Both canonical identifications preserve EVERY forward/inverse vector;
the actual pure evaluation is `(a⊗f)⊗(g⊗o)` on `d⊗b` equal to
`(f(b)·a)⊗(g(d)·o)`,in the original factor order,with no correcting scalar.
Two intermediate Module dictionaries are PROVED equal from their actual scalar
functions;their equality normalization preserves all forward/inverse values.
No cube/action/comparison/metric endpoint is supplied. Receipt:
`verification/codex-deligne-actual-cross-effect-cube-20261030/receipt.json`.

The WHOLE five-model square is checked in the milestone above. Remaining
are full graded/iteration/cover/base-change/L-unit model/arbitrary-line
coherence and actual Ic²9.7→9.8→original9.9.
Independent canonical Mumford12(9.9iii),derivedRΓ determinant attachment,
normalized Serre and SAME-map metrics remain OPEN. Full Deligne paper §§1–11
stays ACTIVE;original smooth/proper/base hypotheses are retained. The older
milestones below retain historical then-current next-step descriptions.

### Checked original cube in Hom presentation (2026-10-30)

`ArithmeticNegativeHomCubeModels` now consumes the actual original head,
SAME native determinant tensor norm/contraction and canonical ORIGINAL
negative-pairing factor. The actual negative cube Hom arrow and WHOLE
five-model square hold for EVERY original vector. No cube/contraction/
compatibility/metric endpoint is supplied. Canonical pointwise Hom Module
aliases are rfl-identical to existing actions. Receipt:
`verification/codex-deligne-actual-hom-cube-models-20261030/receipt.json`.

Original CrossEffect carrier attachment is checked in the milestone above.
Next prove its whole cube model naturality,then graded/iteration/cover/
base-change/arbitrary-line coherence. L/unit models
and canonical negative factor remain fixed in this checked result. Ic²/9.8/9.9,
independent Mumford12,derived RΓ/Serre and SAME-map metrics remain OPEN.
Full Deligne paper formalization stays ACTIVE.

### Checked whole actual cube head (2026-10-30)

`ArithmeticNegativeCubeModelHead` consumes the produced original insertion
and balanced model squares. Its WHOLE square holds for EVERY actual Hom
vector while independently changing the FIVE original models of N(-E),N,
L⊗N(-E),true (L⊗N)(-E),and L⊗N. The actual native norm-Hom factor is fixed;
L and unit models stay canonical. No compatibility square or CBun data is
supplied. Receipt:
`verification/codex-deligne-actual-cube-model-head-20261030/receipt.json`.
All five public types and the closed specification are independently checked;
full δ-unfolding exposes all20binders and the exact original map equality.

Next consume this head in the native contraction/negative-factor cube
assembly. Whole graded/iteration/cover/base-change/arbitrary-line coherence,
Ic²/9.8/9.9, independent Mumford12, derived RΓ/Serre and exact-map metrics
remain OPEN. This head square is not a final Deligne RR isomorphism.

### Checked original model squares (2026-10-30)

`ArithmeticNegativeInsertionModelCoherence` recomputes the ORIGINAL
nonacyclic insertion on genuine finite-projective models and proves its
whole source/target model square. The SAME normalized balanced sheaf arrow
and original insertion commute with ALL THREE model choices independently.
The negative insertion cross-effect commutes with ALL FOUR determinant-model
choices, with both inverse-dual factors; its canonical default is the SAME
published arithmetic map. Receipt:
`verification/codex-deligne-negative-insertion-model-coherence-20261030/receipt.json`.
The public closed actual Prop specifications have ONLY original curve/divisor/
line and genuine-model inputs; independent guards fully unfold their exact
map equalities. Full integral H1/torsion remain in the complex TERMS.

This closes actual model-square inputs, NOT the whole normalized cube.
Next: consume them in the recomputed actual cube head, then its graded,
iterated-divisor, cover/base-change and arbitrary-line descent. Intrinsic
Ic²/9.8/9.9, the derived RΓ determinant attachment, independent canonical
Mumford12, normalized Serre and SAME-map metrics remain OPEN. Full Deligne
paper formalization remains ACTIVE, with each original smooth/proper/base
hypothesis retained; no bad-reduction extension is inferred.

## Current endpoint and critical path (2026-10-29)

**Original Theorem 9.9(i)–(iii) remains open.** For proper smooth curves with
geometrically connected fibres, its general isomorphism (9.9.1) is
`(det Rf_* v)^12 ≅ ⟨ω,ω⟩^(rk v) ⊗ ⟨det v,det v ⊗ ω⁻¹⟩^6 ⊗ Ic²(v)^(-12)`.
The required result is a canonical map on the actual carriers, with the stated
coherences and base change, followed by its same-map metric comparison.

The finite-Cartier determinant norm prerequisite is now checked in
`e41a7d801` (receipt
`codex-deligne-arithmetic-cartier-norm-descent-20261029`): GLOBAL equality
of literal native supported-H0 determinant products, integral norm map,
WHOLE every-vector triangle with the SAME canonical generic norm, and
canonical supported-unit H0→Γ(E,O) normalization. All32 ordinary reports
and independent actual-map/type guards pass on326 source owners.

The immediate consumer is its native exterior/unit tensor attachment for
§6/7.4, followed by the intrinsic geometric pairing and coherent cube(7.4.1).
This finite-support arrow does not establish the final canonical RR map.

The actual ordinary negative-Cartier pairing tensor and native evaluation
are published through `9e98b0125`. The freshly checked balanced packet
`ArithmeticBalancedNegativeTwist` supplies the genuine L⊗N(-E) ≅ (L⊗N)(-E),
its WHOLE coefficient-one original kernel square, every-section law and
frame/cover uniqueness, followed by actual lambda transport and original
nonacyclic insertion. Receipt `codex-deligne-balanced-negative-twist-20261029`
binds687owners/3configs with6standard-only ordinary reports. Full graded
cube/model/base-change coherence and the final canonical theorem remain open.

The actual ORDINARY negative-twist cube is now checked in
`ArithmeticNegativeTwistCube`: P(L,N(-E))≅P(L,N)⊗P(I_E,L),using the original
nonacyclic/balanced insertion and SAME geometric native norm. Its every-vector
normalization square has no correcting scalar or supplied CBun/cube endpoint.
Receipt `codex-deligne-negative-twist-cube-20261029` binds688exactowners/3configs,
2standard-only ordinary reports,both types and exact actual-map/body guards.
Full graded/model/embedding/base-change/iterated-divisor coherence and actual
arbitrary-line descent remain open;this is not full intrinsic §7.4 or9.9.

The next grading packet is also checked:`ArithmeticNegativeTwistCubeGrading`
proves EVERY-prime original finite-projective TERM ranks,actual insertion
and support degree,degree0 of P(I_E,L),and a SAME-map GrLine lift of the
published cube.It proves one WHOLE output Koszul commutation comparison.
Receipt `codex-deligne-negative-cube-grading-20261030`:689owners/3configs,
15standard-only ordinary reports/all types/body guards and FULLY UNFOLDED
EVERY-vector original-map equality.Normal indexing,no exclusions.
This does not complete all graded coherence:first unresolved is the WHOLE
recomputed actual model/source/iterated-insertion cube square,followed by
embedding/base-change/arbitrary-line descent and the numbered final gates.

The shortest remaining algebraic chain is:
1. Attach the checked SAME norm map to actual native exterior/unit tensor lines, including its graded signs and naturality.
2. Consume it in the actual pairing unit/tensor maps and coherent cube (7.4.1).
3. Construct `Ic²` and its canonical addition/trivialization/coherence by
   (9.7.2), (9.7.4)–(9.7.9), then the determinant factorization (9.8.1).
4. Assemble all parts of Theorem 9.9 using the independent prerequisites below.

Independent prerequisites remain: the determinant identification with the actual
perfect derived `RΓ` model, the normalized geometric Serre map of §7.5, and
Mumford's canonical twelfth-root isomorphism. The primary text explicitly invokes
Mumford at §9.8; §9.7–9.9 cannot prove that input without circularity. Existing
all-`q ≥ 2` vanishing and full Čech comparisons are checked donors, not a reason
to re-prove vanishing or to identify `H⁰/H¹` with the integral perfect complex
without its determinant comparison. Root owns the remaining analytic §§10–11
same-map metric comparisons.

The historical tables below are a donor catalog, not endpoint completion claims.
“General” in those tables describes the explicit algebraic/model hypotheses of
the listed declarations. It does not certify an arbitrary-ring virtual category,
a geometric pairing for arbitrary bundles, descent from supplied charts, or an
actual original-surface theorem. The constant-rank category and supplied `pairDet`
interfaces must retain their restrictions; geometric tensor/unit and cover/base-
change descent are open until the actual producers are attached. Seed Weierstrass
and projective-line results remain regression examples.

**Codex F1b continuation (2026-10-28), checked and published.**
`Deligne/FieldCover.lean` constructs `P1Cover.ofField` from finite torsion-free
`k[X]` chart algebras, injective restrictions and both genuine localizations.
`FieldChart.chartEquiv` constructs overlap coordinates; `FieldChart.change`
is Laurent-linear; `FieldChart.ranks_eq` derives equality of chart ranks.
`P1Cover.ofFieldWithBases` computes inverse transition matrices, and
`P1Cover.ofField` obtains bases by the PID theorem. Producer and ordinary audit
passed: five standard-axiom reports, bound by
`verification/codex-takeover-20261028/field-cover/receipt.json`.
Published at `d245eb039` after explicit user approval; the same authorization
covers later audited milestones on the assigned branches in this repository.

**Exact next producers (primary-paper determinant route).**
1. Complete the normalized cube (7.4.1) model-coherence arrow needed by
   the canonical (9.7.4)–(9.7.9) construction, reusing existing normalized
   divisor steps, determinant/norm transitivity and checked line naturality.
2. Construct Ic² by (9.7.2), its canonical addition/trivialization/coherence,
   and the actual factorization (9.8.1).
3. Construct the independent Mumford twelfth-root prerequisite and normalized
   Serre comparison, then all parts of Theorem9.9 on the matching original
   smooth-family carriers, with actual functoriality/base change and the
   §10–11 same-map consumer.

F1b remains checked. The old F1c/P1Cover expansion is an optional route,
not an intrinsic dependency of §9.9: the primary text supplies §9.7's
second existence proof. Its uncommitted F1c work is preserved unaccepted
outside the branch; no current Jorgenson P1Cover consumer was found.

**Technical rule learned.** State comparisons between `detCx`-typed and `CBun.lam`/`var2Lines`
maps as equalities of whole `LinearEquiv`s between definitions with the same declared type.
Elementwise statements hit a non-terminating instance-diamond check. Keep `CBun.lam` a `def`.

## Generality summary (updated 2026-10-28, D3d-4b)

Historical donor classification follows. Each entry is conditional on the listed
model/algebra hypotheses; the current endpoint obligations above take precedence.
Instances (`ℙ¹`, Weierstrass) serve as regression tests, not as the deliverable.

| § | Statement | Proved in general | Only in instances | Open |
|---|---|---|---|---|
| 1.1 | `det` of finite projective modules and two-term perfect complexes; `detQ`; independence of the model; base change; universal models | **general** (any commutative ring, constant ranks; disconnected bases via `BaseSplitting`) | — | — |
| 1.1 | geometric input (flat Čech terms, finitely generated `Rf_*`) | projective flat curves over noetherian `R` with a two-open trivializing cover (`CurveCoherence`) | — | ≥ 3 opens; non-projective proper curves |
| 4 | Picard categories, `det` as a determinant functor, `V(Vect)` | checked constant-rank algebraic category; see explicit declaration hypotheses | — | actual geometric virtual-functor attachment/coherence; no arbitrary-ring category completion inferred |
| 6 | `N_{A/R}`; `⟨𝒪(D), M⟩ = N_{D/S}(M|_D)` for `D` finite locally free; additivity; base change; **`⟨L, M⟩` for arbitrary line bundles** as `det Rf_*((L−𝒪)(M−𝒪))`, with symmetry | **general** (D3; D3b-1 `pairDet`, `pairDetComm`, for two-chart curves with chart-trivial bundles) | Weil reciprocity, symbols, symmetry sign: `ℙ¹_S` only | symbols / Weil reciprocity on general curves; bundles not trivial on the charts |
| 7.1–7.4 | (7.1.1); `det` of short exact sequences of complexes; (7.2.1) for `𝒪(D)` on arbitrary perfect models; (7.2.1)/(7.3.1) in determinant form, `⟨𝒪(D), M⟩ ≅ N_D(M)` for arbitrary `M`; the cube (7.4.1) when a factor is `𝒪(E)`, i.e. biadditivity in each slot; `⟨M, 𝒪(D − E)⟩ ≅ N_D(M) N_E(M)^{-1}`; `D = D₀ + D₁` meeting both charts | **general** for two-chart curves (`ner`, `detSES`, `divisorDetOfModels`; D3b-1 `pairDetDivisor`, `pairDetAdd`, `pairDetAddLeft`, `pairDetDiff`, `pairDetTwoCharts`) | — ; **general divisors** meeting both charts (D3b-2 `GDiv`, `GDiv.step`, `pairDetGDiv`, `pairDetAddGen`); **general biadditivity** `⟨a⊗b, c⟩ ≅ ⟨a,c⟩⊗⟨b,c⟩` for all `a`, `b` and every `c` with a presentation `𝒪(D − E)` (`pairDetBiadd`) | **biadditivity of `⟨,⟩` for all chart-trivial line bundles** on curves finite and locally free over `ℙ¹_R`, connected base (`P1Cover.biadd`, D3c-2) — **constructed from a presentation; the restriction isomorphisms are the frame-independent norm cubes (D3d-1); comparison of two moving sections of one bundle by a character of `A₀₁ˣ` (D3d-2c, `reciprocity`, `chi_mul`); **canonical** biadditivity `canonBiadd`, independent of the presentation (D3d-3, `presBiadd_indep`); D3c-2's `biaddOfSection` is superseded and not compared with it**, via the moving lemma (D3c-1/D3c-2: Serre vanishing, the uniform section `s|_E = 1`, flatness of `Γ(D, ·)` after any base change); still open: curves not finite over `ℙ¹_R` in this form, bundles not trivial on the charts, disconnected bases (D4e-2) |
| 7.1–7.4 (models) | dependence of the divisor step `λ(B) ≃ λ(B') ⊗ det V` on the model of `B'` | **general** (D3d-2a): it changes by `(−1)^{lv}` when the window grows by `l` (`stepW_extend`); the normalized step `stepN = (−1)^{nv} step` is model-independent (`stepN_eq_stepW`) | — | D3c-2's isomorphisms use the un-normalized `step`; their sign behaviour is settled in D3d-3 |
| 7.5 (Serre duality) | Serre duality `C(ω ⊗ L^{-1}) ≃ C(L)^∨[−1]` and `det RΓ(ω ⊗ L^{-1}) ≅ det RΓ(L)` | **general** for two-chart data satisfying the lattice conditions (`isSerreDuality_of_lattice`), with the window models (`fp_finite_of_box`, `fp_hext`); **every** vector bundle on `ℙ¹_R` trivial on the two charts, split or not (`p1Bundle_isSerreDuality`, `p1BundleData`); transfer along chart isomorphisms (`SerreData.transfer`) | Weierstrass `𝒪`, `π^*𝒪(±m)` (via transfer from `ℙ¹`) | lattice conditions for general curves finite over `ℙ¹` (local trace duality); bundles not trivial on the charts |
| 7.5.1 | `(det Rf_*(L − 𝒪))^{⊗2} ≅ ⟨L, L ⊗ ω^{-1}⟩` | **general** for any two-chart curve with Serre duality data and `L = 𝒪(D)`, `D` a relative effective divisor principal in a chart (`var2OfSerreData`, D4e-1); for two-chart curves finite and locally free over `ℙ¹_R` with `π_*𝒪`, `π_*L` trivial on the charts, connected base, Serre duality supplied by transfer (`var2OfP1Transfer`) | regression: `𝒪(d·[0])` on `ℙ¹_R` (`p1Var2`), `𝒪(3m·O)` on the Weierstrass family (`wVar2`, `wVar2General`) | `L` not of the form `𝒪(D)` with `D` principal in a chart; disconnected bases (D4e-2) |
| 7.6 | `M(L ⊗ N) ≅ M(L) ⊗ M(N) ⊗ ⟨L, N⟩^{⊗2}`, `M(L^{-1} ⊗ ω) ≅ M(L)`, and compatibility | determinant side, **general** (any `L`, `N`): `mDetMul` (with `⟨L,N⟩⊗⟨N,L⟩`), `mDetDual` (D4f-1); pairing side in `C.pr` form, **general** on `P1Cover` for all chart-trivial `L`, `N`: `mPrMul`, `mPrDual` (S76a; D4f-1's `mPairMul` for `𝒪(D)`, `𝒪(E)`) | — | commutativity of (7.5.1) with the two structures: stated (`Resp761`, `Resp762`), true up to an unspecified unit (`resp76x_unit`), **`ε² = 1` open** (needs multiplicative/involutive Serre inputs and slot-coherence of biadditivity) |
| 9 | `I c²`, independent Mumford prerequisite, Theorem 9.9 | — | Weierstrass (UniversalWeierstrass) | actual authorized smooth-family canonical maps; all parts of Theorem9.9 |
| 2.1–2.2 | Problems | — | — | open as problems; curve parts recorded in "Problems 2.1–2.2 ledger" (worker G) |

| Paper | Target | Lean declarations (seed or general) | Status |
|---|---|---|---|
| §1.1 | `det` of finite projective modules of constant rank; multiplicativity for short exact sequences, independence of the splitting, naturality, associativity, base change | `Deligne/ProjDet.lean` (`det`, `HasRank`, `hasRank_det`); `Deligne/ExteriorBaseChange.lean` (`extBCEquiv`); `Deligne/DetExact.lean` (`detMulEquiv`, `detMul_indep`); `Deligne/DetCompat.lean` (`detMulEquiv_natural`, `detMul_assoc`, `detMulEquiv_baseChange`) | **general** (D1a, any commutative ring) |
| §1.1 | `det` of two-term perfect complexes `Hom(det P¹, det P⁰)`; determinant of quasi-isomorphisms, functorial, homotopy invariant | `Deligne/LineInvertible.lean` (`invertible_of_hasRank_one`); `Deligne/TwoTermDet.lean` (`detCx`, `IsQIso`, `conePhi`, `pushQ`); `Deligne/TwoTermComp.lean` (`detQ`, `detQ_comp`, `detQ_id`, `detQ_homotopy`, `detQ_iso`) | **general** (D1b, any nontrivial commutative ring, constant ranks) |
| §1.1 | comparison with the finite Hermitian lines over `ℂ`; class-level statements | `Deligne/HermitianCompare.lean` (`toDetCx`, `toDetCx_detLineMap`, `acyclicContraction_eq`); `Deligne/PicClass.lean` (`pic_det_exact`, `pic_det_cone`) | **general** (D1b) |
| §1.1 | free seed (Weierstrass) | `Infrastructure/DetLine.lean`, `Infrastructure/DetStep.lean`, `Infrastructure/CechPointStep.lean` | free modules |
| §1.1 | `det` of a two-term complex `C` (for instance a Čech complex of `Rf_*F`) through perfect models; independence of the model; base change | `Deligne/TwoTermModel.lean` (`exists_lift`, `lift_homotopic`, `modelIso`, `modelIso_self`, `modelIso_trans`); `Deligne/TwoTermBaseChange.lean` (`IsQIso.baseChange`, `detQ_baseChange`, `modelIso_baseChange`); `Deligne/CohModel.lean` (`cohModel_isQIso`) | **general** (D1c); existence of universal perfect models for flat complexes with finitely generated cohomology: **general** (D1d, `Deligne/UniversalModel.lean`, `exists_universal_model`); disconnected-base splitting: **general** (D1e, `Deligne/BaseSplitting.lean`); geometric input (flat Čech terms, finitely generated cohomology) for projective flat `X ⊂ ℙᴺ_R` over noetherian `R` with a two-open trivializing cover: **done** (D1e, `Deligne/CurveCoherence.lean`, `curve_universal_model_split`); covers by ≥ 3 opens, non-projective proper curves, scheme-level base change of the Čech complex: **open** |
| §1.1 | regression: Weierstrass Čech complex of `𝒪` | `Deligne/CohModel.lean` (`weierstrass_cohModel_isQIso`, `weierstrass_H0_rank`, `weierstrass_H1_rank`); older `UniversalWeierstrass/Lambda*.lean`, `BaseChangeIso.lean` | Weierstrass |
| §4.1 | commutative Picard categories; graded lines with the Koszul rule; `ε((a,L)) = (-1)^a` | `Deligne/GradedLine.lean` (`IsPicard`, `GrLine`, `GrLine.isPicard`, `GrLine.epsilon`; a `SymmetricCategory` instance) | **general** (D2; locally constant degrees `LocDeg R` since D2b, signs `sgn` in `Deligne/LocSign.lean`) |
| §4.3, 4.9, 4.12 | `det` as a determinant functor: (a) additivity, naturally in isomorphisms; (b)/(c) zero objects; (d) associativity; (4.3.1) Koszul compatibility; `det(-1) = ε` | `Deligne/DetFunctor.lean` (`detGr`, `detGrMap`, `sigma`, `sigma_natural`, `sigma_left`, `sigma_right`, `sigma_assoc`, `sigma_comm`, `detGrMap_neg`) | **general** (D2) |
| §4.8 | Lemma 4.8 (`3 × 3` diagrams) | `Deligne/Lemma48.lean` (`lemma_4_8`) | **general** (D2) |
| §4.2–4.6 | constant-rank algebraic virtual category and its determinant functor | `Deligne/DetData.lean` (`DetData`, `detData`); `Deligne/VirtualObjects.lean` (`VObj`, `isPicardV`, `genData`, `lift`, `lift_unique`, `detV`) | conditional on these category objects and explicit constant-rank hypotheses; no arbitrary-ring or actual geometric attachment completion; topological description4.2 remains unformalized |
| §6 | the norm `N_{A/R}` of finite locally free algebras; relative effective divisors finite over `S` and `⟨𝒪(D), M⟩ = N_{D/S}(M)`; additivity in `D` and in `M`; base change; on `ℙ¹_S`: `N = Res`, Weil reciprocity, relation (6.1.2), symmetry sign `(−1)^{deg L}` | `Deligne/Norm.lean` (`Nm`, `normOf_smul`, `normTensor_indep`, `Nm_baseChange`); `Deligne/RelDivisor.lean` (`EffDiv`, `nm_add`, `pairingOf_smul`, `pairingAdd_indep`); `Deligne/ProjectiveLine.lean` (`nm_ofMonic_eq_resultant`, `weil_reciprocity`, `effTrans_symbol`, `symmetry_sign`); Weierstrass: `Deligne.lean`, `DeligneSymbols.lean`, `WeilReciprocity.lean`, `DivisorNorm.lean`, `EffectiveSymbols.lean` | **general** algebra (D3, any base) and `ℙ¹_S`; symbols and Weil reciprocity on general curves, chart gluing and `⟨L, M⟩` for arbitrary `L`: **open** |
| §7 | (7.1.1) norms of virtual bundles with transitivity `det_R = Nm ∘ det_A`; `det` of short exact sequences of two-term complexes (with base change); (7.1.4)/(7.2.1) for `𝒪(D)` on perfect complexes | `Deligne/NormVirtual.lean` (`detEnd_restrictScalars`, `ner`, `ner_apply`, `ner_indep`); `Deligne/ComplexSES.lean` (`detSES`, `detSES_baseChange`, `detDivisor`); Weierstrass VAR2: `Infrastructure/Var2Step.lean`, `Var2Uniform.lean`, `DRRUniform.lean` | **general** algebra (D4a); geometric realization (Čech sequences of `M(−D) → M → M|_D`), (7.2.1) for arbitrary virtual bundles, Serre duality for curves in two-chart form (D4b-2); VAR2 (7.5.1) as a line assembly, **general** (D4c-1, `Deligne/Var2Lines.lean`, `var2Lines`); (7.5.1) on `ℙ¹_R` for `L = 𝒪(d·[0])`, **done** (D4c-1, `Deligne/P1Var2.lean`, `p1DivisorDet`, `p1Var2`); UniversalWeierstrass models of `𝒪(±n·O)` and their `λ` identified with Deligne's `det RΓ` (D4c-2, `Deligne/WeierstrassTwist.lean`, `lamEquiv`, `lamModelIso`, `lam0EquivDeligne`); Serre duality for `π^*𝒪(±m)` on the Weierstrass family via the trace to the `y`-line (D4c-3, `Deligne/WeierstrassTrace.lean`, `wTwistData`, `wTwistSerreDet`); model-generic (7.2.1) (D4c-4, `Deligne/DivisorModel.lean`, `divisorDetOfModels`); (7.5.1) for the Weierstrass family and `L = 𝒪(3m·O)`, **done** (D4c-4, `Deligne/WeierstrassVar2.lean`, `wVar2`); general `L` and (7.6): **open** |
| §9 | `I_{X/S}c²`; Mumford `(det Rf_*𝒪)^{12} ≅ ⟨ω, ω⟩`; Theorem 9.9 | `C2.lean` (localized `c₂`), `Lambda.lean`/`Closing.lean` (Mumford, Weierstrass), `DRRIso.lean` … | Weierstrass |
| Problems 2.1–2.2 | additivity, exact sequences, semisimplification | — | open |
| §8 | statements applicable to the authorized arithmetic-surface setting | `N = 1`: `Sec8Curve` (S8a), see §8 ledger | `N ≥ 2`: out of scope (curves only) |

## Interface for the analytic side (Jorgenson session)

The analytic side (§1.2–1.4, §5, §10, §11) is formalized by the Jorgenson session on
`jorgenson/branch`; this branch does not edit it. Its consumers:
- `RequestProject/Jorgenson/ForwardJorgensonTheorem12.lean`, `MumfordNormData.deligne`;
- `ForwardJorgensonRiemannRochMetric.lean`, `theorem_9_2`, with hypothesis
  `12*hE = -2*r*a + r*hL + 6*hM - 12*hIC2`. The earlier sign assertion is not
  accepted independently: verify the primary formula, map direction, Φ and
  metric normalization together on the same actual isomorphism. Root owns
  that analytic convention comparison.

**What this branch must supply.** Each item is an isomorphism of lines, functorial in `E`,
together with a base-change lemma, so that pulling back along `σ : K → ℂ` is a single step.
1. Theorem 9.9 / (11.1.1): `(det RΓ(X, E))^{12} ≅ ⟨ω,ω⟩^{rk E} ⊗ ⟨det E, det E ⊗ ω^{-1}⟩^6 ⊗ I c²(E)^{-12}`, for vector bundles of any rank.
2. Mumford, in the theta-characteristic form (Jorgenson (1.6)): `λ(S)` against `λ(𝒪)`, for
   `S² ≅ ω`.
3. The compatibilities:
   - (11.1.3), additivity for direct sums and extensions;
   - (11.1.4), Serre duality for line bundles;
   - the pairing/projection structure (6.6.1).

**Conventions.**
- `det` is cohomological.
- `⟨𝒪(D), M⟩ = N_{D/S}(M|_D)`.
- `ω = det T^∨`.
- Our residue and trace are the algebraic `Res`, with no `2πi`; the analytic side handles the
  `2π` factors.

**Arithmetic-surface scope and route.** The required result is the paper on
original arithmetic surfaces (with their smooth complex fibres), beyond the
Weierstrass regression. The previous finite-P1-cover/filtration proposal is
retained as optional history; §9.7's determinant-functor existence proof
avoids treating it as mandatory. Reuse checked Faltings same-order
trace/Jacobian/Cartier/norm donors where objects match; no final numerical RR
or metric theorem is assumed. Numerical equalities alone do not define the
canonical paper maps and coherences.

**Recommended entry point (worker I, I1, `Deligne/DRRCurve.lean`, namespace `ArithCoh.Deligne`).**
`drr_curve C P μ G G' hGG hG'G`, a `LinearEquiv` over `R`:
```
⨂[R]^12 (C.vbun G G' hGG hG'G).lam ⊗[R]
  ⨂[R]^12 (ic2 R (C.vbun G G' hGG hG'G).lam (C.L 1).lam (C.detBun G G' hGG hG'G).lam
    (C.vbun G G' hGG hG'G).rk)
≃ₗ[R] ⨂[R]^(C.vbun G G' hGG hG'G).rk (C.pr P.w P.w) ⊗[R]
  ⨂[R]^6 (C.pr (C.detUnit G G' hGG hG'G) (C.detUnit G G' hGG hG'G * P.w⁻¹))
```
i.e. `(det RΓ E)^{12} ⊗ Ic²(E)^{12} ≃ ⟨ω,ω⟩^{rk E} ⊗ ⟨det E, det E ⊗ ω⁻¹⟩^6`. Hypotheses:
`[CommRing R] [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]`; `C : P1Cover R`;
**`P : RR.P1C.PrincipalTraceDual C`** (geometric: the trace dual of `π_*𝒪_X` is principal on both
charts, ratio `w`; `ω := L_{P.w}`); **`μ : RR.MumfordIso R (C.L 1).lam (C.pr P.w P.w)`** (geometric:
Mumford); `G G' : Matrix (Fin n) (Fin n) C.A01`, `G * G' = 1`, `G' * G = 1` (the bundle). It is
`rr12Vec (OmegaData.ofPrincipal P) …`, so it inherits `rr12Omega`'s construction (Serre duality
induced by `Res ∘ Tr`). Corollaries `drr_curve_i`, `drr_curve_ii`, `drr_curve_theta`; instances
`drr_curve_P1`, `drr_curve_weierstrass` (no hypotheses), `drr_curve_hyp` (Mumford only). No
base-change lemma for `drr_curve` yet.

**Statement names.** These are recorded as they land. All of them are in namespace
`ArithCoh.Deligne.RR`, and all are `LinearEquiv`s over a commutative ring `R`. Lines are
invertible `R`-modules. In the shapes below, `λE`, `λO` and `λD` stand for `λ(E)`, `λ(𝒪)` and
`λ(det E)`, and `r = rk E`.

- `ic2 R λE λO λD r := Hom(Hom(⨂^r λO, λE), Hom(λO, λD))` is the (9.7.2) definition.
- `ic2Factor`: `λE ⊗ ic2 ≃ ⨂^r λO ⊗ Hom(λO, λD)`, i.e. (9.8.1).
- `rr12 r μ ν`: `⨂^12 λE ⊗ ⨂^12 ic2 ≃ ⨂^r W ⊗ ⨂^6 P`, where:
  - `μ : ⨂^12 λO ≃ W` is Mumford;
  - `ν : Hom(λO,λD) ⊗ Hom(λO,λD) ≃ P` is (7.5.1) for `det E`.
- `rr12'`: the same with `⊗ Dual(⨂^12 ic2)` on the right.
- `rr2 ν` is 9.9(ii) and `rr1 τ` is 9.9(i).
- `ic2LineTriv : ic2 R λL λO λL 1 ≃ R`.
- `thetaMumford νS β γ μ : ⨂^4 ((λS ⊗ λS) ⊗ λO) ≃ R`. This is the fourth power of (1.6).
- `rr12Chart SL SO D E μ …`: two-chart curves, with `P = rrPairL SL SO D`, i.e.
  `Hom(⟨𝒪(D),ω⟩, ⟨𝒪(D),L⟩)`.
- `rr12ChartDiff SD SO SA D D' E μ …`: the case `det E = 𝒪(D − D')`, with
  `P = rrPairL SD SO D ⊗ Dual(rrPairL SD SA D')`. `nuChartDiff` is its (7.5.1) input.

Worker C (MT1, `Deligne/MumfordTheta.lean`, `Deligne/MumfordWeierstrass.lean`):
- `MumfordIso R λO W := ⨂^12 λO ≃ₗ[R] W` (namespace `RR`): the type of `μ`.
- `P1Cover.thetaBeta hw : C.pr s (s * w⁻¹) ≃ Dual (C.pr s s)` and
  `P1Cover.thetaGamma hw : C.pr w w ≃ ⨂^4 (C.pr s s)`, for `hw : s * s = w` (theta
  characteristic `S = L_s`, `ω = L_w`); proved from `canonBiadd` (general).
- `P1Cover.thetaMumfordP1 hw νS μ : ⨂^4 ((λS ⊗ λS) ⊗ λO) ≃ R`, `λS = (C.L s).lam`,
  `λO = (C.L 1).lam`; hypotheses `νS` ((7.5.1) for `S`) and `μ : MumfordIso R λO (C.pr w w)`.
  This is the algebraic input for `MumfordNormData.deligne`. Only if the analytic side shows
  the isomorphism is an isometry (up to its own constants) does it give
  `4·(2·log‖λS‖ + log‖λO‖) = const`, i.e. Jorgenson (1.6). No metric statement is made here.
- `P1Cover.p1Mumford : RR.MumfordIso R ((self).L 1).lam ((self).pr (sθ R * sθ R) (sθ R * sθ R))`:
  genus 0 on `ℙ¹_R` (MT2, `Deligne/MumfordP1.lean`); unique up to sign over `ℤ`
  (`RR.p1Mumford_unique_int`, MT4).
- `RR.wMumford_family_rigid` (MT4): `wMumford` is the unique base-change-compatible family up
  to one global sign; `RR.iso_eq_unit_smul`: two `MumfordIso`s differ by a unit of the base.
- `RR.wMumford W : MumfordIso k (rrLamO (weierstrassData W)) k` (section ↦ `Δ`) and
  `RR.wMumC2 hΔ : MumfordIso k (rrLamO (weierstrassData W)) (c2Line W)`: genus-one instances.

Worker D (MG2, `Deligne/MonogenicWeierstrass.lean`, namespace `ArithCoh.Deligne.Mgc`),
**instance only**, Weierstrass family, no hypotheses (connected `Spec k`):
- `wRR12Mono W t r : ⨂^12 λE ⊗ ⨂^12 ic2 ≃ ⨂^r (C.pr w w) ⊗ ⨂^6 (C.pr t (t*w⁻¹))`,
  `C = (wData W).cover`, `w = (wOmega W).w = 1`.
- `wRR12Vec W G G' hGG hG'G`: the same for actual rank-`n` bundles `E_G` (B's `vbun`).
- `wThetaMono W hs`; `wLamMono W : λ(𝒪)_C ≃ rrLamO (weierstrassData W)` (`modelIso`).

Worker D (MG1, `Deligne/MonogenicOmega.lean`, namespace `ArithCoh.Deligne.Mgc.MonoData`),
**general** on monogenic covers `D : MonoData R`:
- `D.cover : P1Cover R`; `D.omega w hw : RR.P1C.OmegaData D.cover` (`hw : w = x^{mn−2}`).
- `D.rr12Mono w hw t r μ : ⨂^12 λE ⊗ ⨂^12 ic2 ≃ ⨂^r (C.pr w w) ⊗ ⨂^6 (C.pr t (t*w⁻¹))`,
  `C = D.cover`; Mumford `μ` is the only hypothesis.
- `D.thetaMono w hw hs μ : ⨂^4 ((λS⊗λS)⊗λ𝒪) ≃ R`.
- `D.theta_trace z` (MG3): `Θ(∂F₁ · z) = x^{-mn} Tr(z)`; `Mgc.trace_eq_ell` (Euler).
- `D.theta_trace0 z` (MG4): `Θ(∂F₀ · z) = Tr(z)`; `wRes_eq_theta` (MG4): `η ↔ Θ dz`.
- `D.bc S`, `D.bcIso0/1/01 S`, `D.bc_rho0/1` (MG5): base change of monogenic covers.
- `hypRR12 g f hf t r μ`, `hypTheta g f hf hs μ`, `hypThetaOdd h f hf μ` (MG6): hyperelliptic
  curves of every genus; Mumford `μ` is the only hypothesis (not constructed for `g ≥ 2`).
- `Mgc.CoverIso`, `CoverIso.lamIso`, `CoverIso.prIso`, `MonoData.bcCoverIso` (MG7): transport of
  `λ(L_u)` and `⟨L_a, L_t⟩` along isomorphisms of covers.

Worker A (RR7, `Deligne/RRSelf.lean`), instance `ℙ¹_R`:
- `rr12P1Line R t r : ⨂^12 λE ⊗ ⨂^12 ic2 ≃ ⨂^r ⟨ω,ω⟩ ⊗ ⨂^6 ⟨L_t, L_t ω⁻¹⟩`, no hypotheses.
- `thetaP1Line R : ⨂^4 ((λθ⊗λθ)⊗λ𝒪) ≃ R`, no hypotheses.

Worker A (RR6, `Deligne/RROmega.lean`):
- `rr12Omega Ω t r μ : ⨂^12 λE ⊗ ⨂^12 ic2 ≃ ⨂^r (C.pr Ω.w Ω.w) ⊗ ⨂^6 (C.pr t (t*Ω.w⁻¹))`.
  `Ω : OmegaData C` defines `ω` as the trace dual; Mumford `μ` is the only remaining
  hypothesis.
- `thetaOmega Ω hw μ : ⨂^4 ((λS⊗λS)⊗λ𝒪) ≃ R`.
- `traceDualOf_pairing`: the Serre duality used is the one induced by `Res ∘ Tr`.

Worker A (RR5, `Deligne/RRSerre.lean`):
- `rr12Trace C TL TO r μ`: `rr12P1` with Serre duality proved from local trace duality
  (`TL : TraceDual C w t`, `TO : TraceDual C w 1`).
- `thetaTrace C hw TS TO μ`: the theta form on the same inputs.

Worker A (RR4, `Deligne/RRPair.lean`, namespace `RR.P1C`):
- `var2Pr C serreL serreO : Hom(λ𝒪, λL_t)^{⊗2} ≃ C.pr t (t * w⁻¹)`, i.e. (7.5.1) in Deligne's
  pairing, with `ω = L_w` chart-trivial.
- `rr12P1 C serreL serreO r μ : ⨂^12 λE ⊗ ⨂^12 ic2 ≃ ⨂^r (C.pr w w) ⊗ ⨂^6 (C.pr t (t*w⁻¹))`.
  This is the recommended consumer form.
- `thetaMumfordSerre C hw serreS serreO μ : ⨂^4 ((λS⊗λS)⊗λ𝒪) ≃ R`.

Worker A (RR3, `Deligne/RRNat.lean`):
- `rr12_nat fE fD μ ν ν' hν`: naturality of `rr12` in `E`; `ic2Map fE fD` is the
  functoriality map of `ic2`.

The analytic side should use the product form `rr12`. Its log-norm identity is
`12·log‖λE‖ + 12·log‖Ic²‖ = r·log‖W‖ + 6·log‖P‖`. No base-change lemma has landed yet.

## Results that inherit the model-dependent sign (found in D3d-2a)

D3d-2a (`stepW_extend`) shows that a divisor step `λ(M) ≃ λ(M(−D)) ⊗ det V` built from
fibre-product models with the window of `M(−D)`'s model changes by `(−1)^{l·deg D}` when that
window grows by `l` columns. With `n` the window size (degree-1 rank) of the model of `M(−D)`,
the normalized step `(−1)^{n·deg D}·step` (`GDiv.stepN`) is model-independent.

Each result below is built on a step of this kind: `GDiv.step`, D4b-1's
`twoChart_detDivisor`, or D4c-4's `divisorDetOfModels`. Each is therefore
**canonical up to `(−1)^{n·deg D}` (one factor per divisor step used, with `n` the window size
of the sub-bundle's model); restate via `stepN`**. The restatements are part of D3d-3.

| Milestone | File | Declarations | Steps used |
|---|---|---|---|
| D4b-1 | `TwoChart.lean` | `twoChart_detDivisor` | one step `M(−D) → M` (window of `M(−D)`). **Open (deprioritized 2026-10-28)**: not restated; used only by `p1DivisorDet`, whose (7.5.1) is sign-free (`p1Var2GenN_eq`) |
| D4c-1 | `P1Var2.lean` | `p1DivisorDet`, `p1Var2Gen`, `p1Var2` | `twoChart_detDivisor` for `𝒪 → 𝒪(d·[0])` and for `ω → ω(d·[0])`. **Restated (D3d-4a)**: with normalized steps the sign is `+1` (`p1Var2GenN_eq`) |
| D4c-4 | `DivisorModel.lean` | `divisorDetOfModels` | one step, for arbitrary models. **Restated (D3d-3b)**: `(−1)^{n·deg D}·divisorDetOfModels`, `n = rank Q¹`, is model-independent (`divisorDetOfModels_canon`) |
| D4c-4 | `WeierstrassVar2.lean` | `wDivL`, `wDivω`, `wVar2` | `divisorDetOfModels` along `zDiv m`. **Restated (D3d-4a)**: with normalized steps the sign is `+1` (`wVar2N_eq`) |
| D4e-1 | `GeneralVar2.lean` | `var2OfSerreData`, `var2OfP1Transfer`, `wVar2General` | `divisorDetOfModels` (two steps). **Restated (D3d-4a)**: `var2OfSerreDataN = (−1)^{(a+b)·deg D}·var2OfSerreData` (`var2OfSerreDataN_eq`) |
| D3b-1 | `DetPairing.lean` | `divStep`, `pairDetDivisor`, `pairDetAdd`, `pairDetAddLeft`, `pairDetDiff`, `pairDetTwoCharts` | `divisorDetOfModels` (`divStep`), two to eight steps. **Restated (D3d-4b)** for `divStep` (`divStepN`, `divStepN_remodel_equiv`) and `pairDetDivisor` (`pairDetDivisorN_eq`: sign `(−1)^{(n_M+n_𝒪)·deg D}`; `pairDetDivisorN_remodel`: model-independent). The cube and its corollaries: open |
| D4f-1 | `Var2Structure.lean` | `mPairMul` (pairing side of (7.6.1)) | `pairDetDivisor`. **Open (deprioritized 2026-10-28)**: not restated |
| D3b-2 | `GenDivisor.lean` | `GDiv.step`, `pairDetGDiv`, `pairDetAddGen`, `pairDetDiffGen`, `pairDetBiadd` | `GDiv.step`. **Open (deprioritized 2026-10-28)**: `GDiv.remodel`, `stepN_remodel` drafted in scratch, not promoted (instance-path timeouts; to be redone at the equivalence level) |
| D3c-2 | `MovingLemma.lean` | `biaddOfSection`, `biadd` | `pairDetBiadd` (twelve steps). **Superseded** by D3d-3's `canonBiadd`, which uses only `stepN` and is presentation-independent; not compared with `biaddOfSection`. **Open (deprioritized 2026-10-28)**: comparison with `canonBiadd` not done; downstream work uses `canonBiadd` |

| RR1–RR4 | `RRChart.lean`, `RRDiff.lean`, `RRPair.lean` | `nuChart`, `nuChartDiff`, `rr12Chart`, `rr12ChartDiff` (through `var2OfSerreData` → `divisorDetOfModels` → `detDivisor` → `detSES`); `var2Pr`, `rr12P1` (through `canonBiadd` → `GDiv.step` → `detSES`) | `detSES`. **Worker B's VB1 finding:** `detSES` is natural only up to `(−1)^{q''₁p'₀ + q'₀p''₁}`; `detSESK` is strictly natural. The isomorphisms themselves are unaffected. **Naturality is affected:** `rr12_nat` takes compatibility of `ν` with `fD` as a hypothesis (`hν`). Supplying `hν` geometrically for these `ν` must go through `detSESK` or carry that sign. Ic² additivity (9.7.9) will use `detSESK` |

Not affected:
- the determinant-side (7.6) maps `mDetMul` and `mDetDual`, which use no divisor step;
- Serre duality (`SerreData.det`, `p1BundleSerreDet`);
- D3d-1 (`cubeNorm_eq_frames`, `frames_indep`).

## D1a details (2026-10-28): determinants of finite projective modules

Everything here is over an arbitrary commutative ring `R`; no freeness or locality is assumed.

- **Definition.** `HasRank P n` says `rankAtStalk P p = n` for all primes `p`, and
  `det P n := ⋀[R]^n P`.
  - `hasRank_exteriorPower`: `⋀^k P` has rank `C(n, k)`.
  - `subsingleton_exteriorPower_of_lt`: `⋀^k P = 0` for `k > n`.
  - `hasRank_det`: `det P n` is a line bundle (rank 1).
- **Base change of exterior powers.** `extBCEquiv : S ⊗[R] ⋀[R]^n M ≃ ⋀[S]^n (S ⊗[R] M)` for `M`
  finite projective, with naturality (`extBC_naturality`).
  - It is proved first for free modules (bases) and then for retracts.
- **Multiplicativity.** Let `0 → A → B → C → 0` be exact (`ShortExact i π`), with `A` and `C`
  finite projective of ranks `a` and `c`, and let `σ` be any section.
  - `detMul i a c σ : ⋀^a A ⊗ ⋀^c C → ⋀^{a+c} B` sends `α ⊗ γ` to `(⋀i)α ∧ (⋀σ)γ`.
  - `detMul_indep`: it does not depend on `σ`. The key lemma `wedge_map_indep` says that
    `(⋀i)α ∧ (⋀g')γ = (⋀i)α ∧ (⋀g)γ` when `g' − g` takes values in `i(A)`. This holds because
    `(⋀i)α ∧ i(z)` lies in the image of `⋀^{a+1}A = 0`, and degree-one elements anticommute.
  - `detMul_surjective`: the products `ιMulti(i∘u)·ιMulti(σ∘w)` of total degree `m` span a
    module containing every `ιMulti` of degree `m`. Mixed degrees `(k, l) ≠ (a, c)` with
    `k + l = a + c` vanish because `⋀^{>a}A = 0` or `⋀^{>c}C = 0`.
  - `bijective_of_surjective_of_rankAtStalk`: a surjection between finite projective modules
    with equal rank functions is bijective. The kernel splits off and has rank 0.
  - `detMulEquiv : det A ⊗ det C ≃ det B`. By `detMulEquiv_apply_eq`, it can be computed with any
    section.
- **Compatibilities.**
  - `detMulEquiv_natural`: naturality for isomorphisms of short exact sequences.
  - `detMul_assoc`: for `A ⊂ B ⊂ D` with `C = B/A`, `F = D/A` and `E = D/B`, the two composites
    `det A ⊗ det C ⊗ det E → det D` agree. This holds for any choice of sections, and the
    equality is stated in `ExteriorAlgebra R D` to absorb `a + (c + e) = (a + c) + e`.
  - `ShortExact.baseChange`, `HasRank.baseChange` and `detMulEquiv_baseChange`: base change along
    any `R → S`, through `extBCR` (`extBCR_map`, `extBCR_wedge`).
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D1a_detMul.txt`: 25 axiom
  reports, all `[propext, Classical.choice, Quot.sound]`; the source scan is clean.

## D1b details (2026-10-28): two-term perfect complexes and quasi-isomorphisms

Here `R` is any nontrivial commutative ring. A two-term complex is `d : P⁰ → P¹` with `P⁰`, `P¹`
finite projective of constant ranks `p₀`, `p₁`.

- **Lines.** `invertible_of_hasRank_one` shows that a finite projective module of rank 1 is
  `Module.Invertible`. The proof is global:
  - `⋀² L = 0` gives `f x • y = f y • x`;
  - a dual basis then gives injectivity of `Lᵛ ⊗ L → R`;
  - `1 − t` is idempotent and nilpotent, so `t = 1`, which gives surjectivity.
- **Determinant.** `detCx P = Hom(det P¹, det P⁰) ≅ det P⁰ ⊗ (det P¹)⁻¹`, in the cohomological
  indexing.
- **Quasi-isomorphisms.** `IsQIso d d' f₀ f₁` says that the cone `0 → P⁰ → P¹ × Q⁰ → Q¹ → 0` is
  exact. This forces `f₁ d = d' f₀` (`IsQIso.comm`), and `IsQIso.comp` shows that composites are
  again quasi-isomorphisms.
- **The cone isomorphism.** `conePhi : det Q¹ ⊗ det P⁰ ≃ det P¹ ⊗ det Q⁰` combines the
  multiplicativity of the cone with that of the split sequence. In `⋀(P¹ × Q⁰)` it is
  characterized by `inl γ ∧ inr δ = σβ ∧ coneIn α` for any section `σ` (`conePhi_spec`).
- **The determinant of a quasi-isomorphism.**
  - `pushQ` cancels the invertible lines (`lTE`), with characterization `pushQ_spec` and
    uniqueness `pushQ_unique`.
  - `detQ = (-1)^{q₀(p₀+1)} • pushQ` is strictly functorial: `detQ_comp`, `detQ_id`.
  - `detQ_homotopy`: homotopic maps give the same `detQ`. The proof uses the unipotent
    automorphism `(y, q) ↦ (y, q − h y)`.
  - `detQ_iso`: for an isomorphism of complexes, `detQ φ = ⋀f₀ ∘ φ ∘ (⋀f₁)⁻¹`.
- **Composition** (`TwoTermComp.lean`).
  - `conePhi_cocycle` relates the three cone isomorphisms, with sign
    `(-1)^{p₀q₁+p₀s₁+q₀+s₀q₀}`.
  - It is proved in `⋀(P¹ × Q⁰ × S⁰)`. One top-degree element is evaluated in two ways, using
    explicit sections, three vanishing steps and graded commutativity.
  - `comp_of_cocycle` is an abstract lemma for lines that turns the cocycle into the composition
    law. The rank sign then makes `detQ` strict.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D1b_twoTerm.txt`: 25 axiom
  reports, all `[propext, Classical.choice, Quot.sound]`; the source scan is clean.

### Reuse survey for D1 (main and `codex/drr-branch`)

- **Reused, unchanged.** `FiniteHermitian/{DeterminantLine,DeterminantMap,AcyclicTransport,AcyclicNaturality}.lean`
  (canonical two-term lines over `ℂ` with Hermitian norms). The copies on this branch are
  byte-identical to `main` and build at this pin. `Deligne/HermitianCompare.lean` identifies
  them with the general lines:
  - `toDetCx : DetLine n m V W ≃ detCx`;
  - `toDetCx_detLineMap`: their transport `detLineMap` is `detQ` of the isomorphism of complexes;
  - `acyclicContraction_eq`: their `acyclicContraction` is the ring-level trivialization
    `acyclicDet`.

  So the metric results there apply to these lines; nothing in them was rebuilt.
- **Not duplicated.**
  - `DRR/LambdaClass.lean`, `DRR/ModuleDet.lean` and `DRR/Divisor/NormMultiplicative.lean` work
    in `Pic R` over Dedekind domains (Steinitz classes). `Deligne/PicClass.lean` derives the
    analogous class identities from the canonical isomorphisms, over any ring: `pic_det_exact`
    (compare `stClass_exact`) and `pic_det_cone` (compare `stClass_cone` and
    `lambdaClass_eq_of_qiso`).
  - The identification `Pic.mk (det P) = stClass P` is **open**, since it is not cheap.
- **Surveyed, not reused.** `codex/drr-branch`, `DRR/InsertionMaps/ExactRowDeterminantCore.lean`
  and the `original-extension-core-20261017` cores. These are lattice-level determinant scalars
  (`rowScalar`) of exact rows over a fraction field, with section independence on the generic
  fibre. They are a different framework, and D1a/D1b prove section independence at the ring
  level.

## D1c details (2026-10-28): models, independence of the model, base change

- **Models.** `C = (C⁰ → C¹)` is an arbitrary two-term complex. A model is a two-term perfect
  complex `K` with a quasi-isomorphism `u : K → C`.
  - `IsQIso.of_homotopy`: being a quasi-isomorphism is homotopy invariant.
  - `IsQIso.of_comp`: two out of three.
- **Lifts.**
  - `exists_lift` (needs `P¹` projective): a model lifts along any other model up to homotopy.
    `Q⁰` is identified with the kernel of the cone map (`coneKerEquiv`).
  - `lift_homotopic`: two lifts are homotopic.
  - `IsLift.isQIso`: a lift is a quasi-isomorphism.
- **The canonical isomorphism.** `modelIso : detCx K ≃ detCx K'` is `detQ` of any lift
  (`modelIso_eq`), with `modelIso_self` and the cocycle `modelIso_trans`. So `det C` is well
  defined independently of the model.
- **Base change.**
  - `bcAlg`: the map `⋀_R → ⋀_S` induced by an `R`-linear map.
  - `IsQIso.baseChange`: the cone of perfect complexes splits, so it stays exact.
  - `bcDet`, characterized by `bcDet φ (extBCR γ) = extBCR (φ γ)`.
  - `conePhi_baseChange`, `pushQ_baseChange`, `detQ_baseChange`.
  - `modelIso_baseChange`, for universal models: those that stay quasi-isomorphisms after
    base change.
- **Cohomology model.** `cohModel_isQIso`: when `H¹` has a section `s : H¹ → C¹`,
  `(H⁰ →0 H¹) → C` is a quasi-isomorphism. So `det C ≅ det H⁰ ⊗ (det H¹)⁻¹` when the cohomology
  is finite projective.
- **Regression.** `weierstrass_cohModel_isQIso`: the Weierstrass Čech complex `cechD W` of `𝒪`,
  over any nontrivial ring, has this perfect model. `H⁰` and `H¹` are free of rank 1.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D1c_models.txt`: 22 axiom
  reports. Twenty are `[propext, Classical.choice, Quot.sound]` and two are
  `[propext, Quot.sound]`; the source scan is clean.

Still open in D1:
- **Existence of universal perfect models for proper flat `f`.** This is coherence and
  flatness of `Rf_*`. Here `det Rf_*` is defined from a given universal model of a given Čech
  complex.
- Bounded perfect complexes of length > 2, which are not needed for curves.
- The graded-line formalism with the commutativity sign `(-1)^{ac}` (this belongs with D2).

## D2 details (2026-10-28): Picard categories and `det` as a determinant functor

- **Picard categories and graded lines** (`GradedLine.lean`).
  - `IsPicard C` says that `C` is a monoidal groupoid in which every object has a tensor inverse.
    Commutativity is Mathlib's `SymmetricCategory`.
  - `GrLine R` consists of pairs `(a, L)` with `a : ℤ` and `L` an invertible module.
    - Its monoidal structure is induced from `ModuleCat R` (`Monoidal.induced`).
    - Its braiding is the Koszul rule `ℓ ⊗ m ↦ (-1)^{ab} m ⊗ ℓ`. The hexagons and the symmetry
      are proved elementwise.
  - `GrLine.isPicard`: every object is invertible, with inverse `(-a, Lᵛ)`.
  - `GrLine.epsilon`: the symmetry of `X ⊗ X` is `(-1)^a`, as in Deligne 4.1.
  - Degrees are constant integers. On a disconnected base they would be locally constant.
- **`det` as a determinant functor** (`DetFunctor.lean`). Here `[A] = (rk A, ⋀^{rk} A)`.
  - Functoriality: `detGrMap` (`_refl`, `_trans`).
  - 4.3(a): `sigma h : [B] ≅ [A] ⊗ [C]`, natural for isomorphisms of exact sequences
    (`sigma_natural`).
  - 4.3(b)/(c): `zeroGr : [0] ≅ 𝟙`, with `sigma_right` and `sigma_left`.
  - 4.3(d): associativity for a two-step filtration (`sigma_assoc`).
  - (4.3.1): for `A' × A''` the two sequences differ by the Koszul symmetry (`sigma_comm`).
  - 4.9: `det(-1) = (-1)^{rk}`, which is `ε` (`detGrMap_neg`).
- **Lemma 4.8** (`Lemma48.lean`, `lemma_4_8`).
  - For a commutative `3 × 3` diagram of finite projective modules with exact rows and columns,
    the two isomorphisms `[X] ≅ ⊗[X_i^j]` differ by the interchange `tensorμ`.
  - Proof: the sections are chosen adapted to the diagram, using a common lift `X₂² → X` (a
    projective lift through `X → X₂ ×_{X₂²} X²`). Then the two wedge expressions differ only by
    swapping the middle factors.
- **Open in D2** (as of D2a, resolved in D2b below). The universal Picard category `V(A)` was
  not yet constructed.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D2_picard.txt`: 13 axiom
  reports, 12 of them `[propext, Classical.choice, Quot.sound]` and one `[propext]`; the source
  scan is clean.

## D2b details (2026-10-28): locally constant degrees; the universal category `V(Vect)`

- **Locally constant degrees** (`LocSign.lean`).
  - Degrees are `LocDeg R = LocallyConstant (Spec R) ℤ`, which is Deligne's `Γ(S, ℤ)`.
  - The Koszul sign `(-1)^d` is the unit `sgn d = 1 − 2e`, where `e` is the idempotent of the
    clopen set `{d odd}` (Mathlib's idempotent–clopen correspondence).
  - Lemmas: `sgn_add`, `sgn_congr`, `sgn_const`, `sgn_mul_self` and `sgn_sq`.
  - `GrLine` now uses locally constant degrees, with Koszul braiding `sgn (a b)`, and
    `GrLine.epsilon` gives `ε((a, L)) = sgn a`. D1/D2 determinants have constant degree.
- **Determinant functors** (`DetData.lean`).
  - `FPModN R n` bundles a finite projective module of constant rank `n`; these make up
    `Vect(Spec R)`, graded by rank.
  - `DetData R P` is Deligne's system 4.3 for a braided monoidal `P`: functor, (a), (b)/(c), (d)
    and (4.3.1).
  - `detData : DetData R (GrLine R)` packages D2.
- **`V(Vect)`** (`VirtualObjects.lean`), following Mathlib's free monoidal category.
  - **Construction.**
    - Objects (`VObj`): formal tensor products of `[A]`, formal inverses `dual A`, and the unit.
    - Morphisms: formal composites of identities, inverses, associators, unitors, braidings,
      `ev`, `[e]`, `{Σ}` and `[0] → 1`.
    - These are taken modulo the axioms of a symmetric monoidal groupoid together with 4.3
      (`Rel`).
  - **Structure.** `VObj R` is a `SymmetricCategory` groupoid and every object is invertible
    (`isPicardV`). `genData` is its tautological determinant functor.
  - **Existence.** `lift D : V ⥤ P`, for any determinant functor into a commutative Picard
    category. It is a strict braided monoidal functor, with `lift D [A] = D.obj A`, and it sends
    `[e]`, `{Σ}` and `[0] → 1` to `D.map`, `D.sig` and `D.zero`.
  - **Uniqueness** (`lift_unique`). A functor that agrees with `lift D` on objects, is strictly
    compatible with the monoidal and braided structure, and agrees on the generators equals
    `lift D`.
  - **`det` on virtual objects.** `detV = lift detData : V(Vect) ⥤ GrLine R` has
    `detV [A] = (rk A, ⋀^{rk} A)`.
  - **Scope.** This is the categorical description 4.3 of `V`. The topological description 4.2
    (loops in `BQA`) is not formalized, and neither is uniqueness up to natural isomorphism
    (the full 2-categorical universal property). Only uniqueness among strict functors is
    proved.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D2b_virtual.txt`: 16 axiom
  reports, all `[propext, Classical.choice, Quot.sound]`; the source scan is clean.

## D1d details (2026-10-28): universal perfect models (Mumford's lemma, two-term case)

- **Flatness.**
  - `flat_prod`: products of flat modules are flat.
  - `flat_of_shortExact`: the kernel of a surjection of flat modules is flat. This uses Mathlib's
    `lTensor_injective_of_exact_of_flat`.
- **Universality.**
  - `ShortExact.baseChange_of_flat`: a short exact sequence with flat cokernel stays exact after
    base change.
  - `IsQIso.baseChange_of_flat`: a quasi-isomorphism `K → C` with `C¹` flat stays one after every
    base change, so models of flat complexes are universal.
- **Mumford's lemma, two-term case** (`exists_universal_model`).
  - Setting: `R` noetherian with connected `Spec R`, and `C = (C⁰ → C¹)` with flat terms and
    finitely generated `H⁰` and `H¹`.
  - Construction: lift generators of `H¹` to `f : R^n → C¹` and take `P⁰ = ker(R^n × C⁰ → C¹)`,
    the fibre product.
  - `P⁰` is flat (`flat_of_shortExact`) and finite (from `H⁰` and noetherianity), hence finitely
    presented and projective. It has constant rank because the rank is locally constant and
    `Spec R` is connected.
  - Conclusion: `(P⁰ → R^n) → C` is a quasi-isomorphism, and remains one after every base
    change.
- **`det` of flat complexes.** `modelIso_baseChange_flat`: the canonical isomorphism between the
  determinants of any two models of a flat complex commutes with every base change. Together
  with `modelIso_self` and `modelIso_trans`, this gives `det Rf_*` from any universal model,
  independently of the model and compatibly with base change.
- **Regression.** `weierstrass_cohModel_universal`: the Weierstrass cohomology model is universal.
- **Still open (the geometric half of the D1 gap; D4 and D5 need it for general curves, so it
  will be taken up again no later than the start of D4).**
  1. *Flat Čech terms and finitely generated cohomology.* For a proper flat curve `X → Spec R`
     with a finite affine cover, the Čech complex of an `R`-flat quasi-coherent sheaf has flat
     terms, and its cohomology is finitely generated (coherence of `Rf_*`). It is proved only
     for the Weierstrass family.
  2. *Disconnected-base splitting.* `exists_universal_model` assumes `Spec R` is connected, so
     that `P⁰` has constant rank. For a general noetherian `R`, one must split `R` along the
     finitely many clopen pieces where the rank is constant, using the idempotents of
     `LocSign`/`LocDeg`. One must then glue the resulting models and determinants with
     locally constant degrees. This step is not formalized.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D1d_universal.txt`: 11 axiom
  reports, all `[propext, Classical.choice, Quot.sound]`; the source scan is clean.

## D3 details (2026-10-28): norms, `⟨𝒪(D), M⟩`, Weil reciprocity on `ℙ¹_S` (Deligne §6)

Everything here is over an arbitrary commutative ring `R` (`S = Spec R`).

- **The norm of a finite locally free algebra** (`Deligne/Norm.lean`). Let `A` be finite
  projective of constant rank `n` over `R`.
  - `detEnd hP φ`: the scalar of `⋀ⁿφ` on the D1 line `det P`. It satisfies `detEnd_comp`,
    `detEnd_smul_id` (`rⁿ`), and `detEnd_eq_det` (equal to Mathlib's `LinearMap.det` for free
    `P`).
  - `detMulEquiv_natural_end`: `detMulEquiv` is natural for arbitrary endomorphisms of short
    exact sequences, not only isomorphisms. The proof uses D1a's `wedge_map_indep`.
  - `detEnd_shortExact`: `det(f_B) = det(f_A) det(f_C)`.
  - `Nm hA a := detEnd (a·)`, with:
    - multiplicativity (`Nm_mul`), `Nm(r) = rⁿ`, and `Nm_isUnit`;
    - `Nm_eq_algebraNorm`: equality with `Algebra.norm` for free `A`;
    - `Nm_baseChange`: `Nm_{S⊗A/S}(1 ⊗ a) = Nm(a)`.
  - The norm line `N_{A/R}(M) := Hom_R(det A, det M)` (D1's `detCx M A n n`) and the section
    `N(m) := ⋀ⁿ(a ↦ a·m)`:
    - the norm rule `normOf_smul : N(a·m) = Nm(a)·N(m)`;
    - functoriality `normMap_normOf`;
    - `normLine_invertible`: `N(M)` is a line;
    - frames: `normFrameEquiv : R ≃ N(M)`, `1 ↦ N(τ 1)`, and `normOf_frame_change`, which says
      two generators differ by `Nm` of a unit;
    - base change: `bcDet_normOf`.
  - **Multiplicativity in `M`.** `normTensor : N(M) ⊗ N(M') ≃ N(M ⊗_A M')` sends
    `N(m) ⊗ N(m') ↦ N(m ⊗ m')` for **all** `m`, `m'` (`normTensor_normOf`). Hence it does not
    depend on the frames used to define it (`normTensor_indep`).
- **Relative divisors and `⟨𝒪(D), M⟩`** (`Deligne/RelDivisor.lean`).
  - `EffDiv R B`: `D = V(f)` in an affine chart `Spec B`, with `f` a non-zero-divisor and
    `B/(f)` finite projective of constant rank `deg D` over `R`. This is a relative effective
    Cartier divisor finite locally free over `S`.
  - `nm D h = N_{D/S}(h)`.
  - `addSES`: the sequence `0 → B/(f') → B/(ff') → B/(f) → 0` is exact. Hence `D + D'` is
    again such a divisor.
  - **`nm_add`**: `N_{D+D'}(h) = N_D(h) · N_{D'}(h)`, via `detEnd_shortExact`.
  - `pairing D M := N_{𝒪_D/R}(𝒪_D ⊗_B M)`: this is `⟨𝒪(D), M⟩` in the norm convention, so
    (6.1.3) `⟨𝒪(D), M⟩ ≅ N_{D/S}(M)` holds by definition. Its symbol `pairingOf D m = ⟨1, m⟩`
    satisfies the norm rule `pairingOf_smul`.
  - **`pairingAdd`**: `⟨𝒪(D), M⟩ ⊗ ⟨𝒪(D'), M⟩ ≃ ⟨𝒪(D+D'), M⟩` sends `⟨1,m⟩ ⊗ ⟨1,m⟩ ↦ ⟨1,m⟩`
    for every `m` (`pairingAdd_pairingOf`). Hence it does not depend on the frame
    (`pairingAdd_indep`).
  - Together with `normTensor` (additivity in the second slot, on `𝒪_D`-modules), this is the
    biadditivity of §6.2 for divisors finite over `S`.
- **`ℙ¹_S` over any base** (`Deligne/ProjectiveLine.lean`).
  - `EffDiv.ofMonic f`: the divisor `V(f) ⊂ 𝔸¹_S` of a monic `f`.
  - **`nm_ofMonic_eq_resultant`**: `N_{V(f)/S}(g) = Res(f, g)`. The proof uses Mathlib's
    resultant induction principle and reduces to a split `f` over a field. There
    `nm_prod_X_sub_C` (from `nm_add` and `N_{V(X−a)}(g) = g(a)`) and `resultant_eq_prod_eval`
    agree.
  - **`weil_reciprocity`**: `N_{V(f)}(g) = (−1)^{deg f · deg g} N_{V(g)}(f)`. The sign is the
    tame symbol at `∞`. No disjointness is needed.
  - `nm_baseChange`: compatibility with base change.
  - **`effTrans_symbol`**: Deligne's (6.1.2), `⟨χℓ, m⟩ = χ(div m)⟨ℓ, m⟩` for `χ = f'/f`, in
    cross-multiplied form and for every `m`. Here `effTrans` sends `⟨f, 1⟩ ↦ ⟨f', 1⟩`.
  - **`symmetry_sign`** (§6.2): `N_{V(f')}(f) = (−1)^d N_{V(f)}(f')` for `f`, `f'` of degree
    `d`. Thus the symmetry `⟨ℓ, ℓ'⟩ ↦ ⟨ℓ', ℓ⟩` of `⟨L, L⟩` is `(−1)^{deg L}`.
- **Reused versus new.**
  - Reused: D1's `det`, `endLineEquiv`, `invertible_of_hasRank_one`, `detMulEquiv`,
    `wedge_map_indep`, `bcDet`, `extBCR_map` and `HasRank.baseChange`. From Mathlib: the
    resultant API, `Algebra.norm`, `AdjoinRoot.powerBasis'`, `Module.Invertible.rTensorEquiv`.
  - Generalized from the free, Weierstrass-specific versions:
    - `UniversalWeierstrass/NormLine.lean` (`normOf_smul`);
    - `DivisorNorm.lean` (`norm_mul_divisor` becomes `nm_add`);
    - `Deligne.lean` (`pairingOf_smul`);
    - `EffectiveSymbols.lean` (`effTrans_symbol`).

    The Weierstrass `WeilReciprocity.lean` remains the reciprocity for that family.
  - Not used: main's class-level `DRR/Divisor/NormLine.lean`, which works with classes in `Pic`.
- **Open.**
  - Symbols and Weil reciprocity for general proper flat curves over `S`. Here they are proved
    for `ℙ¹_S` and the Weierstrass family.
  - Divisors not contained in one affine chart, and gluing over charts.
  - `⟨L, M⟩` for arbitrary `L` by Deligne's generators and relations, together with its
    independence of the choice of sections.

  These need the geometric input that is still missing from D1 (see D1d): flat Čech terms,
  finitely generated cohomology, and the disconnected-base splitting.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3_norms.txt`: 28 axiom
  reports, all `[propext, Classical.choice, Quot.sound]`; the source scan is clean.

## D1e details (2026-10-28): the disconnected-base splitting and the geometric input

This closes the two items left open in D1d, except for the parts listed under "Still open".

- **The disconnected-base splitting** (`Deligne/BaseSplitting.lean`, any commutative ring).
  - `rankIdem R P v`: for `P` finitely presented and projective, the idempotent of the clopen
    set `{rank_p P = v}`.
  - `rankValues R P`: the finite set of ranks that occur (`Spec R` is quasi-compact).
  - `rankIdem_mul_of_ne` and `sum_rankIdem`: the rank idempotents form a complete orthogonal
    family.
  - `away_prod_bijective`: for any complete orthogonal family of idempotents,
    `R → ∏ₖ R[1/eₖ]` is bijective.
  - `hasRank_away_rankIdem`: over `R[1/e_v]`, the module `P` has constant rank `v`.
  - **`exists_universal_model_split`**: Mumford's lemma (D1d) over an arbitrary noetherian
    base, with no connectedness assumed. The model `(P⁰ → Rⁿ) → C` is a quasi-isomorphism
    after every base change, and on each piece `R[1/e_v]` of `R ≅ ∏_v R[1/e_v]` it has constant
    ranks `(v, n)`.
  - So `det` of the model, and its independence of the model and its base change (D1c/D1d),
    apply piecewise. The degree `v − n` is the locally constant `LocDeg` of D2b.
  - The glued line `∏_v det_v`, as an invertible `R`-module, is not formalized; it is used
    only piecewise.
- **The geometric input** (`Deligne/CurveCoherence.lean`). This uses `main`'s actual `R`-linear
  Čech complex `cechComplexR φ L 𝔘 : C⁰ → Ž¹` of a line bundle `L` trivialized on a finite
  affine cover. Its cohomology is Mathlib's sheaf cohomology `HR` (`cechComplexR_H0_sheaf`,
  `cechComplexR_H1_sheaf`).
  - Flat Čech terms:
    - `cechC0_flat`: `C⁰` is flat for `X` flat over `Spec R`.
    - `cechC1_flat`: `C¹` is flat for `X` separated and flat. The proof uses `main`'s
      `flat_ΓR_of_flat` and frames `frameC0R`/`frameC1R`.
    - `z1Equiv`: for a cover by two opens, `Ž¹ ≅ L(U₀ ∩ U₁)`. This holds for any abelian sheaf
      with an `R`-action. The proof uses `main`'s `cocycle_diag` and `sres_injective_of_le`.
    - `cechZ1_flat`: hence `Ž¹` is flat.
  - Finitely generated cohomology:
    - `projective_HR_finite`: for `X ⊂ ℙᴺ_R` closed with `R` noetherian, every `Hᵠ(X, L)` is
      finite.
    - `cech_H0_finite` and `cech_H1_finite`.
    - This reuses `main`'s `projective_fp_sheaf_cohomology_finite` (finiteness on projective
      space), `closedImmersion_pushforward_isFinitePresentation`,
      `projectiveSpace_isLocallyNoetherian` and `closedImmersion_sheafH_overBase_linearEquiv`.
      These previously appeared only for the `𝓞_K` curves of `main`.
  - **`curve_universal_model`** and **`curve_universal_model_split`**. Let `X ⊂ ℙᴺ_R` be closed
    and flat over a noetherian `R`, and let `L` be trivialized on two affine opens. Then the
    actual Čech complex of `L` satisfies every hypothesis of Mumford's lemma, with cohomology
    `H⁰(X, L)` and `H¹(X, L)`. Its universal perfect model and its rank splitting are as above.
- **Build fix.** `RequestProject/SheafCohomology/AffineCech.lean` did not compile on this
  branch. The branch had narrowed `Geometry/TwoChartGluing.lean`'s `import Mathlib`, and that
  had been supplying the missing imports. The fix adds the three Mathlib imports
  `AlgebraicGeometry.AffineScheme`, `Morphisms.QuasiSeparated` and `Morphisms.QuasiCompact`, the
  same ones already noted in `Mumford/UniversalWeierstrass/Reuse/AffineCech.lean`. No
  declaration changed. With it, the `BaseLinear`/`ClosedImmersion`/`ProjectiveFiniteness`
  chain builds at this pin.
- **Reused versus new.**
  - Reused: `main`'s Čech complex, Čech-to-sheaf comparisons, flatness of section rings, frames,
    cocycle lemmas, finiteness on projective space and closed-immersion transport; D1d's
    `mumP0`/`mum_isQIso`/`IsQIso.baseChange_of_flat`; Mathlib's idempotent–clopen
    correspondence.
  - New: the splitting, the ring decomposition, `z1Equiv`, the flatness of the Čech terms over
    a general base, and the assembly over a general noetherian base.
- **Still open** (needed for full generality in D4/D5):
  1. Covers by three or more opens. Flatness of `Ž¹` then needs the vanishing
     `Hᵠ(X, L) = 0` for `q ≥ 2` (or a cover by two affines trivializing `L`). Neither is
     available for general relative curves.
  2. Proper curves that are not projective.
  3. The identification of `C ⊗_R S` with the Čech complex of `X ×_R S`, which is scheme-level
     base change. The model is universal for the algebraic base change `C ⊗_R S`.
  4. The glued determinant line over a disconnected base as one invertible `R`-module.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D1e_coherence.txt`: 15 axiom
  reports, all `[propext, Classical.choice, Quot.sound]`; the source scan is clean.

## D4a details (2026-10-28): §7.1–7.2, algebraic core

Everything here is over an arbitrary commutative ring `R`.

- **Transitivity and (7.1.1)** (`Deligne/NormVirtual.lean`).
  - `detEnd_restrictScalars`: for `A` finite free over `R`, `F` finite free over `A`, and
    `v ∈ End_A(F)`, `det_R(v) = Nm_{A/R}(det_A v)`. The proof combines D1's `detEnd`, D3's
    `Nm` and Mathlib's `LinearMap.det_restrictScalars`.
  - **`ner`** (Deligne (7.1.1)): for free `F₀`, `F₁` of rank `r` over `A`, the isomorphism is
    `Hom_R(det_R F₁, det_R F₀) ≃ Hom_R(N(det_A F₁), N(det_A F₀))`.
  - `ner_apply`: it sends `⋀_R u ↦ N(⋀_A u)` for **every** `A`-isomorphism `u : F₁ ≃ F₀`. This
    is Deligne's characterization through the trivializations induced by `F₁ ≃ F₀`.
  - `ner_indep`: so it does not depend on the isomorphism used to build it.
  - `homFrame`: `Hom(L₁, L₀)` is free of rank one on any isomorphism of lines.
- **Short exact sequences of two-term complexes** (`Deligne/ComplexSES.lean`).
  - Line lemmas:
    - `exists_sum_dual_eq_one`, `line_expand`: an invertible module has `Σ ξᵢ(xᵢ) = 1`, and a
      map out of a rank-one module is `Σ ξᵢ(·) φ(xᵢ)`.
    - `homTensorLine`: `Hom(L₁, L₀) ⊗ Hom(L₁', L₀') ≃ Hom(L₁ ⊗ L₁', L₀ ⊗ L₀')` for lines,
      via Mathlib's `homTensorHomMap` and `Module.Invertible.bijective_of_surjective`.
    - `evalLine`: `L ⊗ Hom(L, L') ≃ L'`.
  - **`detSES`**: for a termwise exact sequence `0 → K' → K → K'' → 0` of two-term complexes,
    `det K' ⊗ det K'' ≃ det K`, `φ' ⊗ φ'' ↦ μ⁰ ∘ (φ' ⊗ φ'') ∘ (μ¹)⁻¹`. Here `μⁱ` is D1a's
    `detMulEquiv` in degree `i`.
  - `detSES_tmul` and **`detSES_baseChange`**: compatibility with every base change.
  - `detConc0`: `det(Q → 0) ≃ det Q`.
  - `detRestrict` ((7.1.4) in rank one): `det_R(M|_D) ≃ det_R(𝒪_D) ⊗ ⟨𝒪(D), M⟩`.
  - **`detDivisor`** ((7.2.1) for `𝒪(D)`, on perfect complexes): for a termwise exact sequence
    `0 → K' → K → (M|_D → 0) → 0`, `det K ≃ det K' ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), M⟩)`. Since
    `⟨𝒪(D), 𝒪⟩` is canonically `R` (D3's `pairingFrame` with the identity frame), the ratio of
    the cases `M` and `𝒪` is `⟨𝒪(D), M⟩`.
- **Reconciliation with earlier work** (`Deligne/Reconcile.lean`).
  - D3's `nm_ofMonic_eq_resultant` duplicates the earlier
    `Infrastructure/NormResultant.lean` (`norm_mk_eq_resultant`, Sylvester-map proof), which D3
    should have reused. `nm_ofMonic_eq_resultant'` now derives D3's statement from it, and
    `nm_ofMonic_eq_algebraNorm` identifies the two norms.
  - D3's `normTensor` likewise generalizes the free-case `Infrastructure/NormFunctor.lean`
    (`normTensor`).
- **Reused versus new.**
  - Reused: D1 (`detEnd`, `detMulEquiv`, `detMulEquiv_baseChange`, `bcDet`, `extBCR_induction`,
    `smul_comm_of_rank_one`); D3 (`Nm`, `normMap`, `normLine_invertible`, `invertible_hom`,
    `pairing`); Mathlib (`LinearMap.det_restrictScalars`, `Module.Basis.exteriorPower`,
    `homTensorHomMap`, `exteriorPower.zeroEquiv`).
  - New: transitivity in `detEnd` form, `ner`, `homTensorLine`, `evalLine`, `detSES` and its
    base change, `detDivisor`.
- **Open in D4.**
  1. The geometric realization: Čech complexes of `M(−D) → M → M|_D` forming a termwise exact
     sequence, together with models of exact sequences of flat complexes and the compatibility
     of `detSES` with `modelIso`.
  2. Scheme-level base change of Čech complexes (D1e open item 3).
  3. (7.2.1) for general rank-zero virtual bundles: biadditivity and independence of the
     auxiliary maps `u`, `v`.
  4. Serre duality for relative curves and VAR2 (7.5.1)/(7.6).

  Item 4 needs a relative dualizing sheaf and Serre duality over a general base. These are not
  available on this branch for general curves; `main`'s `PNSerreDuality` covers projective
  space, and `Arith/CodifferentDuality` covers the `𝓞_K` models.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4a_norms_ses.txt`: 16 axiom
  reports, all `[propext, Classical.choice, Quot.sound]`; the source scan is clean.

## D4b-1 details (2026-10-28): two-chart Čech complexes, base change, `M(−D) → M → M|_D`

This covers D4a open items 1 and 2 in Čech form.

- **Two-chart Čech complex** (`Deligne/TwoChart.lean`).
  - `cech2 r₀ r₁ : M(U₀) × M(U₁) → M(U₀₁)`, `(m₀, m₁) ↦ r₁ m₁ − r₀ m₀`.
  - `CurveBridge.lean` identifies `main`'s actual `R`-linear Čech complex of a two-open cover
    with it (`cech_eq_cech2`, through `c0Equiv` and D1e's `z1Equiv`; the identity holds by
    `rfl`).
- **Base change** (`cech2_baseChange`). The Čech complex of the base-changed datum
  `(S ⊗ M(U₀), S ⊗ M(U₁), S ⊗ M(U₀₁))` is the base change of the Čech complex.
  - On affine charts, sections of the pullback over `Uᵢ ×_R S` are `S ⊗_R M(Uᵢ)`. So this is the
    Čech form of `Rf_*` commuting with base change.
  - With D1d's `IsQIso.baseChange_of_flat`, the universal models of D1d/D1e are models of the
    base-changed complex.
  - Not formalized: the scheme-level statement that the glued pullback of the charts is
    `X ×_R S` and carries the pulled-back sheaf.
- **Fibre-product models for a given `f`** (`fpP0`, `fp_isQIso`, `fp_flat`, `fp_finite`,
  `fp_projective`, `exists_fp_gen`). They generalize D1d's Mumford model to any `f : Rⁿ → C¹`
  with `C¹ = im f + im d`.
- **The divisor sequence** (Deligne §7.1). Let `D = V(f) ⊂ U₀` be in the chart ring `A₀`, and
  missing `U₁`.
  - `M(−D)` has Čech data `(ker(M(U₀) → M|_D), M(U₁), M(U₀₁))`.
  - `cechSES0_exact`: `0 → C⁰(M(−D)) → C⁰(M) → M|_D → 0` is exact; in degree one the sequence is
    `0 → M(U₀₁) = M(U₀₁) → 0`.
  - **`fp_ses`**: one `f`, lifting generators of `H¹(M(−D))`, gives models `P'`, `P` of
    `C(M(−D))` and `C(M)` that form a termwise exact sequence `0 → P' → P → (M|_D → 0) → 0`.
  - **`twoChart_detDivisor`**: hence, by D4a's `detDivisor`,
    `det P ≃ det P' ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), M⟩)` on the actual Čech models. This is
    `det Rf_*M ⊗ det Rf_*M(−D)^{-1} ≅ det 𝒪_D ⊗ ⟨𝒪(D), M⟩`.
- **Still open from items 1 and 2.**
  - The sheaf `M(−D)` as an `𝒪_X`-module on the scheme. Here it is used through its Čech data.
  - The module structure of `L(U₀)` over `Γ(U₀, 𝒪)`, needed to apply `fp_ses` to `main`'s
    sections directly.
  - Compatibility of `detDivisor` with `modelIso`, which is independence of the compatible
    models.
  - Scheme-level base change.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4b1_twochart.txt`: 13 axiom
  reports, 12 `[propext, Classical.choice, Quot.sound]` and one `[propext, Quot.sound]`; the
  source scan is clean.

## D4b-2 details (2026-10-28): Serre duality in Čech form; `ℙ¹_R`

- **Dual complexes** (`Deligne/DualComplex.lean`, any commutative ring).
  - `pairingDual_natural`: Mathlib's `pairingDual : ⋀ⁿ(M^∨) → (⋀ⁿ M)^∨` is natural.
  - `pairingDual_bijective_of_basis` and **`pairingDual_bijective`**: it is bijective for free
    and then for all finite projective modules. The general case realizes `P` as a retract of a
    free module and uses naturality.
  - `dualDetEquiv : det(P^∨) ≃ (det P)^∨`, and `transposeEquiv : Hom(L₁, L₀) ≃ Hom(L₀^∨, L₁^∨)`.
  - **`detDual`**: `det(P^∨[−1]) ≃ det P`, for the dual complex with differential `−d^∨`
    (`dualD`).
- **Serre duality in two-chart Čech form** (`Deligne/TwoChartDuality.lean`).
  - Input: line bundles `L` and `L' = ω ⊗ L^{-1}` given by two-chart data, and a residue
    pairing `β : M₀₁ × N₀₁ → R`.
  - The pairing must satisfy the residue theorem on the cover: `β(r₀ m, s₀ n) = 0` and
    `β(r₁ m, s₁ n) = 0`, i.e. forms regular on one chart have no residue.
  - **`phi_chain`**: cup product followed by the residue is a chain map
    `Φ : C(L') → C(L)^∨[−1]`.
  - `dualComp_chain`: composing with the dual of a perfect model `u : P → C(L)` gives a chain map.
  - `IsSerreDuality`: Serre duality is the statement that `u^∨ ∘ Φ` is a quasi-isomorphism.
  - **`serreDet`**: under that hypothesis, `det Rf_* L' ≅ det Rf_* L`, via D1's `detQ` and
    `detDual`. This is the determinant form of Serre duality used in Deligne (7.5).
- **`ℙ¹_R`** (`Deligne/P1Duality.lean`, any ring). This uses `main`'s two-chart Čech complexes
  of `O(n)`; `cechD_eq_cech2` identifies them with `cech2`.
  - `laurentRes`: the residue `Res_{x=0}(c c' dx) = Σ cₖ c'_{−1−k}`.
  - `laurentRes_van0`, `laurentRes_van1`: the residue theorem on the cover for `O(n)`,
    `O(−n−2)`, `ω = O(−2)`.
  - `isQIso_retract`, `p1_model_isQIso`: `main`'s deformation retraction shows that
    `Pₙ = [R^{h⁰} →0 R^{h¹}]` is a model of `Č(O(n))`.
  - `gram0_apply`, `gram1_apply`, `bijective_of_gram`: on these representatives the residue
    pairing has identity Gram matrix.
  - **`p1_isSerreDuality`**: Serre duality holds for `ℙ¹_R` with the residue pairing.
  - **`p1SerreDet`**: `det Rf_* O(−n−2) ≅ det Rf_* O(n)`.
- **Reused versus new.**
  - Reused from `main`: `Geometry/P1Cech`, `P1Laurent` and `P1Cohomology` (`cechD`, `res0`,
    `resInf`, `h0SectionC`, `h1LiftC`, `h0CoordC`, `h1CoordC`, `homotopyC`,
    `cech_deformation_retract`, `h0rank_neg_sub_two`, `h1rank_neg_sub_two`). The residue pairing
    is the two-sided form of `main`'s `resPairC`.
  - Reused from D1: `detQ`, `IsQIso.comp`, `IsQIso.of_comp`, `IsQIso.of_homotopy`,
    `isQIso_of_iso`. From Mathlib: `pairingDual`, `ιMultiDual`, `Module.evalEquiv`.
  - New: bijectivity of `pairingDual` for projective modules, `detDual`, the Čech-form duality
    framework, the `ℙ¹_R` instance.
- **Open.**
  - Serre duality for the Weierstrass family, using the branch's `Omega`/`Adjunction` files.
  - The general two-chart relative curve. A planned route is curves finite locally free over
    `ℙ¹_R`, with `ω_X = Hom(π_* 𝒪_X, ω_{ℙ¹})` and duality pushed down to `ℙ¹_R`; the
    pushforward bundle need not split over a general base.
  - VAR2 (7.5.1)/(7.6).
  - Independence of `twoChart_detDivisor` from the choice of compatible models; this did not
    turn out to be cheap.
  - The ranks of duals of non-free projective models were passed as hypotheses to `serreDet`.
    Resolved in D4b-2a: `hasRank_dual` and `serreDet'`, in `Deligne/DualRank.lean`.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4b2_duality.txt`: 20 axiom
  reports, 19 `[propext, Classical.choice, Quot.sound]` and one `[propext, Quot.sound]`; the
  source scan is clean.

## D4b-2a details (2026-10-28): rank of the dual

`Deligne/DualRank.lean`, over any commutative ring:
- `rankAtStalk_exteriorPower`: `rank_p(⋀ᵏ P) = C(rank_p P, k)`.
- `hasRank_one_of_invertible`: an invertible module has constant rank `1`.
- **`hasRank_dual`**: `P^∨` has constant rank `r` if `P` does. The proof uses
  `⋀ʳ(P^∨) ≅ (⋀ʳ P)^∨`, which is invertible, and `⋀ʳ⁺¹(P^∨) ≅ (⋀ʳ⁺¹ P)^∨ = 0`; then
  `C(s, r) = 1` and `C(s, r+1) = 0` force `s = r`.
- `serreDet'`: `serreDet` without rank hypotheses on the dual model.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4b2a_dualrank.txt`: 4 reports, all
`[propext, Classical.choice, Quot.sound]`; the source scan is clean.

## D4b-2b details (2026-10-28): Serre duality for the Weierstrass family

`Deligne/WeierstrassDuality.lean`, over any nontrivial commutative ring `k`, singular fibres
included.

- `IsQIso.of_comp_left` (general, two-out-of-three): if `f` and `g ∘ f` are
  quasi-isomorphisms and `g` is a chain map, then `g` is a quasi-isomorphism.
- `bijective_of_rank_one_gram`: a Gram map between free rank-one modules that is `1` on
  generators is bijective.
- The residue `wRes c c' = coeffXi(c c')`, the coefficient of `ξ = x²/y` in the overlap monomial
  basis. `wRes_van0` and `wRes_van1` are the residue theorem on the cover `{D₊(Y), D₊(Z)}`. They
  come from the branch's `coeffXi_resY`/`coeffXi_resZ`, since restrictions are ring maps.
- `w_model_isQIso`: D1c's model `[H⁰ →0 H¹]` of the branch's Čech complex, in two-chart form
  (`cechD_swap`).
- **`weierstrass_isSerreDuality`**: Serre duality for `L = 𝒪`, `L' = ω`. The Gram value on the
  generators `(1, 1)` and `ξ` is `coeffXi(ξ) = 1`.
  - `ω` enters through its Čech data in the frame given by the global generator
    `η = (η_Y, −η_Z)`.
  - That this is a global generator is the branch's `omega_trivialization` in
    `Mumford/UniversalWeierstrass/Omega.lean`, with `ω = det T^∨` built from the cotangent
    complex.
- **`weierstrassSerreDet`**: `det Rf_* ω ≅ det Rf_* 𝒪`, via `serreDet'`.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4b2b_weierstrass.txt`: 8
  reports, 7 `[propext, Classical.choice, Quot.sound]` and one `[propext, Quot.sound]`; the
  source scan is clean.
- **Still open.**
  - Duality for `L = 𝒪(n·O)` on the Weierstrass family.
  - General two-chart curves finite and locally free over `ℙ¹_R`, including `ℙ¹` duality with
    vector-bundle coefficients.
  - VAR2 (7.5.1)/(7.6).

## D4b-2c details (2026-10-28): Serre duality data, split bundles on `ℙ¹_R`, transfer

`Deligne/SerreData.lean`, over any commutative ring.

- **`SerreData R`** bundles a full Čech-form Serre duality situation:
  - two-chart data of `L` and `L' = ω ⊗ L^∨`;
  - a residue pairing satisfying the residue theorem on the cover;
  - perfect models of both Čech complexes, with constant ranks;
  - `IsSerreDuality`.

  `SerreData.det` is `det Rf_* L' ≅ det Rf_* L`.
- `IsQIso.prod`: products of quasi-isomorphisms are quasi-isomorphisms.
- **`SerreData.sum`** (`sum_model`, `sum_duality`): Serre duality for direct sums `L₁ ⊕ L₂`. The
  proof transports along shuffles and `Module.dualProdDualEquivDual`.
- **`p1Data n`** packages `O(n)` on `ℙ¹_R` from D4b-2.
- **`splitData n l`**: the split vector bundle `E = O(n) ⊕ ⨁_{m ∈ l} O(m)`, with
  `E^∨ ⊗ ω = ⊕ O(−m−2)`. This is `ℙ¹` Serre duality with vector-bundle coefficients for split
  bundles.
- `splitSerreDet`: `det Rf_*(E^∨ ⊗ ω) ≅ det Rf_* E` for split `E`.
- **`SerreData.transfer`**: Serre duality transfers along isomorphisms of two-chart data (charts
  and overlap) that are compatible with the restriction maps and with the pairing.
  - For a two-chart curve `π : X → ℙ¹_R`, finite over `ℙ¹`, with chart rings over `R[x]`, `R[y]`
    and `R[x^±]`, the Čech data of `L` on `X` are those of `π_* L` on `ℙ¹`.
  - The residue pairing of `X` is `Res ∘ Tr`, with `ω_X = Hom(π_* 𝒪_X, ω_{ℙ¹})`.
  - So when `π_* L` splits in chart frames and the dual data match, `transfer` from `splitData`
    gives Serre duality for `L` on `X`, with the model transported.
- `weierstrassData`: the Weierstrass family `(𝒪, ω)` (D4b-2b), packaged as `SerreData`.
- **Not covered.**
  - Vector bundles on `ℙ¹_R` that do not split in chart frames, which can occur over a general
    base.
  - A route was considered through truncations by pole order. The truncated Čech complexes of
    `E` and `E^∨ ⊗ ω` are exact duals under the residue pairing, but proving the truncations are
    quasi-isomorphic to the full complexes for an arbitrary transition matrix was not done.
  - Formalizing the finite cover `X → ℙ¹` itself, with the trace computation for a specific
    curve such as the Weierstrass `y`-projection. Here it enters only through the hypotheses of
    `transfer`.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4b2c_serredata.txt`: 11
  reports, 9 `[propext, Classical.choice, Quot.sound]` and 2 `[propext, Quot.sound]`; the source
  scan is clean.

## D4c-1 details (2026-10-28): VAR2 (7.5.1) on `ℙ¹_R` for `L = 𝒪(d·[0])`

`Deligne/Var2Lines.lean` and `Deligne/P1Var2.lean`, over any nontrivial commutative ring.

- **`var2Lines`** (any ring, invertible modules) is Deligne's construction of (7.5.1) for
  `L = 𝒪(D)`, as an isomorphism of lines. Its inputs are:
  - the divisor step `λ(L) ≃ λ(𝒪) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), L⟩)`;
  - the divisor step `λ(ω) ≃ λ(ω ⊗ L^{-1}) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), ω⟩)`;
  - Serre duality `λ(ω ⊗ L^{-1}) ≃ λ(L)` and `λ(ω) ≃ λ(𝒪)`.

  Its output is `Hom(λ𝒪, λL)^{⊗2} ≃ Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`, that is,
  `(det Rf_*(L − 𝒪))^{⊗2} ≅ ⟨𝒪(D), L ⊗ ω^{-1}⟩`. It is built from `homCancel`,
  `homSelfTensor` and `homTensorSelf` (Mathlib's `Module.Invertible.rTensorEquiv`) and D3's
  `homInvEquiv`.
- **`p1DivisorDet n m d`** (`m = n − d`) is (7.2.1) on the Laurent models of `ℙ¹_R`:
  `λ(𝒪(n)) ≃ λ(𝒪(m)) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), 𝒪(n)⟩)`, for `D = V(x^d) ⊂ U₀`.
  `λ(𝒪(k))` is the `detCx` of main's Laurent model `(H⁰, H¹)`. The proof:
  - `cechTw_equiv`: the Čech complex of `𝒪(n)(−D)` (D4b-1's `twist0`/`cechTw`, with
    `M(U₀) = R[x]`) is isomorphic to that of `𝒪(n − d)`. The isomorphism is
    `x^d R[x] ≅ R[x]` (`twistE`, using `resD_eq_zero_iff`) together with the shift on the
    overlap (`shiftE`).
  - `laurentP`, `laurentTw` (via D1b's `isQIso_of_iso`; D4c-1 first had a duplicate `isQIso_of_equiv`, removed in D4c-2): main's Laurent model of `𝒪(n − d)` is therefore
    a model of `C(M(−D))`, and its `H¹` lift is the `f` of D4b-1's compatible fibre-product
    models.
  - `fpEquiv`: a model with `P¹ = Rᵏ` is its own fibre product, which gives finiteness,
    projectivity and rank. `fp_ses` and D1a's `ShortExact.finite/projective/hasRank` do the same
    for the model of `C(M)`.
  - D4b-1's `twoChart_detDivisor` gives the divisor isomorphism on the fibre-product models.
    D1c's canonical `modelIso` carries both sides to the Laurent models.
- **`p1Var2 d`** is `var2Lines` with `L = 𝒪(d)`, `ω = 𝒪(−2)` and `ω ⊗ L^{-1} = 𝒪(−2 − d)`. The
  divisor steps are `p1DivisorDet d 0 d` and `p1DivisorDet (−2) (−2−d) d`; the Serre duality
  isomorphisms are D4b-2's `p1SerreDet` at `d` and at `0`. The result is
  `Hom(λ𝒪, λ𝒪(d))^{⊗2} ≃ Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`.
  - Both pairing lines are D3's `pairing (divX d) R[x]`. They are `⟨𝒪(D), M⟩` read through the
    chart frame `e₀` of `M`, which trivializes `M` near `D`. So they are the same `R`-module.
  - The isomorphism is canonical given the frames. `pairingFrame` trivializes each line.
  - `p1Var2Gen` is the same assembly with the twists as variables. This keeps elaboration from
    evaluating `h0rank`/`h1rank` at concrete integers.
- **Reused vs new.**
  - Reused: main's `P1Cech`/`P1Laurent`/`P1Cohomology` (`cechD`, `res0`, `resInf`,
    `h0SectionC`, `h1LiftC`); `p1_model_isQIso`; D1a, D1b and D1c (`ShortExact.*`, `detQ`,
    `IsQIso.comp`, `modelIso`); D3 (`EffDiv.ofMonic`, `pairing`, `pairingFrame`,
    `homInvEquiv`, `invertible_hom`); D4b-1 (`twoChart_detDivisor`, `fp_isQIso`, `fp_ses`);
    D4b-2 (`p1SerreDet`).
  - `Infrastructure/Var2Step.lean` (Weierstrass `var2Up`/`var2Down`) is not used. It works on
    free Weierstrass lines.
  - New: all declarations listed in the audit.
- **Not covered.**
  - (7.5.1) for the Weierstrass family. This needs models of `𝒪(nO)` and their Serre duality
    `λ(𝒪(−nO)) ≃ λ(𝒪(nO))`, which are not yet available.
  - (7.5.1) for divisors other than `d·[0]` on `ℙ¹_R`, and for general `L`.
  - (7.6).
  - Compatibility of `p1Var2` with base change and with adding divisors.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4c1_var2_p1.txt`: 15
  reports, 14 `[propext, Classical.choice, Quot.sound]` and 1 `[propext, Quot.sound]`; both
  commands exit 0; the source scan is clean.

## D4c-2 details (2026-10-28): the UniversalWeierstrass models of `𝒪(±n·O)` in the Deligne framework

`Deligne/WeierstrassTwist.lean`, over any nontrivial commutative ring. No new models: it reuses
the UniversalWeierstrass Čech complexes `dN W n` (`TwistN.lean`, `𝒪(n·O)`) and `dNeg W m`
(`LambdaNeg.lean`, `𝒪(−m·O)`), their free cohomology `H0N/H1N`, `H0Neg/H1Neg`, and the lines
`lam`, `lamNeg`.

- **`detLineEquiv`** (any ring, finite projective modules):
  `Hom(det^∨ F, det^∨ E) ≃ Hom(det E, det F) = detCx F E`. It uses
  `exteriorPower.alternatingMapLinearEquiv` and D4b-2's `transposeEquiv`. So the
  Infrastructure `DetLine` used by every UniversalWeierstrass `λ` is Deligne's `detCx`.
- **Two-chart form.** `cechN_prodComm` and `cechNeg_prodComm` identify `dN` and `dNeg` with D4b-1's
  `cech2`, with `D₊Y`, the chart containing `O`, first (`cechN`, `cechNeg`).
- **Models.** `cohSec` is a section of `C¹ → H¹`, which exists for projective `H¹` by
  projective lifting. With D1c's `cohModel_isQIso` it gives `modelN_isQIso` and
  `modelNeg_isQIso` (for `m ≥ 1`): `H⁰ →0 H¹` is a perfect model of the two-chart complex.
- **`lamEquiv`, `lamNegEquiv`**: the old `λ(𝒪(±n·O))` is canonically `detCx H⁰ H¹`.
- **`lamModelIso`, `lamNegModelIso`**: for **any** perfect model `P` of the Čech complex of
  `𝒪(±n·O)`, D1c's `modelIso` gives `detCx P ≃ λ(𝒪(±n·O))`. This is canonical, independent of the
  lift and of `cohSec`.
- **`lam0EquivDeligne`** (named `lam0Equiv` until 2026-10-30): `lam W 0 ≃ detCx H⁰(𝒪) H¹(𝒪)`. The target is the line of D4b-2b's
  `weierstrassData`, compared through the complex isomorphism `O(D₊Y) ≅ I_O^0` (`yEquivMtw`).
  So `SerreData.det (weierstrassData W)` acts on the old `λ(𝒪)`.
- **Cleanup.** D4c-1's `isQIso_of_equiv` duplicated D1b's `isQIso_of_iso` (`TwoTermDet.lean`). It
  is removed and `P1Var2.lean` now uses `isQIso_of_iso`. The D4c-1 audit prints
  `isQIso_of_iso` instead, and the D4c-2 receipt re-audits `laurentP`, `laurentTw`,
  `p1DivisorDet` and `p1Var2`.
- **Reused vs new.**
  - Reused: UniversalWeierstrass (`dN`, `dNeg`, `H0N`, `H1N`, `H0Neg`, `H1Neg`, `lam`,
    `lamNeg`, `h0NegBasis`, `h1NegBasis`, `yEquivMtw`); D1b/D1c (`isQIso_of_iso`,
    `cohModel_isQIso`, `IsQIso.comp`, `modelIso`); D4b-2 (`transposeEquiv`); D4b-2b
    (`w_model_isQIso`, `weierstrass_H0_rank`, `weierstrass_H1_rank`).
  - New: the declarations in the audit.
- **Next for Weierstrass (7.5.1)** (not done).
  - On `D₊Y` the divisor `V(z)` is exactly `3·O`, because the equation gives `x'³ = 0` when
    `z = 0`. So `D = 3m·O` is a principal `EffDiv` in `YRing`, and D4b-1's
    `twoChart_detDivisor` applies to `L = 𝒪(3m·O)` and to `ω ≅ 𝒪`.
  - The missing input is Serre duality `λ(𝒪(−3m·O)) ≃ λ(𝒪(3m·O))`. The plan is to get it from the
    `y`-line projection `π : E → ℙ¹`. This gives `π_*𝒪 = 𝒪 ⊕ 𝒪(−1) ⊕ 𝒪(−2)` in the frames
    `1, x, x²` and `1, x', x'²`, and `𝒪(3m·O) = π^*𝒪(m)`. Then `SerreData.transfer` from
    `splitData`, once the trace identity `Res_E = Res_{ℙ¹} ∘ Tr` is proved on the overlap.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4c2_weierstrass_models.txt`:
  17 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source
  scan is clean.

## D4c-3 details (2026-10-28): the trace to the `y`-line; Serre duality for `π^*𝒪(±m)` on the Weierstrass family

`Deligne/WeierstrassTrace.lean`, over any nontrivial commutative ring `k : Type`.

- **The projection.** Let `z = Z/Y = 1/y` and `π : E_W → ℙ¹_z`.
  - `D₊Y` lies over `U₀ = Spec k[z]` and `D₊Z` over `U∞ = Spec k[y]`. `O` is the only point over
    `z = 0`, with `π^*(0) = 3·O`.
  - `π_*𝒪 = 𝒪 ⊕ 𝒪(−1) ⊕ 𝒪(−2)` in the frames `1, x', x'²` and `1, x, x²`, since `x = x'/z`.
  - So `π^*𝒪(m)` (which is `𝒪(3m·O)` for `m ≥ 0`) has `π_* = 𝒪(m) ⊕ 𝒪(m−1) ⊕ 𝒪(m−2)`.
- **The trace-dual frame** `cubPhiE` (any ring `S`, monic `p = X³ + A X² + B X + C`):
  `w ↦ (coeff_{r²}(rⁱ w))ᵢ` is an isomorphism `S[X]/(p) ≃ S³`. By Euler, `coeff_{r²}(w) = Tr(w/p'(r))`.
  `cubPhi_eps` proves `coeff_{r²}(rⁱ εʲ) = δᵢⱼ` for `ε = (r² + A r + B, r + A, 1)`; bijectivity
  follows from Orzech's property.
- **Frames.**
  - `e0`, `e1`, `e01`: `L` in `1, x', x'²` and `1, x, x²`, written in `z`-Laurent coordinates on
    the overlap.
  - `f0`, `f1`, `f01`: `L' = ω ⊗ L^{-1} = π^*𝒪(−m)` in the trace-dual frames of `YRing`
    (over `k[z]`), `ZRing` (over `k[y]`) and `OvRing` (over `k[y^±]`).
  - `ω` is trivialized by the invariant differential, as in D4b-2b.
- **Compatibilities.**
  - `w_hr0`, `w_hr1`, `w_hs0`, `w_hs1`: the frames carry `resY`, `y^{∓m}·resZ` to main's `res0`
    and `resInf` on the three summands.
  - **`w_hβ`, the trace identity**: `coeff_{x²y^{-1}}(c c') = Σᵢ Res_{z=0}(aᵢ bᵢ dz)`, that is,
    `Res_E = Res_{ℙ¹} ∘ Tr`.
  - All of these are proved on `k`-bases from the basis bookkeeping of the charts
    (`repr_resY_apply`, `repr_resZ_apply`, `repr_ovY_mul`, `root_pow_mul_resY`). No cubic
    reduction is needed beyond `cubPhi_eps`.
- **`wTwistData m`** is `SerreData.transfer` of `splitData m [m−1, m−2]` to the Weierstrass data
  `(YRing, ZRing, OvRing; resY, y^{−m}·resZ)` / `(…; resY, y^m·resZ)` with the residue `wRes`.
  **`wTwistSerreDet`** is `det RΓ(π^*𝒪(−m)) ≃ det RΓ(π^*𝒪(m))`. This is the concrete instance of
  D4b-2c's transfer that was missing.
- **Reused vs new.**
  - Reused: UniversalWeierstrass charts (`yBasis`, `zBasis`, `ovBasis`, `resY_root`,
    `repr_resY`, `repr_resZ`, `repr_map_of_basis`, `ovY` lemmas); D4b-2b `wRes`; D4b-2c
    `transfer`, `splitData`; main's `res0_apply`, `resInf_apply`, `laurentRes_apply`; Mathlib
    `AdjoinRoot.powerBasis'`, `Basis.smulTower_repr_mk`, `OrzechProperty`.
  - New: the declarations in the audit.
- **Next.** Weierstrass (7.5.1) for `L = 𝒪(3m·O)`:
  - `D = V(z^m) = 3m·O` is principal in `YRing`;
  - the divisor steps for `L` and for `ω ≅ 𝒪` via `twoChart_detDivisor`;
  - Serre duality from `wTwistSerreDet` and `weierstrassData`;
  - assembled by `var2Lines`.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4c3_weierstrass_trace.txt`:
  15 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source scan
  is clean.

## D4c-4 details (2026-10-28): the model-generic divisor step; Weierstrass (7.5.1) for `𝒪(3m·O)`

`Deligne/DivisorModel.lean` (any nontrivial ring, universe `u`) and
`Deligne/WeierstrassVar2.lean` (`k : Type`, `m ∈ ℕ`).

- **`divisorDetOfModels`**. Take two-chart data of `M`, an `EffDiv` `D` in the first chart ring,
  **any** perfect model `P → C(M)` and **any** perfect model `Q → C(M(−D))` with a finite basis
  of `Q¹`. Then `det P ≃ det Q ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), M⟩)`.
  - The proof moves `Q¹` to `Rⁿ` by the basis and builds D4b-1's compatible fibre-product models
    with that `H¹` lift. `twoChart_detDivisor` gives the divisor isomorphism, and D1c's
    `modelIso` returns to `P` and `Q`.
  - This is D4c-1's `p1DivisorDet` argument with the models abstracted. `p1DivisorDet` is left as
    it was.
- **Twists by the local equation** (`M₀ = A₀`): `resD_self_eq_zero_iff`, `twistSelf`
  (`A₀ ≅ f·A₀ = 𝒪(−D)(U₀)`), `odSelf`, `hasRank_odSelf`, and invertibility of `det 𝒪_D` and
  `⟨𝒪(D), A₀⟩`.
- **`zDiv m`**: `V(z^m) = 3m·O` in `O(D₊Y)` is a relative effective divisor of degree `3m`.
  - `z^m` is regular (`zPow_isLeftRegular`).
  - `𝒪_D ≅ (k[z]/z^m)³` (`odMap`, `ker_odMap`, `odEquiv`), with the basis `z^j x'^i`
    (`odBasis`).
- **Twisted complexes.** `cechTw_L`: `C(L(−D)) ≅ C(𝒪)` for `L = π^*𝒪(m) = 𝒪(3m·O)`. `cechTw_ω`:
  `C(ω(−D)) ≅ C(π^*𝒪(−m)) = C(ω ⊗ L^{-1})`. Both use `twistSelf` and multiplication by `z^m` on
  the overlap (`uZ`).
- **The inputs.**
  - `wDivL`: `λ(L) ≃ λ(𝒪) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), L⟩)`;
  - `wDivω`: `λ(ω) ≃ λ(ω ⊗ L^{-1}) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), ω⟩)`;
  - these use the actual models: D4b-2b's cohomology model of `𝒪` and D4c-3's transferred models
    of `π^*𝒪(±m)`;
  - Serre duality: D4c-3's `wTwistSerreDet` and D4b-2b's `weierstrassData.det`.
- **`wVar2`** (D4c-1's `var2Lines`):
  `Hom(λ𝒪, λ𝒪(3m·O))^{⊗2} ≃ Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`. This is Deligne (7.5.1),
  `(det Rf_*(L − 𝒪))^{⊗2} ≅ ⟨𝒪(D), L ⊗ ω^{-1}⟩`, for `L = 𝒪(3m·O)` on the Weierstrass family
  over any ring.
  - The pairing lines are read through the chart frames on `D₊Y`, as in D4c-1.
  - `λ(𝒪)` is identified with the UniversalWeierstrass `lam W 0` by D4c-2's `lam0EquivDeligne`.
- **Relation to the UniversalWeierstrass VAR2.** The old `var2Iso` uses normal forms through
  restriction sequences one point at a time and no Serre duality. `wVar2` follows Deligne's
  construction: divisor steps plus Serre duality. They have not been compared.
- **Reused vs new.**
  - Reused: D4c-1 (`var2Lines`, `fpEquiv`, `HasRank.of_equiv`); D4c-3 (`wTwistData`,
    `wTwistSerreDet`, `rL`, `rL'`, `cubB`); D4b-2b (`w_model_isQIso`, `weierstrassData`); D4b-1
    (`twoChart_detDivisor`, `fp_ses`, `fp_isQIso`); D1c (`modelIso`); D3 (`EffDiv`, `frameD`,
    `pairingFrame`); UniversalWeierstrass charts (`resY_of`, `yBase`, `ovY`, `h1Equiv`);
    Mathlib (`AdjoinRoot.powerBasis'`, `Submodule.Quotient.restrictScalarsEquiv`, `Pi.basis`).
  - New: the declarations in the audit.
- **Not covered.**
  - `L = 𝒪(n·O)` for `3 ∤ n`, where `n·O` is not principal on `D₊Y`;
  - `L` with other divisors;
  - (7.6);
  - a comparison of `wVar2` with the UniversalWeierstrass `var2Iso`.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4c4_weierstrass_var2.txt`:
  14 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source
  scan is clean.

## D4d-1 details (2026-10-28): Serre duality from lattice conditions; arbitrary vector bundles on `ℙ¹_R`

`Deligne/LatticeDuality.lean` and `Deligne/P1Bundle.lean`, over any commutative ring.

- **General theorem** (`isSerreDuality_of_lattice`). Take two-chart data `(L; L' = ω ⊗ L^{-1}; β)`
  satisfying `LatticeDuality`. Then `IsSerreDuality` holds for every perfect model `P → C(L)`
  satisfying the extension condition `hext`. `LatticeDuality` consists of:
  - the residue theorem on the charts;
  - local duality `A^⊥ = A'`, `B^⊥ = B'`, with injective dual restrictions;
  - nondegeneracy;
  - Fredholm representability.

  The proof is a direct cone computation:
  - injectivity from nondegeneracy;
  - exactness by descending a functional along `P¹ × C⁰ ↠ C¹` (`descend`) and representing it;
  - surjectivity from `hext`.

  Nothing in it is specific to `ℙ¹` or Weierstrass.
- **Window (pole-order truncation) models.** For a window `f : Rⁿ → C¹` with
  `C¹ = im f + im d` and `C¹` projective, D4b-1's fibre-product model lies in a box
  `Rⁿ × (M₀ᶠ × M₁ᶠ)` (`hb`) and is a retract of it (`fpRetr`). Hence:
  - it is finite (`fp_finite_of_box`) and projective (`fp_projective_of_box`);
  - `hext` follows from residue representability on the box (`fp_hext`).
- **Every vector bundle on `ℙ¹_R`** that is trivial on the two standard charts, with transition
  matrix `g ∈ GL_r(R[x^±])`, `g g' = g' g = 1`. Such bundles need not split.
  - `p1b_lattice`: the lattice conditions for `E` and `E^∨ ⊗ ω`. The latter has transition
    matrix `x⁻²(g')ᵀ` (`dualM`).
  - The key step is `single_mem_rB`: tails `x^m eᵢ`, `m < −N`, lie in `g·R[x⁻¹]^r` once `N`
    bounds the supports of `g` and `g'` (`exists_matrix_bound`).
  - `win_hf`, `win_hb`: the window spanned by `x^{−1−j} eᵢ` (`j < N`) gives a model inside the
    box `R[x]^r_{≤N} × R[y]^r_{≤2N}`.
  - `box_rep`: residue representability on the boxes.
  - **`p1Bundle_isSerreDuality`**: Serre duality for every `g`, over any ring.
  - Over a connected base (`hasRank_of_preconnected`): **`p1BundleData`** (`SerreData`) and
    **`p1BundleSerreDet`**: `det RΓ(E^∨ ⊗ ω) ≃ det RΓ(E)`.
  - This closes the non-split gap of D4b-2c. `SerreData.transfer` from `p1BundleData` applies to
    any two-chart curve finite over `ℙ¹_R` with `π_*L` trivial on the charts.
- **Not covered.**
  - Vector bundles whose chart modules are projective but not free.
  - Disconnected bases for `p1BundleData`. `p1Bundle_isSerreDuality` needs no connectedness;
    only the constant ranks of `SerreData` do. `BaseSplitting` can be combined with it.
  - Verification of the lattice conditions directly on general curves (local trace duality).
- **x-line projection for `3 ∤ n`** (coordinator item 1, not done). `[X:Z]` has chart `D₊X` over
  `x = ∞`, not the existing `D₊Y`. It would need a third chart ring and is not cheap.
- **Reused vs new.**
  - Reused: D4b-1 (`fpP0`, `fp_isQIso`, `cech2`); D4b-2 (`IsSerreDuality`, `phi0`, `phi1`,
    `dualD`); D4b-2c (`SerreData`, `SerreData.det`); D1b (`coneIn`, `coneOut`); Mathlib
    (`LaurentPolynomial`, `invert`, `trunc`, `AddMonoidAlgebra.support_mul`, `Matrix.mulVec`,
    `Module.isLocallyConstant_rankAtStalk`, `Module.Projective.of_split`).
  - New: the declarations in the audit.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4d1_p1_bundles.txt`: 20
  reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source scan
  is clean.

## D4e-1 details (2026-10-28): (7.5.1) for general two-chart curves

`Deligne/GeneralVar2.lean`, over any nontrivial commutative ring.

- **`var2OfSerreData`**: (7.5.1) for **any** two-chart curve and `L = 𝒪(D)`, `D` a relative
  effective divisor principal in the first chart ring `A₀`. Inputs:
  - Serre duality data `SL` for `(L, ω ⊗ L^{-1})` and `SO` for `(𝒪, ω)`, with arbitrary perfect
    models;
  - the `A₀`-module structures on `L(U₀)` and `ω(U₀)`;
  - the twist isomorphisms `C(𝒪) ≅ C(L(−D))` and `C(ω ⊗ L^{-1}) ≅ C(ω(−D))`, which say
    `L = 𝒪(D)`;
  - bases of the degree-one model terms;
  - `rank L|_D = rank ω|_D = deg D`.

  The pairing lines are the canonical `N_{D/S}(L|_D)` and `N_{D/S}(ω|_D)` of the chart modules,
  with no frame choice. The proof is `divisorDetOfModels` (twice), `SL.det`, `SO.det`, then
  `var2Lines`.
- **`var2OfP1Transfer`**: the corollary for a two-chart curve finite and locally free over
  `ℙ¹_R` (connected base). The curve's chart data of `L`, `ω ⊗ L^{-1}`, `𝒪`, `ω` are identified
  with those of `π_*` on `ℙ¹_R`:
  - the frames `e`, `f` are the trace frames;
  - the pairing is `Res ∘ Tr`;
  - `π_*L` and `π_*𝒪` are given by arbitrary transition matrices, split or not.

  Serre duality is then `p1BundleData` (D4d-1) transferred by `SerreData.transfer`. The
  hypotheses are chart-level identifications, i.e. local trace duality. There is no global
  hypothesis.
- **Regression**: `wVar2General` recovers D4c-4's Weierstrass case as the instance
  `SL = wTwistData m`, `SO = weierstrassData`, `D = V(z^m)`.
- **Reused vs new.**
  - Reused: D4c-4 `divisorDetOfModels`; D4c-1 `var2Lines`; D4b-2c `SerreData`, `.det`,
    `.transfer`; D4d-1 `p1BundleData`; D1b `isQIso_of_iso`.
  - New: `var2OfSerreData`, `curveDataL`, `curveDataO`, `var2OfP1Transfer`, `wVar2General`.
- **Not covered.**
  - `L` not of the form `𝒪(D)` with `D` principal in a chart (e.g. `L = 𝒪(D₁ − D₂)`, or
    divisors meeting both charts). Deligne passes to these via (7.2.1)/(7.3.1) for rank-zero
    virtual bundles.
  - (7.6).
  - Disconnected bases: the next step (D4e-2) is flat base change of Serre duality data to the
    pieces `R[1/e]` of `BaseSplitting`.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4e1_general_var2.txt`: 5
  reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source scan
  is clean.

## D3b-1 details (2026-10-28): `⟨L, M⟩` for arbitrary `L`; (7.2.1)/(7.3.1); biadditivity

`Deligne/DetPairing.lean`, over any nontrivial commutative ring, for two-chart relative curves
with chart rings `A₀`, `A₁`.

- **`CBun`**: a line bundle given by framed chart modules (trivial on each chart), the overlap,
  restrictions, and a perfect model. `λ = lam` is the determinant of the model.
  - `CBun.swap` exchanges the charts with `λ` unchanged.
  - `IsTwist D B B'` encodes `B' = B(−D)` for `D` in the first chart, as an isomorphism
    `C(B') ≅ C(B(−D))`.
  - `divStep` is the divisor step (7.2.1) on the models.
- **`pairDet O L M LM` = `⟨L, M⟩ := Hom(λL ⊗ λM, λ(LM) ⊗ λ𝒪)`** is `det Rf_*((L − 𝒪)(M − 𝒪))`,
  i.e. (7.3.1) for the rank-zero virtual bundles `L − 𝒪`, `M − 𝒪`, taken as the definition. It is
  defined for **all** line bundles.
  - `pairDetComm`: symmetry.
  - `lamCongr`: `λ` of isomorphic bundles, via `modelIso`.
- **(7.2.1) in determinant form** (`pairDetDivisor`): `⟨𝒪(D), M⟩ ≅ N_{D/S}(M|_D)`. The proof is two
  divisor steps, `pairLines`, and second-slot multiplicativity of the norm (`pairingMul`, from
  D3's `normTensor`, frame-independent by `normTensor_indep`).
- **The cube / biadditivity** (`pairDetAdd`, `pairDetAddLeft`):
  `⟨a, b ⊗ 𝒪(E)⟩ ≅ ⟨a, b⟩ ⊗ ⟨a, 𝒪(E)⟩` and `⟨b ⊗ 𝒪(E), a⟩ ≅ ⟨b, a⟩ ⊗ ⟨𝒪(E), a⟩` for
  **arbitrary** `a`, `b`. Equivalently `det Rf_*((a − 𝒪)(b − 𝒪)(𝒪(E) − 𝒪))` is trivial, which is
  (7.4.1) when one factor is `𝒪(E) − 𝒪`. The proof uses four divisor steps along `E`, the
  restriction isomorphism `ab(E)|_E ⊗ 𝒪(E)|_E ≅ a(E)|_E ⊗ b(E)|_E`, and the norm.
- **`𝒪(D₁ − D₂)`** (`pairDetDiff`): `⟨M, 𝒪(D − E)⟩ ≅ Hom(N_E(M), N_D(M))`.
- **Divisors meeting both charts** (`pairDetTwoCharts`): for `D = D₀ + D₁`,
  `⟨𝒪(D), M⟩ ≅ N_{D₀}(M) ⊗ N_{D₁}(M)`. It uses the cube in the second chart, via swapped
  bundles.
- **Scope.**
  - The geometric relations (`L ⊗ M = LM`, twists, restrictions to divisors) enter as chart-level
    isomorphisms. The tensor product bundle is not constructed.
  - Bundles are trivial on each chart.
  - Biadditivity is proved when the varying factor is `𝒪(E)` with `E` principal in a chart, or
    in either chart by swapping. The full cube for three arbitrary bundles needs a presentation
    `𝒪(D − E)` of one of them; that holds for `ℙ¹` and Weierstrass bundles but is not proved in
    general.
- **Reused vs new.**
  - Reused: D4c-4 `divisorDetOfModels`; D4c-1 `homCancel`, `homSelfTensor`; D4a
    `homTensorLine`; D3 `normTensor`, `frameD`, `pairingFrame`; D1c `modelIso`; D1b
    `isQIso_of_iso`; Mathlib `distribBaseChange`, `exteriorPower.map`.
  - New: the declarations in the audit.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3b1_det_pairing.txt`: 12
  reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source scan
  is clean.

## D4f-1 details (2026-10-28): the structures (7.6)

`Deligne/Var2Structure.lean`, over any nontrivial commutative ring, for D3b-1's bundles.

- **Determinant side**, `M(L) = (det Rf_*(L − 𝒪))^{⊗2}` (`mDet`).
  - `mDetMul` (7.6.1): `M(L ⊗ N) ≃ M(L) ⊗ M(N) ⊗ ⟨L, N⟩ ⊗ ⟨N, L⟩` for **arbitrary** `L`, `N`.
    It comes from the line identity `mulLine`. With D3b-1's symmetry, the last factor is
    `⟨L, N⟩^{⊗2}`.
  - `mDetDual` (7.6.2): `M(L^{-1} ⊗ ω) ≃ M(L)`, from Serre duality `λ(ω ⊗ L^{-1}) ≃ λ(L)`.
- **Pairing side**, `M(𝒪(D)) = ⟨𝒪(D), L⟩ ⊗ ⟨𝒪(D), ω⟩^{-1}` (`mPair`, the target of
  `var2OfSerreData`).
  - `mPairMul` (7.6.1) for `L = 𝒪(D)`, `N = 𝒪(E)`:
    `M(L ⊗ N) ≃ M(L) ⊗ M(N) ⊗ (⟨𝒪(D), N⟩ ⊗ ⟨𝒪(E), L⟩)`.
  - The proof uses D3's `pairingAdd` (additivity in the divisor) and `pairingMul`.
  - The extra factor is `⟨L, N⟩ ⊗ ⟨N, L⟩` under (7.2.1).
- **Not covered.**
  - The commutativity of (7.5.1) with both structures.
  - The pairing side of (7.6.2), which needs `ω ⊗ L^{-1} = 𝒪(D')`.
  - Both wait for the general presentation `L = 𝒪(D − E)`, which is the next milestone.
- **Reused vs new.**
  - Reused: D3b-1 (`pairDet`, `pairDetComm`, `homTensorInv`, `rearr`, `pairingMul`,
    `pairingCongr`); D3 `pairingAdd`; D4c-1 `homCancel`; D3 `homInvEquiv`.
  - New: the declarations in the audit.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D4f1_var2_structures.txt`: 7
  reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source scan
  is clean.

## D3b-2 details (2026-10-28): general divisors; general biadditivity modulo presentations

`Deligne/GenDivisor.lean`, over any nontrivial commutative ring, for D3b-1's bundles.

- **`GDiv B' B`** is a divisor step `B' = B(−D)`, given as a termwise exact sequence of Čech
  complexes `0 → C(B') → C(B) → K → 0` with `H¹(K) = 0`. Here `V = H⁰(K) = Γ(D, B|_D)`.
  - `D` may meet both charts and the overlap; nothing is assumed about its position.
  - D3b-1's chart-supported divisors are the special case `GDiv.ofTwist`.
  - The divisor of a section `s` is the case `K = coker(·s)`.
- **Results.**
  - `GDiv.m_ses`: the compatible fibre-product models form `0 → P' → P → V → 0`.
  - **`GDiv.step`**: `λ(B) ≃ λ(B') ⊗ det V`.
  - **`pairDetGDiv`**: `⟨𝒪(D), M⟩ ≃ Hom(det V_𝒪, det V_M) = N_{D/S}(M|_D)`.
  - **`pairDetAddGen`**: the cube `⟨a, b(E)⟩ ≃ ⟨a, b⟩ ⊗ ⟨a, 𝒪(E)⟩` for general `E`. Its
    restriction isomorphism comes from `𝒪_E`-module structures by `cubeNorm` (D3's
    `normTensor`).
  - **`pairDetDiffGen`**: `⟨x, c⟩ ≅ N_D(x) ⊗ N_E(x)^{-1}` for `c ⊗ 𝒪(E) = 𝒪(D)`.
  - **`pairDetBiadd`**: `⟨a ⊗ b, c⟩ ≅ ⟨a, c⟩ ⊗ ⟨b, c⟩` for arbitrary `a`, `b` and every `c` that
    has a presentation `𝒪(D − E)` by general divisors. With symmetry it holds in both slots.
- **What remains: existence of presentations (the moving lemma).**
  - Deligne's route is: for a relatively ample `E` and `n ≫ 0`, `H¹(L(nE)) = 0` (Serre vanishing)
    and `H⁰` commutes with base change; a section `s` of `L(nE)` then gives `D = div(s)`, and
    `L ≅ 𝒪(D − nE)`.
  - In this framework `div(s)` is a `GDiv` with `K = coker(·s)`. `H¹(K) = 0` follows from
    `H¹(L(nE)) = 0`, and `V` is finite projective by the cone of perfect models.
  - Constructing `s` needs the overlap ring structure, which `CBun` does not record. The planned
    setting is curves finite and locally free over `ℙ¹_R` with `E = π^*∞`:
    - D4d-1's windows give `H¹` vanishing for `n ≥ N` and surjectivity
      `H⁰(L(nE)) → L(nE)|_E`;
    - lifting `1` gives `s` with `s|_E` a unit;
    - then the norm of `s` along `π` has unit constant term at `∞`, so `·s` is injective on the
      charts.

    This works over any `R`, with no local-on-base or infinite-residue-field step. It is the
    next milestone.
- **Reused vs new.**
  - Reused: D3b-1 (`CBun`, `pairDet`, `pairDetComm`, `cubeSwap`, `homTensorInv`, `rearr`,
    `splitOff`, `normCongr`); D4a (`detSES`, `detConc0`); D4b-1 (`fpP0`, `fp_isQIso`, `ses1`,
    `cechSES0_exact`); D4d-1 (`fpEquiv`); D1c (`modelIso`); D3 (`normTensor`).
  - New: the declarations in the audit.
- **Note.** `Var2Structure.lean` changed after D4f-1 in docstrings only ("type synonym" instead
  of "opaque"); this receipt rebuilds it.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3b2_general_divisors.txt`:
  10 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source
  scan is clean.

## D3c-1 details (2026-10-28): the moving lemma, part 1, for curves finite over `ℙ¹_R`

`Deligne/P1Cover.lean`.

- **Setting (`P1Cover`).** A two-chart curve finite and locally free of degree `d` over `ℙ¹_R`:
  - chart rings `A₀ ⊇ R[x]`, `A₁ ⊇ R[y]` and the overlap `A₀₁`, with `ρ₀ x · ρ₁ y = 1`;
  - coordinates `A₀ ≅ R[x]^d`, `A₁ ≅ R[y]^d`, `A₀₁ ≅ R[x^±]^d`, linear over `x`, `y`, `x`;
  - the restrictions are D4d-1's `iA`, `rB g`.

  `E = π^*∞ = V(y)`. The chart-trivial line bundles are the `L_u`, for a transition unit
  `u ∈ A₀₁ˣ` (sections `ρ₀ a = u ρ₁ c`), and `L_u(nE) = L_{u xⁿ}`.
- **Proved in general**, over any commutative ring `R`:
  - `lamMat`, `mulMat`, `bm`: `π_* L_u` has transition matrix `[u]·g`.
  - **Serre vanishing** (`h1_zero`, `h1_twist_vanish`): `H¹(L_u(kE)) = 0` for `k ≥ N`, where `N`
    bounds `(π_* L_u)⁻¹`. This is sharper than D4d-1's window bound: it needs only an upper
    degree bound on `h⁻¹` (`single_mem_rB_ub`).
  - **The moving section, uniformly over `R`** (`exists_section`, `section_restrict_E`). For
    `n > N`, `L_u(nE)` has a section `s = (s₀, 1 + y c)`. `s|_E = 1` holds as an identity in
    `A₁/(y)`, not fibre by fibre; `s` is the Čech lift of `1` through `H¹(L_u((n−1)E)) = 0`.
    No residue field or fibre enters.
  - **Regularity, also uniform**:
    - `A₀₁ = A₁[1/y]` (`exists_xpow_mul`);
    - `A₁` is `y`-adically separated (`eq_zero_of_forall_ypow_dvd`);
    - `1 + y c` is regular on `A₁` and on `A₀₁` (`one_add_y_mul_regular`, `…01`);
    - `y` is a unit modulo `1 + y c`, so `A₁ → A₀₁/(s)` is onto (`surj_mod`).
  - `bun`, `L`: `L_u` as a D3b-1 `CBun`, with the D4d-1 window model transported along the
    coordinates. Connected base, for the rank of the model.
  - **`secDiv`**: the divisor of a section `s` of `L_w` is a D3b-2 general divisor step
    `L_u → L_{uw}`, with `K = (A₀/s₀ × A₁/s₁ → A₀₁/s)`. `H¹(K) = 0` comes from `surj_mod`.
    `D = div(s)` may meet the overlap and the fibre `x = 0`.
  - `eDiv` (along `nE`, `s = (1, yⁿ)`) and `sDiv` (along `div(s)` for the moving section): these
    are the two families of steps in the presentation `L_t ≅ 𝒪(div s − nE)`, for every `L_u`.
- **Only in instances.** `P1Cover.self` (`ℙ¹_R` over itself) is a regression instance showing
  the structure is inhabited. The Weierstrass family is not yet packaged as a `P1Cover`.
- **Still open (D3c-2).**
  - `V = Γ(D, L(D)|_D) ≅ A₀/s₀` is finite projective of rank `deg D`.
    - Finite presentation comes from the models (`GDiv.m_ses`).
    - Flatness: `1 + y c` stays regular on `A₁ ⊗ N` for every `N`, by the same
      `y`-adic argument.
    - `Γ(nE, ·) ≅ A₁/yⁿ` is free of rank `nd`.
  - The restriction isomorphisms `mD`, `mE`.
  - The assembled `pairDetBiadd` for all `L_u`.
- **Reused vs new.**
  - Reused:
    - D4d-1 (`Lam`, `iA`, `iI`, `rB`, `lamBasis`, `exists_ub`, `exists_matrix_bound`,
      `bundleN`, `win_hf`, `p1Bundle_model_finite`/`projective`, `hasRank_of_preconnected`,
      `T_mul_apply`, `eq_toL_of_nonneg`, `mulVec_single_apply`);
    - D4b-1 (`cech2`, `fpP0`, `fpD`, `fpU0`, `fp_isQIso`);
    - D1b (`isQIso_of_iso`, `IsQIso.comp`);
    - D3b-1 (`CBun`);
    - D3b-2 (`GDiv`).
  - New: the declarations in the audit. `single_mem_rB_ub` is the upper-bound-only version of
    D4d-1's `single_mem_rB`. It is new because `single_mem_rB` assumes a two-sided bound, which
    the twisted inverse `x^{−k} h⁻¹` does not have uniformly in `k`.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3c1_moving_section.txt`:
  19 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source
  scan is clean.

## D3c-2 details (2026-10-28): the moving lemma, part 2; biadditivity for all line bundles

`Deligne/MovingLemma.lean`, for D3c-1's curves finite and locally free over `ℙ¹_R`, over a
connected base.

- **Proved in general.**
  - `flat_of_coker`: if `F` is flat and `φ ⊗ Q` is injective for every `Q`, then `F/φF` is flat.
    This is a diagram chase on right-exact rows (Mathlib's `lTensor_exact`, `rTensor_exact`).
  - **Regularity after any base change, uniformly over `R`.** No fibres or residue fields enter.
    - `tensor_sep`: `Q ⊗ A₁` is `y`-adically separated, using `R`-linear truncations.
    - `mT_one_add_y_injective`: `1 + y c` is regular on `Q ⊗ A₁`.
    - `…01`: the same on `Q ⊗ A₀₁ = (Q ⊗ A₁)[1/y]` (`tensor_xpow`, with the retraction
      `retr1`).
    - `mT_ypow_injective`: `yⁿ` is regular on `Q ⊗ A₁`.
  - **Flatness of the divisor modules.**
    - `flat_quot_s0`: `A₀/s₀` is flat, because `ρ₀ s₀ = w ρ₁(1 + y c)` and `ρ₀` has the
      retraction `retr0`.
    - `flat_quot_ypow`: `A₁/yⁿ` is flat.
  - **Finite presentation.**
    - `hb_gen` generalizes D4d-1's `win_hb` to any window of bounded degree.
    - `fp_fin_proj`: then the fibre-product models are finite projective.
    - `secDiv_V_fp`: so `Γ(D, ·) = coker(P' → P)` is finitely presented.
  - **The identifications** (`secV0`, `sDiv_hinj`, `secV1`):
    - `Γ(D, L_v|_D) ≅ A₀/s₀`, since `D = div(s)` misses `E` (`A₁/s₁ ≅ A₀₁/s`);
    - `Γ(nE, L_v|_{nE}) ≅ A₁/yⁿ`.

    Hence (`eRank`, `dRank`) all these modules are finite projective of one constant rank,
    for every bundle.
  - **`biaddOfSection`, `biadd`**: `⟨L_a ⊗ L_b, L_t⟩ ≅ ⟨L_a, L_t⟩ ⊗ ⟨L_b, L_t⟩` for **all** units
    `a`, `b`, `t`. It is D3b-2's `pairDetBiadd`, applied to the presentation
    `L_t ≅ 𝒪(div s − nE)` built from twelve divisor steps.
    - The restriction isomorphisms `mD`, `mE` are the chart-frame identifications
      `Γ ≅ A₀/s₀` and `Γ ≅ A₁/yⁿ` (`sSwap`, `eSwap`), which hold for every bundle.
    - With `pairDetComm` the other slot follows.
- **Status of the isomorphism: constructed from a presentation; canonicity open (D3d).**
  `biaddOfSection` depends a priori on the moving section `s` (and on the chart frames).
  - Independence of `s` amounts to Weil reciprocity on the cover. This is planned as D3d-1
    (frames vs `normTensor`), D3d-2 (reciprocity, via the determinant of multiplication by `f`)
    and D3d-3 (independence of `s`).
  - Until D3d-3 is done, the isomorphism must not be used as canonical, e.g. in D5's 9.9.
- **Only in instances.** None new. `P1Cover.self` (D3c-1) is the regression instance. The
  Weierstrass family as a `P1Cover` comes after D3d.
- **Not claimed.**
  - Bundles not trivial on the two charts.
  - Disconnected bases: D4e-2. The connectedness is used only for the ranks of the models.
  - Comparison of `mD`, `mE` with D3's frame-independent `normTensor`. Here they are the
    chart-frame identifications.
- **Reused vs new.**
  - Reused:
    - D3b-2: `GDiv`, `GDiv.m_ses`, `GDiv.hf`, `pairDetBiadd`;
    - D3c-1: `P1Cover`, `secDiv`, `eDiv`, `sDiv`, `exists_section`, `exists_xpow_mul`,
      `ρ1_injective`, `he1_pow`, `iI_injective`;
    - D4d-1: `mem_box`, `box`, `mulVec_apply_ub`/`lb`, `fW_coeff_zero`, `bundleN`,
      `exists_matrix_bound`, `hasRank_of_preconnected`;
    - D4d-1 `LatticeDuality`: `fp_finite_of_box`, `fp_projective_of_box`;
    - D4b-1: `fpEquiv`;
    - D2: `extEquiv`;
    - Mathlib: flatness criteria, `projective_of_finitePresentation`,
      `finitePresentation_of_surjective`.
  - New: the declarations in the audit.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3c2_biadditivity.txt`:
  17 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source
  scan is clean.

## D3d-1 details (2026-10-28): the restriction isomorphisms are norm cubes

`Deligne/Canonicity.lean`.

- **Proved in general** (any nontrivial `R`, any `R`-algebra `A` finite projective of constant
  rank):
  - `cubeNorm_eq_frames`: for frames `τ_x : A ≅ V_x` compatible with the multiplication
    `ι : V_{ab} ⊗_A V_𝒪 ≅ V_a ⊗_A V_b`, D3b-2's `cubeNorm` equals the frame transport
    `⋀(τ_a τ_{ab}⁻¹) ⊗ ⋀(τ_b τ_𝒪⁻¹)`. The proof evaluates on norm sections:
    `detNorm(N(m)α) = α ⊗ N(m)`, `normCongr ι (N m) = N(ι m)`, `normTensor_normOf`.
  - `cubeNorm_indep` (from D3's `normTensor_indep`) and **`frames_indep`**: two frame families,
    each compatible with `ι`, give the same transport.
  - `transport_eq_cubeNorm`: any frame-built isomorphism `⋀(f_a⁻¹ f_{ab}) ⊗ ⋀(f_b⁻¹ f_𝒪)` is the
    conjugate of `cubeNorm` for `A` with its canonical multiplication.
- **On the cover** (`mD_eq_cubeNorm`, `mE_eq_cubeNorm`): the isomorphisms `mD`, `mE` of
  `biaddOfSection` (`sSwap`, `eSwap`) are the norm cubes of `𝒪_D = A₀/s₀` and
  `𝒪_{nE} = A₁/yⁿ`, conjugated by the chart-frame identifications `Γ(D, L_x|_D) ≅ 𝒪_D`.
  By `frames_indep`, any other trivializations compatible with multiplication give the same
  isomorphism.
- **Not covered.**
  - The `𝒪_D`-structure on `Γ(D, ·)` is the one carried by the chart frames.
  - Independence of the moving section `s` is still open (D3d-2: reciprocity via the
    determinant of multiplication by `f`; D3d-3: independence).
- **Reused vs new.**
  - Reused: D3 (`normOf`, `normTensor`, `normTensor_normOf`, `normTensor_indep`); D3b-1
    (`normCongr`); D3b-2 (`cubeNorm`, `detNorm`); D4a (`evalLine`); D2 (`extEquiv`); D3c-2
    (`sV`, `eV`, `sSwap`, `eSwap`).
  - New: the declarations in the audit.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d1_frames.txt`:
  8 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source
  scan is clean.

## D3d-2a details (2026-10-28): how divisor steps depend on models; the normalized step

`Deligne/StepCanon.lean`.

- **Proved in general** (any nontrivial commutative ring).
  - **`detQ_acyclic`**: if `j : P ↪ T` is an inclusion of two-term complexes whose cokernel `Q`
    is acyclic (`d_Q` an isomorphism), then `detQ j φ = detSES(φ ⊗ ⋀ d_Q⁻¹)`, with no sign.
    The proof uses `pushQ_unique` and `conePhi_spec` with a section adapted to the
    filtration.
  - **`detSES_twoFilt`** (from the module lemma `detMul_twoFilt`): for two filtrations
    `A ⊂ B ⊂ D`, `A ⊂ C ⊂ D` with `B/A = D/C = Q` and `C/A = D/B = V`, the two isomorphisms
    `det A ⊗ det Q ⊗ det V → det D` differ by `(−1)^{q₀v₀ + q₁v₁}`.
  - **`GDiv.stepW`**: the divisor step computed with any spanning window `f` for `B'`
    (`m_sesW`, `hfW`). D3b-2's `step` is the case of `B'`'s own window (`step_eq_stepW`, `rfl`).
  - **`stepW_extend`**: extending the window by `l` columns multiplies the step by
    `(−1)^{l·rank V}`.
    - So **`GDiv.step` depends on the model of `B'` through a sign**.
    - This is the usual sign ambiguity of determinants of complexes with ungraded lines.
  - **`stepW_indep`, `stepN`, `stepN_eq_stepW`**: `(−1)^{kv} stepW f` is independent of the
    window. Hence the normalized step `stepN = (−1)^{n v} step` (`n` = the window size of
    `B'`'s model) is model-independent.
- **Consequence for D3c-2.** `biaddOfSection` is built from un-normalized steps. Whether its
  signs depend on the presentation is to be settled in D3d-3, using `stepN`.
- **Next (D3d-2b).** Composition of divisor steps (`stepN` along `D₁ + D₂`), then reciprocity
  `χ(𝒪(F)) = N_F(f)` via the commuting square of multiplications by `s` and `σ`.
- **Reused vs new.**
  - Reused: D1b/D1c (`detQ`, `pushQ_unique`, `conePhi_spec`, `modelIso_eq`, `modelIso_trans`,
    `modelIso_self`, `IsLift`, `line_swap_map`, `mul_comm_graded`, `wedge_map_indep(_mid)`,
    `map_neg_pow`); D1a (`detMul`, `detMulEquiv`, `detMulEquiv_apply_eq`, `map_wedge`); D4a
    (`detSES`, `detSES_tmul`, `detConc0`); D4b-1 (`fpP0`, `fp_isQIso`, `ses1`); D3b-2 (`GDiv`,
    `GDiv.step`).
  - New: the declarations in the audit. `m_sesW`/`hfW` generalize `m_ses`/`hf` from `B'`'s
    window to any window.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d2a_step_models.txt`:
  14 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source
  scan is clean.

## D3d-2b details (2026-10-28): composition of divisor steps

`Deligne/StepComp.lean`.

- **Proved in general** (any nontrivial commutative ring):
  - `detSES_assoc`: associativity of `detSES` for two-step filtrations of two-term complexes
    (degree-wise from D1a's `detMul_assoc`). Rank numerals are handled by `castDet`,
    `detSES'_eq`, `modelIso_castDet` and `detSES_castDet`.
  - `detConc0_detSES`: `det` of a short exact sequence of modules, viewed as complexes in degree
    `0`.
  - `GDiv.stepW_comp`: for `B ⊂ B' ⊂ B''` with steps `G₁`, `G₂`, a step `G` for the composite
    (`ι_G = ι₂ ι₁`), and `0 → V₁ → V → V₂ → 0` compatible with the projections (stated at the
    level of the `K`-complexes), the step of `G` is the composite of the steps of `G₁` and
    `G₂`, all with the window of `B` pushed forward. It is stated for `reι G₁ G₂ G`, which
    equals `G` (`reι_eq`).
  - **`GDiv.stepN_comp`**: the same for the normalized steps of D3d-2a, with no sign. The
    window-change signs of `stepW_comp` cancel exactly.
- **Elaboration.** About 5 minutes. The slow part is unifying the two windows `(ι₂ ∘ ι₁) ∘ f`
  and `ι₂ ∘ (ι₁ ∘ f)` in the last step (`maxRecDepth 8000`).
- **Next.** Reciprocity on the cover: compare the steps along `s`, `σ`, `sσ` through
  `stepN_comp` on both orders; the local symbol from the two filtrations of `A₀/(s₀σ₀)`; and
  multiplicativity of the comparison character.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d2b_step_composition.txt`
  13 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source scan is clean.

## D3d-2c details (2026-10-28): reciprocity for frame steps

`Deligne/Reciprocity.lean`. Setting: `P1Cover` (a curve finite and locally free of degree `d` over
`ℙ¹_R`), connected base, chart-trivial line bundles `L_u`, `u ∈ A₀₁ˣ`.

- **New definitions.**
  - `MovSec w`: a moving section `σ = (σ₀, 1 + y c)` of `L_w` (`ρ₀ σ₀ = w ρ₁(1 + y c)`), with the
    rank `d` of `A₀/σ₀`. `MovSec.mul` is the product (`s₀ = τ₀σ₀`). `eSec n = (x₀ⁿ, 1)` is the
    denominator section of `L_{xⁿ}`.
  - `fstep σ y v : λ(L_v) ≃ λ(L_y) ⊗ det(A₀/σ₀)` for `v = y w`: D3d-2a's normalized step `stepN`
    along `sDiv`, followed by the chart-`0` frame `sV`.
  - `mulΔ σ τ : det σ ⊗ det τ ≃ det(στ)`, from `0 → A₀/σ₀ →(τ₀·) A₀/τ₀σ₀ → A₀/τ₀ → 0`
    (`ses_mulQ_redQ`).
  - `commΔ σ ξ : det σ ⊗ det ξ ≃ det ξ ⊗ det σ`, from the two filtrations of `A₀/σ₀ξ₀`. It does
    not involve any bundle.
  - `ratio ξ ξ' y`, `chi ξ ξ' y`.
- **Proved.**
  - `fstep_comp`: `σ` then `τ` is the step along `στ`, through `mulΔ`. It comes from D3d-2b's
    `stepN_comp`, via `sDiv_stepN_comp`.
  - `fstep_congr`: congruence in the data `(w, s₀, c, d)`.
  - `fstep_commute`: the steps along `σ` and `ξ` commute up to `commΔ σ ξ`, for every bundle
    `L_y`.
  - `square_compare`, `thetaOf_spec`: abstract line lemmas. They give the square argument:
    `r_{yz} = Θ_σ(r_y)`, with `Θ_σ` a fixed endomorphism of the line `Hom(det ξ, det ξ')`, hence
    a scalar (`ratio_mul_eq`, `ratio_mul`).
  - **`reciprocity`**: for two moving sections `ξ`, `ξ'` of the same `L_u` and **every** `y`,
    `T_{ξ'}(y) T_ξ(y)⁻¹ = χ(y) · (1 ⊗ ρ)` with `ρ = r_1`.
  - **`chi_mul`**, `chi_one`: `χ` is a character of `A₀₁ˣ`. The square argument gives
    `χ(yz) = χ(y)χ(z)` for every `z` with a moving section (`chi_mul_of_mov`). These are
    `xⁿ` (`eSec`) and `b xⁿ` for `n` large (the uniform moving lemma `exists_section`, D3c-1);
    cancelling `χ(xⁿ)` gives all `a, b`.
- **Reused.** D3c-1/D3c-2 (`sDiv`, `sV`, `exists_section`, flatness), D3d-2a (`stepN`), D3d-2b
  (`stepN_comp`), `homCancel`, `endLineEquiv`, `invertible_hom`, `detMulEquiv`,
  `detMulEquiv_natural`.
- **Generality.** All `P1Cover`s over connected bases and all chart-trivial line bundles. The
  local symbol is not computed explicitly. Only its existence as a bundle-independent constant is
  used, which is all that canonicity needs.
- **Elaboration.** About 1.5 minutes. `fstep_symm_tmul`, `fstep_comp` and `ratio_mul_eq` need
  `maxRecDepth 8000`. The operator `Θ_σ` is stated abstractly (`thetaOf`): when it was
  instantiated directly, kernel checking took over 6 minutes.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d2c_reciprocity.txt`:
  21 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source
  scan is clean.

## D3d-3 details (2026-10-28): the canonical biadditivity isomorphism

`Deligne/CanonicalPairing.lean`.

- **Line algebra, proved in general** (any commutative ring):
  - `cancelEquiv`: cancelling an invertible factor.
  - `pairOf f g : L₁ ⊗ M₂ ≃ M₁ ⊗ L₂`, for `f : L₁ ⊗ A ≃ M₁ ⊗ B` and `g : L₂ ⊗ A ≃ M₂ ⊗ B`
    (`B` invertible): `g⁻¹`, then `f`, then cancel `B`.
  - `pairOf_compare`: changing the auxiliary lines by `j_A : A ⊗ C → A'` and
    `j_B : B ⊗ C → B'` (`j_B` onto), with a scalar `c` on `f`, gives
    `c · pairOf f' g' = pairOf f g`. Specializations: `pairOf_compare_lin`, `pairOf_compare_same`.
  - `lineOfIso e : R ≃ Hom(L, M)`; `biaddOf` sends `e_{ab}` to `e_a ⊗ e_b`.
  - `biaddOf_indep`: `biaddOf` is unchanged when the generators are rescaled by units with
    `κ_{ab} = κ_a κ_b`.
- **On `P1Cover`s** (connected base, chart-trivial bundles `L_u`):
  - `Pres t` is a presentation of `L_t`: a moving section `ξ` of `L_W`, with `W = t xⁿ`. The
    denominator is the fixed section `eₙ = (x₀ⁿ, 1)` of `L_{xⁿ}` (`eSec`).
    `presΦ P x : λ(L_x) ⊗ det(div ξ) ≃ λ(L_{xt}) ⊗ det(div eₙ)` goes down along `ξ` and up
    along `eₙ`, using D3d-2c's frame steps.
  - `presElt P x := pairOf (presΦ P x) (presΦ P 1)`, a generator of `⟨L_x, L_t⟩`.
  - `presBiadd P a b := biaddOf (presElt P (ab)) (presElt P a) (presElt P b)`.
  - `presElt_same_n`: for presentations with the same `n`,
    `χ(x) · presElt P' x = presElt P x`, with `χ` D3d-2c's character.
  - `presElt_mulE`: refining `(n, ξ)` to `(n + m, ξ eₘ)` does not change `presElt`
    (`presΦ_mulE`, with `det(eₙ) ⊗ det(eₘ) ≃ det(eₙ₊ₘ)` from `fstep_comp` and `fstep_congr`).
  - **`presBiadd_indep`**: `presBiadd P a b = presBiadd P' a b` for all presentations `P`, `P'`.
    Both are refined to level `n + n'`, then compared by `presElt_same_n` and `biaddOf_indep`.
  - `exists_pres` (from D3c-1's `exists_section`); `canonBiadd`, `canonBiadd_eq`,
    `canonBiadd_elt`.
- **What is and is not canonical.**
  - The isomorphism `canonBiadd a b t` is canonical: independent of the moving section, of `n`,
    and of all choices in the steps (it uses only `stepN`, which is model-independent by D3d-2a).
  - The generators `presElt P x` are not canonical: they move by a character of `A₀₁ˣ`.
  - The chart frames are part of the setup (`L_u` is given by its transition function `u` on the
    two charts).
- **Not done.**
  - Comparing D3c-2's `biaddOfSection`, which uses un-normalized steps along `nE` and `cubeNorm`,
    with `canonBiadd`. Downstream work uses `canonBiadd`.
  - Restating the other rows of "Results that inherit the model-dependent sign" via `stepN`
    (D3d-3b).
- **Reused.** D3d-2c (`fstep`, `fstep_comp`, `fstep_congr`, `reciprocity`, `chi_mul`, `eSec`),
  D3c-1 (`exists_section`), `homCancel`, `endLineEquiv`, `pairDet`.
- **Generality.** All `P1Cover`s over connected bases; all chart-trivial line bundles.
- **Elaboration.** About 2 minutes. `presElt_same_n` and `presΦ_mulE` need raised heartbeats
  (2M, 4M). The slow steps were rewrites inside frame steps, which were replaced by explicit
  `congrArg`/`trans` terms and pre-stated hypotheses.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d3_canonical_biadditivity.txt`:
  20 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source
  scan is clean.

## D3d-3b details (2026-10-28): canonicity of the chart divisor step

`Deligne/DivisorCanon.lean`, `DivisorCanonIndep.lean`, `DivisorCanonModels.lean` (split into three
cached modules of under 200 lines each).

- **Proved in general** (two-chart data `(M₀, M₁, M₀₁; r₀, r₁)` with `M₀` an `A₀`-module, `D ⊂ U₀`
  an effective divisor, any nontrivial ring):
  - `divW f`: the chart divisor step computed with an arbitrary window `f : Rᵏ → M₀₁` for
    `M(−D)`, between arbitrary models of `C(M)` and `C(M(−D))`.
  - `divisorDetOfModels_eq_divW`: D4c-4's step is `divW` for the window `v₁ ∘ b⁻¹`, followed by
    `detRestrict`.
  - `divW_extend`: extending the window by `l` columns multiplies the step by `(−1)^{l·deg D}`.
    `divW_indep`: `(−1)^{k·deg D} divW f` does not depend on `f`.
  - `divW_models`: `divW` is natural in both models.
  - **`divisorDetOfModels_canon`**: for models `(Q, b)`, `(Q', b')` of `C(M(−D))` with `n`, `n'`
    columns and models `P`, `P'` of `C(M)`,
    `(−1)^{n·deg D} (modelIso_Q ⊗ 1) ∘ divisorDetOfModels = (−1)^{n'·deg D} divisorDetOfModels' ∘ modelIso_P`.
- **Reused.** D3d-2a's `ses_jFp`, `isLift_jFp`, `detQ_acyclic'`, `detSES_twoFilt`, `appL`; D4b-1's
  `fp_ses`; D1c's `modelIso_trans`, `modelIso_eq`.
- **Not done.** The composites in the sign table built on `divisorDetOfModels` or
  `twoChart_detDivisor` are not restated one by one. Each is a composite of such steps with
  model-independent maps, so its normalization is the product of the per-step signs.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d3b_divisor_step_canon.txt`:
  10 reports, all `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source
  scan is clean.

## D3d-4a details (2026-10-28, partial): the sign of (7.5.1) under normalized steps

`Deligne/LineScale.lean`, `Deligne/Var2Sign.lean`.

- **General line algebra** (any commutative ring): `arrowCongr_smul`; `homCancel_natural`,
  `homCancel_symm_natural`; `congr_refl_smul(')`; `assembly_smul`, `assembly_natural` (for
  assemblies `T ∘ arrowCongr α β`); `var2Lines_smul`: rescaling D4c-1's two steps by `c`, `d`
  rescales `var2Lines` by `c d⁻¹`; `var2LinesN`, `var2LinesN_eq_trans`, `var2LinesN_eq_self`.
- **(7.5.1), general** (`var2OfSerreDataN`, `var2OfSerreDataN_eq`): built from D3d-3b's normalized
  steps `(−1)^{n·deg D}·divisorDetOfModels`, it equals `(−1)^{(a+b)·deg D}·var2OfSerreData`, `a`,
  `b` the windows of the models of `𝒪` and `ω ⊗ L^{-1}`. Its two steps are model-independent by
  `divisorDetOfModels_canon`. The Serre duality maps `SL.det`, `SO.det` are taken as given; their
  own model dependence is not examined here.
- **Instances**: `wVar2N_eq` (Weierstrass, windows `1` and `3m`, or `1`, `1` for `m = 0`;
  `deg = 3m`) and `p1Var2GenN_eq` (`ℙ¹_R`, windows `0` and `d + 1`; `deg = d`): the sign is `+1`,
  since the exponent is of the form `n(n+1)`.
- **Technical finding (affects the rest of D3d-4).** Equations between maps on `detCx`-typed lines
  and maps through `var2Lines`/`CBun.lam` must be stated as equalities of `LinearEquiv`s between
  definitions with the same declared type. Elementwise statements make the unifier compare
  `LinearMap.addCommMonoid` with `AddCommGroup.toAddCommMonoid LinearMap.addCommGroup` on nested
  hom-types, which does not terminate within 2M heartbeats. For the same reason `CBun.lam` must stay
  a `def` with `inferInstanceAs` instances: the previous WIP made it an `abbrev`, which breaks
  instance synthesis for `λ ⊗ λ` (`DetPairing.lean`); that change is reverted.
- **Reused.** D4c-1 `var2Lines`, `homCancel`; D4e-1 `var2OfSerreData`; D4c-4 `wDivL`, `wDivω`,
  `wVar2`; D4c-1 `p1DivisorDet`, `p1Var2Gen`; D3d-3b `divisorDetOfModels_canon` (for the claim
  that the normalized steps are canonical).
- **Open in D3d-4.** D3b-1 (`pairDetDivisor`, `pairDetAdd`, …), D3b-2 (`GDiv.step`-based) and
  D4f-1 (`mPairMul`) restatements with model independence over `CBun.withModel`. These are in
  progress in the uncommitted `Remodel.lean`/`LineNat.lean`, to be redone at the `LinearEquiv`
  level. D4b-1's `twoChart_detDivisor` (used by `p1DivisorDet`) is not restated separately. The
  comparison of D3c-2's `biaddOfSection` with `canonBiadd` is also open.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d4a_var2_sign.txt`: 20
  reports, all within `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source
  scan is clean.

## D3d-4b details (2026-10-28, partial): the normalized (7.2.1) is independent of the models

`Deligne/Remodel.lean`, `Deligne/LineNat.lean`, `Deligne/PairDivisorN.lean`. Over any nontrivial
commutative ring, for D3b-1's two-chart bundles `CBun`.

- **Changing models.** `CBun.Model B` is another perfect model `P → C(B)` with `P¹ = Rⁿ`;
  `B.withModel m` is the same bundle with that model; `B.remodel m : λ(B) ≃ λ(B with m)` is D1c's
  `modelIso`. `modelIso_compIso`: `modelIso` is unchanged under an isomorphism of the target
  complex. `IsTwist.remodel`: a twist stays a twist for any models.
- **`divStepN`** `= (−1)^{n'·deg D}·divStep` (`n'` the window of `B(−D)`).
  **`divStepN_remodel_equiv`**: `remodel ≫ divStepN' = divStepN ≫ (remodel' ⊗ 1)` for all model
  changes of `B` and `B(−D)`, from D3d-3b's `divisorDetOfModels_canon`.
- **Line algebra** (any commutative ring): `pairLines_smul`, `pairLines_natural`, and their
  equivalence-level forms `pairLines_smulOfUnit`, `pairLines_natural_equiv`;
  `trans_smulOfUnit_comm`.
- **(7.2.1).** `pairDetDivisorN`, D3b-1's `pairDetDivisor` with normalized steps;
  **`pairDetDivisorN_eq`**: `pairDetDivisorN = (−1)^{(n_M+n_𝒪)·deg D}·pairDetDivisor`, as
  equivalences; **`pairDetDivisorN_remodel`**: `pairRemodel ≫ pairDetDivisorN' = pairDetDivisorN`
  for every change of the models of `𝒪`, `𝒪(D)`, `M`, `M(D)`. So `⟨𝒪(D), M⟩ ≅ N_{D/S}(M|_D)`
  is canonical after normalization.
- **Heartbeats.**
  - `divStepN_remodel_equiv` needs 1M: one transport from the `detCx` instance world to the
    `CBun.lam` world.
  - `pairDetDivisorN_eq` needs 1M and `pairDetDivisorN_remodel` needs 4M, the same bounds as
    D3b-1's own `pairDetDivisor`/`pairDetAdd`: matching steps against `pairLines`' slots compares
    the exterior-power and norm-line instance paths.
  - The previous WIP's attempt to make `CBun.lam` an `abbrev` is reverted; see D3d-4a.
- **Reused.** D3d-3b `divisorDetOfModels_canon`; D1c `modelIso_eq`, `IsLift.exists`; D3b-1 `CBun`,
  `IsTwist`, `divStep`, `pairDetDivisor`, `pairLines`, `rearr`, `rearr'`; D4c-1 `homCancel`;
  D3d-4a `arrowCongr_smul`, `homCancel_symm_natural`, `neg_one_units_ratio'`.
- **Open in D3d-4.**
  - The cube `pairDetAdd` and its corollaries (`pairDetAddLeft`, `pairDetDiff`,
    `pairDetTwoCharts`): same method, needs `cubeLeft`/`cubeRight` naturality, including
    naturality of `homTensorInv`.
  - D3b-2's `GDiv.step` rows: `GDiv.remodel` and `stepN_remodel` exist in scratch
    (`../s/i.lean`), not yet promoted.
  - D4f-1's `mPairMul`.
  - D4b-1's `twoChart_detDivisor`.
  - D3c-2's `biaddOfSection` vs `canonBiadd`.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d4b_divisor_pairing_models.txt`:
  19 reports, all within `[propext, Classical.choice, Quot.sound]`; both commands exit 0; the
  source scan is clean.

## F1a details (2026-10-28, partial): chart coordinates on the overlap

`Deligne/FieldChart.lean`, over a field `k`, for a unit `u₀ ∈ A₀₁ˣ`, with `ψ = eval₂ (T ↦ u₀)`:
- `chartMap u₀ σ b : k[T^±]ⁿ → A₀₁`, `v ↦ ∑ ψ(vᵢ) σ(bᵢ)`, for a chart basis `b` over `k[X]`;
- `chartMap_smul`: it is `ψ`-semilinear;
- `chartMap_coords`: it restricts to `σ` on coordinates;
- `chartMap_injective`, `chartMap_surjective`: it is bijective when `σ` is injective and
  `A₀₁ = A[1/θ(X)]`;
- `fill_toLaurent`, `fill_invert`: clearing denominators for both charts.

These are general (any field `k`, any chart ring with a finite basis). Open: F1b `P1Cover.ofField`
(see "Current state and next steps"). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-28_F1a_field_chart.txt`: 7 reports, all
`[propext, Classical.choice, Quot.sound]`; both commands exit 0; the source scan is clean.


## Actual native exterior/unit norm receiver — checked 2026-10-29

`ArithmeticCartierNormDescent` now constructs
`arithmeticCartierNormNativeExteriorEquiv` on the literal original
finite-support HR0 exterior lines. Its degree is the PRODUCED generic
Cartier-algebra rank; finite/projective hypotheses are discharged from the
original finite-flat divisor. Explicit universal-wedge/native-ideal maps
and ideal multiplication attach the SAME published integral norm.

`arithmeticCartierNormSupportedExteriorEquiv` uses literal
HR0(pullback Eι unitC), via the canonical supported-unit H0→Γ(E,O) map.
Native and supported-unit squares, and WHOLE every-vector triangles to the
SAME canonical geometric generic norm, are proved. The data-first generic
precomposition retains the original module dictionaries; no action or
comparison premise is supplied. Distinct supported-unit/unitE carriers and
native reference bases are still related by maps, not identified.

Receipt `verification/codex-deligne-arithmetic-cartier-native-exterior-20261029`
binds329 source owners/all artifacts/3configs (1fresh,328retained),9ordinary
standard-only reports/all exported types,4Prop guards,two10parameter/
every-vector/actual-HR0/SAME-generic-norm guards and exact canonical
precomposition producer/body guards. New proofs use default limits.

Immediate exact paper consumer: transport the actual supported determinant
DATA degree/reference coordinates to this common exterior degree and feed
the original pairing/cube7.4.1 middle arrow. Then actual intrinsic cube
coherence→Ic²9.7.4–9.7.9→factor9.8.1→original Theorem9.9.
This closes the native exterior/unit norm prerequisite, not intrinsic cube
or final RR. Independent Mumford12, derived RΓ determinant identification,
normalized Serre and SAME-map metrics remain OPEN. Full Deligne paper ACTIVE;
all numbered obligations and original proper/smooth/base hypotheses retained.


## Original native determinant-data pairing/tensor attachment — checked 2026-10-29

`ArithmeticCartierNativePairingTensor` proves the actual
`curveAcyclicQuotientData.rank` equals the produced generic Cartier-algebra
rank, then transports literal supported HR0 exterior degrees. Its
`arithmeticPairingNegativeCommonExteriorNorm` consumes the ORIGINAL
negative-Cartier arithmetic pairing, with its original nonacyclic insertion
and finite-projective complex TERMS; no generic H0/H1 replacement is made.

`arithmeticSupportedNativeDetToCommonExterior` uses the SAME explicit native
wedge/reference isomorphism and produced degree transport.
`arithmeticCartierNativeDeterminantTensorEquiv` therefore acts on the actual
original native determinant-data lattices, using the published canonical
supported-unit exterior norm. The WHOLE every-native-vector receiver square
is proved. No rank, reference-basis equality, tensor comparison, correcting
scalar or final RR premise is supplied.

Receipt `verification/codex-deligne-native-pairing-tensor-20261029` binds679
source owners/all artifacts/3configs (1fresh,678exact retained),6ordinary
standard-only reports/all types and proposition/every-vector/native-data/
SAME-map/exact-conjugation guards. Joint old pairing and new norm owners
match without source conflicts, donor edits or overlays. Default new limits.

Next exact §7.4 consumer: actual negative-Cartier pairing tensor map and
balanced genuine twist cube, with intrinsic coherence and frame/cover/base
change descent. Then Ic²9.7→factor9.8→original Theorem9.9. Independent
Mumford12, genuine derived RΓ determinant identification, normalized Serre
and SAME-map metrics remain OPEN. Full Deligne paper ACTIVE; original
proper/smooth/base hypotheses retained.


## Actual ordinary negative-Cartier pairing tensor — checked 2026-10-29

`ArithmeticNegativeCartierPairingTensor` constructs the actual ordinary
map `P(O(-E),L⊗M) ≃ P(O(-E),L)⊗P(O(-E),M)` on the original chosen arithmetic
lambda carriers. No four independent CBun objects or supplied tensor norm,
Serre or RR endpoint occurs in its interface. The actual native determinant
tensor norm produces the inverse-Hom split; invertible projective lines
are used without a global integral basis.

The WHOLE arithmetic pairing/native-Hom square holds on EVERY pairing
vector. The native evaluation law holds for EVERY original native φ,t,o:
applying the canonical Hom-tensor map to the produced split at the SAME
native tensor image of `t⊗o` gives exactly `o⊗φ(t)`. Order is retained
explicitly and there is no correcting scalar. The native-Hom map, square
and evaluation certificate are constructed together from C/E/L/M.

Receipt `verification/codex-deligne-negative-cartier-pairing-tensor-20261029`
binds685 source owners/all artifacts/3configs:6fresh (1new actual owner and
5unchanged pure line/determinant donors),679exact retained. Six ordinary
standard-only reports cover all4actual and2used donor types. Independent
actual-carrier/9parameter/every-vector10parameter/every-native-φ,t,o12parameter/
SAME-native-map/exact-evaluation-order/no-correction guards pass. New proofs
use default limits; existing donor local budgets are preserved. The exact
pre-existing finite-model opacity barriers are reused without kernel trust
changes or model/action transport.

These are ORDINARY maps on the original chosen arithmetic lambda carriers.
Full graded/model/frame-cover-base-change coherence remains OPEN, as do
balanced genuine twist/cube, Ic²9.7→9.8→original9.9, independent Mumford12,
genuine derived RΓ determinant identification, normalized Serre and SAME-map
metrics. Full Deligne paper ACTIVE; proper/smooth/base hypotheses retained.
