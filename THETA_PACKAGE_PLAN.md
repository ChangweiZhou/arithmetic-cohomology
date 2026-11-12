# Theta package plan (Riemann surfaces, genus g ≥ 1)

Consumers: Faltings δ (M8 in FRR_ROADMAP_NOETHER.md) and the Jorgenson session, which uses it on plumbing
surfaces. Status markers: **[C]** checked in source or Mathlib during this survey. **[M]** classical
mathematics, not yet in Lean. **[?]** a conjecture or design guess that still needs confirming.
No file was compiled for this plan.

## 0. Survey facts

| Item | Status |
|---|---|
| `ArithCoh.Jorgenson.Surface.FiniteHolAtlas M` (ι, fintype, chart, cover, holo), frozen in `Surface/HolAtlasCore.lean`. This is a Mathlib-only `module`. `ofCompactManifold` is an **existential** (`∃ S, ∀ i, S.chart i ∈ atlas ℂ M`). `ofComplexFibre` gives `Nonempty`. | [C] (coordinator; HolAtlasSurface.lean on branch) |
| `ArithCoh.Archimedean.AtlasPort.LineAtlas M`, from `Surface/AtlasPort/Core.lean` (129 lines). Here `M : Type` (universe 0) and `ι : Type`, with no Fintype. `compact` and `t2` are fields. There is no bridge to FiniteHolAtlas. | [C] |
| Codex `Degeneration/SurfaceDifferentials.lean`: `differentialSpace S E`, `Differential`, `coefficient_transform`, `period` (143 lines). Also `SurfaceChartChains.lean`: `ChartChain S n` with `start`, `finish`, `path`, `integral` (89 lines). These import the heavy `HolAtlasSurface` (Plumbing). | [C] |
| **Junk defect.** `differentialSpace` constrains `a i z` only on `(chart i).target`, so its values off the target are free. That makes the space infinite-dimensional, and `finrank` is 0. A genus defined as finrank of this space would be wrong. The same holds for any section space of the "tᵢ holomorphic on target + cocycle" shape. | [C] (carrier read) |
| Jorgenson `ForwardRiemannThetaDegeneration.lean` (559 lines, Mathlib-only), namespace `ArithCoh.Jorgenson.Theta`. It has `thetaTerm`, `riemannTheta Ω` (**z = 0 only**), `imMat`, `quad`, `summable_gauss*`, `exists_uniform_of_pos`, `det_schur` and `OneNodePeriods`. `FayActualOneNodePeriods.oneNodePeriods` has `Ω n i j = (bCycles n i).integral (form n j)`: row = B-cycle, column = A-normalised form. Its docstring says "symplectic-marking theorem remains separate". | [C] |
| X_σ `ThetaFamily/` (310 files, 28.7k lines). No `.olean` exists for any Abel* file. Neither `ComplexFibreUnitCorrectedHolomorphicForms`, `ComplexFibreAnalyticSerrePerfectPairing` nor `M5GagaRR` is built. The Green files (`M5ArakelovGreen`, `ComplexFibre*Green*`) are built. Abel* contains no `sorry` or `axiom`. | [C] |
| X_σ periods (unbuilt): `abelPeriodHom : Additive π₁ →+ (Forms →ₗ ℂ)` via the homotopy-invariant path integral; `abelNormedIntegralPeriods_isZLattice`; `abelIntegralPeriods_finrank_eq` (rank = dim_ℝ Forms*); `AbelPeriodTorus` (compact, T2, complex manifold); `abelPeriodMap_contMDiff`; `abelPeriodCharacterH1Map_injective`; `abelUnitDolbeaultH1_real_finrank_eq_dualForms`. **Basis-free**: there is no marking, no Ω and no intersection form. | [C] |
| Riemann–Roch on X_σ: `M5GagaRR.CurveRRData` is a **numerical shell**. Serre duality, χ-step, degrees and h⁰ vanishing are all structure fields (named hypotheses). No analytic or algebraic `h⁰(D) − h⁰(K−D) = deg D − g + 1` exists anywhere in the tree. | [C] |
| X_σ ∂̄-kernel: `ComplexFibreLineZeroHolomorphic` and `complexFibreGlobalLineDbar_eq_zero_iff_holomorphic` (ComplexFibreLineDbarKernel.lean). | [C] |
| Mathlib, present: `jacobiTheta₂` (with `_add_left`, `_add_left'`, `hasFDerivAt_jacobiTheta₂`), `differentiable_tsum` and `hasFDerivAt_tsum` (any normed domain, so usable on ι → ℂ), `ZLattice`/`IsZLattice`/`ZSpan`, `Matrix.PosDef`, `FundamentalGroup`, `Abelianization`, covering-space lifting, `IsManifold`, `contDiffGroupoid`. | [C] |
| Mathlib, missing: complex tori; Hartogs or several-variable analyticity from differentiability; a usable singular H₁ (`singularHomologyFunctor` exists, but only the totally-disconnected computation is there); the Hurewicz theorem; intersection forms; surface classification and canonical dissection; Riemann theta in g variables. | [C] |

## (a) Setting decision: the abstract FiniteHolAtlas (decided by the coordinator)

Trade-offs, for the record. X_σ-only would reuse 28.7k lines of Abel periods directly. But it locks out the
plumbing family, which is the Jorgenson consumer, and X_σ's period theory is basis-free and unbuilt anyway.
The abstract route serves both consumers. Its cost is that it must re-establish finite-dimensionality and
periods on the atlas, and that X_σ facts reach it only through bridges (§d). Neither setting has H₁ or an
intersection form. We therefore make the **marking an explicit input whose defining property is analytic**
(§b). X_σ then becomes one instance through `ofComplexFibre`, or through `ofCompactManifold` together with
`complexFibre_isManifold`.

**What the interface must expose:** (i) a junk-free holomorphic section space for a cocycle on a
FiniteHolAtlas; K is the cocycle `deriv ∘ transition`. (ii) Integrals of sections of K along closed chart
chains. (iii) An area pairing ⟨ω,η⟩ = (i/2)∫ω∧η̄ through a chart partition of unity. (iv) A
FiniteHolAtlas+cocycle → LineAtlas bridge (Jorgenson asked for it).

Universe note. Their `LineAtlas` needs `M : Type`, so the spin statement is stated for
`S : FiniteHolAtlas.{0} M`. Everything else stays universe-polymorphic.

## (b) Route with the fewest new foundations

1. **No homology: use a marking characterised by the Riemann bilinear identity.** Let κ be finite, and let
   aᵢ, bᵢ be closed chart chains. A marking requires:
   (α) for all holomorphic ω, η: Σᵢ (Aᵢω·Bᵢη − Bᵢω·Aᵢη) = 0;
   (β) ⟨ω,η⟩ = (i/2)·Σᵢ (Aᵢω·conj Bᵢη − Bᵢω·conj Aᵢη), for every chart partition;
   (γ) generation: every closed chain's holomorphic period functional is a ℤ-combination of the A- and
   B-functionals.
   [M] By Hodge, H¹(ℂ) = H^{1,0} ⊕ conj H^{1,0}, and the cup product pairs these as in (α) and (β). So
   (α)+(β)+(γ) is equivalent to the classical condition that "[aᵢ],[bᵢ] is a ℤ-basis of H₁ with
   intersection matrix J". This equivalence is a documented theorem, not an assumption. No H₁, π₁
   abelianisation or polygon model is needed. The topological content lies in *producing* a marking
   (T6), which is where the canonical dissection or Stokes argument lives. For plumbing, that is the
   Jorgenson session's "separate marking theorem".
   Sign check [C by hand]: for ω = Σ xⱼωⱼ with x real, A = x and B = Ωx, so ⟨ω,ω⟩ = Σ Im(x̄ᵢ(Ωx)ᵢ) = xᵀ(Im Ω)x.
   This matches the classical a·b = +1 with Ωᵢⱼ = ∫_{bᵢ} ωⱼ (Jorgenson's row/column convention).
2. **The bilinear relations then cost only analysis on the atlas.** (α) gives Ω symmetric. (β) gives
   Im Ω > 0 and A-period injectivity, hence genus ≤ |κ|. The reverse inequality (|κ| = genus, which is
   existence of the normalised basis) is Hodge-level. On X_σ it comes from
   `abelIntegralPeriods_finrank_eq` + `abelUnitDolbeaultH1_real_finrank_eq_dualForms` together with (γ).
   On the abstract atlas it needs the ported Dolbeault stack.
3. **θ needs no surface** (T1, T2). Port the Gauss bounds from Jorgenson's Mathlib-only file. Get
   holomorphy in z from `differentiable_tsum` on ι → ℂ; Mathlib has no Hartogs, so we state
   `Differentiable ℂ`, not analyticity. Get non-vanishing from the Fourier coefficient
   ∫_{[0,1]^g} θ(x+iy) dx = 1.
4. **Riemann vanishing without a polygon** [M, the route is a design choice]. Treat θ(A(P)−e) as a section
   of a line bundle on M. Then: deg = g by curvature (Poincaré–Lelong with the θ-metric, and ∫ A*ω_J = g
   via (β)); the X_σ Green function is built and can supply the log-singular Stokes step. Use Abel in
   Picard form: Pic⁰ ≅ H¹(O)/H¹(ℤ) ≅ J, which reuses the character→Dolbeault injection. Define κ as the
   constant with O(div θ(A(·)−e)) ≅ L₀ ⊗ χ_e. Then RR (deg g−1 and deg g) together with Jacobi inversion
   give Θ = W_{g−1} + κ. **RR must be built**: the tree has only the `CurveRRData` shell. Analytic RR
   comes from Serre duality (exists on X_σ, unbuilt) plus the skyscraper step. Its dimension input is the
   genus T0 defines. Avoid the classical ∮ θ'/θ over a cut polygon; it needs the dissection.
5. **Spin characteristic, defined intrinsically by monodromy** [M; the convention is ?]. For an embedded,
   C¹-closed chain γ and a spin cocycle (c, h) with h·c² = T'·(h∘T), set q(γ) = 1 iff the continuous
   square root u with u²·h·γ′ > 0 returns to itself. Then ε = (q(aᵢ)), ε′ = (q(bᵢ)). Checked by hand: on a
   torus with trivial L and straight loops, the lift is periodic, so ε = ε′ = 1 and θ[1,1] = θ₁ is odd,
   consistent with h⁰(O) = 1. Parity agrees with Atiyah: h⁰ ≡ Arf q = ε·ε′ (mod 2). The general
   identification of q with the half-period A(D) + κ (Johnson) is milestone T11.

## (c) Milestones (namespace `ArithCoh.Theta`, directory `RequestProject/Theta/`; every file a `module` with `public import`, defs under `@[expose] public section`)

Size calibration: AbelPeriodQuotient + Atlas + ChartTransitions + ComplexManifold come to 285 lines for a
period torus with its complex atlas. The Abel path-homotopy invariance files come to 323. AbelCharacter*
is 2.1k. Codex Fay* is 4.1k. The whole ThetaFamily is 28.7k.

### T0: Statement file for (a)–(d), with fixed names (Jorgenson's first request)
Files: `Theta/Core/Sections.lean`, `Theta/Core/Marking.lean`, `Theta/Core/Theta.lean`,
`Theta/Core/Statements.lean`. Imports: vendored HolAtlasCore (exact commit hash), cherry-picked
`AtlasPort/Core.lean` (its 6 Chart* imports are byte-identical here [coordinator]), Mathlib. Codex chains
are reached either by asking Jorgenson to re-base SurfaceDifferentials, SurfacePeriodBounds and
SurfaceChartChains onto HolAtlasCore, or, as a fallback, through our own `Theta.ClosedChain` with the same
fields and a bridge lemma kept on their branch.
Size 500–800 lines. Risk: low mathematically, high in design, because the names freeze. Contents:
definitions, Props and the trivial lemmas (submodule closure, `toLineAtlas`).
```lean
variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)
-- Sections.lean
structure LineCocycle where coeff : S.ι → S.ι → ℂ → ℂ; coeff_zero; coeff_analytic; coeff_self; coeff_comp
  -- field shapes copied verbatim from LineAtlas; transition := Conformal.transition S.chart
def canonicalCocycle : LineCocycle S          -- coeff i j z = if z ∈ (transition ..).source then deriv (transition S.chart i j) z else 0
def LineCocycle.sections (c) : Submodule ℂ (S.ι → ℂ → ℂ)
  -- t i AnalyticOnNhd on (chart i).target ∧ t i z = 0 off target (junk-free; fixes the finrank defect)
  -- ∧ ∀ i j z ∈ (transition S.chart i j).source, t i z = c.coeff i j z * t j (transition S.chart i j z)
def LineCocycle.h0 (c) : ℕ := Module.finrank ℂ c.sections
abbrev holForms : Submodule ℂ (S.ι → ℂ → ℂ) := (canonicalCocycle S).sections
def genus : ℕ := Module.finrank ℂ (holForms S)        -- (d); the genus-law `genus : Surf → ℕ` instantiates with this
def AtlasPort.LineAtlas.holSections (L : LineAtlas M) : Submodule ℂ (L.ι → ℂ → ℂ)  -- same shape, for any LineAtlas
def AtlasPort.LineAtlas.h0 (L) : ℕ := Module.finrank ℂ L.holSections               -- exposed analytic h⁰ (c)
def LineCocycle.toLineAtlas [CompactSpace M] [T2Space M] (c : LineCocycle S) : LineAtlas M  -- (M : Type)
theorem LineCocycle.h0_toLineAtlas : c.toLineAtlas.h0 = c.h0
def differentialToHolForm : Differentials.Differential S ℂ →ₗ[ℂ] holForms S   -- indicator of target (only if re-based)
-- Marking.lean
def chainIntegral (γ : ClosedChain S) : holForms S →ₗ[ℂ] ℂ            -- Σ segment periods, as in Codex `integral`
structure ChartPartition where ρ : S.ι → M → ℝ; cont; nonneg; tsupport_sub : tsupport (ρ i) ⊆ (S.chart i).source; sum_one
def formInner (P : ChartPartition S) (ω η : holForms S) : ℂ :=
  ∑ i, ∫ z in (S.chart i).target, (P.ρ i ((S.chart i).symm z) : ℂ) * ω.1 i z * conj (η.1 i z)
structure SymplecticMarking (κ : Type*) [Fintype κ] [DecidableEq κ] where
  a b : κ → ClosedChain S
  holo_alt : ∀ ω η, ∑ i, (A i ω * B i η - B i ω * A i η) = 0                 -- (α)
  inner_eq : ∀ P ω η, formInner S P ω η = (I/2) * ∑ i, (A i ω * conj (B i η) - B i ω * conj (A i η))  -- (β)
  generates : ∀ γ : ClosedChain S, ∃ m n : κ → ℤ, ∀ ω, chainIntegral S γ ω = ∑ i, (m i * A i ω + n i * B i ω)  -- (γ)
def IsNormalizedPeriodMatrix (m) (Ω : Matrix κ κ ℂ) : Prop :=
  ∃ ω : κ → holForms S, (∀ i j, A i (ω j) = if i = j then 1 else 0) ∧ ∀ i j, Ω i j = B i (ω j)
def periodMatrix (m) : Matrix κ κ ℂ := if h : ∃ Ω, IsNormalizedPeriodMatrix S m Ω then h.choose else 0  -- (a)
-- Theta.lean (Mathlib only; shared with T1)
def IsSiegel (Ω : Matrix ι ι ℂ) : Prop := Ω.IsSymm ∧ (Ω.map Complex.im).PosDef
def thetaTerm (Ω) (z : ι → ℂ) (n : ι → ℤ) : ℂ := cexp (π*I*∑ i, ∑ j, n i*Ω i j*n j + 2*π*I*∑ i, n i*z i)
def riemannTheta (Ω) (z) : ℂ := ∑' n, thetaTerm Ω z n
def thetaChar (α β : ι → ℝ) (Ω) (z) : ℂ := ∑' n, cexp (π*I*Q Ω (n+α) + 2*π*I*⟪n+α, z+β⟫)
abbrev HalfChar (ι) := (ι → ZMod 2) × (ι → ZMod 2)
def HalfChar.theta (c : HalfChar ι) Ω z := thetaChar (c.1.val/2) (c.2.val/2) Ω z
-- Statements.lean: Props only, proved later
def NormalizedBasisExists (m) : Prop := ∃ Ω, IsNormalizedPeriodMatrix S m Ω                     -- (b)
def RiemannBilinear (m) : Prop := NormalizedBasisExists S m ∧ IsSiegel (periodMatrix S m)       -- (b)
def GenusEqMarkingCard (m : SymplecticMarking S κ) : Prop := genus S = Fintype.card κ           -- (d)
structure ImmersedLoop ... -- embedded, C¹-closed chain (velocity transported across joins and the seam)
def SpinData (c : LineCocycle S) : Prop :=          -- L ⊗ L ≅ K
  ∃ h : S.ι → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (h i) (S.chart i).target ∧ ∀ z ∈ (S.chart i).target, h i z ≠ 0) ∧
    ∀ i j z, z ∈ (transition S.chart i j).source →
      h i z * c.coeff i j z ^ 2 = (canonicalCocycle S).coeff i j z * h j (transition S.chart i j z)
def spinQuadratic (c) (hc : SpinData S c) (γ : ImmersedLoop S) : ZMod 2   -- 1 iff the square-root lift is periodic
def IsSpinCharacteristic (m) (hm : ∀ i, embedded (m.a i) ∧ embedded (m.b i)) (c) (hc) (ε : HalfChar κ) : Prop :=
  ε = (fun i => spinQuadratic .. (m.a i), fun i => spinQuadratic .. (m.b i))
def SpinThetaVanishing (m) (c) (hc) : Prop :=                                                     -- (c)
  ∀ ε, IsSpinCharacteristic .. ε → (c.h0 = 0 ↔ ε.theta (periodMatrix S m) 0 ≠ 0)
```
Notes. `A i ω := chainIntegral S (m.a i) ω`, and likewise for B. Jorgenson's (a) is met by T4's
`periodMatrix_eq_of_isNormalized`. For their data, `IsNormalizedPeriodMatrix` follows from
`a_periods` + `oneNodePeriods_matrix` via `differentialToHolForm`, because chains run inside chart
targets. They still owe the proof that their cycles form a `SymplecticMarking`.
Bridges to keep on their branch: `riemannTheta Ω 0 = Jorgenson.Theta.riemannTheta Ω` (by rfl modulo the
z-term) and `Ω.map im = imMat Ω`.
[?] Whether `ImmersedLoop` should instead be fields of the marking, as optional `regular` data, needs
agreement with Jorgenson. If their chains have corners, `spinQuadratic` needs smoothed representatives.

### T1: θ for abstract Ω with Im Ω > 0 (no surface)
`Theta/Analytic/{Summable,Holomorphic,QuasiPeriodic,Characteristic,Nonvanishing}.lean`.
Declarations:
- `summable_thetaTerm (hΩ : (Ω.map im).PosDef) (z)`, locally uniform on compacts;
- `riemannTheta_differentiable : Differentiable ℂ (riemannTheta Ω)`;
- `riemannTheta_add_int (m : ι → ℤ)`;
- `riemannTheta_add_period : θ(z + Ωn) = cexp (-π*I*Q Ω n - 2*π*I*⟪n,z⟫) * θ z`;
- `riemannTheta_neg`;
- `thetaChar_eq_shift` (θ[α,β](z) = exp(…)·θ(z + Ωα + β));
- `HalfChar.theta_neg = (-1)^(ε·ε′)`, hence `HalfChar.theta_zero_of_odd`;
- `integral_riemannTheta_cube = 1`, hence `riemannTheta_ne_zero_somewhere`;
- `riemannTheta_jacobiTheta₂` (for g = 1, equal to Mathlib's).

Dependencies: Mathlib, plus Jorgenson's `summable_gauss_fin` and `exists_uniform_of_pos`, copied because
they are Mathlib-only. Size 1.5–3k. Risk: low; the Fourier-integral swap is the only fiddly part.
Interface first: none needed.

### T2: Abstract Jacobian and theta divisor
`Theta/Analytic/Jacobian.lean`, `ThetaDivisor.lean`.
Declarations:
- `periodLattice Ω : Submodule ℤ (ι → ℂ)` (ℤ^g + Ωℤ^g), with `periodLattice_isZLattice (hΩ)`;
- `Jac Ω := (ι → ℂ) ⧸ periodLattice Ω`, compact and T2, with `Jac.complexManifold`; generalise the
  285-line AbelPeriodQuotient/ChartTransitions/ComplexManifold pattern to any discrete full ZLattice;
- `thetaDivisor Ω : Set (Jac Ω)`, well defined by T1;
- `thetaDivisor_isClosed` and `thetaDivisor_ne_univ`.

Size 1–2k. Risk: low.

### T3: Forms and periods on the atlas
- `holForms_finiteDimensional`, which needs compactness. Route: Montel or Cauchy estimates on a shrunk
  finite cover (sup-norm unit ball compact), via Riesz.
- `genus_eq_of_compatible`, so the genus does not depend on the atlas.
- `formInner_indep` (partition independence) and `formInner_self_pos`.
- `chainIntegral` well defined: reuse Codex `period_chart_invariant`.
- Junk-free iso `holForms ≃ₗ Differential S ℂ ⧸ junk`.

Size 3–6k. Risk: medium; finite-dimensionality is the real analysis.

### T4: Bilinear relations from a marking
- `periodMatrix_symm` (α); `periodMatrix_im_posDef` (β);
- `aPeriods_injective`, giving `genus_le_card`;
- `periodMatrix_eq_of_isNormalized` (uniqueness);
- `riemannBilinear_of_card (h : genus S = card κ) : RiemannBilinear S m`;
- `periodLattice_eq_marking_periods` (γ).

Size 1–2k. Risk: low–medium. Dependencies: T0, T3.

### T5: Genus equals the marking rank (Hodge)
- `genusEqMarkingCard` for X_σ, through bridge B1 (§d) and the ThetaFamily lattice rank 2·dim;
- for the abstract atlas, via the ported Dolbeault/Laplacian AtlasPort stack.

Size 5–15k. Risk: high (abstract), medium (X_σ, once ThetaFamily builds). Interface first: state it as
`GenusEqMarkingCard`, which T0 already does.

### T6: Existence of markings
- X_σ: build loops from ThetaFamily's π₁ lattice basis. Proving (α) and (β) for them is Stokes on a
  dissection, i.e. surface classification.
- Plumbing: Jorgenson's separate theorem.

Size 10–30k+. Risk: **research-scale**, the main topological wall. Interface first: `Nonempty (SymplecticMarking S κ)` as a hypothesis of downstream results.

### T7: Abel–Jacobi and the theta section on M
- `abelJacobi m p₀ : M → Jac (periodMatrix S m)`, holomorphic; reuse `abelPeriodMap_contMDiff` on X_σ,
  composed with the normalised-basis iso V*/Λ ≅ ℂ^g/(ℤ^g+Ωℤ^g);
- `thetaPullback_degree = g`, via the θ-metric curvature, Poincaré–Lelong and the Green function.

Size 5–10k. Risk: high.

### T8: Abel's theorem and Jacobi inversion
Picard form: `abel_iff : D ~ D' ↔ AJ D = AJ D'`, using exp-sequence, Serre duality and character
injection; `jacobi_inversion : Surjective (AJ on effective deg-g)`.

Size 8–20k. Risk: high.

### T9: Riemann–Roch for line cocycles
Statement: `h0 c - h0 (K ⊗ c⁻¹) = deg c - genus S + 1`. Turn `CurveRRData`'s fields into theorems: Serre
duality (X_σ pairing, then ported) and the skyscraper step.

Size 8–20k. Risk: high. Interface first: `RiemannRochStatement S : Prop` in T0′.
Rev 5: on X_σ, T9 comes from roadmap MDol (Mittag-Leffler on the built Dolbeault theory, by induction on the
divisor), at 4–12k with medium risk. The Serre-pairing build is no longer a prerequisite.

### T10: Riemann vanishing and the spin form
- `riemannConstant m p₀`;
- `thetaDivisor_eq_W_add_kappa : Θ = W_{g−1} + κ`;
- `riemannVanishing_spin`, which discharges `SpinThetaVanishing` in Abel-characteristic form.

Size 5–15k. Risk: high. Dependencies: T7–T9.

### T11: Monodromy characteristic versus half-period (Johnson/Atiyah)
`isSpinCharacteristic_iff_halfPeriod : IsSpinCharacteristic .. ε ↔ AJ D + κ = (Ω ε + ε′)/2`.

Size 5–15k. Risk: high, and the conventions are uncertain [?]. Fallback: if this stalls, T0 can add
`IsSpinCharacteristicAbel` as a second, provably equivalent name.

Total for T0–T11: about 55–140k lines. This is consistent with M8's 80–200k once θ-metric curvature and
`faltingsDelta` are added.

## (d) Reuse map and build prerequisites

| Milestone | Feeds from | Must build or port first |
|---|---|---|
| T0 | HolAtlasCore (vendor at hash), AtlasPort/Core.lean (cherry-pick), Codex chains (re-base request) | nothing heavy; check the module-import chain compiles |
| T1 | Jorgenson `ForwardRiemannThetaDegeneration` Gauss lemmas; Mathlib `jacobiTheta₂`, `differentiable_tsum` | none |
| T2 | ThetaFamily AbelPeriodQuotient/Atlas/ChartTransitions/ComplexManifold (pattern only) | none (generalise; do not import X_σ) |
| T3 | Codex SurfaceDifferentials (`period_chart_invariant`), Jorgenson `Conformal.AtlasMetric` / area overlap | re-base onto HolAtlasCore |
| T4 | T0, T3 | none |
| T5 (X_σ) | AbelLoopPeriods, AbelPeriodLattice, AbelIntegerRealBasis, AbelDolbeaultDimension, ComplexFibreUnitCorrectedHolomorphicForms | **compile ThetaFamily (Abel* closure) and UnitCorrectedForms**; bridge B1: `holForms (ofComplexFibre atlas) ≃ₗ ComplexFibreUnitCorrectedHolomorphicOneForms` (2–4k) |
| T5 (abstract) | AtlasPort Dolbeault/Laplacian ports (AreaScalingClosedDbar …) | Jorgenson's port status |
| T7 | `abelPeriodMap_contMDiff`, AbelPeriodComplexManifold; M5ArakelovGreen / ComplexFibreGreen* (built) | T5-X_σ |
| T8 | AbelCharacterInjection, AbelCharacterDolbeault, ComplexFibreAnalyticSerrePerfectPairing | **compile the Serre pairing** |
| T9 | ComplexFibreAnalyticSerrePerfectPairing, ComplexFibreLineDbarKernel, `CurveRRData` (as target shape) | Serre pairing compiled |
| T10/T11 | T7–T9, T1–T2 | — |

## (e) The smallest milestones useful on their own

1. **T0**, the statements. It unblocks Jorgenson immediately: they can cite `genus`, `periodMatrix`,
   `SymplecticMarking`, `RiemannBilinear`, `LineAtlas.h0`, `SpinThetaVanishing` and
   `GenusEqMarkingCard`. Besides the definitions, the only proofs are the submodule axioms and
   `toLineAtlas`; about 1 week.
2. **T1**, θ(z,Ω) for any Ω with Im Ω > 0. It is Mathlib-only, needs no surface, strictly extends
   Jorgenson's z = 0 θ, and provides quasi-periodicity, holomorphy, characteristics, parity and
   non-vanishing. M8 needs these, whatever happens with T5–T6.

Then come T2, T3 and T4, which give Ω with the bilinear relations *conditional on* `genus = |κ|` and a
marking. That is genuinely useful: plumbing data, once proved to be a marking, lands in the Siegel space.

## Open items for coordinator and Jorgenson
- Agree the junk-free convention: tᵢ = 0 off the target. It is compatible with their shape, and their
  "= L² ker ∂̄" proof is unaffected. Otherwise `genus` and `h0` are 0.
- Re-base SurfaceDifferentials and SurfaceChartChains onto HolAtlasCore, or accept our `ClosedChain` and
  a bridge.
- Whether marking loops come with embedded C¹ representatives, which `spinQuadratic` needs.
- The HolAtlasCore commit hash, needed to vendor the file.

## Resolved with the Jorgenson session (2026-10-30)
- **Zero outside the chart target:** confirmed for both differentials and LineAtlas sections. Jorgenson adds this condition to `differentialSpace` when they rebase it.
- **Codex's SurfaceDifferentials, SurfacePeriodBounds and SurfaceChartChains:** Jorgenson rebases them onto HolAtlasCore in the commit that wires that file in. The namespace stays `ArithCoh.Jorgenson.Differentials`. We vendor all four files and do NOT write our own `ClosedChain`.
- **Marking loops:** the T0 marking structure must REQUIRE embedded C¹ representatives. Jorgenson proves their plumbing B_{g+1} satisfies this by smoothing at its two junctions. A_{g+1}, the core circle of the neck, is already embedded and smooth.
- **Universe 0** for the spin statements is accepted.
- **Hash for HolAtlasCore plus the rebased files:** pending. T0 starts once it arrives.
- **Update (2026-10-31):** Jorgenson's first rewire commit does NOT yet add the zero-outside-target condition to `differentialSpace`. That change comes in a later commit. T0 must therefore enforce the condition itself, in our own definitions: a junk-free subspace of `differentialSpace`, or an explicit hypothesis. The bridge to their space is added once their condition lands.

## Status after M8a and the follow-up (2026-10-31, lane Θ)

- **D01 analytic half: done.** `thetaInversionFormula : ThetaInversionFormula ι` for every finite `ι`
  (`Theta/Analytic/InversionGeneral.lean`), with `s Z = (gaussInt Z)⁻¹ = (∫_{ℝ^g} e^{πi xᵀZx} dx)⁻¹`.
  Route: Poisson summation on `ℤ^g` (`PoissonMulti.lean`, from Mathlib's `UnitAddTorus` Fourier series),
  the Gaussian Fourier transform for a real positive definite `Y` with complex frequency
  (`ThetaInversionReal.lean`), hence the case `Z = iY`; then analytic continuation in one variable along
  `t ↦ i·Im Z + t·Re Z` on a strip, where `θ` is holomorphic along holomorphic period-matrix families
  (`ThetaFamilies.lean`, which also proves `IsSiegel.neg_inv` and `IsSiegel.det_ne_zero`).
- **T5 (abstract):** reduced and sharpened. `HodgeRank.lean` proves
  `HarmonicPeriodsExist S m ↔ card κ ≤ genus S ↔ GenusEqMarkingCard S m`, and `realPeriods_injective`
  (the real-period map `holForms S → ℝ^{κ⊕κ}` is injective). What remains is exactly the surjectivity of
  that map, i.e. the existence of enough holomorphic forms.

### T5 sub-plan, rev 5 (2026-10-31): the Dolbeault–Hodge route on X_σ

This supersedes the Hodge–Weyl table below. Milestone MT5D in FRR_ROADMAP_NOETHER.md rev 5.

**Target.** `HarmonicPeriodsExist S m`, equivalently `card κ ≤ genus S` (HodgeRank.lean), for S the partition atlas
of X_σ and for every symplectic marking m. Compatible atlases follow by `genus_eq_of_compatible` and
`complexFibreAnalyticGenus_eq_theta_genus` (Arch/ComplexFibreArakelovGenusTheta.lean, built).

**What it uses.** Only the resolvent and closed-range half of the spectral stream, all built, in roadmap §1a rows
1–4. It uses no Weyl lemma, no C⁰ estimate and no heat semigroup. Research-scale items are marked **[R]**.
Estimated total 5–12k lines.

| Step | Content | Built inputs | Size |
|---|---|---|---|
| D0 | Weyl's lemma is **not needed** on this route. It is proved anyway: `weylLemmaPlane : WeylLemmaPlane` (RP/Analysis/PlanarElliptic/Weyl.lean, built), which closes the old H3 | — | done |
| D1 (replaces H1, H2, H4) | L² Dolbeault decomposition for the trivial line: L²Ω^{0,1} = closure(∂̄ C^∞) ⊕ ℋ^{0,1}, with ℋ^{0,1} = (range ∂̄)^⊥ the harmonic (0,1)-forms | `complexFibreIntegratedGlobalGraphDerivative_isClosed_range` (Arch/ComplexFibreIntegratedGlobalClosedRange.lean); Arch/ComplexFibreIntegratedHarmonicOne.lean | done (built) |
| D2 | ℋ^{0,1} ≅ conj(holomorphic 1-forms), so dim_ℝ ℋ^{0,1} = 2·genus. One direction is built: harmonic forms are smooth with holomorphic conjugate coefficient. The converse is new: conj ω is ∂̄*-closed, by a one-line pairing computation | Arch/ComplexFibreHarmonicOneSmoothRepresentative.lean:`…_metricConjugate_analyticOnNhd`; Arch/ComplexFibreUnitCorrectedHolomorphicForms.lean | 0.5–1k |
| D3 | The class map from closed smooth real 1-forms modulo exact ones into ℋ^{0,1}, σ ↦ π_ℋ(σ^{0,1}), is injective. Proof: (1) if σ^{0,1} = ∂̄u with u ∈ L², then u is smooth; (2) σ real gives σ = ∂ū + ∂̄u; (3) dσ = 0 gives ∂∂̄(Im u) = 0, so Im u is constant (the kernel of Δ_F is the constants); (4) hence σ = du is exact | `complexFibreIntegratedGlobalGraph_smooth_primitive`; `arakelovFaltingsEigenvalue_eq_zero_iff`, `arakelovSmoothScalar_eq_mean_of_laplacian_zero` (rr/FaltingsArakelovPrincipalGreen.lean) | 1–2k |
| D4 **[R]** (= old H5) | Poincaré duals of the marking loops: `DeRhamPeriodsExist S m` (ResearchProps.lean), i.e. closed smooth real forms σ_γ in a collar of each embedded C¹ loop γ, with ∫_δ σ_γ = δ·γ | the global Stokes of Theta/Surface/Stokes.lean (in progress); PlanarStokes.lean | 3–6k |
| D5 (= old H6) | Assembly. The 2·card κ duals have period matrix J, which is nondegenerate, so they are independent modulo exact forms. By D3 they stay independent in ℋ^{0,1}, so 2·card κ ≤ 2·genus (D2). HodgeRank.lean then gives `HarmonicPeriodsExist` | Theta/Surface/HodgeRank.lean | 0.3k |

**Side products.**
- The Mittag-Leffler step on the same Dolbeault theory (roadmap MDol) gives base-point-freeness of the canonical
  system, which is μ_Ar's last input.
- By induction on the divisor, the same step gives analytic RR on X_σ. That is T9 for X_σ.

**Demoted.**
- The abstract-atlas T5 now uses the same steps D1–D5, through Jorgenson's AtlasPort ports of these files
  (IntegratedGlobalClosedRange, IntegratedHarmonicKernel, …) once they are vendored.
- The X_σ Abel* alternative below is no longer needed.

### T5 sub-plan (rev 4, superseded): the Hodge–Weyl step (`HarmonicPeriodsExist`)

Research-scale items are marked **[R]**. Estimated total 10–20k lines.

| Step | Content | Size | Notes |
|---|---|---|---|
| H0 | `ChartedSpace ℂ M` and `IsManifold 𝓘(ℂ) ω M` from a `FiniteHolAtlas` (charts cover, transitions holomorphic). This gives Mathlib's smooth partitions of unity and bump functions on `M`. | — | **done**: `atlasChartedSpace`, `atlasIsManifold` (`Theta/Surface/ChartedSpace.lean`) |
| H1 | The real Hilbert space `L²Ω¹(M)` of measurable 1-forms `aᵢ dz + bᵢ dz̄` transforming by the cocycle, with the norm `Σᵢ ∫ ρᵢ(|aᵢ|²+|bᵢ|²)`. Partition independence is the `formInner_indep` argument (`PartitionIndependence.lean`). Completeness via `Lp`. | 1–2k | within reach |
| H2 | The subspaces `E = closure{df}` and `E* = closure{⋆df}` for smooth `f`, and Stokes on `M` for smooth forms: `⟨df, ⋆dg⟩ = 0`, reduced to the plane through a smooth partition of unity. | 1–2k | within reach (Green/Stokes in ℂ for compactly supported smooth functions is integration by parts on ℝ²) |
| H3 **[R]** | (Interface done: `WeylLemmaPlane`, `WeaklyHarmonicOn` and `exists_realOfHolomorphic_of_weaklyHarmonic` in `Theta/Analytic/WeylLemma.lean`; the lemma itself is open.) Weyl's lemma: a locally L² form orthogonal to `E ⊕ E*` is smooth and harmonic, so locally `α = Re(f dz)` with `f` holomorphic. In the plane: mollification by a radial `ContDiffBump`, plus the mean-value characterisation of weakly harmonic functions. Mathlib has convolution and bumps but no weak-harmonic regularity. | 2–4k | the analytic core |
| H4 | `L²Ω¹ = E ⊕ E* ⊕ H`, and `H ≅_ℝ holForms S` via `α ↦ α + i⋆α`. Uses H3 and the existing `holForms` cocycle. | 1k | after H3 |
| H5 **[R]** | Poincaré duals of the marking loops: for an `EmbeddedLoop` γ, a smooth closed 1-form `σ_γ` supported in a collar of γ with `∫_δ σ_γ = δ·γ` for closed chains δ. Build the collar along a chart chain of the embedded C¹ loop (tubular neighbourhood in each chart, glued at the joins). Then (α), (β) and (γ) give the period matrix of the projections `π_H σ_{aᵢ}, π_H σ_{bᵢ}` as `J`, which is non-degenerate, and hence `realPeriods` is surjective. | 3–6k | the topological core |
| H6 | Assembly: `HarmonicPeriodsExist S m` for every symplectic marking of a compact Hausdorff `M`. | 0.3k | — |

The **X_σ alternative** still holds: `abelIntegralPeriods_finrank_eq` with
`abelUnitDolbeaultH1_real_finrank_eq_dualForms` gives `card κ ≤ genus`. That needs ThetaFamily's Abel* closure to be built,
plus the bridge `holForms (ofComplexFibre …) ≃ₗ ComplexFibreUnitCorrectedHolomorphicOneForms`. This route is blocked
until then.

### T6 and T7 (status 2026-10-31)

- **T6 (existence of markings): research-scale, not started.** Downstream results already take the marking
  `m : SymplecticMarking S κ` as an explicit argument, which is the planned interface.
- **T7 (Abel–Jacobi): not started.** What exists: `periodLattice_eq_span_loopPeriods` (the periods of closed chart loops
  span `ℤ^κ + Ωℤ^κ`), `Jac Ω` as a complex manifold, `atlasIsManifold`, and holomorphy of θ along holomorphic
  period-matrix families. Next steps, all within reach:
  (a) chart-chain reversal and concatenation into `ChartLoop`s, with additivity of `chartChainIntegral`.
      Jorgenson's `SurfaceChartChainExtension`/`SurfaceChartChainAppendIntegral` (`appendSegment`) cover one-segment
      appends and should be vendored first.
  (b) existence of a chart chain between any two points of a connected `M`.
  (c) `abelJacobi m p₀ : M → Jac (periodMatrix S m)` is well defined (by (a) and (γ)), and holomorphic: in a chart
      disc it is a local primitive of the normalised forms.
  `thetaPullback_degree = g` remains research-scale (θ-metric curvature and Poincaré–Lelong).

### T7 progress (2026-10-31, after vendoring Jorgenson's `appendSegment` files at `607420402`)

Done in `Theta/Surface/AbelJacobi.lean` and `Theta/Analytic/JacobianMaps.lean`:
- `exists_chartChain`: chart chains join any two points of a preconnected surface;
- `exists_chain_sub`: closing chains into loops, with integral `C₁ − C₂`;
- `abelJacobiVec_sub_mem`, `abelJacobi`, `abelJacobi_eq`: the Abel–Jacobi map, well defined;
- `Jac.contMDiff_mk`, `exists_local_abelJacobi`, and `abelJacobi_chart_contMDiffAt`: the map is holomorphic in every
  chart disc.

Remaining for T7: restating holomorphy as `ContMDiff` for `atlasChartedSpace` (bookkeeping), and
`thetaPullback_degree = g` (research-scale).

### Status (2026-10-31, follow-up 3)

- **T7 bookkeeping: done.** `abelJacobi_contMDiff` (`Theta/Surface/AbelJacobiSmooth.lean`): the Abel–Jacobi map is
  complex-analytic for `atlasChartedSpace S` → `Jac`.
- **H2, planar core: done.** `integral_dx_dy_sub_dy_dx_eq_zero` (`Theta/Analytic/PlanarStokes.lean`): `∫ df ∧ dg = 0`
  for `C²` functions on ℂ with `g` compactly supported. The global form on `M` (summing over a smooth partition of unity
  from H0) is not yet written.
- **H1 and H4: superseded (rev 5).** Dolbeault steps D1 (built) and D2 replace them; see "T5 sub-plan, rev 5".
- **H3: closed (rev 5).** `weylLemmaPlane` (RP/Analysis/PlanarElliptic/Weyl.lean, built) proves `WeylLemmaPlane`. The rev 5
  route does not use it.
- **H5 [R]:** stated in the sub-plan above. Not formalised as a Lean Prop yet.
- **Degree of the theta pullback [R].** Precise statement, not yet formalised in Lean. Let `M` be compact and connected,
  `m` a marking with normalised basis, `Ω = periodMatrix S m`, and `e ∈ ℂ^κ` such that `p ↦ θ(AJ(p) − e)` is not
  identically zero. Its local lifts are `z ↦ θ(Ω, c + F(z) − e)`, with `F` the primitive of
  `abelJacobi_chart_contMDiffAt`; the zero orders are independent of the lift, by quasi-periodicity and
  `riemannTheta_add_periodLattice`. Then the zero set is finite and the sum of the orders is `genus S`.
  Proof route: the residue theorem for `d log θ(AJ − e)` around a canonical dissection (needs T6), or the curvature of the
  θ-metric (`thetaWeight`) integrated against `AJ*` (needs Poincaré–Lelong on `M`).

### Status (follow-up 4)

- **H5 and the degree-g step are now named Lean Props** in `Theta/Surface/ResearchProps.lean`:
  `DeRhamPeriodsExist S m` (the output of H5: closed smooth real 1-forms with prescribed `a`/`b` periods; uses `RealForm S`,
  `RealForm.IsClosedForm`, `RealForm.chainPeriod`) and `ThetaPullbackDegree m hN p₀` (zero orders read on holomorphic
  local lifts `IsAJLift`, via `thetaPullbackOrder`).
- **H2 global, design (not yet built).**
  (i) Give `M` the real structure `IsManifold 𝓘(ℝ, ℂ) ⊤ M` from the same charts (holomorphic transitions are real
      smooth), so that Mathlib's `SmoothPartitionOfUnity.exists_isSubordinate` applies.
  (ii) For smooth `f, g` and a smooth chart partition `ρ`, use `ρᵢ J(F, G) = J(F, ρᵢG) − G J(F, ρᵢ)`, where
      `J(F, G) = ∂ₓF ∂ᵧG − ∂ᵧF ∂ₓG`.
  (iii) The first term integrates to 0 by `integral_dx_dy_sub_dy_dx_eq_zero`, after replacing `F` by `χF` with a smooth
      cut-off `χ = 1` near `supp ρᵢ` (Mathlib's `exists_smooth_zero_one_nhds_of_isClosed`).
  (iv) The second term sums to 0 because `Σᵢ ρᵢ = 1`. To compare charts this needs the 2-form change of variables
      `J(F∘τ, G∘τ) = |τ'|² J(F, G)∘τ`, with the Jacobian argument of `PartitionIndependence.lean`.
- **H1, H4:** superseded by D1–D2 (rev 5).

### Status (follow-up 5, theta lane, 2026-10-31)

Built (lb.sh "Build completed successfully"; axioms only propext/Classical.choice/Quot.sound, audited in `Theta/AuditM8a.lean`):
- **H2 global: done.** `Theta/Surface/Stokes.lean` (5 s). `jac F G = ∂ₓF∂ᵧG − ∂ᵧF∂ₓG`; `jac_comp` (`J(F∘τ,G∘τ) = |τ'|² J(F,G)∘τ`),
  `jac_mul_right`, `jac_sum_right`, `jac_congr`; `integral_jac_eq_zero_of_contDiffOn` (planar Stokes with `F` only `C²` on an open
  `U ⊇ tsupport G`, bump cut-off); `atlasIsManifoldReal : IsManifold 𝓘(ℝ, ℂ) ∞ M`; `ChartSmooth S f`, `chartSmooth_of_contMDiff`;
  `SmoothChartPartition S`, `exists_smoothChartPartition` (Mathlib smooth partitions); `chartExt`/`chartExt_spec` (extension by 0);
  `setIntegral_density_change` (2-form densities `hᵢ = |τ'|² hⱼ∘τ`); `integrableOn_target_of_vanish`;
  `sum_integral_cutoff_jac_eq_zero` (generic family ρ) and **`wedgeIntegral_eq_zero : wedgeIntegral S P f g = 0`** (`∫_M df∧dg = 0`).
- **H1 (optional after rev 5) and the Hilbert part of H4: built anyway.** `Theta/Surface/L2Forms.lean` (14 s): encoding
  `α = Re(f dz)` (real 1-forms carry the cocycle `τ'`, `⋆ = −i`); scoped instance `atlasFintype`; `L2Ambient`, `L2Cocycle`, `L2Forms`;
  `ae_comp_transition`; `isClosed_L2Forms`, instance `L2Forms.completeSpace`; `integrableOn_density_change`,
  `memLp_chart_of_cocycle` (continuous cocycle forms are L², conformal invariance); `L2Forms.mk'`, `holToL2`; `dCoeff`,
  `dCoeff_chart_change`, `exactForm`, `exactL2`, `coexactL2`, `l2Inner`; `re_l2Inner_exactForm_star` (`⟨df, ⋆dg⟩ = 0`).
  `Theta/Surface/HodgeDecomposition.lean` (4 s): `exists_unique_orthogonal_decomposition` (`V = E ⊕ F ⊕ (E⊔F)ᗮ` for `E ⟂ F`).
  Not done (superseded by rev 5, so left): an InnerProductSpace on L2Forms with the intrinsic `l2Inner` (needs the coercivity
  `‖aᵢ‖² ≤ Σⱼ ∫ρⱼ|aⱼ|²`, via an a.e.-cocycle version of `setIntegral_density_change` with density `ρⱼ·1_{Uᵢ}·|a|²`), and `H ≅ holForms`.

**MT5D continuation note (not started; next worker start here).**
- D4 is the core. It needs the global Stokes in the form `∫_δ dφ = 0` for closed chains and `∫_M dφ ∧ σ`-type pairings;
  `Stokes.lean` gives `wedgeIntegral_eq_zero` for globally smooth `f, g` and the chart tools (`chartExt_spec`,
  `setIntegral_density_change`, `jac_chart_change`, `comp_symm_eventually_zero`) reusable for a collar construction.
  Suggested first file `Theta/Surface/PoincareDual.lean`: for an `EmbeddedLoop` γ, a smooth real `RealForm` σ_γ = d(χ) on the collar
  minus its jump (χ a smooth step across γ), closedness `RealForm.IsClosedForm`, and `chainPeriod δ σ_γ` = intersection number.
  The cleanest Lean route for the intersection count is probably to *define* the dual forms only for the marking loops and prove
  `RealForm.chainPeriod (m.a j).chain σ_{b i} = δᵢⱼ` etc. directly from the local collar model, not general δ·γ.
- D2/D3/D5 consume Arch/ComplexFibre* files (X_σ). Build them with lb.sh if needed (do not edit them).

## T6 route (probe, 2026-10-31, lane Θ)

Markers as in §0: **[C]** checked in source, in Mathlib, or by a clean compile in this probe; **[M]** classical
mathematics not yet in Lean; **[?]** conjecture or design guess; **[R]** research-scale.

### What a marking really asks for

1. **The fields are period-level** [C]. In `SymplecticMarking`, (α), (β) and (γ) mention the loops only through
   `chainIntegral S (a i).toChartLoop`. No field asks that the loops be disjoint or meet once. Each `a i` and
   `b i` only has to be embedded on its own.
2. **Built in this probe** [C] (`Theta/Surface/MarkingExistence{Loops,Chain}.lean`; each compiles in about 5 s;
   the audit `MarkingExistenceAudit.lean` shows only the standard three axioms for all 28 declarations):
   - `loopPeriods S`, the subgroup generated by loop periods. `mem_loopPeriods_iff`: on a nonempty preconnected
     `M`, every element is the period functional of **one** closed chart loop. The proof uses only
     `exists_chain_sub` and `exists_chartChain`.
   - `ChainMarking S κ`: the fields of `SymplecticMarking` with `ChartLoop`s in place of `EmbeddedLoop`s.
     `PeriodMarking S κ`: functionals `P : κ ⊕ κ → holForms S →ₗ[ℂ] ℂ` in `loopPeriods S` satisfying (α), (β)
     and (γ), written with `symplPair`. There are maps `SymplecticMarking → ChainMarking`, between
     `ChainMarking` and `PeriodMarking` in both directions, and
     `PeriodMarking.toSymplecticMarking (h : ∀ x, EmbeddedRealisable S (P x))`.
   - `PeriodMarking.transform T hT`: (α), (β) and (γ) are invariant under `T ∈ Matrix.symplecticGroup κ ℤ`.
     `symplPair_mulVec` does this through Mathlib's `J`; `T⁻¹` is integral by `SymplecticGroup.symplectic_det`.
   - `nonempty_symplecticMarking_of_transform`.
3. Hence **T6 = T6a + T6b** [C, as Lean reductions]:
   - **T6a**: `Nonempty (PeriodMarking S κ)`, equivalently a `ChainMarking`. This is a statement about the
     lattice `Λ = loopPeriods S` and the area form only, with no embeddedness.
   - **T6b**: some `T ∈ Sp(2g, ℤ)` makes all `2g` transformed functionals periods of embedded C¹ loops.
     It suffices that every primitive `λ ∈ Λ` is embedded-realisable: `Sp(2g, ℤ)` acts transitively on
     primitive vectors [M].

### Q1. Is there a route without singular homology or a polygon dissection?

Yes, for the homology half: the **lattice route** below, with `Λ` in the role of `H₁`. No route avoids
**Poincaré duality over ℤ** (unimodularity) or the **embedded realisation** of classes. Those two are the
irreducible topological inputs. The Dolbeault theory (rev 5 §1b, D1–D3) supplies the real, rank-2g half and
nothing integral.

| Step | Content | Inputs | Status | Size, risk |
|---|---|---|---|---|
| L0 | `Λ = loopPeriods S` is a group, and each element is a single chart loop | `exists_chain_sub` | **done** [C] | — |
| L1 | `Λ` is a full ℤ-lattice of rank 2g in `V = (holForms S)^*` (as a real space). On X_σ this is `abelNormedIntegralPeriods_isZLattice` together with `abelIntegralPeriods_finrank_eq`, but those are stated for `Additive π₁` and `ComplexFibreUnitCorrectedHolomorphicOneForms`. Two bridges are needed: B1 (forms), and "π₁ path periods = chart-loop periods", by subdividing a continuous loop into chart chains, using the built homotopy invariance. On the abstract atlas, discreteness needs (β) for some basis, which is circular; so this step is X_σ only | ThetaFamily Abel* (**no `.olean` exists** [C]); B1 | [M] | 2–5k, medium (it is mostly the ThetaFamily build) |
| L2 | **The Riemann bilinear relation for all loops**: put `E(∫_γ, ∫_δ) := 2·Im H*(∫_γ, ∫_δ)`, where `H*` is the Hermitian form on `V` dual to `formInner`. Then `E` is ℤ-valued on `Λ` and equals the intersection number. Route: Poincaré-dual forms `σ_γ` of embedded loops, i.e. D4 = H5, strengthened to `∫_M α ∧ σ_γ = ∫_γ α` for closed `α` (Stokes on a collar) and `∫_δ σ_γ ∈ ℤ` (`σ_γ = f_γ^* dθ` with `f_γ : M → ℝ/ℤ`). Then show that `Λ` is generated by periods of embedded loops: resolve the double points of a C¹ loop in general position (smoothing a crossing keeps the period functional and splits the loop) | Stokes.lean (in progress), PlanarStokes | [M][R] | 4–8k, high |
| L3 | **Unimodularity**: every `φ ∈ Hom(Λ, ℤ)` equals `E(·, δ)` for some `δ ∈ Λ`. Route: (i) a closed real form `α` with periods `φ`. On X_σ this is de Rham surjectivity, from `AbelRealPeriodFullness` and the D3 injection, or from `DeRhamPeriodsExist`; (ii) `f = exp(2πi ∫α) : M → S¹`, smooth; (iii) a regular value `c`. Mathlib has only equidimensional Sard (`MeasureTheory/Function/Jacobian.lean`) [C], so the 2→1 C² Sard is new; (iv) `f⁻¹(c)` is a finite disjoint union of embedded circles. This needs the implicit function theorem (in Mathlib) and the classification of compact 1-manifolds (not in Mathlib) [C]; (v) `Σ_j E(·, δ_j) = φ` by counting signed crossings | L2, D3 | [M][R] | 4–8k, high |
| L4 | **Frobenius normal form**: an alternating unimodular form on a free ℤ-module of rank 2g has a symplectic basis. Mathlib has `Matrix.symplecticGroup` and `J` but no normal-form theorem [C] (`Analysis/Calculus/Darboux.lean` is unrelated). Proof: induction, splitting off `⟨e, f⟩` with `E(e, f) = 1`, which exists by unimodularity because `e` is primitive | Mathlib only | [M], **clearly feasible** | 0.5–1k, low |
| L5 | From a symplectic basis of `(Λ, E)` to a `PeriodMarking`: (γ) is basis-ness by `mem_loopPeriods_iff` [C]; (β) restates `E = J` through `H*`; (α) says `holForms` is E-Lagrangian, i.e. `E(iu, iv) = E(u, v)`. This is linear algebra on the finite-dimensional `holForms` (`holForms_finiteDimensional` is built) | L1, L2 | [M], low–medium | 0.5–1k |
| L6 | **T6b**: embed a primitive class. Take the level-set multicurve of L3 for the dual functional, then make it connected by band surgery along arcs between components; for a primitive class with the right choice of value this gives a single circle. Then smooth into an `EmbeddedLoop` given by a chart chain (C¹ joins, injectivity on `Fin × [0, 1)`) | L3 (iii)–(iv) | [M][R] | 3–8k, high |

Total about 15–30k. That is consistent with the earlier 10–30k+, but no step is a surface classification, a
polygon or singular homology. The hard parts, as asked:

- **(H-unimod) unimodularity**: L3 (ii)–(v). Its new foundations are 2→1 Sard, compact 1-manifolds, and the
  level-set Poincaré dual. [M][R]
- **(H-embed) realising classes by embedded loops**: L2's resolution of crossings (for integrality) and L6
  (for single connected representatives). [M][R]

**The Dolbeault/harmonic candidate (rev 5 §1b), assessed.** It gives `dim_ℝ H¹_dR = 2g` and the Hodge
representation `h_δ` of the functional `α ↦ ∫_δ α`: by Riesz on the finite-dimensional harmonic space it
exists with no topology [M]. But integrality of `E` amounts to `h_δ` having integral periods. That is
Poincaré duality, which Dolbeault does not give. The injection "closed/exact → ℝ^{2g}" by marking periods
presupposes (γ) for a marking, so it cannot produce one: it is circular for T6 [C, by reading HodgeRank's
`realPeriods_injective`, which takes `m` as input]. **Verdict**: Dolbeault feeds L1 and L3(i) only.

**The period-lattice candidate, assessed.** It is the right skeleton (L0–L5). L0 is done. L4 and L5 are routine
algebra. L1 is bridging. The unimodularity of the intersection pairing (L2–L3) and embedded realisation (L6)
remain the research-scale core.

### Q2. Mathlib inventory [C]

- **Present**: `FundamentalGroup`, `Abelianization` (`GroupTheory/Abelianization/Defs.lean`),
  `Matrix.symplecticGroup`, `Matrix.J`, `SymplecticGroup.mem_iff'`, `symplectic_det`, `coe_inv`, the
  Smith-normal-form-type structure theorems for modules over a PID (`LinearAlgebra/FreeModule/PID.lean`,
  `Submodule.smithNormalForm`), `ZLattice`, the implicit function theorem, the circle `ChartedSpace`, and the
  equidimensional Sard (`addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`).
- **Absent**: the symplectic or Frobenius normal form of alternating forms (over ℤ, or even over a field); Sard
  for dimension m → n with m > n; the classification of compact 1-manifolds; a Jordan curve theorem; a usable
  singular H₁ with Hurewicz; intersection numbers; surface classification; tubular neighbourhoods.

### Q3. Weakening the interface

- **Who uses embeddedness** [C, grep]: every downstream file (Bilinear, HodgeRank, AbelJacobi, AbelJacobiSmooth,
  ResearchProps) uses only `(m.a i).toChartLoop` or `.chain`. In Lean, even `IsSpinCharacteristic`
  (Statements.lean) uses only `.toImmersedLoop`, and `EmbeddedLoop.injective` is used nowhere.
- **Mathematically** [M]: the bilinear relations (T4), genus = card (T5), Abel–Jacobi (T7), Abel/Jacobi (T8),
  RR (T9) and Riemann vanishing in the Picard/curvature form of §(b)4 (T10) need only a `ChainMarking`. Only the
  spin characteristic (`spinQuadratic`, T10-spin, T11) needs embedded loops: the monodromy count of an immersed
  loop shifts by its number of double points mod 2, so `q` is a quadratic refinement of `E` only on
  simple loops (Johnson). Jorgenson's `B_{g+1}` is the reason the embedded field is there.
- **Recommendation** [?, needs agreement with Jorgenson]: restate T4–T10 for `ChainMarking`; this is mechanical.
  `SymplecticMarking.toChainMarking` makes every existing result a corollary. Keep `SymplecticMarking` for the
  spin statements only. Alternatively, define the spin characteristic through T11's Abel form
  (`IsSpinCharacteristicAbel`), which removes embedded loops from the critical path altogether. T6 on that path
  is then T6a alone (L1–L5), and T6b moves to the spin lane.

### Next steps, in order

1. L4 (Frobenius normal form over ℤ), as `Theta/Surface/MarkingExistenceFrobenius.lean`; Mathlib-only.
2. L5 as a Lean reduction: given `E` on `Λ` with the H*-compatibility, a symplectic basis gives a `PeriodMarking`.
3. State L2 and L3 as named Props, in the style of `ResearchProps.lean` (`LoopIntersectionIntegral`,
   `LoopIntersectionUnimodular`), so that `T6a` becomes `L1 ∧ L2 ∧ L3 → Nonempty (PeriodMarking S κ)` with
   `card κ = genus`.
4. Coordinate the `ChainMarking` refactor of T4–T10 with Jorgenson.

## T6 follow-up (2026-10-31): are embedded loops or a dissection needed on T6→T8→T10→M8c?

**Answer: no** [M, the route below; every Lean input it names is checked [C] in the tree]. On the critical path,
`ChainMarking`/`PeriodMarking` (α, β, γ) suffices once three tools are added: the residue theorem on `M`,
period-free primitives, and the θ-metric corrections. Embedded loops are needed only for T6b, the spin
characteristic `spinQuadratic`, IsSpinCharacteristic and T11. With the spin characteristic in Abel form, none of
these is on the M8c path. A canonical dissection is needed **nowhere**. The one topological input that remains
is T6a itself (L1–L3: lattice rank, integrality, unimodularity). The theta function needs it, because a
principal polarisation is exactly unimodularity.

### The tools that replace the polygon

- **(R) The residue theorem on M, for smooth (1,0)-forms.** Let `η` be a (1,0)-form, smooth on `M ∖ P` with `P`
  finite, and of the form (meromorphic)·(smooth) near `P`. Then `Σ_{p∈P} res_p η = (1/2πi) ∫_M ∂̄η`. Proof:
  apply the global Stokes theorem (H2-global, in progress in Stokes.lean) to `η` minus cut-offs of its principal
  parts; the planar residue at one point is a polar-coordinate computation. Size 2–4k, medium risk.
- **(P) Primitives of period-free forms.** If a closed smooth 1-form `α` has `chainPeriod = 0` on every
  `ChartLoop`, then `F_α(p) = ∫_{p₀}^p α`, along any chart chain, is a well-defined smooth function on `M`. This
  is the `abelJacobi` pattern, with `exists_chain_sub` and `exists_chartChain` [C]. Size 0.5–1k, low risk.
- **(θ) Single-valued corrections.** By (γ), every chart loop `γ` has coefficients `(m, n)` with `∫_γ ω = m + Ωn`
  on the normalised basis, and by `riemannTheta_add_period` [C] the local lift of `θ(AJ − e)` changes by
  `exp(−πi nᵀΩn − 2πi nᵀ(AJ − e))`. Put `Y = Im Ω`. The smooth multivalued function `y(p) = Y⁻¹ Im AJ(p)`
  changes by exactly `n`. Hence:
  - `‖θ‖²(AJ − e) = |θ|² exp(−2π (Im)ᵀ Y⁻¹ (Im))` is a genuine function on `M`;
  - `∂_{e_k} log θ(AJ − e) − 2πi·y_k`-type expressions are single-valued.
  Only (γ) and `periodLattice_eq_span_loopPeriods` [C] are used, never an intersection number of two loops.

### The steps, from a chain marking

| Step | Polygon-free argument | Uses | Size, risk |
|---|---|---|---|
| T7-deg `ThetaPullbackDegree` | `u = log‖θ‖²(AJ − e)` is a function on `M`, with `u = ord·log|z − p|² + smooth` at the zeros. By (R), `Σ ord = (i/2π) ∫_M ∂̄∂u_smooth`. The chart calculus gives `∂̄∂u = (π/2)·Σ_{jk} (Y⁻¹)_{jk} ω_j ∧ ω̄_k`, up to the normalisation to be fixed. By (β), `(i/2)∫ ω_j ∧ ω̄_k = ⟨ω_j, ω_k⟩ = Y_jk` (this check was done by hand in §(b)1). So the count is `tr(Y⁻¹Y) = g`. Zeros are finite by the identity theorem on a compact connected `M` | (R), (θ), (β), `abelJacobi_contMDiff` [C] | 2–4k, medium |
| T10a: sum of zeros | Let `U = {e : θ(AJ(·) − e) ≢ 0}` and, for `e ∈ U`, let `D_e` be the zero divisor. Then `∂_{e_k} Σ_{p∈D_e} AJ_j(p) = Σ res(ω_j ∂_{e_k} log θ(AJ − e))`. After the (θ)-correction this is single-valued, and (R) turns it into `∫_M ω_j ∧ ∂̄ y_k`, which (β) evaluates to `δ_jk`. So `e ↦ AJ(D_e) − e` is locally constant. `U` is connected: join `e, e' ∈ U` along the complex line through them, where only the discrete zeros of `t ↦ θ(AJ(p_e) − e(t))` are removed. Hence `AJ(D_e) = e + κ` | (R), (θ), (β), Jacobian maps [C] | 3–5k, medium |
| T8a: Jacobi inversion | By T10a, `AJ(M^g) ⊇ U + κ`, and `U` is dense: a nonzero holomorphic θ cannot vanish on an open set, by the one-variable identity theorem on lines. `AJ(M^g)` is compact, hence closed. So AJ is onto. No `Sym^g` manifold and no proper mapping theorem are needed | T10a, `riemannTheta_ne_zero_somewhere` [C] | 0.5–1k, low |
| T8b: Abel (⇒) | For `f` with `div f = D − D'` and `D_t = f⁻¹(t)`: `t ↦ AJ(D_t)` is locally constant on `P¹ ∖ (branch values)`, because its derivative `Σ_{f(p)=t} ω_j(p)/f′(p)` is the sum of the residues of the single-valued `ω_j/(f − t)`, which is 0 by (R). It is continuous at the branch values (local normal form `f = zⁿ·unit`, using `analyticOrderAt` [C]). So `AJ(D_0) = AJ(D_∞)` | (R), (γ) for well-definedness | 2–4k, medium |
| T8c: Abel (⇐) | `O(D − D')` has degree 0 and carries the flat metric `h = Σ ord log G(p, ·)` (the Arakelov Green function, built on X_σ). Reciprocity: its holonomy along a chart loop `γ` is `exp(2πi E(AJ(D − D'), λ_γ))`. Proof: differentiate in the moving point. `ArakelovGreenBergmanIdentity` (MBerg, roadmap §1b) gives `∂_p ∂_x log G` in terms of `ω_a(p) conj ω_b(x)`, and (β) identifies the coefficients with `E`. The value at `p = q` is trivial, and `E` is ℤ-valued on `Λ` (L2), so the right side is single-valued. Trivial holonomy gives a flat, hence holomorphic, nowhere-zero section, so `D ~ D'` | MBerg (shared with M4), Green [C built], L2 | 4–8k, high (mostly MBerg) |
| T10b: `Θ = W_{g−1} + κ` | The standard deduction (Mumford, Tata I, II §3) from T7-deg, T10a, T8 and RR (T9 via MDol). It uses no contour | T9 | 2–4k, medium |
| M8c (T1-Θ, D03, D04) | These need the canonical Θ on `Pic_{g−1}`, i.e. T10b, plus the θ-metric. No spin characteristic is needed (`κ` is the Riemann constant and `2κ = AJ(K)`). D05 (the separating node) needs the marking loops of each component to stay away from the neck. That is a support condition on chart loops, not embeddedness [?, to confirm with Jorgenson's plumbing marking] | T10b | as in the roadmap |

Total for T7-deg + T8 + T10 on chain markings is about 14–30k (rev-5 plan: 18–45k), of which (R) and MBerg are
the shared foundations. The dissection-based alternative would additionally need the canonical polygon, i.e.
T6b plus surface classification (≥ 10k, research-scale), so the polygon-free route is strictly cheaper.

**Where the embedded loops are still needed.** Only in `spinQuadratic`, which is well defined on homology only
for simple loops (Johnson), so in SpinThetaVanishing and T11. If the spin characteristic is taken in Abel form
(`IsSpinCharacteristicAbel : ε ↔ AJ(D) + κ = (Ωε + ε′)/2` with `2D ~ K`), then N13's spin part also runs on
chain markings, and T6b leaves the critical path.

### Draft restatement of T4–T10 for chain markings (NOT applied; to be coordinated with Jorgenson)

Design B (least breaking):
- move `ChainMarking` (now in `Surface/MarkingExistenceChain.lean`) into `Core/Marking.lean`;
- keep `SymplecticMarking` exactly as it is, so Jorgenson's constructors are unchanged;
- add `instance : Coe (SymplecticMarking S κ) (ChainMarking S κ) := ⟨SymplecticMarking.toChainMarking⟩`.

Every call site written for a `SymplecticMarking` then still elaborates, through the coercion.

| File | Declarations retyped `(m : SymplecticMarking S κ)` → `(m : ChainMarking S κ)` | Proof change |
|---|---|---|
| Core/Marking.lean | `SymplecticMarking.A/B/A_apply/B_apply/holo_alt'` → `ChainMarking.*` (the old names kept as `rfl` aliases); `IsNormalizedPeriodMatrix`, `periodMatrix`, `periodMatrix_spec` | drop `.toChartLoop` |
| Core/Statements.lean | `NormalizedBasisExists`, `RiemannBilinear`, `GenusEqMarkingCard`, `periodMatrix_spec_of_normalizedBasisExists`, `RiemannBilinear.isSiegel`. **Kept on `SymplecticMarking`**: `IsSpinCharacteristic` and `SpinThetaVanishing` (they use `.toImmersedLoop`); inside them write `periodMatrix S ↑m` | none |
| Surface/Bilinear.lean | all 17 `SymplecticMarking` declarations (`aPeriods`, …, `periodLattice_eq_span_loopPeriods`) | drop `.toChartLoop` (2 places in `periodLattice_eq_span_loopPeriods`) |
| Surface/HodgeRank.lean | `HarmonicPeriodsExist`, `realPeriods`, and the 7 theorems | none expected |
| Surface/AbelJacobi.lean, AbelJacobiSmooth.lean | `abelJacobiVec_sub_mem`, `normalizedBasis*`, `abelJacobi*` | none expected |
| Surface/ResearchProps.lean | `DeRhamPeriodsExist` (`.chain` stays), `IsAJLift`, `thetaPullbackOrder`, `ThetaPullbackDegree` | none |
| Audit files | names unchanged | — |

About 150–300 changed lines, low risk. The only risk is coercion elaboration in the spin statements. The order is
Marking, then Statements, then Bilinear, then everything else, one compile each.

### Status (follow-up 6, theta lane, MT5D)

Built (lb.sh "Build completed successfully"; axioms only propext/Classical.choice/Quot.sound, audited in `Theta/AuditMT5D.lean`):
- **`Theta/Surface/PoincareDualObstruction.lean` (5 s). The MT5D target is false for general markings.** `circleLoop`
  (a chart circle as an `EmbeddedLoop`), `chainIntegral_circleLoop` (all its holomorphic periods vanish, Cauchy),
  `exists_nullLoop`, `SymplecticMarking.extendNull m ℓ hℓ n : SymplecticMarking S (κ ⊕ Fin n)` (append `n` pairs
  `(ℓ, ℓ)`; (α), (β), (γ) survive because they only see holomorphic periods), `exists_marking_genus_lt_card`,
  `not_harmonicPeriodsExist_extendNull`, `not_genusEqMarkingCard_extendNull`, `not_deRhamPeriodsExist_extendNull`.
  So `card κ ≤ genus S` needs a hypothesis on the marking; `DeRhamPeriodsExist` (D4's output) is one, and it is
  **not** implied by the marking axioms. D4 can therefore not be proved for an arbitrary `SymplecticMarking`; it must
  be proved for the markings T6 constructs (or T0's marking must be strengthened, e.g. by intersection data).
- **`Theta/Surface/DolbeaultReduction.lean` (6 s). D5 and the precise Hodge input.** `reMulCLM`, `realPartForm f`
  (`Re (f dz)` as a `RealForm`), `realPartForm_isClosedForm`, `chainPeriod_realPartForm`;
  `deRhamPeriodsExist_of_harmonicPeriodsExist` (D4's output is *necessary*); `sum_period_sub_re_chainIntegral_eq_zero`
  / `chainPeriod_sub_re_chainIntegral_eq_zero` (exact forms have zero periods on closed chart loops: FTC per segment,
  telescoped with `join` and `closed`); Props `HodgeDecompositionExists S` (every closed `RealForm` is
  `Re (f dz) + dφ`), `HodgeRepresentativesExist S`; `harmonicPeriodsExist_of_deRhamPeriodsExist`,
  `card_le_genus_of_deRhamPeriodsExist`, `genusEqMarkingCard_of_…`, `riemannBilinear_of_…`,
  `card_le_genus_iff_deRhamPeriodsExist` (under Hodge: `card κ ≤ genus S ↔ DeRhamPeriodsExist S m`).
- **Regularity defect found.** `RealForm.smooth : ContDiffOn ℝ ⊤`, and `⊤ : WithTop ℕ∞` is `ω`, so `RealForm`s are
  *real-analytic* (checked: `example : (⊤ : WithTop ℕ∞) = ω := rfl` in the audit). A collar-supported Poincaré dual is
  never analytic. Hence the `C^∞` layer in the same file: `SmoothRealForm`, `DeRhamPeriodsExistSmooth` (D4 target),
  `HodgeDecompositionExistsSmooth` (D1–D3 target), `deRhamPeriodsExistSmooth_of_deRhamPeriodsExist`,
  `hodgeDecompositionExists_of_smooth`, `card_le_genus_of_deRhamPeriodsExistSmooth`,
  `genusEqMarkingCard_of_…Smooth`, `riemannBilinear_of_…Smooth`, `card_le_genus_iff_deRhamPeriodsExistSmooth`.

**MT5D continuation note (next worker start here).** What remains is exactly two Props:
1. `HodgeDecompositionExistsSmooth S` for `[CompactSpace M] [T2Space M]` (D1–D3, a property of the surface; true).
   Route on the abstract atlas: L² projection of a closed smooth α onto `(Ē ⊕ Ē*)ᗮ` (`L2Forms.lean`,
   `exists_unique_orthogonal_decomposition`); `α ⟂ E*` needs a Stokes variant `∫ dg ∧ α = 0` for closed α
   (generalise `wedgeIntegral_eq_zero`); the harmonic part is `Re (f dz)` with `f` holomorphic by Weyl
   (`weylLemmaPlane`, `exists_realOfHolomorphic_of_weaklyHarmonic`, chartwise); `α − Re f ∈ Ē` smooth ⇒ exact needs
   one more regularity step (the potential is smooth: weak `Δφ = d⋆(α − h)` plus Weyl for Poisson, or local Poincaré
   lemma + zero periods). Still missing: an `InnerProductSpace` on `L2Forms` with the intrinsic `l2Inner`
   (follow-up 5 note). The X_σ Arch stack (D1 built) is only usable for the X_σ partition atlas, via
   `complexFibreFormsEquivPartitionHolForms`, and D2/D3 there are unbuilt too.
2. `DeRhamPeriodsExistSmooth S m` (D4) — a hypothesis on the marking (see the obstruction above). It should be proved
   for T6's markings, not for all markings; the collar construction must produce `SmoothRealForm`s.
Then `card_le_genus_of_deRhamPeriodsExistSmooth` gives `card κ ≤ genus S`, `GenusEqMarkingCard`, `RiemannBilinear`.

## Chain-marking compatibility layer and the non-degeneracy decision (2026-10-31)

**Built** [C: clean compiles, built into the library]:
- `RequestProject/Theta/Surface/MarkingChainCompat.lean` imports only `Core/Statements`. It holds `ChainMarking`
  and `SymplecticMarking.toChainMarking`; both were moved here from MarkingExistenceChain, with the same names.
  Nothing in T0 changed. Primary chain versions, with their compatibility lemmas:
  - `ChainMarking.{A, B}` (`A_toChainMarking`, `B_toChainMarking`, by rfl);
  - `ChainMarking.IsNormalizedPeriodMatrix` (`isNormalizedPeriodMatrix_toChainMarking`, Iff.rfl);
  - `ChainMarking.periodMatrix` (`periodMatrix_toChainMarking`, rfl);
  - `ChainMarking.NormalizedBasisExists` (`normalizedBasisExists_toChainMarking`);
  - `ChainMarking.RiemannBilinear` (`riemannBilinear_toChainMarking`);
  - `ChainMarking.GenusEqMarkingCard` (`genusEqMarkingCard_toChainMarking`);
  - `ChainMarking.IsSpinCharacteristic` (`isSpinCharacteristic_toChainMarking`);
  - `ChainMarking.SpinThetaVanishing` (`spinThetaVanishing_toChainMarking`).

  Spin: `SpinLiftPeriodicChart` and `chartSpinQuadratic` restate the lift condition on `ChartLoop`
  (`spinQuadratic_eq_chartSpinQuadratic` is rfl). The chain spin characteristic requires
  `ChartLoop.IsEmbedded` for every marking loop, since `q` is a homology invariant only on simple loops.
  For non-embedded chain markings the spin Props are therefore vacuous; the Abel form (T11) is meant for
  them.
- `NondegChainMarking S κ extends ChainMarking S κ` adds `card_eq_genus : card κ = genus S`. The conversion is
  `SymplecticMarking.toNondegChainMarking m (h : GenusEqMarkingCard S m)`. Accessor:
  `NondegChainMarking.genusEqMarkingCard`.
- `RequestProject/Theta/Surface/MarkingChainNondeg.lean` provides:
  - `ChainMarking.aPeriods_injective` and `ChainMarking.genus_le_card`;
  - `NondegChainMarking.aPeriods_surjective`;
  - **`NondegChainMarking.A_ne_zero` and `B_ne_zero`**: no marking loop is null. So MT5D's
    `SymplecticMarking.extendNull` (PoincareDualObstruction.lean) is never non-degenerate.

**Decision: the non-degeneracy condition is `card κ = genus S`** (a field). Why this one and not the other two
candidates:
1. **It is exactly what the consumers need.** Each of these takes `genus S = card κ` and nothing else:
   `riemannBilinear_of_card`, `normalizedBasisExists_of_card` (Bilinear), and HodgeRank's
   `HarmonicPeriodsExist ↔ card κ ≤ genus S` together with `genus_le_card`. So DeRham/Harmonic, Riemann
   bilinear and Siegel all follow for the non-degenerate marking (via the chain restatement of
   Bilinear/HodgeRank drafted above).
2. **It excludes null loops** [C]: `A_ne_zero` and `B_ne_zero`. More generally, given (α) and (β), it is
   equivalent [M, the `X ⊕ X̄ = ℂ^{2κ}` argument] to the ℝ-linear independence of the `2·card κ` functionals.
   With (γ) that makes them a ℤ-basis of the lattice Λ.
3. **The alternatives are worse.**
   - "The loop periods generate Λ" is already (γ), and it does not exclude null pairs: they add zero
     generators.
   - "ℤ-basis of Λ" is a correct condition, but proving `card κ = genus` from it needs L1 (Λ is discrete of
     rank 2g), which is not available on the abstract atlas.
   - "Topological intersection matrix = J" needs an intersection theory we deliberately do not build.
4. **T6 constructs it.** The reduction L1 ∧ L2 ∧ L3 ⇒ `PeriodMarking` takes a ℤ-basis of Λ indexed by
   `Fin (2·genus S)` (L1) and `κ` with `card κ = genus S`. Its output, through `PeriodMarking.toChainMarking`,
   is therefore a `NondegChainMarking`. The T6 target statement is `Nonempty (NondegChainMarking S κ)` for
   `card κ = genus S`, and with T6b (L6) `Nonempty (SymplecticMarking S κ)` together with
   `GenusEqMarkingCard`.

The old `SymplecticMarking` Props are unchanged, so Jorgenson's `ForwardJorgensonThetaBridge`,
`GeometricPairCharOneNode` and `FibreSpinNoHarmonicTheta` keep compiling as they are. Their hypotheses
`RiemannBilinear S m` and `GenusEqMarkingCard S m` are now known to be genuinely needed, because they fail for
the extended markings.

**Note on `RealForm.smooth`.** In this Mathlib `ContDiffOn ℝ ⊤` with `⊤ : WithTop ℕ∞` means analytic, not
`C^∞`. So `DeRhamPeriodsExist` (ResearchProps) asks for real-analytic forms, which is much stronger than
de Rham's theorem gives with cut-offs. MT5D's `SmoothRealForm` (DolbeaultReduction.lean, with `∞`) is the
right carrier, and the L2/L3 Props of T6 do not use `RealForm` at all.

## T6 status after L4, L5 and the Props (2026-10-31)

Built [C, clean compiles, in the library; the audit `Theta/Surface/MarkingExistenceAudit.lean` shows only the
standard axioms for all 59 audited declarations]:
- **L4**, `Theta/Surface/MarkingExistenceFrobenius.lean` (Mathlib-only, about 8 s):
  - `Frobenius.exists_symplecticFamily`, the module form. A finite free ℤ-module with an alternating form
    `B` such that `B : N → N^*` is surjective has a spanning symplectic family. The proof is strong induction
    on the rank, splitting `N ≅ ℤ² × (ker B u ⊓ ker B v)`.
  - `IsSymplecticFamily.linearIndependent`.
  - `Frobenius.exists_symplectic_congr`, the matrix form: `Kᵀ = −K`, `IsUnit K.det` and `ι ≃ κ ⊕ κ` give a
    `T` with `Tᵀ K T = −J`.
- **L5 and the Props**, `Theta/Surface/MarkingExistenceReduction.lean` (about 11 s):
  - `IsAreaMatrix S b K`: (β) and (α) with an integer bivector `K`;
  - **L1** `LoopLatticeRank S`: `Λ` has a basis indexed by `Fin (2·genus)`;
  - **L2** `LoopAreaIntegral S`: for every such basis, an integral alternating `K` with `IsAreaMatrix`;
  - **L3** `LoopAreaUnimodular S`: every such `K` has unit determinant;
  - **L6** `PrimitiveEmbeddable S`, using `IsPrimitiveLoopPeriod`;
  - the reduction: `periodMarkingOfBasis`, `periodMarkingOfBasis_isPrimitive`, `nonempty_periodMarking`,
    **`nonempty_nondegChainMarking`** (T6a: `card κ = genus → L1 → L2 → L3 → Nonempty (NondegChainMarking S κ)`)
    and **`exists_symplecticMarking`** (T6: `… → L6 → ∃ m : SymplecticMarking S κ, GenusEqMarkingCard S m`).

What remains of T6 is exactly the four named Props. L1 is on X_σ, via the Abel lattice and bridge B1. L2 and
L3 are [R], via Poincaré-dual forms and level sets. L6 is [R], and by the follow-up section above it is off the
M8c path. In the L2/L3 Props the area bivector `K` is, up to sign, the inverse of the intersection matrix, so
the topological content is stated purely with periods and `formInner`.

### Status (follow-up 7, theta lane): D1–D3 done on X_σ

Built (lb.sh "Build completed successfully"; 44 declarations in `Theta/AuditMT5D.lean`, axioms only propext/Classical.choice/Quot.sound):
- `Theta/Surface/DolbeaultChartAlgebra.lean` (6 s): `holoCoef`/`antiCoef` of a real covector (`reMulCLM_holoCoef`, `reMulCLM_injective`,
  `holoCoef_comp_smul`, `antiCoef_comp_smul`, `form01_comp_smul`), `localDbar_ofReal`, `localDpartial_antiCoef_im` (closed ⇒ `∂(α^{0,1})` real),
  `differentiableAt_of_localDpartial_conj` (Cauchy–Riemann).
- `Theta/Surface/DolbeaultXSigmaForm.lean` (10 s): generic chart-transition chain rule; `pullCov`, `pullCov_indep`;
  `coherentOfReal α : complexFibreCoherentSmooth01Submodule` (the `(0,1)`-part of `α : SmoothRealForm S`, `S = complexFibrePartitionHolAtlas P`);
  `coherentOfReal_coefficient`.
- `Theta/Surface/DolbeaultXSigma.lean` (11 s): `formalAdjoint_integral_zero` (`∫ ∂̄*ω = 0`, adjoint graph tested against `1`),
  `formalAdjoint_coherentOfReal_im`, `hodgeCoef_differentiableAt`, `hodgeCoef_transition`, `hodgeForm`, and
  **`hodgeDecompositionExistsSmooth_xSigma (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) :
  HodgeDecompositionExistsSmooth (complexFibrePartitionHolAtlas C σ hSmooth P)`**. Route as instructed: `g = ∂̄*(α^{0,1})` real mean-zero,
  `complexFibreScalar_exists_real_smooth_meanZero_solution` gives `Δv = g`, `F = holoCoef(α − d Re v)` is holomorphic by CR and glues.
  No Weyl lemma needed (everything is smooth). Area density: `complexFibreSmoothAreaDensityOfPartition P` (no extra hypothesis).
  Corollaries: `card_le_genus_xSigma_of_deRhamPeriodsExistSmooth`, `genusEqMarkingCard_xSigma_…`, `riemannBilinear_xSigma_…`,
  `card_le_genus_xSigma_iff_deRhamPeriodsExistSmooth`.
- **Abstract atlas: not done.** `HodgeDecompositionExistsSmooth S` for a general compact `FiniteHolAtlas` needs the same three inputs on the
  abstract atlas (a smooth mean-zero Laplace solver, a global `∂̄*` scalar, `∫ ∂̄* ω = 0`); only Stokes/L² pieces exist there, so it does not
  fall out cheaply. Other compatible atlases of X_σ: transport via `genus_eq_of_compatible` would need a `SmoothRealForm` transfer (not written).
- Remaining for MT5D on X_σ: only D4 (`DeRhamPeriodsExistSmooth`), now owned by the T6 marking worker.

### Status (follow-up 8, theta lane): L1 real half, L1 ⇐ discreteness, D4 for non-degenerate markings

Built: `Theta/Surface/MarkingExistenceLattice.lean` (7 s; lb.sh OK; audited in `Theta/AuditMT5D.lean`, 52 decls, standard axioms only).
- **D4 for T6a's marking: done, and cheap without L1.** `ChainMarking.realPeriods_injective` (from (β)),
  `NondegChainMarking.realPeriods_surjective` (dimension count with `card_eq_genus`),
  `NondegChainMarking.deRhamPeriodsExistSmooth` (`ChainMarking.DeRhamPeriodsExistSmooth`: closed C^∞ — in fact `Re (f dz)` —
  forms with any prescribed a/b periods), `deRhamPeriodsExistSmooth_of_genusEqMarkingCard` (symplectic version).
  So for markings with `card κ = genus`, D4 holds; it was only ever open for degenerate markings.
- **L1, real half (rank ≥ 2g): done on any compact, preconnected, nonempty atlas.** `eq_zero_of_re_loopPeriods`: a holomorphic form
  whose loop periods all have zero real part is 0. Proof: `rePotential f p₀` (Re of ∫ along a chain from p₀) is well defined
  (`rePotential_eq`, closing chains with `exists_chain_sub`), locally `const + Re F` with `F` a holomorphic primitive
  (`rePotential_local`), continuous, attains its max; maximum principle for `|exp F|` makes it constant (`rePotential_const`);
  then `exp F` is locally constant so `f = F' = 0`. No Hodge input needed.
- **L1 ⇐ discreteness: done.** Prop `LoopPeriodsDiscrete S` (∃ ε > 0, a loop period with all `‖φ (finBasis j)‖ < ε` is 0) and
  `loopLatticeRank_of_discrete : LoopPeriodsDiscrete S → LoopLatticeRank S` (span from the real half, rank from `ZLattice.rank`).

**Continuation note (L1).** The only missing input of L1 is `LoopPeriodsDiscrete S` (rank ≤ 2g; equivalently finite generation of
Λ plus injectivity of `Λ ⊗ ℝ → V*`). It is topological, not analytic. Built nowhere: Jorgenson's SurfacePeriodBounds only bound single
segment periods. The X_σ route is ThetaFamily's `abelNormedIntegralPeriods` lattice (`AbelPeriodLattice.lean`: discrete, full rank, via
`AbelPeriodFiniteGeneration` + `AbelCharacterRankBound`), but all 74 `ThetaFamily/Abel*` files are unbuilt, and a bridge is needed:
`loopPeriods (complexFibrePartitionHolAtlas P) = (abelIntegralPeriods p).map (dual of complexFibreFormsEquivPartitionHolForms)`.
Bridge outline: (⊆) a `ChartLoop` gives a based loop by `ChartChain.pathTo` plus a connecting path, and the chart-chain integral equals
`abelPathIntegral` (subdivide each C¹ segment into chart discs; use local primitives as in `rePotential_local`); (⊇) every based
loop is homotopic to a chart chain (Lebesgue-number subdivision) and `abelPathIntegral` is homotopy invariant (built in the Abel stack).

### Status (follow-up 9, theta lane): L1 reduced to two topological Props; route evaluation

**Evaluation of the nerve route (coordinator's steps 1–3): it holds up**, with two corrections.
- Step 1 needs *shrunk* convex pieces: chart balls `U_q = chart⁻¹ B(c_q, r_q)` with `closedBall(c_q, 2r_q) ⊆ target`. The transition
  functional `τ(q,q',x) = Ψ_q(x) − Ψ_{q'}(x)` (`Ψ_q(x)` = period functional of the straight chart segment `c_q → x`, linear in the form)
  is only *locally constant* on `U'_q ∩ U'_{q'}` (2r-balls), which may have infinitely many components; it takes finitely many values on
  the compact `K = chart⁻¹ closedBall(c_q,r_q) ∩ chart⁻¹ closedBall(c_{q'},r_{q'})`. So `Λ ⊆ ⟨D⟩`, `D = ⋃ τ(K_{qq'})` finite.
  Per segment, by Lebesgue subdivision: `∫_seg − (Ψ_{q'}(end) − Ψ_q(start)) ∈ ⟨D⟩` for any admissible `q, q'` (prove on short
  intervals by FTC + holForms cocycle, then additivity over `[a,m] ∪ [m,b]`, induction on the subdivision); choosing one `q` per join
  point telescopes the loop to `0 mod ⟨D⟩`. No nerve/H₁ combinatorics is needed for FG. Jorgenson's chains do not help with subdivision.
- Step 2 needs the cocycle `c` on *components* (edge = (q, q', component of `U'_q ∩ U'_{q'}` meeting `K_{qq'}`), finitely many), defined
  from χ via edge loops `b_q → x → b_{q'} → (spanning-tree path) → b_q`; cocycle identity on triple overlaps because the three edge loops
  sum to a loop of period 0. Then `f_q = Σ_k ρ_k c_{kq}` (smooth partition subordinate to `U'`), `α = d f_q` as a `SmoothRealForm`
  (chart independence as in `pullCov_indep`), periods by the same subdivision. Estimated 1–1.5k lines; step 1 0.5–0.7k.
- Step 3 (algebra): **done**, and simpler than discreteness: FG ⇒ free (torsion-free in a ℂ-space); the real-period map
  `T f = (Re eₖ f)ₖ` is injective (real half, follow-up 8) and surjective (characters + Hodge), so `rank Λ = 2g` directly.

Built: `Theta/Surface/MarkingExistenceRank.lean` (9 s, lb.sh OK; audit 55 decls, standard axioms):
`LoopPeriodsFG S`, `LoopCharactersRealizable S`, `exists_holForm_of_closed`, `loopPeriods_isTorsionFree`,
**`loopLatticeRank_of_fg_of_characters : LoopPeriodsFG S → LoopCharactersRealizable S → HodgeDecompositionExistsSmooth S →
LoopLatticeRank S`** (compact T2 preconnected nonempty), and `loopLatticeRank_xSigma_of_fg_of_characters` (Hodge built on X_σ).
Next: `MarkingExistenceFG.lean` (step 1, design above), then `MarkingExistenceCharacters.lean` (step 2).

### Status (follow-up 9b): step 1 DONE; refined design for step 2

Built: `Theta/Surface/MarkingExistenceFG.lean` (6 s, lb.sh OK; audit 60 decls, standard axioms): `ChartBall` (V ⊆ Kb ⊆ V'),
`segPsi`/`ptPsi` (segment period functionals, primitives: `segPsi_hasDerivAt`), `transitionFun` + `transitionFun_eventually_eq`
(locally constant), `finite_image_of_eventually_const`, `exists_finite_cover`, `transitionGroup`, `segClaim_short/trans/unit`
(Lebesgue subdivision), `chainIntegral_mem_transitionGroup`, **`loopPeriodsFG : LoopPeriodsFG S`** (compact T2, any atlas), and
**`loopLatticeRank_of_characters : LoopCharactersRealizable S → HodgeDecompositionExistsSmooth S → LoopLatticeRank S`**.

**Step 2 design (next worker start here; no spanning tree / edge loops needed).**
1. Extend `χ : Λ →+ ℝ` to `χ̃ : (holForms S →ₗ[ℂ] ℂ) →+ ℝ` (ℝ is divisible, hence an injective ℤ-module; Mathlib Baer /
   `Module.Baer.injective` or `AddCommGroup` divisible ⇒ injective). Set `c B B' x = χ̃ (transitionFun B B' x)`: locally constant on
   `V' B ∩ V' B'` (from `transitionFun_eventually_eq`) and an *exact* cocycle `c B B' + c B' B'' = c B B''` (telescoping of `ptPsi`).
2. Smooth partition `ρ` on `M` subordinate to `{V' B}_{B ∈ t}` (Mathlib `SmoothPartitionOfUnity.exists_isSubordinate` with
   `atlasIsManifoldReal`; chart smoothness via `chartSmooth_of_contMDiff` in Stokes.lean). `f_B := −Σ_{B''} ρ_{B''} · c B'' B` is
   C^∞ on `V' B` and `f_B − f_{B'} = c B B'` there (cocycle; `Σρ = 1`).
3. `α_i(w) := fderiv ℝ (f_{B} ∘ (chart i).symm) w` for any `B ∈ t` with `symm w ∈ V' B` (independent: differences locally constant);
   `SmoothRealForm` (smooth, cocycle by the chain rule as in `hodgeCoef_transition`, closed by symmetry of second derivatives).
4. Periods: generalise `segClaim_*` to an additive group `A` with subgroup `Γ`, potentials `H_B : M → A`, segment values additive
   in intervals and equal to `H_{B₀}(P b) − H_{B₀}(P a)` on short pieces, transitions in `Γ`. Apply with `A = V* × ℝ`,
   `H_B = (ptPsi B, f_B)`, `Γ = graph(χ̃)` (since `f_B − f_{B'} = χ̃ (ptPsi B − ptPsi B')`): the loop value
   `(chainIntegral γ, α-period γ) ∈ Γ`, i.e. `α.chainPeriod γ.chain = χ(γ)`. Est. 0.6–0.9k lines.

### Status (follow-up 9c): step 2 DONE — L1 proved on X_σ

Built: `Theta/Surface/MarkingExistenceCharacters.lean` (10 s, lb.sh OK; audit 67 decls, standard axioms only). Route as in 9b, no edge loops:
`exists_extend_character` (Baer, ℝ divisible), `fB`/`fGlob`/`fB_eq` (`fB B = F + χ' ∘ ptPsi B`), `fB_contDiffAt`, `fderiv_fB_eq`,
`charCoeff`/`charForm` (a `SmoothRealForm`), `charForm_isClosedForm`, `charClaim_short/trans/unit` (Lebesgue subdivision),
`charForm_chainPeriod : α.chainPeriod γ.chain = χ' (chainIntegral S γ)`, **`loopCharactersRealizable : LoopCharactersRealizable S`**
(compact T2, any atlas), `loopLatticeRank_of_hodge : HodgeDecompositionExistsSmooth S → LoopLatticeRank S`, and
**`loopLatticeRank_xSigma [Nonempty X_σ] (hConnected) : LoopLatticeRank (complexFibrePartitionHolAtlas C σ hSmooth P)`**.
`LoopPeriodsDiscrete` itself was not needed (L1 is proved as `rank Λ = 2g` directly; discreteness follows since a ℤ-basis of
size 2g spanning the 2g-dim real space is an ℝ-basis — not formalised).
Remaining for T6 on X_σ: L2 (`LoopAreaIntegral`), L3 (`LoopAreaUnimodular`), L6 (`PrimitiveEmbeddable`). Abstract atlas: only
`HodgeDecompositionExistsSmooth S` is missing for L1.

### Evaluation (follow-up 10, theta lane): L2 and L3 on X_σ — no code written

**L2 = (A) + (B).** For a ℤ-basis `b` of Λ let `e*_r` be the dual integral characters and `α_r = charForm(e*_r)`. Then
`f dz ≡ Σ_r b_r(f) α_r` modulo exact forms (periods agree, `loopCharactersRealizable` + `exists_holForm_of_closed`), so with
`Q_rs = ∫_X α_r ∧ α_s` one gets `⟨f,g⟩ = (i/2)·b(f)ᵀ (c·Q) conj b(g)` and `b(f)ᵀ Q b(g) = 0` (c a fixed sign from the
`formInner` / orientation convention). So `K = c·Q`, which is alternating.
- (A) analytic, moderate (est. 1.5–2.5k lines): a global wedge integral `∫_X α ∧ β` of closed C^∞ real forms (partition of unity, as
  `wedgeIntegral` in Stokes.lean); Stokes `∫ dφ ∧ β = 0` for β closed but not exact (chartwise `∫ (∂ₓb − ∂ᵧa) = 0` for compactly supported
  1-forms; generalises `wedgeIntegral_eq_zero`); and `∫ Re(f dz) ∧ Re(g dz)`-type identities against `formInner`.
- (B) integrality of `Q` on integral characters (est. 4–7k lines): `u = exp(2πi Φ_χ)`, with `Φ_χ` the chain potential of `α_χ`
  (well defined mod ℤ, as `rePotential`), so `u: X → S¹` is smooth; then `Q = deg(u, v)` via the coordinator's (i)–(iii). Mathlib has
  Sard only in Euclidean form (`addHaar_image_eq_zero_of_*`). The pieces needed are: an inverse-function-theorem neighbourhood count;
  local change of variables with sign (`setIntegral_density_change` is for conformal maps only, so a general Jacobian version is
  needed); a primitive on T² for top forms of zero integral (Fourier or explicit); and Stokes on X for pullbacks of exact forms
  (part of A). Standard but long, not research-scale.

**L3 (`det K = ±1`) is research-scale: Poincaré duality over ℤ.**
- (b) is not viable. `K` is already uniquely determined by (β) once `b` is fixed, so the bilinear relations carry no information about
  `det K` beyond what defines it. A volume identity such as `vol(J) ↔ det K` has no independent analytic evaluation.
- Reduction that works: if every `γ` in a ℤ-basis of Λ has an integral Poincaré dual, i.e. a closed form `η_γ` with integral periods and
  `∫_X η_γ ∧ β = ∫_γ β` for all closed β, then for the cup form `Q^♭ : H → H*` on `H = Hom(Λ, ℤ)` we get `PD* ∘ Q^♭ = id`, so
  `det Q = ±1`.
- Integral PDs need embedded C¹ representatives of a basis (the collar construction, D4/H5 for embedded loops) plus the L6-type statement
  that primitive classes are simple closed curves; or, by route (a), level sets `u⁻¹(θ)` of a regular value as unions of closed
  Hamiltonian orbits (implicit function theorem, ODE flow on a compact level set, a periodicity argument replacing the classification
  of 1-manifolds, and coarea/Fubini near the level set).
- Estimate 8–15k lines either way, so research-scale. Since `K = c·Q` with `Q` integral (after L2), principal polarisation is exactly
  this Poincaré duality.
- Fallback for theta: L1 + L2 alone give a (possibly non-principal) polarisation `Q` on Λ. The Frobenius normal form (built,
  `MarkingExistenceFrobenius`) gives elementary divisors `d_1 | … | d_g`, and theta functions with characteristics on `V*/Λ` exist for
  any polarisation type. So a theta function needs only L2.

### Status (follow-up 11, theta lane): L2(A) reusable lemmas built

Built: `Theta/Surface/WedgeIntegral.lean` (8 s, lb.sh OK; audit 75 decls, standard axioms):
`cw` (dx∧dy-coefficient of a wedge of covectors) with `cw_comp_smul` (|τ'|² law), `cw_antisymm`, `cw_add_left`, `cw_smul_left`, `cw_sum_left`,
`cw_reMulCLM : cw (Re a, Re b) = Im (a·conj b)`; `fderiv_apply_const`; **`integral_cw_closed_eq_zero`** (planar Stokes for dE∧β, β closed
on an open U, E compactly supported in U, two IBPs with a bump cut-off); `dForm φ hφ : SmoothRealForm S` (exact forms), `cw_chart_change`,
`integral_cutoff_cw`, `sum_integral_cutoff_cw_eq_zero`; `formWedge P α β = Σᵢ ∫ ρᵢ cw(αᵢ, βᵢ)`; **`formWedge_dForm_eq_zero`**
(Stokes: ∫ dφ∧β = 0 for closed β); `formWedge_antisymm`; `integrableOn_wedge_density`; **`formWedge_add_exact`** (cohomological
invariance in the first slot, for closed β); `integrableOn_target_of_vanishC`; **`formWedge_realPartForm : ∫ Re(f dz)∧Re(g dz) = Im ⟨f,g⟩`**.

**Next (L2(A) assembly, est. 0.4–0.7k):** (1) de Rham injectivity on X_σ: a closed form with zero loop periods is exact
(Hodge `hodgeDecompositionExistsSmooth_xSigma` + `eq_zero_of_re_loopPeriods`); (2) `Re(f dz) ≡ Σ_r Re b_r(f)·α_r` and
`Re(−i f dz) ≡ Σ_r Im b_r(f)·α_r` mod exact, for `α_r = charForm(e*_r)`; (3) `Im⟨f,g⟩`, `Re⟨f,g⟩ = Im⟨f, i g⟩` expanded with
`formWedge_add_exact` + bilinearity into `Q_rs = formWedge α_r α_s`; (4) package as `IsAreaMatrix` with the real matrix `c·Q`.
(Needs `SmoothRealForm` linear combinations: add `SmoothRealForm.add/smul` or work coefficientwise as in `formWedge_add_exact`.)
**L2(B) check:** Mathlib's `integral_image_eq_integral_abs_det_fderiv_smul` (already used in `setIntegral_density_change`) covers the
sign-aware change of variables once each regular-value preimage neighbourhood is split by the sign of `det`: on each injective piece
(inverse function theorem: `HasStrictFDerivAt.toOpenPartialHomeomorph`) the sign is constant, so `∫ f*φ = Σ sign·∫ φ` follows with
`abs_det`. Euclidean Sard: `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`. Remaining L2(B) pieces as in follow-up 10.

### Status (follow-up 12, theta lane): L2(A) assembled; L2 reduced to integrality of the cup matrix

Built: `Theta/Surface/LoopAreaAnalytic.lean` (14 s, lb.sh OK; audit 82 decls, standard axioms):
`SmoothRealForm.comb` (a − Σ c_r α_r) with `comb_isClosedForm`, `chainPeriod_comb`; `formWedge_comb_left`, `formWedge_congr_left`;
**`exact_of_zero_periods`** (de Rham injectivity under Hodge); `dualChar`, `dualForm` (closed forms of the dual characters of a ℤ-basis),
`loopPeriod_expand`, `realPartForm_comb_exact`, `formWedge_realPartForm_expand`; `cupMatrix b P` (`Q_rs = ∫ α_r ∧ α_s`),
`cupMatrix_antisymm`, **`im_formInner_eq_cup`** (`Im⟨f,g⟩ = Σ Q_rs Re b_r(f) Re b_s(g)`); `IsRealAreaMatrix`, `formInner_smul_left/right`,
`isRealAreaMatrix_of_im` (algebra: (β) with K = Q, and (α), from the Im formula + sesquilinearity + partition independence),
**`isRealAreaMatrix_cupMatrix`**, **`loopAreaIntegral_of_integral`** (L2 ⇐ integer cup matrices), `isRealAreaMatrix_cupMatrix_xSigma`.
Sign: K = Q exactly (c = 1).

**L2(B) target (precise):** for every ℤ-basis `b` of Λ and smooth chart partition `P`, `cupMatrix b P` has integer entries, i.e.
`∫_M α_χ ∧ α_ψ ∈ ℤ` for the character forms of integral characters χ, ψ (independent of P by `formWedge_add_exact`-type arguments; only one
P is needed by `loopAreaIntegral_of_integral`'s hypothesis as stated — it quantifies over all P, so prove it for all or weaken the hypothesis).
Degree route as in follow-up 10/11: `u = exp(2πi Φ_χ)`, `Φ_χ` the chain potential (mod ℤ well defined since χ is ℤ-valued; reuse
`rePotential`-style construction from `MarkingExistenceLattice`), `(u, v) : M → T²`, `∫ α_χ∧α_ψ = ∫ (u,v)^*(dθ₁∧dθ₂)`, Sard (Euclidean, chartwise),
regular-value preimage count (inverse function theorem), local change of variables by sign (`integral_image_eq_integral_abs_det_fderiv_smul`),
primitive on T² for zero-integral top forms, Stokes for pullback of exact forms (`formWedge_dForm_eq_zero`). Est. 4–7k lines; not started.

### Follow-up 13 (theta lane): one-partition hypothesis done; evaluation of the `Bf_mem` blueprint

Done: `loopAreaIntegral_of_integral` now only needs, for each ℤ-basis, *some* smooth chart partition with an integer cup matrix
(LoopAreaAnalytic.lean rebuilt; audit 82 decls, standard axioms).

**Evaluation of jacobian-variety `Bf_mem` / `eq_zero_of_Bf` (Surface/PeriodDiscrete.lean 437–700, MIT) — read, not yet ported.**
- What it proves: `B(x, y) = Im ⟨y, ν_x⟩ ∈ π ℤ` on `Λ × Λ`, where `ν_x` is the L²-dual (`⟨ν_x, ω⟩ = π x(ω)`). Up to the factor π this is the
  **intersection form `E` on Λ** (the Riemann form of the polarisation), integral; `eq_zero_of_Bf`: `E` non-degenerate.
- **Mismatch with our L2 as stated.** `IsAreaMatrix`'s `K` (= our `cupMatrix`, the cup form on the *dual* characters) is `±E⁻¹`
  (K computes ⟨·,·⟩ from periods; E computes it from L²-duals). So `Bf_mem` gives `E` integral, while `LoopAreaIntegral` asks for `E⁻¹` integral;
  `E⁻¹` integral ⇔ `det E = ±1` given `E` integral — that is L3. Hence `Bf_mem` does **not** imply `loopAreaIntegral_of_integral`'s hypothesis
  without L3; together, `E` integral ∧ `det E = ±1` ⇔ L2 ∧ L3.
- Recommendation: restate the T6 reduction on `E`: L2' := `E` integral (from a `Bf_mem` port), L3 := `det E = ±1`; Frobenius applies to `E`
  verbatim, and a theta function with characteristics needs only L2'. Then `K = ±E⁻¹` (a short algebraic lemma from (β) and the definition of ν_x).
- Port cost: their proof needs `FChain`/`F`/`θ` (FormalChain.lean 331, SegmentFn.lean 398 — per-segment multiplicative functions with 2πi
  log-jumps, i.e. smoothed Poincaré-dual currents of chart chains), part of Abel.lean (vertex smoothing `Fs`, 327), the (0,1)-Hodge decomposition
  `θ = ∂̄u + ν̄` (on X_σ: from the built formal adjoint + mean-zero solver, as in DolbeaultXSigma), and PeriodDiscrete 437–700.
  Est. 1.5–2.5k lines on our ChartChain/holForms/formInner. Note the `F Γ` construction is exactly an integral Poincaré-dual device; it is the
  natural starting point for L3 as well.

### Status (follow-up 14, theta lane): T6 restated on E; K = −E⁻¹ proved; L2′ port not started

Built: `Theta/Surface/LoopIntersection.lean` (11 s, lb.sh OK; audit 88 decls, standard axioms). Credits jacobian-variety (MIT).
`integrableOn_formInner_density`, `formInner_add_left/right`; `innerDual` (ν ↦ ⟨·,ν⟩, ℝ-linear, bijective), `stdPartition`,
**`rieszForm φ`** with `formInner_rieszForm : ⟨ω, rieszForm φ⟩ = φ ω` (any partition); `intersectionMatrix b`
(`E_ts = Im b_s(rieszForm b_t)`; `π·E` = jacobian-variety's `Bf`); `im_formInner_of_isRealAreaMatrix`;
`realPeriods_basis_surjective`; **`areaMatrix_mul_intersection : K * Eᵀ = 1`** for every real area matrix (so `K = −E⁻¹`);
**`intersectionMatrix_det_ne_zero`** (non-degeneracy, = `eq_zero_of_Bf`); Props **L2′ `LoopIntersectionIntegral`**,
**L3′ `LoopIntersectionUnimodular`**; **`loopArea_of_intersection : Hodge → L2′ → L3′ → L2 ∧ L3`**;
**`exists_symplecticMarking_of_intersection`** (T6 = card κ = g, L1, Hodge, L2′, L3′, L6).

**Continuation note — L2′ (`Bf_mem` port), design (est. 2–3k lines):**
1. *Straight-segment chains.* Formal chains `FChain` of straight chart segments in convex chart balls with orientations. Every loop period
   is the period of a closed `FChain` (Lebesgue subdivision as in `segClaim_unit`; a C¹ piece inside a convex disc has the same holomorphic
   period as the straight segment, both = primitive difference — `segPsi_hasDerivAt`).
2. *Multiplicative per-segment function (reusable for L3).* `E_s = exp(χ · Log((z−b)/(z−a)))` in the chart of the segment's ball (χ a cutoff ≡ 1
   near the segment, compactly supported in the ball), extended by 1: smooth and non-vanishing off the endpoints, `∂̄E_s = E_s θ_s` with
   `θ_s = Log((z−b)/(z−a)) ∂̄χ` a compactly supported smooth (0,1)-form; vertex behaviour `(w−w₀)^{±1}·K`. `F Γ = Π E_s^{±1}`, `θ Γ = Σ ±θ_s`,
   `ord Γ` = boundary; for closed Γ the vertex factors cancel and `F Γ` extends to a smooth non-vanishing `Fs`.
3. *Key pairing* `∫ θ_s ∧ ω = π ∫_s ω` for holomorphic ω (Cauchy–Pompeiu for the segment: jacobian-variety `Analysis/SegmentCP`).
4. *(0,1)-Hodge on X_σ*: `θ = ∂̄u + conj(ν)`-form with `ν` holomorphic: via `coherentOfReal`-style transfer to `complexFibreCoherentSmooth01Submodule`,
   mean-zero solver for `Δu = ∂̄*θ` after removing the harmonic part (the harmonic (0,1)-forms are `conj(holForms)` by D2-type argument, or project via
   `rieszForm`: subtract `conj(ν)` with `⟨ω, ν⟩ = ∫ θ∧ω`, then `∂̄*`-forcing is mean zero and orthogonal …).
5. *Closed-chain data* (PeriodDiscrete 213–486): `F' = Fs·e^{−u}`, `d log F' = ν̄ − ν + β` with β holomorphic; following `F'` along chains
   (`Fp_segment`, `Fp_chain`) gives `exp(∫_{l₁}−∫_{l₂})(β − ν + ν̄) = 1`; real parts force β = 0 (`eq_zero_of_re_loopPeriods`-type), imaginary parts
   give `Im ∫_δ ν ∈ π ℤ`; with `ν = rieszForm(π·γ)` (key pairing + Hodge) this is `π E(γ, δ) ∈ π ℤ`.

### Status (follow-up 15, theta lane): audit split; L2′ port steps 2 (planar) and 3 done

- Audit split: `Theta/AuditMT5D.lean` (MT5D, 44 decls, 126 s) and `Theta/AuditTheta6.lean` (T6, 129 s before this round).
- `Theta/Analytic/SegmentFunction.lean` (6 s): the **reusable planar multiplicative segment function** (credit jacobian-variety
  `Seg.E`): `segRatio`, `segRatio_mem_slitPlane`, `segLog` (holomorphic off the segment), `SegCutoff` (χ ≡ 1 on open `U ⊇ [a,b]`),
  `segExp = exp(χ·segLog)` (`segExp_ne_zero`, `segExp_eq_ratio` on U∖{a,b}, `segExp_eq_one` off supp χ, `segExp_mul_sub` vertex identity,
  `segExp_contDiffAt` off {a,b}), `segTheta = segLog·∂̄χ` (`segTheta_contDiff`, `segTheta_eq_zero` on U), **`localDbar_segExp`**
  (∂̄E = E·θ off {a,b}); `localDbar_eq_zero_of_differentiableAt`, `localDbar_contDiff`.
- `Theta/Analytic/SegmentPompeiu.lean` (7 s): port of jacobian-variety SegmentCP on our `complexFibreRR_cauchyPompeiu`:
  `log_div_eq_integral`, `volume_segment`, `locallyIntegrable_inv_norm`, **`integral_dbar_mul_log`**, and the key pairing
  **`integral_segTheta_mul : ∫ segTheta·f = π(b−a)∫₀¹ f(b_t)dt`** for f holomorphic near supp χ.
**Remaining for L2′:** step 1 (loops → closed formal chains of straight chart segments), step 2 on M (transport `segExp`/`segTheta` from a chart
disc to M; product `F Γ`, `θ Γ`; vertex cancellation for closed Γ ⇒ smooth non-vanishing `Fs`), step 4 ((0,1)-Hodge `θ = ∂̄u + conj ν`
on X_σ), step 5 (closed-chain data ⇒ E integral). See follow-up 14 design.
**Refined design for the rest of L2′ (next worker; est. ~1.6k lines), reusing what is built:**
(a) *M-version*: a straight chart segment `s = (i, a, b)` with `[a,b]` in a convex disc `B ⊂⊂ target_i`, cutoff `χ` supported in `B`:
    `E_s(x) = segExp(chart_i x)` on the source, `1` elsewhere; `θ_s` the (0,1)-coefficient family (coherent form via the chart transition law
    `b_k = b_i(T)·conj T'`, cf. `coherentOfReal`); `F Γ = Π E_s^{±1}`; for closed Γ the vertex identity `segExp_mul_sub` makes the exponents
    cancel, so `F Γ` is smooth and non-vanishing on M (`Fs`), with `∂̄ Fs = Fs·θ Γ`.
(b) *(0,1)-Hodge on X_σ*: for a coherent smooth (0,1)-form θ: `g = ∂̄*θ` has mean zero (`formalAdjoint_integral_zero`); solve `Δv = g` for real and
    imaginary parts separately (the solver is real; Δ has real coefficients); then `∂̄*(θ − ∂̄v) = 0` ⇒ coefficient `b` has `∂b = 0` ⇒ `ν = conj b`
    glues to a holomorphic form (as `hodgeCoef_differentiableAt`/`hodgeForm`).
(c) *Pairing*: `∫_M θ_s ∧ ω` is a single chart integral, = `π ∫_s ω` by `integral_segTheta_mul`; `∫ ∂̄u ∧ ω = 0` by `formWedge_dForm_eq_zero`
    applied to `Re u, Im u` against the closed real forms `Re(ω dz)`, `Re(−iω dz)`; `∫ conj ν ∧ ω` = `formInner` (cw_reMulCLM-type identity), so
    `ν = π·rieszForm(γ)` up to a fixed constant.
(d) *Closed chains*: `F' = Fs·e^{−u}`, `∂̄F' = F'·conj ν`, `β := ∂ log F' + ν` holomorphic; along a chart loop δ, FTC for `t ↦ F'(δ t)` gives
    `exp ∫_δ (β − ν + conj ν) = 1`; real parts ⇒ `Re ∫_δ β = 0` for all loops ⇒ `β = 0` (**`eq_zero_of_re_loopPeriods`**, built);
    imaginary parts ⇒ `Im ∫_δ ν ∈ π ℤ`, i.e. `E(γ, δ) ∈ ℤ`.
(e) *Step 1*: for γ a chart loop, Lebesgue-subdivide (as `segClaim_unit`) into pieces in convex discs and replace each by the chord in that disc's
    chart (same holomorphic period: `segPsi_hasDerivAt` primitive difference); consecutive chords share endpoints in M, giving a closed Γ.

### Status (follow-up 16, theta lane): L2′ step 2 on the surface, part 1

Built: `Theta/Surface/ChordFunction.lean` (7 s, lb.sh OK): `ChartSeg S` (straight chord `[a,b]` in chart `i` with cutoff
`SegCutoff`, compact support in the target), `start`/`stop`, `E s : M → ℂ` (`segExp` in chart i, 1 off the source),
`E_ne_zero`, `Kset` (compact), `E_eq_one` off `Kset`, `E_comp_eq` (in chart j: `segExp ∘ T`), `E_contDiffAt` (C^∞ off the endpoints),
`ord`, `dslope_transition_contDiffAt/ne_zero`, **`E_local_form`** (vertex behaviour `(w−w₀)^{ord}·K`, K smooth non-vanishing).
**Next (file `ChordChain.lean`):** closed chord chain Γ (list of `ChartSeg × Bool`, consecutive stop = start, cyclic); `F = Π E^{±1}`;
Σ ord = 0 at every point; `Fs v := Π K_s(chart v)` at vertices (chart `atlasChartIdx`), `F` elsewhere; Fs smooth (vertices isolated: finite,
T2) and non-vanishing; `θ_s^{(j)} = segTheta∘T · conj T'` (0 off source), `∂̄(Fs∘φⱼ⁻¹) = Fs·Σ±θ_s` (chain rule
`dbarCoefficient (A ∘ (c•1)) = conj c · dbarCoefficient A`; at vertices by continuity). Then follow-up 15 (b)–(e) with the real-form
reformulation: `η = Im(dFs/Fs)/2π` is a closed `SmoothRealForm` with integer loop periods (FTC for `Fs ∘ δ`), `Re(dFs/Fs) = d log|Fs|`
exact, and the complex wedge identity `W(L, g dz) = 2iθg` (L = dFs/Fs) gives `∫ η ∧ Re(g dz) = Im γ(g)/2`, `∫ η ∧ Re(−ig dz) = −Re γ(g)/2`
via `formWedge_dForm_eq_zero` + `integral_segTheta_mul`; then Hodge (`η ≡ Re(f dz)`), `formWedge_realPartForm` ⇒ `f ∝ i·rieszForm γ`,
and integer periods of η ⇒ `E(γ, δ) ∈ ℤ`. (This replaces the (0,1)-Hodge + β argument of jacobian-variety.)

### Status (follow-up 17, theta lane): L2′ — closed chord chains, `Fs`, and the forms `R`, `J`

Built (lb.sh OK, no sorry): `Theta/Surface/ChordChain.lean` (7 s): `ChordLoop S` (chords `seg k`, `stop k = start (k+1)` cyclic),
`ord_sum_eq_zero`, `prod_zpow_eq`, `F = Π E_k`, `V` (finite), `Kf`/`Kf_spec`, `F_local`, **`Fs`** (smooth extension) with `Fs_ne_zero`,
`Fs_eq_F` off V, `Fs_local`, **`Fs_contDiffAt`** (C^∞ in every chart). `Theta/Surface/ChordLog.lean` (8 s): `G i = Fs ∘ φᵢ⁻¹`,
`Lc i = G⁻¹ • dG` (`Lc_smooth`, `Lc_cocycle`, `Lc_eventuallyEq_fderiv_log`: locally d log), `reCov`/`imCov`, `cov_closed`,
**`Rform`**, **`Jform`** (closed `SmoothRealForm`s, `Re`/`Im` of `dFs/Fs`), `exp_integral_Lc` (FTC: `exp ∫ L(γ')·Fs(start) = Fs(end)`),
`Lperiod`, **`exp_Lperiod_loop`** (= 1 on chart loops), `Jform_chainPeriod_eq_im`, **`Jform_chainPeriod_mem`** (`J`-periods ∈ 2πℤ).
**Next (file `ChordPairing.lean`, ~0.45k):** (i) `R` has zero loop periods (`Re Lperiod = 0`) ⇒ exact under Hodge (`exact_of_zero_periods`)
⇒ `formWedge R Y = 0` for closed `Y`; (ii) pointwise algebra `cw(imCov L, Re g) + cw(reCov L, Re(−ig)) = 2 Re(dbarCoefficient L · g)`;
(iii) `θ_j = dbarCoefficient (Lc j)` equals a.e. `Σ_k θk_j`, `θk_j w = conj(T') · segTheta_k(T w)` on the source of chord k, else 0
(log-derivative of the product off V; chain rule `dbarCoefficient (A ∘ (c•1)) = conj c · dbarCoefficient A`); (iv) partition + density change
`Σ_j ∫ ρ_j θk_j g_j = ∫_{T_k} segTheta_k g_k = π (b−a) ∫₀¹ g(segPt)` (`integral_segTheta_mul`); hence
`formWedge (J/2π) (Re g) = Re (chordPeriod Γ g)`. Then assembly (Hodge ⇒ `J/2π ≡ Re(f dz)`, `f = i·rieszForm(chordPeriod)`, integer periods
⇒ `E ∈ ℤ`) and step 1 (chart loop → chord loop with the same holomorphic periods).

### Status (follow-up 18, theta lane): L2′ proved modulo step 1 (chord realisation)

Built (lb.sh OK, no sorry; AuditTheta6 61 decls, 166 s, standard axioms): `ChordTheta.lean` (`thetaK`, `dbar_E_div`,
`dbarCoefficient_Lc`, `cw_im_re_add`, `dbarCoefficient_comp_smul`), `ChordPairing.lean` (`setIntegral_density_change_complex`,
`thetaK_continuousOn`, `thetaK_integral`, `chordPeriod`, `chordPeriodL`, **`theta_integral`**), `ChordIntersection.lean`
(`formInner_conj_symm`, `eq_zero_of_im_formInner`, `Rform_chainPeriod_eq_zero`, `formWedge_J_add_R`, **`formWedge_Jform`**
(`∫ J ∧ Re(g dz) = 2π Re chordPeriod g`), **`im_chainIntegral_rieszForm_mem`** (`Im δ(rieszForm(chordPeriod Γ)) ∈ ℤ` — the `Bf_mem`
analogue), `ChordRealizable S`, **`loopIntersectionIntegral_of_chordRealizable : Hodge → ChordRealizable → L2′`**).
The argument is real-form: no (0,1)-Hodge decomposition and no `β`-step were needed (the `J`-periods are integral by FTC on `Fs`,
`R` is exact by de Rham injectivity, and the pairing is pointwise algebra + the segment Cauchy–Pompeiu identity).

**Remaining for L2′: step 1, `ChordRealizable S`** (est. 0.3–0.4k): for a chart loop γ, Lebesgue-subdivide each segment (as in
`segClaim_unit`, cover by `ChartBall`s) into pieces lying in convex discs `B(c, r)` of radius r with `closedBall(c, 2r) ⊆ target`;
replace each piece by the chord between its endpoints in that disc's chart (cutoff: `exists_contMDiffMap_one_nhds_of_subset_interior`
on the segment inside `B(c, 2r)`; `hab` needs consecutive points distinct — drop degenerate pieces, whose holomorphic period is 0);
the chord's holomorphic period equals the piece's (both are `segPsi`-primitive differences, `integral_segCurve_primitive`); consecutive
chords share endpoints in M, so they form a `ChordLoop` (with `n+1 ≥ 1` chords; a constant loop has period 0 — use a pair of opposite chords).
**Refined step-1 design (next worker):** (a) *discretisation*: with a finite `ChartBall` cover `t` and one uniform N (Lebesgue
number per segment, min over the finitely many segments), points `x m = φ_{i_k}⁻¹(γ_k(s/N))`, `m ↔ (k, s)`, cyclic in `Fin L`,
`L = (len+1)N`, and balls `B m ∈ t` with `x m, x (m+1) ∈ V(B m)`; then `chainIntegral γ = Σ_m (ptPsi (B m) (x (m+1)) − ptPsi (B m) (x m))`
(`segIntegral_short` per piece, `intervalIntegral.sum_integral_adjacent_intervals` per segment, joins/closedness at the boundaries).
(b) *chord loop from points*: midpoints `y m ∈ ball(c, r)` distinct from both ends in chart coordinates (one of `p + ε, p + 2ε`,
`ε = (r − |p − c|)/3`); chords `x m → y m → x (m+1)` in chart `B m`, cutoff `ContDiffBump` (rIn = r, rOut = 2r) shared by the ball
(`U = ball(c, r)`); `2L` chords indexed by `Fin (L*2)` (`divNat`/`modNat`); chord period = `segPsi B b − segPsi B a` (both primitive
differences, `integral_segCurve_primitive`), so `chordPeriodL = Σ_m (ptPsi(B m)(x(m+1)) − ptPsi(B m)(x m)) = chainIntegral γ`.

### Status (follow-up 19, theta lane): **L2′ DONE** (abstract atlas under Hodge; unconditional on X_σ)

Built: `Theta/Surface/ChordRealize.lean` (8 s, lb.sh OK; AuditTheta6 64 decls, 181 s, standard axioms only):
`ChartBall.bump` (ContDiffBump r/2r), `ChartBall.segCutoff`, `ChartBall.chord`, `ChartBall.chord_period` (chord period =
`segPsi` difference), `succP`/`succP_injective`/`succPEquiv` (cyclic successor on `Fin (len+1) × Fin (N+1)`), **`chordRealizable :
ChordRealizable S`** (compact T2: Lebesgue subdivision with a uniform N, chords between consecutive subdivision points; degenerate
chords allowed), **`loopIntersectionIntegral_of_hodge : HodgeDecompositionExistsSmooth S → LoopIntersectionIntegral S`**, and
**`loopIntersectionIntegral_xSigma`** (L2′ on X_σ, hypotheses: nonempty, preconnected).
Refactors this round: `ChartSeg` no longer requires `a ≠ b` (degenerate chords have `E ≡ 1`: `E_eq_one_of_eq`; `E_local_form` split
into `E_local_form_of_ne`); `ChordLoop` is indexed by any `Fintype ι` with a permutation `next` (was `Fin (n+1)` with `k+1`).
Remaining for the principal polarisation: **L3′ `LoopIntersectionUnimodular`** (det E = ±1). With L1 (`loopLatticeRank_xSigma`), L2′ and
L3′, `exists_symplecticMarking_of_intersection` needs only L6 (embedded representatives). The multiplicative chord machinery
(`ChartSeg.E`, `ChordLoop.Fs`, `Jform`, `formWedge_Jform`) is the reusable Poincaré-dual device for L3′: `J_Γ/2π` is an integral
closed form with `∫ (J_Γ/2π) ∧ Re(g dz) = Re ∫_Γ g dz`, i.e. an integral Poincaré dual of every chord loop.
**Strategic note for L3′ (det E = ±1).** Now `K = cupMatrix = −E⁻¹` (`areaMatrix_mul_intersection`) with `E` integral (L2′). Hence
**L3′ ⇔ the cup matrix `Q_rs = ∫ α_r ∧ α_s` of the dual character forms is integral** (L2(B), the degree statement): `det E · det Q = ±1`
with both integral forces `det E = ±1`. So the only remaining input for the principal polarisation is the cup-product integrality of
integral classes (`∫ α_χ ∧ α_ψ ∈ ℤ` for ℤ-valued characters), e.g. by the degree route of follow-up 10 (B). The chord duals `J_Γ/2π`
are integral Poincaré duals (`∫ (J_Γ/2π) ∧ β = ∫_Γ β` for closed β via Hodge + Stokes), but they only show that PD lands in
`Hom(Λ, ℤ)`; surjectivity of PD is exactly L3′.

### Design (follow-up 20, theta lane): L3′ via cup integrality — simplified degree route (not yet built)

Goal: `∫_M α_χ ∧ α_ψ ∈ ℤ` for the character forms of ℤ-valued characters (then `det E · det Q = ±1`, so L3′).
1. *Potentials.* By Hodge `α_χ = Re(f dz) + dφ`; on a chart disc `Re G + φ` (G a holomorphic primitive, `isExactOn_ball`) is a local
   primitive. The chain potential `Φ_χ(p) = ∫_{p₀}^{p} α_χ` (any chart chain, as `rePotential`) is well defined mod ℤ (integral periods).
   For a ℤ²-periodic smooth `h : ℝ² → ℝ`, `hF := h(Φ_χ, Φ_ψ)` is a well-defined smooth function on M.
2. *No Stokes on T² needed.* If `∫_{[0,1]²} h = 0` then `h = ∂₁A + ∂₂B` with periodic smooth `A, B` (explicit:
   `A(x,y) = ∫₀ˣ h̄`, `h̄(x) = ∫₀¹ h(x,s) ds`, `B(x,y) = ∫₀ʸ (h(x,s) − h̄(x)) ds`), and pointwise
   `(∂₁A + ∂₂B)∘F · cw(α_χ, α_ψ) = cw(d(A∘F), α_ψ) − cw(d(B∘F), α_χ)`, whose integral vanishes by `formWedge_dForm_eq_zero`.
   Hence `Q(χ,ψ) = ∫_M (h∘F) · α_χ∧α_ψ` for every periodic `h` with `∫ h = 1` (weighted `formWedge`).
3. *Degree.* Take `h` a bump of mass 1 near a regular value `y` of `F = (Φ_χ, Φ_ψ) mod ℤ²` (chart-wise Sard:
   `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` on local lifts, countably many ℤ²-translates); `F⁻¹(y)` finite
   (compact, inverse function theorem `HasStrictFDerivAt.toOpenPartialHomeomorph`), disjoint sheets `U_x`; on each sheet
   `∫ h(F) det DF = sign_x ∫ h` (`integral_image_eq_integral_abs_det_fderiv_smul`, constant sign on the sheet), after moving the partition
   contributions of `U_x` into one chart (`setIntegral_density_change`). So `Q(χ,ψ) = Σ_x sign_x ∈ ℤ`.
Estimated 1.5–2.5k lines (step 2 ≈ 0.4k, step 1 ≈ 0.4k, step 3 ≈ 1–1.5k).

### Status (follow-up 21, theta lane): **L3′ DONE** — cup integrality by the degree route; T6a unconditional on X_σ

Built (lb.sh OK, no sorry, no axiom; `Theta/AuditTheta6b.lean` 26 decls, 85 s, standard axioms only
`[propext, Classical.choice, Quot.sound]`), ≈1.26k lines in total, implementing the follow-up 20 design:
- `Surface/CupTorusPrimitive.lean` (214 lines, 6 s), **step 2**: `ModPotential β` (a potential mod ℤ: near every chart point it equals,
  up to integers, a local primitive of β); `ModPotential.hasFDerivAt_comp` / `chartSmooth_comp` (`u ∘ Φ` is smooth with
  `d(u∘Φ) = u'(Φ)·β` for 1-periodic smooth `u`); `perPrim` (`x ↦ ∫₀ˣ (a−1)`, periodic when ∫₀¹ a = 1); `wedgeW` (weighted cup integral);
  **`wedgeW_eq_formWedge`**: `∫ a(Φ) b(Ψ) α∧β = ∫ α∧β` for 1-periodic smooth a, b of mass 1. Product bumps suffice, so no 2D torus
  primitive is needed: `ab − 1 = ∂₁(A·b) + ∂₂B`, with A and B the 1D periodic primitives; then `formWedge_dForm_eq_zero` twice.
- `Surface/CupPotential.lean` (144 lines, 7 s), **step 1**: `rePotential_eq_mod`, `rePotential_local_mod` (the `rePotential` lemmas
  mod ℤ); **`exists_modPotential`** (Hodge: `Φ = rePotential f p₀ + φ`); `dualForm_modPotential`.
- `Surface/CupDegree.lean` (710 lines, 14 s), **step 3**: `lin`/`lin_det` (Jacobian determinant = `cw`); `cdist t = 1 − cos 2πt`
  (with `le_cdist: 8t² ≤ cdist t` on |t| ≤ 1/2); `exists_bump` (periodic, mass 1, `smoothTransition ∘ cdist`); `integral_bump_prod`
  (Fubini on ℂ ≅ ℝ²); **`sheet_integral`** (`integral_image_eq_integral_abs_det_fderiv_smul`); `exists_lift`;
  **`exists_regular_value`** (Sard, chart by chart, on a finite cover by lift discs, with countably many ℤ²-translates);
  **`exists_sheet`** (IFT `HasStrictFDerivAt.toOpenPartialHomeomorph`; constant sign, image in ball(y,1/2) containing a ball, compact
  closure in the chart, fibre point unique); `integrableOn_loc_own`, **`sum_integral_loc`** (partition bookkeeping with
  `setIntegral_density_change`); **`formWedge_eq_int`**: `∫_M α∧β ∈ ℤ` for closed α, β with mod-ℤ potentials (fibre finite by
  compactness, sheets disjoint by `Set.Finite.t2_separation`, a positive lower bound for the distance to the fibre off the sheets,
  then `Q = Σ_p sign_p`).
- `Surface/CupUnimodular.lean` (150 lines, 6 s): **`cupMatrix_integral`**; **`loopIntersectionUnimodular_of_hodge`** (L3′:
  `Q Eᵀ = 1` with Q and E integral); `loopArea_of_hodge` (L2 ∧ L3); **`nonempty_nondegChainMarking_of_hodge`**;
  `exists_symplecticMarking_of_hodge` (needs L6); X_σ versions **`loopIntersectionUnimodular_xSigma`**, `loopArea_xSigma`,
  **`nonempty_nondegChainMarking_xSigma`** (T6a on X_σ; hypotheses: nonempty, preconnected, `card κ = genus`), and
  `exists_symplecticMarking_xSigma` (still takes `PrimitiveEmbeddable`, L6).
Remaining for T6 proper (a `SymplecticMarking` by embedded loops): only L6 `PrimitiveEmbeddable`. The NondegChainMarking route needs nothing more.

### Status (follow-up 22, theta lane): M8c start — Jacobian of X_σ, `‖θ‖` on Pic_{g−1}, D02 curvature

Built (no sorry, no axiom; `Theta/AuditTheta7.lean` 16 decls, 51 s, standard axioms only):
- `Surface/ChainJacobian.lean` (6 s): Riemann's bilinear relations for **chain** markings
  (`ChainMarking.IsNormalizedPeriodMatrix.isSymm/.im_posDef/.isSiegel`, `loopPeriodVec_mem_periodLattice`),
  `NondegChainMarking.normalizedBasisExists`, **`NondegChainMarking.isSiegel`**, `normalizedBasis`, the Abel–Jacobi map
  `NondegChainMarking.abelJacobi` (`abelJacobi_eq` along any chain, `abelJacobi_change_base`, `abelJacobi_self`).
- `Surface/FaltingsThetaPic.lean` (8 s): the classical interface **`NondegChainMarking.RiemannClassical m p₀`** (Prop fields only:
  `riemann_theorem` Θ = W_{g−1} + κ, `theta_stabilizer` (trivial stabiliser of Θ), `jacobi_inversion`); derived: `riemannConstant`,
  `riemannConstant_unique`, `RiemannClassical.change_base`, `riemannConstant_change_base` (κ_{p₁} = κ_{p₀} + (g−1)AJ_{p₀}(p₁)),
  `picToJac` (Pic_{g−1} → Jac, D ↦ AJ(D) + κ), **`picToJac_change_base`**, **`thetaNormPic`** (= ‖θ‖(P₁+…+P_g−Q), p.402),
  `thetaNormPic_change_base`, **`thetaNormPic_eq_zero_iff`** (‖θ‖(D) = 0 ⇔ D ∈ W_{g−1}), **`exists_thetaNormPic_pos`**;
  on X_σ: `xSigmaMarking` (chosen non-degenerate chain marking of rank g), **`xSigmaMarking_isSiegel`**.
- `Analytic/ThetaCurvature.lean` (6 s), **D02 curvature**: `laplacian_mul_affine`, `laplacian_thetaWeight_line`,
  **`laplacian_log_thetaNorm_line`**: off Θ, Δ_t log‖1‖(z + t u)|₀ = −2π(ᵗRe u Y⁻¹ Re u + ᵗIm u Y⁻¹ Im u), independent of z
  (translation-invariant curvature; log|θ| harmonic on lines via Mathlib `AnalyticAt.harmonicAt_log_norm`).
- `rr/FaltingsThetaPicDelta.lean` (8 s with tl.sh; **needs a roots entry in lakefile.toml** to be built by lake): d5 bridge,
  `xSigmaThetaNormPic` (d5's `thetaNorm` parameter, concrete), `faltingsDeltaXSigma` (d5's `faltingsDelta` at g = genus, `detNorm`
  still a parameter), `faltingsDeltaXSigma_change_base`, `xSigmaThetaNormPic_exists_pos`.
Remaining for M8c (Faltings' own claims; not hypothesised anywhere): T1-Θ (the λ-bundle 𝒩 on X^r with its insertion metric, its
curvature via [A2] — the algebra is `Faltings/Calculus/Theorem1ThetaCurvatureAlgebra.lean` — and descent: pluriharmonic ratio on
compact X^r is constant); T1-i/T1-U (isometry invariance); D03 (deg g−1 norm = X-invariant multiple of ‖θ‖⁻¹); D04 instance of
`FaltingsDeltaSpec` (needs D03 + T1-iii + `detNorm` from the Arakelov metric on Ω¹, G01/G05); D05. Also: independence of the marking
(Sp(2g,ℤ) change of Ω with the θ-characteristic) is not done. Prerequisite infrastructure missing: λ(RΓ(X_σ, O(D))) for divisors with
complex points (the d3 interface is arithmetic, place-wise, fixed-word), X^r as a complex manifold with line bundles.

### Status (follow-up 23, theta lane): T1-Θ curvature pullback built; M8c item (1) is large — proposed cut

Built (lb.sh OK, no sorry/axiom; AuditTheta7 now 21 decls, 66 s, standard axioms):
- `Analytic/ThetaCurvaturePullback.lean` (11 s): `laplacian_mul_at` (product rule for Δ), `laplacian_im_mul_im`,
  **`laplacian_log_thetaNorm_comp`**: for holomorphic `L` with θ(L 0) ≠ 0,
  Δ_t log‖1‖(L t)|₀ = −2π(ᵗRe L′ Y⁻¹ Re L′ + ᵗIm L′ Y⁻¹ Im L′).
- `Surface/AbelJacobiCurvature.lean` (5 s): `NondegChainMarking.abelJacobi_chart_lift` (AJ∘φᵢ⁻¹ = [F], F′ = (ω_j)),
  **`laplacian_log_thetaNormJac_abelJacobi`**: the curvature of φ*‖θ‖, φ(P) = AJ(P) + e, in a chart is the Y⁻¹-form on (ω_j(z))_j
  (p.397, one factor).
**Item (1) (λ(RΓ(X_σ,O(D))) for complex-point divisors with the insertion metric) is large: est. 6–15k lines.** Pieces:
λ(D) = det L(D) ⊗ det Ω(D) on the analytic objects (~0.5k); the insertion isos λ(D) ≅ λ(D−P) ⊗ O(D)[P] in the two jump cases
(leading coefficient `complexFibreRRLeading` exists; the Ω-side residue coefficient map and the determinant isos of the 5-term
sequence do not) (~1.5–3k); the fibre metric on O(D)[P] (Green function + Arakelov residue normalization) (~1–2k); word
independence of the metric (T1-W, Faltings' "consequence of G(P,Q) = G(Q,P)") (~3–8k).
**Proposed cut.** D03/D04 only use D = P₁+…+P_g − Q in general position; along O(−Q) ⊂ O(P₁−Q) ⊂ … every step is an Ω-jump and
L(·) = 0, so the Theorem-1 norm along this chain is exactly d5's ratio R(P,Q) = ‖det ω_j(P_k)‖·ΠG(P_j,Q)/Π_{j<k}G(P_j,P_k).
D03+D04 then reduce to: **‖θ‖(ΣP−Q)/R(P,Q) is constant** (= exp(−δ/8)), which can be proved directly, one variable at a time:
(a) log of the ratio is harmonic in P_k off a finite set — curvature cancellation: θ-pullback (built now) + det-norm (Arakelov metric
on Ω¹; needs G05 `detNorm`) + Green (∂∂̄ log G = μ − δ_P, [A2]/MBerg) + μ_Ar = Bergman density (Y⁻¹-form = Σ|ω_ON|², cheap from
`formInner`); (b) the singularities cancel — zero divisors in P_k match by **Riemann's vanishing theorem with multiplicities**
(classical; would be a new `RiemannClassical` field); (c) a bounded function harmonic off a finite set on compact connected X is
constant. Estimate 3–6k given MBerg; it yields a `FaltingsDeltaSpec` instance (D04) and the degree g−1 part of D03 without λ-lines.
The general λ-metric (T1-i, T1-U, all L) stays with item (1).

### Status (follow-up 24, theta lane): D04 cut, first steps

Built (lb.sh OK, no sorry/axiom; AuditTheta7 23 decls, 67 s, standard axioms):
- `Surface/HarmonicConstant.lean` (5 s): `ChartHarmonic`, `ChartHarmonic.continuous`, **`chartHarmonic_const`** (step (c): chart-harmonic
  ⇒ constant on compact connected M), **`NondegChainMarking.formInner_normalizedBasis`** (`⟨ω_j, ω_k⟩ = (Im Ω)_{jk}`: Gram = Y, so the
  Y⁻¹-form of the θ-pullback curvature is the Bergman density Σ|ω_ON|²).
- `Surface/FaltingsThetaVanishing.lean` (6 s): `IsAJLiftChain`, `thetaPullbackOrderChain`, and the classical Prop
  **`NondegChainMarking.RiemannVanishingMult h`** (separate from `RiemannClassical`, which is unchanged).
Remaining for the cut: (a) the det-norm and Green Laplacians on the partition atlas (bridge `holForms S` ↔ the frame-atlas forms of
M14/G05, `complexFibreSmoothScalarFaltingsLaplacian_in_chart`, `complexFibreNormalizedLogPotential_smooth_germ_laplacian`), the
Arakelov metric on Ω¹ from `arakelovGreenDiagonalRegularization_holds` and its curvature (G05, `ArakelovGreenBergmanIdentity`), and
the coefficient bookkeeping with `arakelovMuAr`; (b) order matching at the finitely many bad points (θ via `RiemannVanishingMult`,
det via its zeros at the P_l, Green via the diagonal regularization) ⇒ log F is C² and harmonic in each variable; (c) done;
then constancy in all variables ⇒ `FaltingsDeltaSpec` instance.

### Status (follow-up 25, theta lane): D04 cut — bridge and Green factor

- Bridge (step 1): no new code needed for charts. The partition-atlas charts are the frame charts (`S.chart k = φ k.val`, definitional),
  `complexFibreScalarInChart f k.center = f ∘ (φ k).symm` (rfl), and `z ∈ (φ k).target` gives the global-chart target by `.1`;
  forms: `complexFibreFormsEquivPartitionHolForms` (ComplexFibreArakelovGenusTheta).
- `Surface/FaltingsDeltaGreen.lean` (8 s): **`laplacian_log_multiplicativeGreen_partition`**: off the pole,
  Δ_w log G_q(φ_k⁻¹ w) = −2π A_k(w)/V (Mathlib Δ), from `faltingsElliptic_fibrePotential_chart_laplacian`.
  AuditTheta7: 25 decls, 78 s, standard axioms.
Remaining for the constancy theorem, in order:
(2b) Laplacian in the pole variable: G_{P_k}(Q) as a function of P_k (`complexFibreMultiplicativeGreen_reciprocity` gives symmetry, then
     reuse the lemma above).
(2c) det-norm: define `detNorm` concretely as |det(ω_j(P_l))|·Π_l ‖dz‖_Ar(P_l) with ω an L²-ON basis and log‖dz‖_Ar = −H(z,z) for the
     diagonal regularization H (`arakelovGreenDiagonalRegularization_holds`); its Laplacian in P_k is
     4(H_{zz̄}+H_{zw̄}+H_{wz̄}+H_{ww̄}) on the diagonal: H_{zz̄}, H_{ww̄} from the Green Laplacian, the mixed terms from
     `arakelovGreenBergmanIdentity_holds`; note these live in `arakelovOmegaChart`, a third chart family, so a chart-change step for
     log‖dz‖ (|τ′| factor, harmonic) is needed.
(2d) Coefficient check at A = arakelovMuAr: θ: −2π·Bergman (built: `laplacian_log_thetaNormJac_abelJacobi` + `formInner_normalizedBasis`),
     Green and det terms must cancel it.
(3) order matching at the finitely many bad points (`RiemannVanishingMult`, zeros of det at the P_l, log|z−w| singularities).
(4) constancy (`chartHarmonic_const`, built) in each variable ⇒ `FaltingsDeltaSpec` instance.

### Status (follow-up 26, theta lane) and CONTINUATION NOTE for the next worker (D04 constancy)

Built this round (lb.sh OK, no sorry/axiom; AuditTheta7 27 decls, 89 s, standard axioms):
- (2b) `Surface/FaltingsDeltaGreen.lean`: **`laplacian_log_multiplicativeGreen_partition_pole`** (pole variable, via
  `complexFibreMultiplicativeGreen_reciprocity`), next to `laplacian_log_multiplicativeGreen_partition` (free variable):
  both give Δ log G = −2π A_k/V in a partition chart, off the other point.
- (2c, calculus) `Analytic/DiagonalLaplacian.lean`: **`diagLaplacian_eq`**: Δ(z ↦ H(z,z)) = Δ₁H + Δ₂H + 2(H_{xu} + H_{yv}) for C² H;
  `H_{xu} + H_{yv}` = Re(4·`arakelovMixedWirtinger` H).

Built inputs to use (all on X_σ):
- θ: `NondegChainMarking.laplacian_log_thetaNormJac_abelJacobi` (curvature of φ*‖θ‖ = −2π·(Y⁻¹-form on (ω_j(z)))),
  `formInner_normalizedBasis` (Gram of the A-normalised basis = Im Ω, so Y⁻¹-form = Σ|ω_ON|² for formInner-ON bases).
- Green: the two partition-chart Laplacians above; `faltingsElliptic_fibrePotential_chart_laplacian` for any frame chart.
- Arakelov metric on Ω¹: `arakelovGreenDiagonalRegularization_holds` (in the chart `arakelovOmegaChart x`:
  log G(z,w) = log|w−z| + H(z,w), H jointly C^∞ near the diagonal), `arakelovGreenBergmanIdentity_holds`
  (`arakelovMixedWirtinger H (z,w) = (π/2) Σ_a b_a(z) conj b_a(w)` for an ON basis b of
  `ComplexFibreHolomorphicOneFormEnergySection`), `arakelovMuAr` (rr/FaltingsArakelovAdmissibleOmegaFinal.lean,
  for LCI curves `C.toProjectiveFlatRelativeCurve`, needs `hGI`, `0 < genus`).
- Constancy: `chartHarmonic_const` (Surface/HarmonicConstant.lean). Classical inputs: `RiemannClassical` (unchanged),
  `RiemannVanishingMult` (Surface/FaltingsThetaVanishing.lean).
Next steps (in this order):
1. Define on X_σ (rr/ file, since arakelovMuAr lives in rr/): `‖dz_x‖_Ar(z) := exp(−H(z,z))` in `arakelovOmegaChart x`, and the
   concrete `detNorm Pt := |det(ω_j(P_l))| · Π_l ‖dz‖_Ar(P_l)` for a formInner-ON basis ω, with the chart change between
   `arakelovOmegaChart x` and the partition chart k (factor |τ′|: harmonic, cancels with the chart change of det).
   Check chart independence of the definition (Jacobian factors cancel).
2. Laplacian of −log‖dz‖_Ar: by `diagLaplacian_eq`, Δ₁H = Δ₂H = −2πA/V (Green Laplacian minus the harmonic log|w−z|, extended to
   the diagonal by continuity of D²H) and the mixed term = (π/2)·4·Σ|b_a|² ⇒ Δ(−H(z,z)) = 4πA/V − 4π Σ|b_a(z)|².
3. Coefficient check at A = arakelovMuAr (expected A/V = Σ|b_a|²/g; relate energy-section ON basis to formInner ON basis, factor
   conventions!): Δ_{P_k} log F = −2πB + (−4πA/V + 4πB) + 2πA/V − 2π(g−1)A/V ... must vanish; get the exact constants first.
4. Order matching at bad points: θ (RiemannVanishingMult), det zeros at P_l (antisymmetry), Green log|z−w|; show log F is locally
   C² and harmonic in each P_k on all of X; then `chartHarmonic_const` per variable ⇒ F constant on the general set ⇒ instance of
   d5 `FaltingsDeltaSpec` (`exists_general` from `xSigmaThetaNormPic_exists_pos` + open dense general-position set).

### Status (follow-up 27, theta lane): **D04 DONE** — `FaltingsDeltaSpec` instance on `X_σ` at `A = μ_Ar`

Built (tl.sh clean, no sorry/axiom; `lb.sh FaltingsDeltaXSigmaSpecAudit` OK, 102 s incl. deps; audit
`rr/FaltingsDeltaXSigmaSpecAudit.lean` 11 decls, 69 s, axioms `[propext, Classical.choice, Quot.sound]` only):
- `Surface/FaltingsDeltaQStep.lean` (10 s): abstract interface **`NondegChainMarking.ThetaGreenKernel m G`** (pos, symm,
  smooth off pole, `Δ log G(p,·) = −(2π/g)·bergmanForm` in every chart, pole expansion `log|w−w(p)| + smooth`);
  `bergmanForm` (= `ᵗReω Y⁻¹ Reω + ᵗImω Y⁻¹ Imω`, the θ curvature); `thetaPic_zeros` (by `RiemannVanishingMult` +
  Riemann's theorem: zeros of `Q ↦ θ(ΣP − Q)` are exactly the `P_j`, each simple); `qStep_good`, `qStep_bad`;
  `const_of_locallyHarmonic`, `const_of_harmonic_off_finite`; **`thetaGreen_Q_const`**: `‖θ‖(ΣP−Q) = c(P)·Π_j G(P_j,Q)`.
- `Surface/FaltingsDeltaPStep.lean` (10 s): `evalForm`, **`resNorm`** (`‖dz‖_G(p) = lim |w−z(p)|/G(p,z⁻¹w)` in the chosen
  chart), **`detNormG ω' G P = |det ω'_a(P_l)| Π_l ‖dz‖_G(P_l)`**, `pairProd`, `faltingsRatio`, `GoodConfig`;
  `limit_at_point` (Q → P_k: `t Π_{j≠k}G(P_j,P_k) = det Y^{1/4} e^{−πW(e′)} |ζ(P_k)| ‖dz‖(P_k)`, `ζ = Σ ∂_jθ(e′) ω_j`),
  `zetaForm_vanish` (Riemann's theorem), `zeta_eq_smul_det` (Cramer), `pairProd_split`;
  **`faltingsRatio_update`**: moving one `P_k` between good configurations keeps the ratio.
  **No Laplacian in the `P_k` and no order matching in the `P_k` is needed** (this replaces steps 1–4 of follow-up 26;
  `diagLaplacian_eq`, the diagonal regularization `H` and `arakelovGreenBergmanIdentity_holds` are not used).
- `Surface/FaltingsDeltaGeneric.lean` (9 s): identity theorem for `holForms` (`holForm_eq_zero_of_eventually`,
  `holForm_exists_ne_zero`), `continuous_abelJacobi`, `goodConfig_nhds` (open), `goodConfig_update` (slice), `detForm`,
  `faltingsRatio_box`, `faltingsRatio_eq_of_good`, `exists_goodConfig`; **`faltingsRatio_constant`**.
- `Surface/FaltingsDeltaBergman.lean` (7 s): **`thetaBil_eq_sum_normSq`** (Y⁻¹-form on a Gram-`Y` basis = Σ|ON basis|²).
- `rr/FaltingsDeltaXSigmaSpec.lean` (17 s, **roots entry added**): `xSigmaGreen_smooth`, `xSigmaGreen_pole` (partition
  chart, from the canonical-chart factorisation `complexFibreMultiplicativeGreen_chart_eventuallyEq` + `dslope`),
  `xSigmaChartPartition`, `xSigmaPairing_eq_formInner` (energy inner product = `formInner`), `xSigma_bergmanForm_eq`,
  `xSigmaGreenKernel`, `xSigmaONBasis`, `xSigmaFormBasis`, **`detNormXSigma`** (ON basis of the energy section, Arakelov
  residue metric of `G_{μ_Ar}`), `arakelovMuAr_bergman` (`μ_Ar = bergmanForm/g`, `V = 1`), and
  **`faltingsDeltaSpecXSigma`** : `FaltingsDeltaSpec C₀ σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg) hConnected (genus S)
  (xSigmaThetaNormPic … h) (detNormXSigma …)`, hypotheses: `[Nonempty X_σ]`, `hGI`, `hg : 0 < g`, `h : RiemannClassical`,
  `hV : RiemannVanishingMult h` (no GAGA, no claim of Faltings).
Remaining / optional: (i) identify `resNorm` (chosen partition chart) with d2's `ArakelovOmegaMetric.residueMetric`
(canonical chart; chart change factor `|τ′|`, cf. `arakelovOmegaRegularPart_exp_eq`) — not needed for the instance;
(ii) `|det|` independence of the ON basis (unitary change) and of the marking — not needed (the spec only fixes δ via
`FaltingsDeltaSpec.unique`); (iii) D03 (general `L`, Theorem-1 metric), D05.

### Status (follow-up 28, theta lane): Theorem 6 with the concrete δ; basis independence; d2 metric

Built (tl.sh clean, lb.sh OK, standard axioms only):
- `rr/FaltingsNoetherTheorem6Delta.lean` (9 s; audit `…DeltaAudit`, 34 s): `FaltingsDeltaSpec.castGenus`,
  `faltingsCanonicalDetNorm` (D04 `detNormXSigma` at every place, read at genus `g`),
  `FaltingsCanonicalThetaVanishing` (`RiemannVanishingMult` at the base point chosen by
  `FaltingsCanonicalThetaClassical`), `faltingsCanonicalDeltaSpec`, **`faltingsNoether_theorem6_delta`**: Theorem 6 as
  printed at `faltingsCanonicalNormalization g faltingsCanonicalDetNorm`; δ(X_w) = d5's `faltingsDelta` and it satisfies
  p.402 at every general configuration. No δ / detNorm hypothesis; new hypotheses `hRC` (RiemannClassical) and `hRV`
  (RiemannVanishingMult) at every place.
- `rr/FaltingsDeltaXSigmaBasis.lean` (13 s; audit 26 s): `evalMatrix_basis_change`, `detNormG_basis_change`,
  **`detNormXSigma_indep`** (any orthonormal basis gives the same `detNorm`; unitary change, `|det| = 1`),
  **`resNorm_mul_deriv_eq_residue`** (`‖dφ‖_G(p)·|(z_p∘φ⁻¹)′| = ‖dz_p‖_M(p)` for every d2 `ArakelovOmegaMetric M`, e.g.
  `residueMetric`; proved directly from the residue field, `arakelovOmegaRegularPart_exp_eq` not needed).
- D03 (degree g−1 part of Theorem 1) is NOT cheap: it needs λ(RΓ(O(D))) with the Theorem-1 insertion metric for
  complex-point divisors (item (1) of follow-up 23, est. 6–15k lines); the D04 cut does not provide it.

### Status (follow-up 29, theta lane): Theorem 1 metric systems; insertion data of λ(RΓ(X_σ, O(D)))

Built (tl.sh clean, lb.sh OK, no sorry/axiom; `Theta/AuditTheta8.lean` 17 decls, 45 s, axioms
`[propext, Classical.choice, Quot.sound]` only):
- `Surface/FaltingsLambdaLine.lean` (7 s): a metric on `Λ^{top}V ⊗ Λ^{top}W` is `a·|det v|·|det w|`
  (`volAbs`, fixed `finBasis`; no exterior powers). `volAbs_eq_basis`, `volAbs_map`, **`volAbs_cons`**
  (`|det(f, v')| = K|det v'||ℓ f|` for `V' = ker ℓ`), **`lJump_iff`**, **`omegaJump_iff`**: in both jump
  cases the insertion isomorphism `λ(D) ≅ λ(D−P) ⊗ O(D)[P]` is an isometry for `a`, `b` iff `a = c·b`.
- `Surface/FaltingsTheorem1System.lean` (7 s): `InsertionData` (spaces `L D`, `Ω D`, `incL`, `incΩ`,
  `lead`, `res`, kernels, exactly-one-jump, fibre weight `κ`), `IsoAt` (Theorem 1 (iii) at `(D,P)`),
  **`isoAt_iff`** / `insFactor`, `IsSystem`; **`IsSystem.unique`** (T1-U: two systems differ by one
  common scalar), `eq_of_base`, `smul`, **`isSystem_square`** (the square identity every system
  satisfies: the content of T1-W), **`IsSystem.chain`** (metric along a chain of Ω-jumps with
  `L = 0`: `ν(E_k)|det F_k| Π κ = ν(D) Π |res_m ω_m|`, the p.402 computation), `lJump_one`,
  **`IsSystem.swap`** (one-point move `D ↦ D − P + P'` in degree g−1: the λ-metric changes by the
  ratio of `‖s‖_{O(E)}` at `P`, `P'`, `s` the section of `L(D+P')`).
- `Surface/FaltingsLambdaXSigma.lean` (14 s): the concrete data on `X_σ` with MDol's `L(D)`, `Ω(D)`:
  `germCoeff` (+ lemmas), `xSigmaOmega_order_chart`, `xSigmaOmegaRestrict`, `xSigmaOmegaMono`,
  `xSigmaIncL`, `xSigmaIncΩ`, `xSigmaLead` (coeff. of `z^{−D(P)}`), `xSigmaRes` (coeff. of
  `z^{D(P)−1}`, residue pairing with the fibre), **`xSigmaLead_ker`**, **`xSigmaRes_ker`**,
  **`xSigma_jump`** (exactly one jump, from `complexFibreAnalyticRiemannRoch_all`; no residue theorem
  needed), `xSigmaResNorm`, `xSigmaFibreWeight` (`‖dz‖_G(P)^{−D(P)} Π_{y≠P} G(y,P)^{D(y)}`, all in
  `complexFibreRRChartAt P`), **`xSigmaInsertionData`** (G a parameter, positive off the diagonal,
  positive residue metric), **`xSigma_system_unique`** (Theorem 1 uniqueness on `X_σ`).
Not done (in order of use):
1. **Existence (T1-W)**: a system exists iff the square identity holds for `insFactor` (discrete
   Poincaré lemma on `ℤ^{(X)}`, combinatorial, ~0.3k) **and** the analytic square identity on `X_σ`
   (the four jump-type combinations; mixed cases use the residue theorem; Faltings' "G(P,Q)=G(Q,P)").
   Without it, statements "for every system ν" are conditional on T1-W.
2. **D03 on the chain** (bridge only, ~0.6–1k): on `X_σ`, for a good configuration identify
   `Ω(Σ_{j≥m}P_j − Q)` with forms vanishing at the remaining `P_j` (via `xSigmaIncΩ` into
   `Ω(−Q) ≅ Ω(0)`: `L(−Q) = 0` and RR give the iso, no residue theorem), `xSigmaRes` with the value in
   `complexFibreRRChartAt`, the chart change to the partition chart (`τ'` for forms, `|τ'|⁻¹` for
   `‖dz‖`, cf. `resNorm_mul_deriv_eq_residue`), then `IsSystem.chain` + the L-jump at `(0,Q)` (κ = 1)
   + `faltingsRatio_constant` give `ν(ΣP−Q) = ν(0)·c_δ/‖θ‖(ΣP−Q)` (normalisation `ν(0)` from
   `‖1 ⊗ ω_ON∧‖ = 1`).
3. **T1-i in degree g−1** via `IsSystem.swap` + the θ/section identity `‖θ‖(E − x) = c(E)·‖s‖_{O(E)}(x)`
   (as `thetaGreen_Q_const`, generalised from `E = ΣP_j` to `E` with `h⁰(E) = 1`); this replaces the
   X^r curvature argument of p.396–397 by one-point moves. Then (iii) reduces T1-i to degree g−1.
4. T1-ii for general admissible `L` (needs T1-i to identify `L ≅ O(D)`).

### Status (follow-up 30, theta lane): **Theorem 1 existence on X_σ at G = G_{μ_Ar}** (item (1) of follow-up 29)

Built (tl.sh clean, lb.sh OK, no sorry/axiom):
- `Surface/FaltingsTheorem1Existence.lean` (5 s): `IsClosedCochain`, `lineSum`, `extendPot`,
  `exists_potentialOn`, `potentialOn_unique`, **`exists_potential`** (discrete Poincaré lemma on `ℤ^{(X)}`),
  `SquareIdentity`, **`InsertionData.exists_system`** (square identity ⇒ a system with any `ν 0 = c > 0`),
  **`exists_system_iff`** (systems exist iff the square identity holds).
- `Surface/FaltingsLambdaLine.lean` (+): `volAbs_shear`, `volAbs_swap`, `volAbs_of_not_linearIndependent`,
  **`volAbs_cons₂`** (codimension-two determinant isomorphism, `|det(x,y,v)| = K|det v||ℓ₁x ℓ₂y − ℓ₁y ℓ₂x|`).
- `Surface/FaltingsTheorem1Square.lean` (14 s): `SquareCompat` (inclusions commute, coefficients at `P'` see
  no removal of `P ≠ P'`, **residue relation** `lead_P f·res_P ω + lead_{P'} f·res_{P'} ω = 0`, κ-symmetry);
  `square_LL`, `square_ΩΩ`, `square_LΩ_ΩL`, `square_LΩ_LΩ` (the residue case), `(Ω,L|Ω,L)` impossible,
  **`square_of_compat`**, `squareIdentity_of_compat`, **`exists_system_of_compat`**.
- `Surface/FaltingsLambdaXSigmaSquare.lean` (18 s): `xSigma_cL`, `xSigma_cΩ`, `xSigma_lL1/2`, `xSigma_rΩ1/2`,
  **`xSigmaFibreWeight_square`** (from `G(P,P') = G(P',P)`), `germCoeff_mul`,
  **`integral_localDbar_eq_germCoeff`** (`∫ ∂̄ψ·G = −π·Res`), `xSigmaPointCharts_exists`,
  **`xSigma_resid`** (residue relation from MDol's `complexFibreRR_residue_theorem`, via `f·(ω/ω₀)·ω₀`, `ω₀ ≠ 0`),
  **`xSigma_squareCompat`**, **`xSigma_exists_system`** (any symmetric positive `G` with positive residue metric, `g ≥ 1`).
- `rr/FaltingsLambdaXSigmaGreen.lean` (14 s, **roots entry added**): `xSigmaGreen_pole_frame` (pole expansion of
  `G_A` in every frame chart), `xSigmaGreen_resNorm_pos`, `xSigmaGreenInsertionData`,
  **`xSigmaGreen_exists_system`**, `xSigmaGreen_system_unique`, and at `A = μ_Ar`:
  **`xSigmaArakelov_exists_system`**, **`xSigmaArakelov_system_unique`**.
So on X_σ (g ≥ 1, connected) the Theorem-1 metric on `λ(RΓ(X_σ, O(D)))` for complex-point divisors exists
(every insertion isomorphism an isometry, both jump types, canonical admissible metrics of `G_{μ_Ar}`) and is unique
up to the value on `λ(O)`. Hypotheses: `hGI`, `0 < g`, connectedness; nothing of Faltings assumed.
Not done: (2) D03 on the chain — plan unchanged from follow-up 29 item 2 (chain spaces via `xSigmaOmegaRestrict`
of the dual basis `η_m` with `η_m(P_l) = δ_{ml}`, chain image = `incΩ_{0,Q} η_m` by ext, the chart change between
`complexFibreRRChartAt` and the partition chart for form values (`τ'`) and residue metric (`|τ'|⁻¹`), then
`IsSystem.chain` + IsoAt at `(0,Q)` give `ν(ΣP−Q) = 1/R(P,Q) = exp(−δ/8)/‖θ‖(ΣP−Q)` under
`ν(0)·|det 1|·|det ω_ON| = 1`; est. 0.6–0.9k); (3) T1-i in degree g−1 via `IsSystem.swap`.

### CONTINUATION NOTE (follow-up 31, D03 in progress): `rr/FaltingsLambdaD03.lean` (no roots entry yet)
Convention (docstring of the file): our λ(D) = ΛL(D) ⊗ ΛΩ(D) = Faltings' λ(H⁰)⊗λ(H¹)^{-1} via Serre duality; ν(D) = ‖1‖ when
L = Ω = 0; normalization ν(0)·volAbs(![1])·volAbs(ω_ON in Ω(0)) = 1. Target: `xSigma_chain_norm`: ν(ΣP−Q)·R(P,Q) = 1, then with
D04's spec: ν(ΣP−Q) = exp(−δ/8)/‖θ‖(ΣP−Q) (Faltings' printed form) and ν⁻¹ = exp(δ/8)‖θ‖.
Done in the file: chainDiv_eq_Ico/chainDiv_apply_cases (E_k = Σ_{m∈Ico k g} P_m − Q), wProd (multiplicative fibre products).
Steps left (all designed): (1) ratio tendsto in any frame chart (copy `hlim` of `xSigmaGreen_resNorm_pos`) and chart change
r_j = |τ'| r_i (compose with T = φ_i⁻¹ ≫ φ_j, slope → τ'); (2) dual basis η_m = Σ_a (M⁻¹)_{m a} b_a in holForms S
(η_m(P_l) = δ), moved to Ω(0) by `complexFibreFormsEquivPartitionHolForms.symm` + ofEq `complexFibreAnalyticOmegaSubmodule_zero`;
ω_m := xSigmaOmegaRestrict E_{m+1} 0 η_m (order condition from η_m(P_l) = 0); res_m ω_m = η_m in MDol chart = τ'_m;
(3) IsSystem.chain with Qs m = P_m, F_g = eqΩ ∘ incΩ_{0,Q} ∘ η ∘ rev (ext off T = image ∪ {Q}), volAbs perm-invariant;
(4) IsoAt at (0,Q) (L-jump, lead(const 1) = 1, κ(0,Q) = 1, L(−Q) = 0 from finrank L(0) = 1); finrank Ω(D) = 0 by the
Ω-step count; (5) algebra: Πκ_k/Π|res_k| = pairProd/(Π r_part(P_k) Π G(Q,P_k)), Ioi↔Ico via Fin.map_valEmbedding_Ioi.

### Status (follow-up 31, theta lane): **D03 DONE** on X_σ at μ_Ar; T1-i in degree g−1 for general divisors ΣP − Q
`rr/FaltingsLambdaD03.lean` (51 s, roots entry added, lb.sh OK, standard axioms only). Supersedes the continuation note above.
- **Convention**: λ(D) = ΛL(D) ⊗ ΛΩ(D) = Faltings' λ(H⁰) ⊗ λ(H¹)^{−1} via Serre duality; ν(D) = ‖1‖ when L(D) = Ω(D) = 0;
  normalization `FaltingsNormalized`: ‖1 ⊗ ω₁∧…∧ω_g‖ = 1 on λ(O), ω = `xSigmaFormBasis` (ON).
- Pieces: `chainDiv_eq_Ico`, `chainDiv_apply_cases`, `wProd` (+ add/sub/sum/single), `green_ratio_tendsto`,
  **`green_ratio_chart_change`** (r_j = |τ'| r_i), `holToΩ0`, `omega0_value_chart`, `xSigmaRes_eq_value`, `volAbs_comp_perm`,
  `resNorm_eq_deriv_mul`, `finrank_Ω_step`.
- **`xSigma_chain_norm`** (any A, any basis b): ν(ΣP − Q) · ‖det b(P)‖ΠG(P_j,Q)/Π_{j<k}G(P_j,P_k) = 1 for every system
  normalized by b, if det ≠ 0, P_j distinct, Q ∉ {P_j}. (Proof: dual basis η_m, chain of Ω-jumps via `IsSystem.chain`,
  insertion at (0,Q), chart change τ' of form values and residue metric.)
- `xSigma_exists_normalized_system`; **`xSigma_D03`**: ν(ΣP − Q) = exp(−δ/8)·‖θ‖(ΣP − Q)⁻¹ (Faltings' printed form,
  δ = D04's `faltingsDeltaSpecXSigma … .delta`, at every `FaltingsDeltaGeneral` configuration); **`xSigma_D03_inv`**
  (ν⁻¹ = exp(δ/8)‖θ‖); `xSigma_D03_invariant` (ν·‖θ‖ = exp(−δ/8)).
- **`xSigma_T1i_degree`**: two general divisors of degree g−1 with the same `picToJac` class have equal λ-norms (T1-i at χ = 0).
Not done: T1-i for divisors not of the form ΣP − Q in general position, and for χ ≠ 0 (reduction via (iii) and `IsSystem.swap`);
the bridge `div f` ⇒ equal `picToJac` (Abel's theorem, classical, not available as a Prop field).

### Status (follow-up 32, theta lane): D03 / T1-i unconditional; **T1-i for all divisors** (reduction via (iii))
`rr/FaltingsLambdaTheorem1.lean` (tl.sh 39 s, roots entry added, lb.sh OK, axioms `[propext, Classical.choice, Quot.sound]`).
- **Riemann inputs discharged** (via `xSigmaMarkingD_riemannClassical`, `NondegChainMarking.riemannVanishingMult`,
  `faltingsDeltaSpecXSigma_riemann`): **`xSigma_D03_riemann`**, `xSigma_D03_inv_riemann`, `xSigma_D03_invariant_riemann`,
  **`xSigma_T1i_degree_riemann`**, `xSigma_T1i_degree_system` (any system, not only the normalized one). Hypotheses: `hGI`,
  `0 < g`, connectedness, a base point `p₀` (δ is `(faltingsDeltaSpecXSigma_riemann … p₀).delta`).
- Abstract (any `InsertionData`): `volFactor`, `volAbs_equiv_comp`, `ShiftIso d N` (isometry `O(D) ≅ O(D − N)` for all `D`:
  `mL`, `mΩ` commuting with `incL`/`incΩ`, `lead ↦ a P · lead`, `a P · res(mΩ ·) = res`, `|a P| κ(D−N,P) = κ(D,P)`),
  `IsIsometryAt`, `ratio`, **`ShiftIso.ratio_step`** (both jump types), **`ShiftIso.ratio_eq`**, **`ShiftIso.isIsometryAt_of`**
  (isometry at one divisor ⇒ at all), `isIsometryAt_of_finrank_zero`.
- `xSigma_general_finrank`: `L(ΣP − Q) = Ω(ΣP − Q) = 0` in general position (prefix of the `xSigma_chain_norm` chain).
- **`xSigma_T1i`**: for every system at `G_{μ_Ar}` and every `e : ShiftIso dAr N` with `N = (ΣP − Q) − (ΣP' − Q')`, both
  general, equal `picToJac`: `e` induces isometries `λ(D) ≅ λ(D − N)` for **every** `D`. (`IsSystem.swap` not needed:
  the degree-g−1 terminal step is D03 + `‖θ‖` depending only on the class.)
Not done: (a) constructing `ShiftIso` from a meromorphic `f` on `X_σ` (multiplication maps on MDol's normalized `L(D)`, `Ω(D)` —
values at `supp D` are normalized to 0, so products need re-normalization at finitely many points; `germCoeff_mul` for
`lead`/`res`; `log|f| = Σ ord_y f log G(y,·) + c` on `X_σ` for `κ_comm`, cf. `arakelovLogExpansion_of_local`, whose local
Prop is still open); (b) Abel's theorem (`div f = N` ⇒ equal `picToJac`; then the class hypothesis of `xSigma_T1i` is automatic);
(c) existence of a general reference pair `(ΣP − Q, ΣP' − Q')` for a given `N` (genericity); (d) T1-ii (needs a model of
admissible `L` and `L ≅ O(D)`; with (a) it is the statement that the transported metric is independent of the presentation,
which is `xSigma_T1i`).

### Status (follow-up 33, theta lane): **Theorem 2 connected to Theorem 1** — (★) derived; T1-ii (a) not started
`rr/FaltingsTheorem2Closed.lean` (tl.sh 24 s, roots entry added, lb.sh OK, axioms `[propext, Classical.choice, Quot.sound]`).
- Abstract (any `InsertionData`): `lChainEnd`, `lChainWeight`, `evalMap`, `evalMat`, `evalAlt`, `LeadCompat`, `lChain_step`,
  **`IsSystem.lChain`** (metric along a chain of L-jumps: `ν(E)|det u| = ν(E − ΣP)·|det lead_{P_k} u_j|·Π_k κ(E − Σ_{l<k}P_l, P_k)`
  when `dim L(E) = n`, `Ω(E) = 0`, evaluation injective), `lChainEnd_finrank` (`L = Ω = 0` at the end), `lChainEnd_eq`.
- X_σ: `xSigmaEval`, `xSigmaLead_eq_eval` (lead = value off supp D), `xSigmaEval_eq_zero`, `xSigmaAdmWeight` (`‖1‖_{O(D)}(x) =
  Π G(y,x)^{D y}`), `xSigma_leadCompat`, **`xSigma_lChainWeight_eq`** (`Π κ = Π‖1‖(P_k)/Π_{l<k}G`), `triGreen`,
  `greenProduct_eq_triGreen_sq`.
- **`xSigmaT2Data`** (`FaltingsT2VolumeData` of O(D) from a system `ν` at `G_A`: φ_j = ‖1‖_{O(D)}·b_j, vol = (ν(D)|det b|)²·Leb,
  v(Q) = ν(D − ΣQ)²), field (★) **proved** (`xSigma_star_real`); `xSigma_star_v_lower`; **`faltingsTheorem2_closed`**,
  `faltingsTheorem2_closed_deg` (d = deg D, `r ≤ d` from RR, g ≥ 1).
- **`xSigma_nu_lower_general`** (μ_Ar): `ν(ΣP − Q) ≥ c > 0` at every general ΣP − Q (D03 + `xSigma_thetaNormPic_bdd`).
Remaining hypothesis of Theorem 2: `hlow : ∀ E, L(E) = 0 → Ω(E) = 0 → c ≤ ν E` (all E = D − ΣQ, Q general for O(D)). D03 gives it
only for general ΣP' − Q; the extension needs T1-i for arbitrary E of degree g−1 (class invariance via a ShiftIso from f, item (a)
below) + Abel/Jacobi inversion (every E with h⁰ = 0 is ~ a general ΣP' − Q). `MemLp`/orthonormality of b are hypotheses (the
definition of an ON basis; existence of an ON basis needs boundedness of ‖1‖_{O(D)}·b_j near supp D, not built).
CONTINUATION (T1-ii (a), ShiftIso from a meromorphic f, NOT started; design): input `f : I → ℂ → ℂ` chart-compatible, meromorphic,
`meromorphicOrderAt (f i) z = N(y)` at every z in target (y = (φ i).symm z). `mL D D' h g i z := if z ∈ target ∧ D'(y) = 0 then
germCoeff 0 z (f i * g i) else 0` (renormalization at supp D ∪ supp D' ∪ supp N; off that set it is `f i z * g i z` by
`germCoeff_zero_of_continuousAt`; ext via `complexFibreRRL_ext`); key analytic lemma: a function equal on a punctured nbhd to a
meromorphic F with order ≥ 0 and equal to `germCoeff 0 z F` at z is analytic at z (Mathlib `MeromorphicNFAt`/`toMeromorphicNFAt`);
order bound at supp D' from the punctured germ; chart compatibility of `germCoeff 0` under a holomorphic chart change; `mΩ` the
same with f⁻¹ (forms: the chart rule carries `deriv T`); inverses by ext. `a P := germCoeff (N P) (centre P) (f (chartAt P))`;
`lead_comm`/`res_comm` from `germCoeff_mul`; `incL_comm`/`incΩ_comm` by ext off a finite set. `κ_comm` is the isometry condition
`‖a P‖ = ResNorm(P)^{N P}·Π_{y≠P} G(y,P)^{N y}` (|f| = Π G(y,·)^{N y}); take it as a hypothesis ("f an isometry"), its discharge
needs `log|f| = Σ N_y log G(y,·) + c` (`arakelovLogExpansion_of_local`, local Prop open). Estimated 0.8–1.2k lines.

### Status (follow-up 34, theta lane): **T1-ii (a) done** — `ShiftIso` from an actual meromorphic `f`; Theorem 2 with `hlow` replaced by two named Props
`rr/FaltingsLambdaT1ii.lean` (tl.sh 73 s, roots entry added, lb.sh OK, axioms `[propext, Classical.choice, Quot.sound]`).
- Multiplication maps (renormalized by MDol's `complexFibreRRNormalize`, no new removable-singularity lemma needed):
  `mulSupp`, `xSigmaMulL E D D' hle f : L(D) →ₗ L(D')` (`f ∈ L(E)`, `D + E ≤ D'`), `xSigmaMulΩ` (`D' ≤ D − E`), `_val`, `_eventually`,
  `xSigmaMulL_comp`/`xSigmaMulΩ_comp` (`f'·f = 1` off `supp E` ⇒ identity).
- `xSigmaFibreWeight_add` (`κ(A+B,P) = κ(A,P)κ(B,P)`).
- **`XSigmaUnit N`** (`f ∈ L(−N)`, `finv ∈ L(N)`, `f·finv = 1` off `supp N`, i.e. `div f = N`); `mL`/`mΩ` (equivs by `f`, `f⁻¹`),
  `a P = germCoeff (N P)` of `f` at P, `a_mul_b`, `incL_comm'`, `incΩ_comm'`, `lead_comm'`, `res_comm'`, `κ_comm'`;
  `IsGreenIsometry G` (`‖a P‖ = κ_G(N,P)`), `IsGreenNorm G` (`‖f‖ = Π_{y∈supp N} G(y,·)^{N y}` off `supp N`);
  **`XSigmaUnit.shiftIso`** : `ShiftIso (xSigmaInsertionData G) N`.
- **`xSigmaUnit_isGreenIsometry_of_greenNorm`** (any `A`, `G = G_A`): global Green norm ⇒ fibre isometry (limits, `green_ratio_tendsto`,
  `complexFibreMultiplicativeGreen_continuous`). The Green norm itself (Green's expansion of `log|f|` for MDol's chart functions) is NOT
  proved; rr/FaltingsArakelovPrincipal* concern algebraic `f` on X_K and still rest on open local Props, so they do not provide it.
- Abstract: `volFactor_of_finrank_zero`, `ShiftIso.ratio_of_finrank_zero`, `ShiftIso.nu_ratio_const`, `ShiftIso.nu_eq_of_isIsometryAt`.
- μ_Ar: **`xSigma_T1ii_ratio_const`** (unconditional: `ν(E − div f)/ν(E)` is one constant `c_f` over all E with L = Ω = 0);
  `XSigmaAbelPrincipal p₀` (named Prop: Abel's theorem for `div f = (ΣP−Q) − (ΣP'−Q')` ⇒ equal `picToJac`);
  **`xSigma_T1ii`** (isometry `λ(D) ≅ λ(D − div f)` for every D, when div f is a difference of two general ΣP − Q, under Abel),
  **`xSigma_T1ii_nu`** (`ν(E − div f) = ν(E)` when L(E) = Ω(E) = 0, same hypotheses).
`rr/FaltingsTheorem2Final.lean` (tl.sh 38 s, roots entry added, lb.sh OK, standard axioms):
- `XSigmaJacobiRepresentation p₀` (named Prop: every E with L = Ω = 0 is `E − div f = ΣP' − Q` general, f with Green norm),
  `XSigmaT1iiGeneral` (named Prop: `ν(E − div f) = ν(E)` for every f with Green norm and E with L = Ω = 0);
  **`xSigma_nu_lower_all`** (hlow from these + `xSigma_nu_lower_general`), **`faltingsTheorem2_final`** (Theorem 2 at μ_Ar, d = deg D, for
  every system ν, no `hlow`).
Remaining (exact):
1. `XSigmaT1iiGeneral` for arbitrary f. `xSigma_T1ii` covers only `div f = (ΣP−Q) − (ΣP'−Q')` with both general. Since `c_f` is a
   constant (`xSigma_T1ii_ratio_const`) and multiplicative in f (to prove: `shiftIso` of `f·g` = composite; ext off a finite set), it
   suffices that every principal divisor be a sum of principal divisors of that pair shape, or a direct argument for `c_f = 1`
   (e.g. a family/continuity argument over Pic_{g−1}); the D03 formula alone does not determine ν at E not of the form ΣP − Q.
2. Abel's theorem `XSigmaAbelPrincipal` (div f ⇒ AJ(div f) = 0; classical: `∫ log|f|`/residues of `d log f` against the period basis).
3. `XSigmaJacobiRepresentation`: for E with L = Ω = 0 and Q, `finrank L(E+Q) = 1` (RR + `Ω(E+Q) ⊆ Ω(E) = 0`); a spanning f gives
   `XSigmaUnit` only after computing its exact zero divisor (orders of f at finitely many points, finv by `complexFibreRRNormalize` of
   `1/f`); genericity of `div f + E + Q` in Q (`FaltingsDeltaGeneral`: det ≠ 0, distinct points, Q ∉ P', ‖θ‖ > 0) needs a dimension
   argument; Green norm of f = item 4.
4. Green's expansion for MDol chart functions: `log‖f‖ − Σ N_y log G_A(y,·)` harmonic off supp N with removable singularities ⇒ constant
   (`arakelovWeakHarmonic_eq_mean`-type lemma on X_σ), giving `IsGreenNorm` after scaling f.

### Status (follow-up 35, theta lane): **Green norm (A) proved**; T1-ii general reduced to one classical generation Prop
`rr/FaltingsLambdaT1iiFinal.lean` (tl.sh 83 s, no warnings, roots entry added, lb.sh OK, axioms `[propext, Classical.choice, Quot.sound]`).
- (A), any area density `A`, `G = G_A`: `XSigmaUnit.order_f_eq` (order of f = N exactly in every chart), `ptVal`/`ptVal_eq` (chart-independent
  value), `logNorm_continuousAt`, `xSigmaUnit_logLocalForm` (`RR.ArakelovLogLocalForm` for `log|f|`, via `meromorphicOrderAt_eq_int_iff` +
  `RR.m5ce_logNorm_harmonic_of_chartAnalyticAt`), `xSigmaUnit_current` (Poincaré–Lelong, `RR.arakelovLog_current_of_localForm`),
  **`xSigmaUnit_degree_eq_zero`** (deg div f = 0, test φ = 1), `xSigmaUnit_greenWeak` (with `arakelovGreenLogNorm_current`),
  **`xSigmaUnit_greenNorm_up_to_const`** (`|f| = e^k Π G_A(y,·)^{N y}` off supp N, `RR.arakelovWeakHarmonic_eq_mean`), `XSigmaUnit.smul`,
  **`xSigmaUnit_exists_greenNorm`**, `xSigmaUnit_exists_greenIsometry`. No new analysis was needed: all pieces existed (M5b/M5ce lanes).
- (B) at μ_Ar: the named classical inputs (Abel + Jacobi representation) do NOT give `XSigmaT1iiGeneral`: E and E − div f cannot both be
  `ΣP − Q` as divisors unless div f is pair-shaped, and the representation only produces a further f' with unknown constant c(div f')
  (one gets c(N)·c(N') = 1, not c(N) = 1). Minimal extra named Prop: **`XSigmaPrincipalPairGenerated p₀`** (every principal divisor is
  in `AddSubmonoid.closure` of `XSigmaPairPrincipal` = principal divisors `(ΣP−Q) − (ΣP'−Q')`, both general; classically by moving a general
  degree-g effective divisor along N = Σ(x_k − y_k)). `xSigma_T1ii_pair`, **`xSigmaT1iiGeneral_of_pairGenerated`** (Abel + pair generation).
- `XSigmaJacobiRepresentationDiv` (representation without Green norm), `xSigmaJacobiRepresentation_of_div` (via (A)),
  **`faltingsTheorem2_T1iiFinal`**: Theorem 2 at μ_Ar from `XSigmaJacobiRepresentationDiv`, `XSigmaAbelPrincipal`, `XSigmaPrincipalPairGenerated`.
Remaining named classical inputs: Abel (`XSigmaAbelPrincipal`), divisor-level Jacobi inversion (`XSigmaJacobiRepresentationDiv`),
pair generation of principal divisors (`XSigmaPrincipalPairGenerated`).

### Status (follow-up 36, theta lane): **fold ↔ Theorem-1 bridge: mechanism proved, comparison open** (not a clean restriction)
`rr/FaltingsLambdaFoldSystem.lean` (tl.sh 33 s, no warnings, roots entry added, lb.sh OK, axioms `[propext, Classical.choice, Quot.sound]`).
- Mismatch: the fold `actualRRGreenLambdaNorm` lives on `pointLambda C w (complexLine O(D)) = Λ H⁰ ⊗ (Λ H¹)^∨` of ALGEBRAIC (Ext)
  cohomology; `IsSystem` for `xSigmaGreenInsertionData` is one real `ν E` per analytic divisor against `volAbs` in MDol's chart-function
  spaces `L(E)`, `Ω(E)`. Algebraic (ii) holds by construction (`pointUpNormWithCoordinate_isometry`); vertical primes are transport
  isometries; the same `G_A` (`complexFibreMultiplicativeGreen … P A`) enters both sides.
- Proved: `InsertionData.FoldReach` (chain of single-point (iii)-steps from 0), **`FoldReach.eq_mul`/`eq`** (restricted uniqueness: no global
  `IsSystem.unique` needed, the fold's intermediate divisors are partial Galois orbits), `ChainIso`, **`FoldReach.up_list`/`down_list`**
  (the fold's `iteratedKernel` steps along `primeHorizontalOrderedPoints`, ±), `FoldReach.isSystem_of_forall`,
  **`xSigmaArakelov_foldReach_eq_system`** (μ_Ar: ∃ system ν, ν 0 = μ 0, μ = ν on reachable divisors), `actualRRPrimeComplexPoints`,
  `actualRRDivisorAtPlace` (`D ↦ D ⊗_w ℂ`, independent of `D.2`).
- OPEN (needed to turn each fold step into `IsoAt` for the transported scalar): (1) GAGA H⁰ for O(E) into MDol's `L(E)` (only injectivity
  into holomorphic sheaf H⁰ is proved; sheaf sections ↔ chart functions not built); (2) H¹(O(E)) ≅ Ω(E)^∨ (even E = 0 is the named Prop
  `ArakelovGagaH1Unit`); (3) naturality for 0 → O(E−P) → O(E) → O(E)[P] → 0 vs `xSigmaLead`/`xSigmaRes`; (4) Green fibre core ↔
  `xSigmaFibreWeight`. Consumers NOT discharged: `FaltingsT1NNormIdentity` (also needs ν(K) from the λ(Ω¹) normalization, which
  `IsSystem` lacks since ν 0 is free, and the genus-one Green/discriminant computation) and `hmap` of `frrR08_volume_ge_of_map` (also the
  frame Jacobian of the λ-density and H¹ = 0).

### Status (follow-up 37, theta lane): **fold step = Theorem-1 insertion isometry, given GAGA; (3),(4) need more than (1),(2)**
`rr/FaltingsLambdaFoldBridge.lean` (tl.sh 56 s, no warnings, roots entry added, lb.sh OK, axioms `[propext, Classical.choice, Quot.sound]`).
- Generic: `adaptedBasis`/`rowScalar_adapted` (row coordinate of an adapted frame is 1), **`imageFiveTerm_adapted`** (five-term insertion on
  adapted frames, no scalar), determinant lemmas (`det_dualBasis_pairing`, `pairing_det_change` via `exteriorPower.pairingDual`,
  `norm_det_append_single`, `det_append_zero`, `det_block_cons`), `oneBasis`.
- For any `InsertionData`: analytic five-term sequence `L(D−P) → L(D) →lead ℂ →(·res) Ω(D−P)^∨ →incΩ^∨ Ω(D)^∨ → 0` (`anDelta`,
  `anSeq_exact₀/Q/₁`, `anSeq_surj`), `anIns` (= `imageFiveTermInsertion`, same construction as `complexPointCohomologyInsertion`),
  `refDual`, `refGen`, `anCoord`; **`isoAt_of_anIns`** (both jump cases): if `anIns` multiplies `a·|coord|`, `b·|coord|` by `κ D P`, then `IsoAt D P a b`.
- `GagaAt d E H0 H1` (items (1),(2): `e0 : H0 ≃ L(E)`, `e1 : H1 ≃ Ω(E)^∨`), `GagaAt.chi`, `GagaAt.scalar` (μ = N(χ⁻¹ refGen)),
  `FoldGagaComparison` (GagaAt at every divisor), `FoldGagaComparison.mu`.
- `GagaStepData` = what (3) needs beyond (1),(2): fibre coordinate `eQ : H⁰(O(E)[P]) ≃ ℂ` and four squares
  (`e0∘incl⁰ = incL∘e0'`, `eQ∘restr = lead∘e0`, `e1'∘δ = (·res)∘eQ`, `e1∘incl¹ = incΩ^∨∘e1'`). Item (4) = hypothesis
  `κ_fold(eQ⁻¹ 1) = d.κ D P` (`xSigmaFibreWeight`). Neither follows from bare equivalences (rescaling e0 rescales μ).
- **`gagaStep_isoAt`**: abstract algebraic five-term sequence + (ii) for its insertion + GagaAt at both ends + GagaStepData + (4) ⇒
  `IsoAt D P μ_D μ_{D−P}`. Uses `imageFiveTermInsertion_naturality` (existing) + `isoAt_of_anIns`. **`FoldGagaComparison.eq_system`,
  `eq_system_up_list`**: along fold chains, μ = ν (Theorem-1 system, μ 0 = ν 0).
OPEN (not done):
1. Concrete instance for the actual point step (`pointUpNorm` / `complexPointGeometricInsertion`): proof written (scratch), the only
   obstacle is the defeq `complexPointCohomologyInsertion C σ p N hN x = imageFiveTermInsertion (pointInclusion 0) … x` by `rfl`, which
   times out at 200k heartbeats (generic-lemma pattern needed: state the five-term map equality with pointFirstRow/… as variables).
2. Applying to `actualRRGreenLambdaNorm … D w`: the fold also passes through `actualRRPullNorm` transports along sheaf isos
   (pullback/associator/unit/positive cancellation); `FoldGagaComparison` must be compatible with these (one more naturality square per
   transport: e0, e1 commute with H⁰/H¹ of the sheaf iso), and the fold's lines must be identified with `H^i(O(E))` for
   `E = actualRRDivisorAtPlace` partial sums. Plus the scalar `exp(−D.2 w · χ)`.
3. `hmap` (FaltingsR08Corollary) and `FaltingsT1NNormIdentity` not attempted (also need ν(K) normalisation, frame Jacobian, H¹ = 0 as in fu36).

### Status (follow-up 38, theta lane): **λ-metric bridge steps (1), (2), (4) done; (3) done for one horizontal prime; (5), (6) open**
New files (all in `roots`, lb.sh OK, axioms `[propext, Classical.choice, Quot.sound]`, no sorry):
- `rr/FaltingsLambdaBridgeStep.lean`. (1) **`complexPointCohomologyInsertion_eq_image`** (the defeq of fu37 OPEN-1: `unfold` the three
  row defs, then `rfl`, 12 s), `complexPointGeometricInsertion_image`, **`pointUpNorm_image_isometry`**, **`pointDownNorm_image_isometry`**
  ((ii) for `imageFiveTermInsertion`, fibre norm `κ ∘ pointQuotientDetFibreEquiv`), `PointGagaStep` (= `GagaStepData` for the four
  actual arrows), **`pointUpNorm_isoAt_of_gaga`**, **`pointDownNorm_isoAt_of_gaga`** (actual fold point steps ⇒ `IsoAt`),
  `pointUpNorm_scalar_eq_system`, `pointDownNorm_scalar_eq_system` (propagate "scalar = ν" across one step). (2) `GagaAt.scalar_transport`,
  `GagaAt.scalar_determinantEquiv`, `GagaAt.scalar_const_mul`.
- `rr/FaltingsLambdaBridgeDown.lean`. `listDownDiv`, `listDownDiv_eq`, `OrderedGaga` (GAGA family along the ordered kernel),
  **`actualRROrderedDownNorm_scalar_eq_system`**, `OrderedGaga.scalar_eqMp(_packet)` (fold casts), **`actualRRListUpNorm_scalar_eq_system`**,
  **`actualRROrderedUpNorm_scalar_eq_system`** (both ordered horizontal insertions, on the fold's own definitions).
  Note: state the up theorems with `List (FamilySection (complexFibreMap C σ))`; with `ComplexRationalPoint` lists the two (defeq)
  `List.length`s in `Fin` bounds make unification unfold Ext group structures (timeouts). 4M heartbeats on the two up theorems.
- `rr/FaltingsLambdaBridgeAssembly.lean`. `GagaAt.scalar_of_chi` (transport along any intertwining `T`), (4)
  **`actualRRGreenLambdaNorm_scalar`** (scalar of `actualRRGreenLambdaNorm … D w` = `exp(−D.2 w χ)` · scalar of the finite fold, `rfl`),
  **`actualRRHorizontalNegativeNorm_scalar_eq_system`**, **`actualRRHorizontalPositiveNorm_scalar_eq_system`** (one horizontal prime,
  both signs, with GAGA naturality `hT` for `horizontalNegativeTransport` / `horizontalPositiveTransport`).
Hypotheses used beyond `GagaAt` (NOT the allowed GAGA citation alone; reported, not hidden): `PointGagaStep`/`GagaStepData` (item 3:
naturality of GAGA+Serre for the point sequence, Ext-δ ↦ `· res`), `h4` (item 4: fold Green fibre core of the leading-coefficient-1 fibre
element = `d.κ`), `hT` (GAGA naturality for the fold's sheaf maps; part of GAGA functoriality).
OPEN: (3) outer recursion `actualRRFiniteSignedNormList` (power tails, associators/unit isos, vertical pulls, `actualFiniteSignedConsFrom`
casts) — the closure lemmas above cover each operation, the induction over the private list recursion is not written; (4b) item 4 itself
(needs the concrete GAGA map in the algebraic Green coordinates); (5) `FaltingsT1NNormIdentity` (needs, beyond the bridge, `ν` at the
divisor of ω̂ via T1-ii from ν(0) = scalar of `faltingsLambdaNu0`, the identification of `vol` and of Mumford's `M.s` with analytic
coordinates, and the genus-one Green/discriminant computation); (6) `hmap` (frame Jacobian of the λ-density, H¹ = 0) — not attempted.

### Status (follow-up 39, theta lane): **λ-metric bridge step (3) DONE under ONE GAGA citation; item (4) isolated as a named Prop**
New files (roots entries added after `FaltingsLambdaBridgeAssembly`; compiled with `lake env lean` against built deps; axioms of every
theorem `[propext, Classical.choice, Quot.sound]`, no sorry; see the end of this entry for the lb.sh state):
- `rr/FaltingsLambdaBridgeGaga.lean` — (A) hypothesis hygiene. `FoldSheafMap` (inductive: the fold's sheaf maps on `X_σ` — unitors,
  associators, the vertical cons isos, `I_E ⊗ M ≅ M(−E)`, the arithmetic→complex kernel maps, the ordered kernel isos, the positive
  cancellations), `FoldLine N E` (inductive: `(O,0)`, point twists `N(−p) ↔ N` both ways, fold sheaf maps both ways) and
  **`FaltingsGagaDeltaFunctor`** = the one classical citation "GAGA for the fold's line bundles is an isomorphism of δ-functors
  compatible with Serre duality": fields `gaga N E h : GagaAt E (H⁰ N) (H¹ N)`, `natural₀/natural₁` (naturality for every
  `FoldSheafMap`), `delta` (`PointGagaStep` for every point sequence of a fold line: inclusions, restriction, connecting map ↦ `·res`).
  The old hypotheses `PointGagaStep`/`GagaStepData` and `hT` are now fields / consequences of this one structure. Indexing is by
  `FoldLine` because `GagaAt E (H⁰ N) (H¹ N)` only exists for `N^an ≅ O(E)`, and naturality for ALL isos is contradictory (`c·id`).
  Classical existence: GAGA + Serre duality + the canonical rational section `1` of the fold lines (all fold maps are multiplication maps
  of fractional ideals; the vertical iso is the adjunction mate of the inclusion). Generic lemmas `GagaAt.chi_transport`, `scalar_congr`,
  `scalar_cast`, `scalar_heq`, `scalar_iso`, `scalar_iso'`, `chi_iso`, `FoldLine.downList/upList`.
- `rr/FaltingsLambdaBridgeHorizontal.lean` — `FoldFibreMatchingAt` (item (4) at one fold line), **`FaltingsGagaDeltaFunctor.chi_arith`**
  (δ-naturality ⇒ the arithmetic→ordered-kernel transport is compatible; the `hT` of fu38 is DERIVED), **`horizontalNegative_gaga`**,
  **`horizontalPositive_gaga`** (one horizontal prime, both signs, all of `G`, `S`, `cOut/cIn`, `hT` from `Γ`), `foldLine_*Step`,
  `foldLine_powerNeg/Pos`, `negPowDiv`, `posPowDiv`.
- `rr/FaltingsLambdaBridgeFold.lean` — **`powerNeg_scalar`**, **`powerPos_scalar`** (power tails, for any family satisfying the fold's
  recursion equations).
- `rr/FaltingsLambdaBridgeWord.lean` — `foldTailDivisor` (+ `_toList` = `actualRRDivisorAtPlace`), `foldLine_tail`, `foldLine_divisor`,
  **`FaltingsFoldFibreMatching`** (item (4), named Prop), **`FaltingsGagaDeltaFunctor.rescale`**/`rescale_eQ` (ℂˣ-symmetry),
  `signedPower_gaga_scalar`, **`word_gaga_scalar`** (step (3): induction over the word via the public
  `faltingsLambdaFold_nil/insertH/insertV`; the power-tail recursion equations are the existing readbacks
  `actualRRPowerTailPacket_succ_{true,false}`), and
  **`actualRRGreenLambdaNorm_gaga_scalar`**: for `Γ : FaltingsGagaDeltaFunctor C hregular hdim w.embedding e`,
  `hmatch : FaltingsFoldFibreMatching … Γ`, any `νs` with `e.IsSystem νs` and `h0 : (Γ.gaga (complexLine O) 0 FoldLine.unit).scalar (ν0 w) = νs 0`:
  `(Γ.gaga (complexLine (O(D))) (D ⊗_w ℂ) _).scalar (actualRRGreenLambdaNorm … D w) = exp(−D.2 w · χ_geom D) · νs (D ⊗_w ℂ)`.
  (`h0` is the normalisation of the system at `O`; with `ν0 = faltingsLambdaNu0` it is definitional Hodge normalisation (iii).)
- (A) judgment on `h4`: NOT provable from the GAGA structure. Every field of `FaltingsGagaDeltaFunctor` is linear, so `Γ.rescale c`
  (all comparisons and fibre coordinates times `c ∈ ℂˣ`) is again an instance; the fibre element of coordinate 1 is divided by `c`
  (`rescale_eQ`), the fold's Green core is homogeneous and `d.κ` is fixed, so the matching pins `‖c‖ = 1`. What is missing is exactly
  the explicit GAGA map in Green coordinates: the analytification of the algebraic fibre `N|_q` of a fold line in MDol's chart at `q`
  (leading coefficient relative to the canonical section `1`), plus the computation that the fold's Green point core
  (`actualRRPrimePowerTailPointCore`, `actualRRHorizontalHeadUpperCore`, suffix twists `actualRRDistinctSuffixPointCore`) of that element
  is `d.κ (E − Σ ps) q = Π G(y,q)^{…}·ResNorm(q)^{…}` (`xSigmaFibreWeight`). Kept as the separate named hypothesis
  `FaltingsFoldFibreMatching` (not hidden in the GAGA structure).
- (C) `FaltingsT1NNormIdentity`: NOT attempted beyond analysis. Remaining after the bridge: (i) the value on `vol` — the bridge gives the
  scalar of `refGen`; `lam1.logMetric w = log ν_{ω̂,w}(vol)` needs `anCoord` of the GAGA image of `vol` (explicit GAGA map again);
  (ii) `ν(ω̂ ⊗_w ℂ)` from `ν(0)` (= Hodge normalisation, definitional) via T1-ii for `div(dz)` (genus 1: `K ~ 0`) — needs T1-ii for that
  `f` (fu35: Abel/Jacobi/pair-generation inputs, or a direct argument) and the isometry constant `‖dz‖_Ar`; (iii) Mumford's `M.s` and the
  Weierstrass discriminant identity `‖Δ‖` ↔ Faltings' δ at genus one.
- Engineering (important for successors): use the fold module's own instance constants
  (`attribute [local instance] instHasExt…_faltingsRRActualFiniteSignedHorizontalNorm` etc.) — with freshly declared local `HasExt`
  instances (whose types may elaborate a different `Abelian` path) comparisons with the fold's determinant lines exhausted memory
  (OOM-killed; the parallel full build lost a module that way once); never `have`-bind `LocallyRankOne` proofs that end up inside
  compared terms; `rfl`-unfolding `actualRRHorizontalPowerTailNorm (n+1)` blows up — use the existing `actualRRPowerTailPacket_succ_*`.
OPEN: `FaltingsFoldFibreMatching` (item (4), see above); construction of a `FaltingsGagaDeltaFunctor` (classical citation, by design);
(5) `FaltingsT1NNormIdentity`; (6) `hmap`.

### Status (follow-up 40, theta lane): **h4 reduced to its base case `ps = []` by a canonical-fibre GAGA field; base case open (missing object)**
`rr/FaltingsLambdaBridgeCanonical.lean` (roots entry after `FaltingsLambdaBridgeWord`, lb.sh OK, axioms of every theorem
`[propext, Classical.choice, Quot.sound]`, no sorry).
- `foldFibreOne Γ N E hN h q` (the element of GAGA fibre coordinate 1, as in h4). **`FaltingsGagaCanonical`** = `toGaga :
  FaltingsGagaDeltaFunctor` + `fibre_natural`: for `q ≠ p`, `fibreCrossMap q p N` (fibre at `q` of `N(−p) ↪ N`) sends
  `foldFibreOne (N(−p), E−p)` to `foldFibreOne (N, E)`. Green-free, invariant under `rescale` (so NOT h4). Classical reason:
  `eQ` = coefficient of `z_q^{−E(q)}` of `s/1`; `N(−p) ⊂ N` share the rational section `1`, `(E−p)(q) = E(q)`. (In the L-jump
  case it follows from `sf`, `sq` and `lead_{E,q} ∘ incL_{E,p} = lead_{E−p,q}`; in the Ω-jump case it needs δ-naturality for the
  morphism of point sequences, not a field of fu39's structure.)
- `xSigmaFibreWeight_subPt_ne` (`κ(E−p,q) = κ(E,q)/G(p,q)`, `q ≠ p`), `xSigmaInsertionData_κ_subPt`;
  **`foldFibreMatchingAt_of_canonical`** (all suffixes from `ps = []`: one `twistGreenCore_norm` per suffix point + `fibre_natural`);
  `FaltingsFoldFibreMatchingBase` (h4 at `ps = []`, named Prop); **`FaltingsGagaCanonical.foldFibreMatching`**;
  **`actualRRGreenLambdaNorm_gaga_scalar_canonical`** (bridge for `e = xSigmaInsertionData … G_A`, hypotheses `Γc`, `hbase`,
  `h0`, `[∀ w, ConnectedSpace X_w]` (needed by `xSigmaInsertionData`)).
OPEN — the base case `FaltingsFoldFibreMatchingBase`. At `q ∈ supp E` no fibre-map argument exists (`N(−q)|_q → N|_q` is 0). A
non-tautological "eQ is canonical" field on the base carriers needs a definitional object the tree lacks: the canonical analytic
fibre coordinate of the carriers `Pow ⊗ Tail`, `P_p ⊗ Pow ⊗ Tail` at `q` (coefficient of `z_q^{−E(q)}` in `complexFibreRRChartAt q`
of a local algebraic section relative to the carrier's canonical rational section `1`). `FoldLine` is a Prop (no section data);
`O(p)` is `invG` (cocycle), not a subsheaf of the function field; the existing analytification
(`complexFibreOpenAlgebraicLineCoefficient`) gives frame coefficients of `complexLine L` sections, not chart functions relative to
`1` (fu36 already noted the missing `O(E)^an`-sections ↔ MDol `L(E)` map). Constructible on the carriers by the fold's recursion
(ideal fibre at support: `coord_t · d(t∘φ_RR⁻¹)(z_q)`; away: value; `O(p)`: dual via `tensorInvGIso`; tensor: product). Then
`hbase` needs the Green computation `1/coef_t = ResNorm_RR(q)·|d(t∘φ_RR⁻¹)(z_q)|·Π_{y≠q} G(y,q)^{E y}`, i.e.
`ResNorm_can(q) = exp(Re regPart_q(q))`, the chart change `ResNorm_RR = |T'|·ResNorm_can` (cf. `xSigmaGreen_pole_frame`) and the
"other/all original Green products" `= Π G(q_k, q)`.

### Status (follow-up 41, theta lane): **h4 base case PROVED from a canonical-analytification GAGA field; bridge under the GAGA citation + h0 only**
`rr/FaltingsLambdaBridgeBase.lean` (roots entry after `FaltingsLambdaBridgeCanonical`, lb.sh OK, no warnings, axioms of every theorem
`[propext, Classical.choice, Quot.sound]`, no sorry).
- **The object** (the canonical analytic fibre coordinate of the base carriers, by the carrier's recursion): `rrToCanonicalChart q`
  (MDol chart → canonical unit chart), `cartierRRDerivative … t = d(t∘φ_RR⁻¹)(z_q)`, `horizontalSupportScale p hp j` (for the fold's
  Green-chosen equation `t_j` of `q_j`, private `actualRRHorizontalPointOriginalGreenData`), `primeNegativeScale` (support: that; away,
  vertical: 1), `primePositiveScale` (inverse), `primePowerScale`, `integerPrimeScale`, `finiteListScale`, `powerTailScale` (products),
  **`powerTailCanonicalCoordinate`** `= powerTailScale • (fold datum).coordinate`, **`headCanonicalCoordinate`** (via the associator
  `headAssocFibre`, the map of `actualRRHorizontalHeadUpperCore`).
- **GAGA field**: **`FaltingsGagaCanonicalBase C σ hSmooth P A hConnected hregular hdim d`** extends `FaltingsGagaCanonical` by
  `base_divisor`/`head_divisor` (the `FoldLine` divisor of `Pow_n⊗Tail`, `P_p⊗(Pow_n⊗Tail)` is the divisor of `1`:
  `foldTail − n·Σ_p`, `foldTail + (n+1)·Σ_p`; consistent with the fold's own derivations: `negPowDiv_foldTail`, `posPowDiv_foldTail`)
  and `base_coordinate`/`head_coordinate` (the fibre element of GAGA coordinate 1 has canonical coordinate 1). Green-free; fixes the
  ℂˣ-normalisation that `rescale` left free.
- **Green computation (all proved)**: `xSigmaResNorm_eq_regularPart` (`ResNorm_RR(q) = e^{Re regPart_q(q)}/|T′(z_q)|`, limit computed
  from `complexFibreMultiplicativeGreen_chart_eventuallyEq`), **`cartierRRDerivative_mul_coefficient`** (`|d(t∘φ_RR⁻¹)|·coef_t·ResNorm_RR = 1`,
  chain rule + `complexFibreCartierGreenNormCoefficient_pole`), `xSigmaFibreWeight_add/_neg/_zero/_pos₀/_pointsDivisor`,
  **`primeNegative_coefficient`** (`|scale|·coef = κ(Σ_p, q)`; support `ResNorm⁻¹·otherOriginalGreenProduct`, away `allOriginalGreenProduct`,
  vertical 1; unfolds the private fold data via `….eq_1` of macro names and a cast lemma `datum_cast_coefficient`),
  `primePositive_/primePower_/integerPrime_/finiteList_/powerTail_coefficient`, `powerTail_coreNorm_of_canonical`,
  `head_coreNorm_of_canonical`, **`FaltingsGagaCanonicalBase.foldFibreMatchingBase`** (for `dA = xSigmaInsertionData … G_A`).
- **`actualRRGreenLambdaNorm_gaga_scalar_base`**: the bridge with hypotheses `Γb : FaltingsGagaCanonicalBase … (dA)` (the citation) and
  `h0` (normalisation) only, plus the standing `[∀ w, ConnectedSpace X_w]`.
- Caveats (honest): the canonical coordinate is expressed through the fold's coordinates; its identification with the classical
  coefficient of `z_q^{−E(q)}` against `1` relies on the fold's documented meaning of those coordinates (support: coefficient against
  `[t_j]` via `cartierGeometricPointCoordinates`; away: value, `(s/t)(q)·t(q)`; `O(p)`: dual through `O(−p)⊗O(p) ≅ O`, whose auxiliary
  `Classical.choice` coordinate is claimed to cancel by the existing Γ/tensor independence law — not re-proved here; tensor: product,
  not re-proved as a lemma about `actualRRArithmeticTensorPointCoordinates`). The fields quantify over every `FoldLine` derivation of a base
  carrier; classically consistent because every fold map is multiplication by `1`.
OPEN: construction of `FaltingsGagaCanonicalBase` (classical citation, by design); (5) `FaltingsT1NNormIdentity`; (6) `hmap`.

### Status (follow-up 42, theta lane): **Theorem 7(b) closed** — summed norm identity derived from bridge + T1-ii + named inputs
`rr/FaltingsTheorem7bClosed.lean` (roots entry after `FaltingsT7bPieces`, lb.sh OK, no warnings, axioms of every declaration
`[propext, Classical.choice, Quot.sound]`, no sorry).
- Proved: `faltingsT7b_exists_acyclic` (genus one: `E₀ = P − Q` with `L = Ω = 0`, via `xSigma_general_finrank`),
  `faltingsT7b_deg_eq_zero`, **`faltingsT7b_geometricEuler_eq_zero`** (`χ_geom(ω̂) = 0`: GAGA ranks = `dim L(E_w)`, `dim Ω(E_w)`, RR),
  **`faltingsT7b_norm_vol`** (step (i)+(ii): `‖vol‖_w = faltingsT7bAnalyticNorm · faltingsT7bRefScalar`; bridge
  `actualRRGreenLambdaNorm_gaga_scalar_base` with `h0` discharged by `xSigmaGreen_exists_system`; H of `xSigmaUnit_genusOne_nu_shift`
  from `XSigmaT1iiGeneral` at `E₀`), `faltingsT7b_normSum` (`FaltingsT1NNormSum`), **`faltingsElliptic_theorem7b_closed`**,
  `faltingsElliptic_theorem7b_closed_abel` (T1-ii from `XSigmaAbelPrincipal` + `XSigmaPrincipalPairGenerated`).
- Hypotheses of `faltingsElliptic_theorem7b_closed` beyond the paper's context: `Γb` (`FaltingsGagaCanonicalBase`, GAGA citation),
  `hprin` (`E_w = ω̂ ⊗_w ℂ` principal on `X_w`: genus one + `ω̂ ≅ ω`), `hT1` (`XSigmaT1iiGeneral`), `M`
  (**`FaltingsEllipticMumfordAnalyticInput`** = `FaltingsEllipticMumfordInput` + field `analytic`: Deligne's
  "discriminant section = (2πi)¹²Δ dz^{⊗12} under analytification", in norms, summed over `w`, for every `f = dz/η`), `hHodge`
  (**`FaltingsT7bHodgeDz`**: Faltings' normalisation `‖1 ⊗ dz‖_{λ(O)} = ‖dz‖_{L²}` of `ν0` read through `Γb` at `O`), and the
  instance `[∀ w, ConnectedSpace X_w]` (derivable: `faltingsT7b_connectedSpace`).
OPEN: `hHodge` for `ν0 = faltingsLambdaNu0` (needs `Γb`'s `e1` at `O` vs the Dolbeault/L² Serre pairing, constants included);
`hprin` from `eOmegaHat` (GAGA H⁰ + exact orders); the meaning of `analytic` uses GAGA naturality for multiplication by `f`
(not a field of `Γb`).

### Status (follow-up 43, theta lane): **`hHodge` PROVED for the corrected normalisation; `faltingsLambdaNu0` is off by `π` (definitional bug); `hprin` still open**
`rr/FaltingsTheorem7bFinal.lean` (roots entry after `FaltingsTheorem7bClosed`, lb.sh OK, no warnings, no sorry, axioms of every
declaration `[propext, Classical.choice, Quot.sound]`).
- **Constant computed.** `e1` of `Γb` at `O` is pinned by `delta` to the RESIDUE pairing (`anDelta = c ↦ c·res`, `res = germCoeff`).
  Classically (Stokes, `∫_X ω ∧ ∂̄(χ c/z) = 2πi c Res_p(ω/z)`): `e1(α)(ω) = (1/2πi)∫ ω ∧ α_Dol = ε (2πi)⁻¹ ∫ α_Dol ∧ ω`, `ε = ±1`
  (sign of the algebraic δ). The tree's `complexFibreIntegratedAnalyticSerrePairing u t = 2i⟪eC⁻¹t, u⟫` IS `∫ α_Dol ∧ t`
  (`dz̄∧dz = 2i dx∧dy`); for `t = (unit correction)⁻¹ ω`, canonical unit metric, `‖eC⁻¹ t‖_{H¹} = ‖ω‖_{L²}`
  (`faltingsT7b_complementary_norm`, PROVED). Hence for an L²-unit `c ∈ H¹(O)`: `|e1(c)(dz)| = (1/2π)·2·‖dz‖ = ‖dz‖/π`.
- **`faltingsT7b_lambdaNu0_refScalar_mul_dzCoord`**: `faltingsT7bRefScalar(faltingsLambdaNu0) · faltingsT7bDzCoordNorm dz = ‖dz‖/π`;
  **`faltingsT7b_not_hodgeDz_lambdaNu0`**: `¬ FaltingsT7bHodgeDz` for `ν0 = faltingsLambdaNu0` (`P`, `A_w`, canonical unit metric).
  DEFINITIONAL BUG: `faltingsLambdaNu0` puts the Dolbeault-L² metric on `H¹(O)` (`‖[η̄]‖ = ‖η‖`); Faltings' metric is the residue-Serre
  dual of `(i/2)∫ω∧ω̄` (`‖[η̄]‖ = ‖η‖/π`), so `ν0_Faltings = π · faltingsLambdaNu0`. (With `faltingsLambdaNu0` Theorem 7(b) would read
  `δ_w = −ε_w log(2¹²‖Δ‖)`.) **Fix** (new name, nothing edited): `faltingsLambdaNu0Serre := π · faltingsLambdaNu0`
  (`_smul`, `_pos`); equivalently use on `H¹(O)` a basis orthonormal for `(1/π)`·Dolbeault-L².
- **Refined citation** `FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI` extends `FaltingsGagaCanonicalBase` by
  `e0_one` (GAGA H⁰ sends the unit section to the constant `1`) and `serre` (`∃ ε = ±1, e1 α ω = ε (2πi)⁻¹ ·
  complexFibreIntegratedAnalyticSerrePairing (faltingsLambdaH1Map α) ((complexFibreComplementaryUnitCorrectionEquiv).symm ω)`).
  Generic lemmas: `faltingsT7b_detLineCoordinate_transport_symm` (coordinates through `cohomologyExteriorTransport`),
  `faltingsT7b_norm_inner_of_finrank_one`, `faltingsT7b_basis_det_unique`, `faltingsT7b_dual_basis_unique`;
  `FaltingsGagaSerreBase.h1Map_injective` (GAGA injectivity derived from `serre`).
- **`faltingsT7b_hodgeDz_serre`**: `FaltingsT7bHodgeDz` for `ν0 = faltingsLambdaNu0Serre` (PROVED from `Γs`, genus one).
- **`faltingsElliptic_theorem7b_final`** (+ `_abel`): Theorem 7(b) with `ν0 := faltingsLambdaNu0Serre`, hypotheses `Γs`
  (`FaltingsGagaSerreBase`, citation), `M` (`FaltingsEllipticMumfordAnalyticInput`, citation), `hT1` (`XSigmaT1iiGeneral`, citation;
  or `XSigmaAbelPrincipal` + `XSigmaPrincipalPairGenerated`), and `hprin : FaltingsT7bCanonicalPrincipal` (named; see OPEN).
OPEN — (b) `hprin` (`E_w = ω̂ ⊗_w ℂ` principal) is NOT derivable in the present tree: the GAGA field `e0` is only a linear iso
`H⁰(O(ω̂)_w) ≃ L(E_w)` (no orders); missing (i) GAGA for `ω_{X_w}` (or algebraic `h⁰(ω_{X_w}) = h¹(ω_{X_w}) = 1`, i.e.
`dim L(E_w) = dim Ω(E_w) ≥ 1`, whence `deg E_w = 0` by analytic RR) — nothing about `pointH (complexLine (omegaAdj C))` ranks or
`deg(ω̂ ⊗_w ℂ) = 2g−2` exists; (ii) a constructor of `XSigmaUnit (−E)` (hence of `XSigmaUnit E` via `f⁻¹`) from `0 ≠ f ∈ L(E)` with `deg E = 0` (exact orders need the degree
of a principal divisor, which the tree has only for units, `xSigmaUnit_degree_eq_zero`, plus finiteness of zeros and the inverse
`f⁻¹ ∈ L(−E)` chart data). Either (i)+(ii), or a GAGA field with exact orders for the fold line `O(ω̂)` + GAGA for `ω`, would close it.

### Status (follow-up 42, theta lane): **Corollary to Theorem 3 closed for every number field (named classical inputs only); Theorem 5(a) from it**
New files (roots entries after `FaltingsR08RealLevel`; lb.sh OK; axioms of every theorem `[propext, Classical.choice, Quot.sound]`, no sorry):
- `rr/FaltingsRRCorollaryFrame.lean` (generic): `frc_exists_orthonormalizer` (LDL: `N S Nᴴ = 1`),
  `frc_euclideanComplex_ofLp_measurePreserving` (`EuclideanSpace ℂ (Fin r) ≃ Fin r → ℂ` preserves Lebesgue, Haar test on the
  unit ball), `frcTranspose`/`frcTranspose_measurePreserving` (`(K⊗ℝ)^r ≃ Π_{w real} ℝ^r × Π_{w cx} ℂ^r`), `frcFrame P`,
  **`frc_map_frame`**, **`frc_hmap`** (density `Π_w (‖det P_w‖ √scale_w)^{m_w}` ⇒ corrected `hmap` with `κ = 2^{r₂}`).
- `rr/FaltingsRRCorollaryClosed.lean`: the ACTUAL frame from GAGA (`frcGaga`, `frcGagaBasis` = GAGA image of the `K`-basis of the Haar
  density, `frcONB` = `L²`-ONB with REAL transition matrix when the Gram matrix is real, `frcP`), **`frc_greenNorm_volumeElement`**
  (λ-norm of the Haar volume element = `|det_{L(E)} GAGA basis| · e^{−D'_w χ} ν(E)`, from `actualRRGreenLambdaNorm_gaga_scalar_base`),
  **`frc_hmap_actual`** (corrected `hmap`, κ = 2^{r₂}), **`frc_section_divisor`**, `frcLevel` (all fields of
  `FaltingsR08XSigmaRealMapLevel`), `frcNu0`, `frcNu`; **`faltingsRRCorollary_closed_of_lowerBound`** (any `A`),
  **`faltingsRRCorollary_closed`** (`A = μ_Ar`, `hμ1` proved), `faltingsRRCorollary_closed_totallyComplex`,
  **`faltingsTheorem5a_closed`** (Theorem 5(a), no Corollary input).
- Named classical inputs (new, stated on the GAGA citation Γb): `FaltingsGagaSectionDictionary` (R06 + GAGA: `s = f·1_{D'}`,
  `div f + D' ≥ 0`, GAGA sends `s ⊗_w 1` to `f`, `log|f|_w ∈ L¹`) and `FaltingsGagaRealGram` (real places: `L²` Gram matrix of
  K-rational sections is real — `F_∞`-invariance, not expressible without conjugation on `X_w`; vacuous for totally complex K).
  Old: `FaltingsGagaCanonicalBase` (Γb), Theorem-2 inputs `XSigmaJacobiRepresentationDiv`, `XSigmaAbelPrincipal`,
  `XSigmaPrincipalPairGenerated` (at μ_Ar). Standing: `hg` (genus ≥ 1 at every place), instance `ConnectedSpace X_w(ℂ)`.

### Status (follow-up 44, theta lane): **`hprin` PROVED from `eOmegaHat`; Theorem 7(b) complete under the three citations**
`rr/FaltingsTheorem7bComplete.lean` (roots entry after `FaltingsTheorem7bFinal`, lb.sh OK, no warnings, no sorry, axioms of every
declaration `[propext, Classical.choice, Quot.sound]`).
- **Observation.** In `faltingsElliptic_theorem7b_final` `omegaHat` is a free divisor: nothing ties it to `ω_{X/B}` (`M.analytic` is
  vacuous if `E_w` is not principal), so `hprin` is not derivable from `Γs, M, hT1` alone. The paper's definition of `ω̂` is needed:
  `eOmegaHat : RR.divisorSheaf C₀ hregular hdim omegaHat ≅ omegaAdj C` (same form as in rr/FaltingsEllipticTheorem7b.lean).
- **(1) ranks** (no new citation): `faltingsT7c_pointHIso` (sheaf iso ⇒ `pointH` iso, as `actualIsoHR`); `faltingsT7c_omegaHat_h0`
  (`h⁰(ω̂_w) = h⁰(ω_w) = h¹(O_w)` by the PROVED `arakelovAlgebraicSerreDualityRank_holds`, `= dim Ω(0) = g = 1` by `Γs`'s GAGA `e1` at `O`),
  `faltingsT7c_omegaHat_h1` (`h¹(ω̂_w) = h¹(ω_w) = h⁰(O_w)` by the PROVED A06 `finrank_h0_unit_eq_h1_omega_proof`, `= dim L(0) = 1`).
  GAGA at the fold line `O(ω̂)` then gives `dim L(E_w) = dim Ω(E_w) = 1`.
- **(2) principality** (pure analysis on `X_σ`, generic): `faltingsT7c_L_eq_zero_of_punctured` (identity theorem for every `L(D)`,
  meromorphic, clopen argument), `faltingsT7c_mulL_ne_zero` (product of non-zero elements non-zero: orders add),
  `faltingsT7c_canonicalDivisor_eq_zero` (genus one: `div ω₀ = 0`, from RR at `K`, so `dim Ω(E) = h⁰(−E)`),
  `faltingsT7c_xSigmaUnit_of_pair` (`0 ≠ f ∈ L(−E)`, `0 ≠ g ∈ L(E)` ⇒ `fg = c ≠ 0` constant by Liouville ⇒ `(f, c⁻¹g)` is an
  `XSigmaUnit E`), **`faltingsT7c_xSigmaUnit_of_finrank_pos`** (genus one, `L(E) ≠ 0 ≠ Ω(E)` ⇒ `E` principal). No residue theorem and no
  degree-of-principal-divisor lemma were needed (the earlier diagnosis (ii) is bypassed: `deg E_w = 0` is not used).
- **`faltingsT7b_canonicalPrincipal_of_eOmegaHat`**: `FaltingsT7bCanonicalPrincipal` from `eOmegaHat` + `Γs`.
- **`faltingsElliptic_theorem7b_complete`** (+ `_abel`): Theorem 7(b) with hypotheses the paper's context + `eOmegaHat` and the
  citations `Γs` (`FaltingsGagaSerreBase`), `M` (`FaltingsEllipticMumfordAnalyticInput`), `hT1` (`XSigmaT1iiGeneral`; or
  `XSigmaAbelPrincipal` + `XSigmaPrincipalPairGenerated`). Standing instance `[∀ w, ConnectedSpace X_w]` kept (derivable,
  `faltingsT7b_connectedSpace`; it occurs in the type of `Γs`).
