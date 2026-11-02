# Tower intersection design: Codex's fibre periods form a `PeriodMarking` at every level

Status: design note, 2026-10-31. One spike was built: `Degeneration/TowerIntersectionSpike1.lean`
(compiles, `#print axioms` gives `propext, Classical.choice, Quot.sound`).

## 0. Summary

**Goal.** For every tower level `L` (with `T : TowerFay2 L`) and every large `m`, show that Codex's
`2(g+1)` period functionals `levelPer L T m` on the fibre `X = stepFib L T m` form a `PeriodMarking`.
By `levelAnalytic_iff` this is the same as (α′) `LevelPeriodSymm`, (β′) `LevelAreaBasis` and
(γ′) `LevelLatticePeriods`. Also show the exact third-kind identity `LiftBilinearMarked`.

**Recommendation: route D, "inductive de Rham plus Poincaré-dual forms".**

1. Carry one extra invariant up the tower: the Hodge input `HodgeDecompositionExistsSmooth L.S`, or
   equivalently, relative to the marking, (S1):
   > (S1) a closed `C^∞` real form whose periods on the marking loops all vanish is exact.
2. Glue (S1) from `L` to `X` along the neck. This needs a Poincaré lemma on the annulus, cutoffs and
   a primitive glued across the neck. Using the spike, (S1) on `X` then gives Hodge on `X` with no
   elliptic theory.
3. Compute the intersection pairing of Codex's loops exactly, through a basis of closed forms dual to
   the loops:
   - L's own dual forms, made to vanish near the disks and extended by `0` over the neck;
   - the compactly supported neck form `η = d λ(|z|)`, dual to `b_new`;
   - `ν = J_Γ / 2π`, built from theta's chord-loop function `Fs` for a closed chord loop `Γ` that
     realizes `b_new` inside the complement of the old loops, corrected by a multiple of `η`. This is
     dual to the core.

   The cup matrix of this basis comes out standard. With (S1) on `X`, the theta algebra
   (`isRealAreaMatrix_of_im`) gives (α′) and (β′), and the integral periods of the dual basis give
   (γ′). No Abel–Jacobi map modulo the lattice is needed.
4. The same chord-path Poincaré dual, run once more with the poles of the third-kind seed as the
   endpoints, proves `LiftBilinearMarked` **exactly**. The regularization trick (§5) uses only the
   Hodge input on `X` and the marking `mF`.

The disjointness hypothesis `arcB_cut` enters in exactly one place: the support of `J_Γ` misses the
old loops. This is the step that no reciprocity law can replace.

**Size.** About 7–8k lines in total (table in §6). For comparison, the explicit pair-0 genus 1→2 proof
is about 10k lines for a single surface.

**Hypothesis gap (must fix first, §7.1).** As stated, `LevelAnalytic2` and `LiftBilinearMarked` are
**not true** in general. The data say only that the old loops of `T.mB` are *exterior* loops: they
avoid the closed disks `|z| ≤ 1/4`. Codex's new B-cycle runs radially through the overlap annulus
`1/4 < |z| ≤ r` (the start of `neckCrossing τ r`). An old loop that crosses that radial segment has
nonzero intersection with `b_new`, and then (α′) or (β′) fails. In `LiftBilinearMarked`, the radial
pieces from the poles to the cut points must also avoid `mF`'s loops. A field such as "the loops (and
the arcs of the other pairs) avoid the radial segments `R.first.symm '' [0,1)` and
`R.second.symm '' [0,1)` of every pair" is needed. The torus base satisfies it.

---

## 1. Evaluation of the candidate routes

### (A) Inductive cut-surface Stokes on `L ∖ (two disks)` from L's relations and R2/R3

The idea was to write the fibre form on the exterior via Codex's sewing representation
(`FixedKernelData.exterior = sewnExterior seed kernel coeffs`): seed (first or third kind on `L`) plus
`∮ c(w) K(·, w)`, where `K(·, w)` are A-normalized third-kind kernels with poles inside the removed
disks. One would then evaluate the fibre's bilinear sums with L's (α) and the reciprocity laws R2/R3,
and add the neck annulus by hand as in pair 0's `neck_green`.

- **(α′) only, and laboriously.** R2 holds mod lattice. It becomes exact for `w` and `p` in one disk
  that misses the loops, by continuity in `w`: the discrepancy is a continuous lattice-valued function
  that vanishes at `w = p`. Combined with R3 (symmetry of the regular kernel part), period symmetry
  reduces to symmetry of Codex's sewing equation. That is Fay/Yamada's argument. It is plausible but
  heavy: the Neumann series, plus neck matching with `regular i j`.
- **Fails for (β′).** The area identity is an `L²` statement. It needs `∫_{L°} K_w ∧ h̄` and
  `∫_L ω₃ ∧ h̄`, pairings of meromorphic forms against **antiholomorphic** ones. R2 and R3 are
  holomorphic–holomorphic, and L's marking sees only holomorphic periods. Any regularization of a form
  with residues at `p₁, p₂` needs a 1-chain joining the poles, so the arc's relation to L's loops has
  to be supplied topologically.
- **No cut surface.** On an abstract `FiniteHolAtlas` with an abstract `SymplecticMarking` there is no
  polygon, so "Stokes on the cut surface" has no carrier.
- **The question "which statement on L is needed?"** It is the bilinear and area relation for
  differentials holomorphic on `L ∖ disks` with circle periods, including antiholomorphic partners.
  It does **not** follow from L's marking plus R2/R3 plus the Laurent decomposition. It does follow
  from Hodge(L) plus the chord-path Poincaré dual of the arc. That is route D.

### (B) Hodge on the abstract fibre via elliptic theory, plus asymptotics (`pz1_intersection_eq_of_near`)

- Porting the X_σ Hodge theory is ~100k+ lines (ROADMAP).
- The "near" argument also needs asymptotics of the full Gram matrix. `‖w_new‖²` grows like
  `−log|τ|`, so it needs `L²` neck estimates, which are again Stokes-type statements.
- **Rejected.** Route D gets Hodge on every fibre *without* elliptic theory, by induction, and then
  computes the intersection matrix exactly, so no asymptotics are needed.

### (C) Other routes

- **(C1) Area identity from period symmetry plus positivity by continuity in `τ`.** This is false as
  an algebraic implication. Take a chain marking `m'` on `X` (theta T6a under Hodge) and write
  Codex's periods as `T · periods(m')` with `T` integral. Then (α′) only says that the integer
  antisymmetric `D = TᵀJT − J` vanishes on the Lagrangian `L_Ω × L_Ω`, and that leaves `g²` real
  dimensions (Hermitian forms on `L_Ω`). `D = −2J` is excluded by `Im Ω > 0`, but not every `D` is.
  Pinning `D = 0` needs `|D| < 1` from asymptotics of the Gram matrix, as in (B). **Rejected.**
- **(C2) Identify Codex's period matrix with the period matrix of R2-type normalized forms.** This
  handles (α′) as in (A) but not (β′) or (γ′). **Rejected as the main route.** It remains a useful
  cross-check of signs.
- **(D) Inductive de Rham plus Poincaré duals: chosen.**

---

## 2. Notation and geometry

- `L`: a level, with atlas `S = L.S`, base pair `B` (charts `z` near `p₁`, `u` near `p₂`), marking
  `mB = (aᵢ, bᵢ)_{i ∈ ι}`, and `card ι = g = genus S`.
- `X = Fiber B τ`, with `τ = parameterValue k ∈ (0, small)` **real positive**
  (`FayCommonParameters.parameterValue n = 1/(n+1)`). Its atlas is
  `plumbingDifferentialAtlas`: exterior charts `Sum.inl i` (the chart `i` restricted to
  `B.exterior = L ∖ {|z| ≤ 1/4, |u| ≤ 1/4}`) and the neck chart `Sum.inr ()` (the annulus
  `|τ| < |z| < 1`, with `u = τ/z`).
- Overlaps of neck and exterior: `1/4 < |z| < 1` and `|τ| < |z| < 4|τ|`. The **pure neck**
  `4|τ| ≤ |z| ≤ 1/4` lies in no exterior chart.
- Codex's loops on `X`:
  - old `aᵢ, bᵢ`: exterior loops, chains literally the Fay chains (`T.oldB`);
  - core `a₀`: the circle in the neck;
  - `b₀ = bNew`: the arc `arcB` (exterior, disjoint from the old loops by `arcB_cut`) followed by the
    neck crossing `neckCrossing τ r`, the radial segment `[τ/r, r]` on the positive real axis of the
    neck chart (`Closes`, residual `NeckClosing`).

  Their functionals are `levelPer L T m` (with `ClosurePeriods`).
- **Band.** Fix `4|τ| < a < b < 1/4` and a smooth `λ : ℝ → [0,1]` with `λ = 1` on `[0,a]` and `λ = 0`
  on `[b,∞)`. The band is `{a ≤ |z| ≤ b}` in the pure neck. Old loops and the arc miss the pure neck.

## 3. The inductive invariant and its propagation (Hodge without elliptic theory)

**Invariant.** `Hodge(L) := HodgeDecompositionExistsSmooth L.S`.
- It is intrinsic to the surface. Given the marking (α), (β), it is equivalent to (S1) relative to
  `mB` (`SmoothExactRel S γ_mB`).
- Hodge ⟹ (S1): `α = Re f + dφ`, the real marking periods of `f` vanish, and (β) gives
  `‖f‖² = (i/2) Σ (A conj B − B conj A) = 0` for purely imaginary `A, B`.
- (S1) ⟹ Hodge: this is **the spike**.

**Base.** The flat torus `torusLevel`. For (S1) there:
- lift a closed periodic `C^∞` form to `ℂ`;
- take its primitive, a Poincaré lemma on `ℂ` (or on any rectangle-convex set, by integrating
  horizontally and then vertically, which is FTC plus differentiation under the integral);
- the jumps of the primitive are the periods, so a form with zero periods has a periodic primitive,
  which descends. Size about 0.7k.

**Step (S1)(L) ⟹ (S1)(X)** (lemma `smoothExact_fibre`). Let `α` be closed `C^∞` on `X` with all
Codex periods zero.

1. **Neck primitive.** The core period of `α` is zero, so on the neck chart annulus `α = dψ_N`
   (Poincaré lemma on the annulus: pull back by `exp` to a strip, use the rectangle-convex primitive,
   get periodicity from the zero circle period).
2. **Cut off.** Let `χ` be the function `λ(|z|)`-type on `X`: `1` on the band, compactly supported
   in the pure neck. Set `α' = α − d(χ ψ_N)`. Then `α' = 0` on the band, and `α'` has the same
   periods as `α`, since exact forms have zero periods on closed chains
   (`sum_period_sub_re_chainIntegral_eq_zero` with `f = 0`).
3. **Descend to L.** Define `α_L` on `L`:
   - `α'` on `B.exterior`;
   - `α'`'s neck coefficient in the disk `|z| < 1` for `|z| > a`, and `0` for `|z| ≤ a`;
   - likewise in `u`.

   This is smooth (it vanishes on the band) and closed. Its `mB` periods are those of `α'` on the old
   loops, which are `0`.
4. **Use (S1)(L).** This gives `α_L = dφ_L`.
5. **Glue.** On the two overlap annuli, `φ_L` and `(1 − χ)ψ_N` are both primitives of `α'`, so they
   differ by constants `k₁`, `k₂` (each overlap annulus is connected). The `b_new` period of `α'` is
   the arc part plus the neck part, which equals `k₁ − k₂`. It vanishes, so `k₁ = k₂ = k`.
   `Φ := φ_L` on the exterior and `(1−χ)ψ_N + k` on the neck is a global primitive of `α'`, and
   `α = d(Φ + χψ_N)`.

**Step (S1)(X) ⟹ Hodge(X)** (`hodgeDecompositionExistsSmooth_of_smoothExactRel`, **proved in the
spike**). The real period map `holForms X → ℝ^{2(g+1)}` is injective: (S1) makes `Re f` exact, so all
of `f`'s real loop periods vanish and `eq_zero_of_re_loopPeriods` applies. By dimension
(`dim_ℝ = 2·genus = 2(g+1)`, from `stepFib_genus`) it is bijective. Then subtract `Re f`.

## 4. The intersection pairing via a dual basis, and (α′), (β′), (γ′)

Index Codex's loops by `x ∈ K := (ι ⊕ Unit) ⊕ (ι ⊕ Unit)`. A **dual basis** is a family of closed
`C^∞` forms `ζ_y` on `X` with `∫_{γ_x} ζ_y = δ_xy`.

### 4.1 Generic endgame (any surface): lemma `periodMarking_of_dualBasis`

Hypotheses:
- (S1)(X) relative to the loops `γ`;
- a dual basis `ζ` whose cup matrix `formWedge P ζ_x ζ_y` is the standard matrix `J_K`;
- each `ζ_y` has integral periods on every chart loop. A `ModPotential` mod `ℤ` suffices.

Conclusion: `chainIntegral ∘ γ` is a `PeriodMarking`. Proof:
- `Re f − Σ_x Re(γ_x f) ζ_x` has zero `γ`-periods, so it is exact by (S1).
- By `formWedge_realPartForm`, `formWedge_dForm_eq_zero` and bilinearity,
  `Im⟨f,g⟩ = Σ J_K Re Re`. `isRealAreaMatrix_of_im` (LoopAreaAnalytic) then gives (α) and (β).
- (γ): for a chart loop `δ`, set `c_x := ∫_δ ζ_x ∈ ℤ`. Exactness gives
  `Re ∫_δ f = Σ c_x Re γ_x(f)`; apply this to `i·f` as well.

### 4.2 The dual basis on the fibre

- **Old directions.** On `L`, Hodge(L) gives `ζ^L_x = Re f_x` with real `mB` periods `δ`. These have
  integral periods by L's (γ), with mod-`ℤ` potential `rePotential` (`CupPotential`). Their cup matrix
  is `J` by L's (α), (β) and the identity
  `∫ Re f ∧ Re g = Σ (Re A_f Re B_g − Re B_f Re A_g)`.
  - Make them vanish on `|z|, |u| ≤ 1` by subtracting `d(χ_k φ_k)`, where `φ_k` is a disk primitive.
    This changes no period and no cup product (Stokes).
  - Extend by `0` over the neck to get `ζ^X_x`. The old periods are unchanged, the core period is `0`,
    and the `b_new` period is some `c_x`.
  - Set `ζ'_x := ζ^X_x − c_x η`. The mod-`ℤ` potential glues: on the neck it interpolates `t₁` to
    `t₁ − c_x ≡ t₂ (mod ℤ)`.
- **Dual to `b_new`.**
  - `η := d(λ(|z|))` on the neck, `0` elsewhere: closed, compactly supported in the band, potential
    `λ(|z|) mod ℤ`.
  - Periods: `0` on the old loops and on the core (`dλ(r)` along a circle is `0`), and `±1` on
    `b_new` (the radial crossing passes through the band once).
  - Poincaré-dual identity for closed `β`: `∫_X η ∧ β = ±∫_core β`. This is a planar computation in
    polar coordinates on the annulus: `β = (c/2π) dθ + dψ`.
- **Dual to the core.** Take `ν := J_Γ/(2π) − s·η`, where:
  - `Γ` is a closed **chord loop** on `X` (theta `ChordLoop`): chords inside an open
    `U ⊇ image(bNew)` with `U ∩ ⋃ old loop images = ∅`, plus one neck chord along `[τ/r, r]` (real,
    since `τ > 0`). It has the holomorphic periods of `bNew`, by a "near" version of
    `chordRealizable`.
  - `J_Γ = Jform` (closed `C^∞`, periods in `2πℤ`) is `0` off the chord cutoffs, so all old periods
    of `J_Γ` are `0`. **This is where `arcB_cut` is used.**
  - The core period of `ν` is `±1`. Proof: the two Poincaré-dual identities give
    `∫_core J_Γ = ±∫_X η∧J_Γ = ∓2π ∫_Γ η = ∓2π`.
  - `s := (1/2π) ∫_{bNew} J_Γ ∈ ℤ`, so the `b_new` period of `ν` is `0`.
  - Poincaré-dual identity for `J_Γ` and closed `β`: `∫_X J_Γ ∧ β = 2π ∫_Γ β`. For `β = Re(g dz)`
    this is `formWedge_Jform` (theta), whose only use of Hodge is `Rform = d log|Fs|`. That is
    trivially exact, so the lemma is Hodge-free. For exact `β` it is Stokes. In general use Hodge(X)
    from §3.

### 4.3 Cup matrix of `(ζ', η, ν)`

| pair | value | reason |
|---|---|---|
| `(ζ'_x, ζ'_y)` | `J_L` | disjoint supports with `η`; the rest is computed on `L` via Stokes (transfer lemma) |
| `(ζ'_x, η)` | `0` | disjoint supports; `η∧η = 0` |
| `(ζ'_x, ν)` | `0` | `(1/2π)∫ζ^X_x∧J_Γ = ±∫_Γ ζ^X_x = ±c_x`, cancelled by `−c_x · (1/2π)∫η∧J_Γ = ∓c_x` |
| `(η, ν)` | `±1` | `η`'s Poincaré-dual identity |

So the cup matrix is `J_L ⊕ (new 2×2 block)`. The sign of the new block is fixed by the orientation
of `neckCrossing` against the core. Pair 0's proved `planar_bilinear`
(`A₁B₁ − B₁A₁ = B₂A₂`, standard sign) is a consistency check for Codex's conventions. Then §4.1 gives
(α′), (β′) and (γ′) at every level.

## 5. `LiftBilinearMarked` exactly (not mod lattice)

Setting: on `X`, a reserved pair with marked points `q₁, q₂`. `ω₃ = N.data (inr ()).seed` is
third-kind with residues `±1/2πi` and A-normalized against `mF`. `ω_j = N.data (inl j).seed`
(Codex's forms, `A_a ω_j = δ`). `c` is a crossing arc disjoint from `mF`'s loops.

1. **Chord path.** Let `Γ_c` be the chord path from `q₂` to `q₁`:
   - the radial chord `[0, r]` in the second chart;
   - a near chord realization of `c` inside `X ∖ ⋃ loops(mF)`;
   - the radial chord `[r, 0]` in the first chart.

   `F_c = Π E_k` has a simple zero at `q₁` and a simple pole at `q₂` (`ord` from `E_local_form`).
   `J_c = Im(dF_c/F_c)` and `R_c = Re(dF_c/F_c) = d log|F_c|`.
2. **Regularize.** `ρ := Re ω₃ − J_c/2π` and `ρ₂ := Im ω₃ + R_c/2π` are closed `C^∞` forms on all of
   `X`. Near `q₁`, `Re ω₃ = d arg z/2π + smooth` and `Im ω₃ = −d log|z|/2π + smooth`; the
   singularities cancel (removable).
   - Periods on `mF`: `A ρ = A ρ₂ = 0`, `B_i ρ = Re B_i ω₃`, `B_i ρ₂ = Im B_i ω₃`. `J_c` and `R_c`
     have zero periods on `mF`'s loops: they vanish there (support), and `R_c` is exact off the poles.
3. **Smooth bilinear relation (W) for `mF`** (from Hodge(X) and mF's (α), (β)):
   `∫ σ ∧ τ = Σ (A σ B τ − B σ A τ)` for closed `C^∞` real forms. It gives:
   - `∫ ρ ∧ Re ω_j = −Re B_j ω₃`;
   - `∫ ρ₂ ∧ Im ω_j = 0`;
   - `∫ ρ ∧ Re(iω_j) = 0`;
   - `∫ ρ₂ ∧ Im(iω_j) = −Im B_j ω₃`.
4. **Pointwise identity off the poles.** Since `ω₃ ∧ ω_j = 0`:
   `ρ∧Re ω − ρ₂∧Im ω = −(1/2π) Im((dF_c/F_c) ∧ ω) = −(1/2π) Im(∂̄log F_c ∧ ω)`.
   The right-hand side is a smooth, compactly supported 2-form (the `∂̄`-part is `Σ thetaK_k`).
   Theta's `thetaK_integral` / `cw_im_re_add` give its integral as `−Re chordPeriod_{Γ_c}(ω)`. This is
   per chord, so it holds for open paths too.
5. **Conclusion.** `B_j ω₃ = chordPeriod_{Γ_c}(ω_j)` **exactly**. Split `Γ_c` into the two radial
   pieces and the realization of `c`:
   `∫_{radial} ω_j = −coefficientPrimitive a₀ 0 r + coefficientPrimitive a₀ 1 r = regularCrossingLimit`
   (`FayCrossingAsymptotics`), and `∫_c ω_j` equals the chord realization of `c`. This is exactly the
   `LiftBilinearMarked` identity. No lattice ambiguity appears, because no path is chosen anywhere:
   the class of `c` relative to `mF` is encoded by the support condition.

**Needed hypothesis:** `mF`'s loops avoid the radial segments `[0, r]` of the reserved charts (§7.1).
`LiftBilinearMarked` should take this, plus `Hodge (stepFib L T m)`, as hypotheses. Both are available
in the tower: the first from the strengthened avoidance fields, the second from §3.

## 6. Lean lemma list

Namespaces are abbreviated. Exists = present in the repository. New = to be built.

| # | Lemma / definition (signature sketch) | Status | Size |
|---|---|---|---|
| E1 | `formWedge_dForm_eq_zero (P) (hφ : ChartSmooth S φ) β (hβ : β.IsClosedForm) : formWedge S P (dForm φ hφ) β = 0` | exists (`WedgeIntegral`) | — |
| E2 | `formWedge_realPartForm P f g : formWedge … (Re f) (Re g) = (formInner S P f g).im` | exists | — |
| E3 | `isRealAreaMatrix_of_im`, `IsRealAreaMatrix`, `SmoothRealForm.comb`, `chainPeriod_comb` | exists (`LoopAreaAnalytic`) | — |
| E4 | `sum_period_sub_re_chainIntegral_eq_zero` (exact forms have zero loop periods) | exists (`DolbeaultReduction`) | — |
| E5 | `eq_zero_of_re_loopPeriods`, `rePotential_*`, `ModPotential`, `exists_modPotential` | exists (`MarkingExistenceLattice`, `CupPotential`, `CupTorusPrimitive`) | — |
| E6 | `ChordLoop`, `ChartSeg`, `Fs_contDiffAt`, `Fs_ne_zero`, `Jform`, `Rform`, `exp_Lperiod_loop`, `thetaK_integral`, `formWedge_J_add_R`, `formWedge_Jform` (under Hodge), `chordRealizable` | exists (`Chord*`) | — |
| E7 | `stepFib_genus`, `levelAnalytic_iff`, `levelAnalytic_of_transform` | exists (`TowerFay2Analytic`) | — |
| S1 | `SmoothExactRel S γ`; `rePeriodMap_injective`; **`hodgeDecompositionExistsSmooth_of_smoothExactRel (γ : κ → ChartLoop S) (hS1 : SmoothExactRel S γ) (hcard : card κ = 2 * genus S) : HodgeDecompositionExistsSmooth S`** | **proved (spike 1)** | 0.1k |
| N1 | `smoothExactRel_of_hodge (m : SymplecticMarking S κ) (hH : Hodge S) : SmoothExactRel S (marking loops)` | new | 0.15k |
| N2 | `formWedge_Jform'` (Hodge-free: `Rform = dForm (log ‖Fs‖)`) and `formWedge_Jform_closed (hH) β : formWedge P Γ.Jform β = 2π · Γ.realPeriod β` | new | 0.3k |
| N3 | planar Poincaré: `exists_primitive_rectConvex`, `exists_primitive_annulus (α) (hclosed) (hper : ∮ α = 0)` for `C^∞` covector fields | new | 0.5k |
| N4 | cutoffs on the fibre: `neckBump`, `dFormLoc` (d of a function locally constant outside a compact set in a chart, extended by `0`), with periods and `ModPotential` | new | 0.4k |
| N5 | transfer: `SmoothRealForm.descend` (X→L, for forms vanishing on the band) and `SmoothRealForm.ascend` (L→X, for forms vanishing on `|z|,|u| ≤ 1`), with chain-period and `formWedge` compatibility | new | 1.0k |
| N6 | **`smoothExact_fibre : SmoothExactRel L.S (mB loops) → SmoothExactRel (stepFib L T m) (Codex loops)`** (eventually in `m`, given `NeckClosing`, `ClosurePeriods`) | new | 0.5k |
| N7 | base: `smoothExactRel_torus` for `torusLevel r` | new | 0.7k |
| N8 | `periodMarking_of_dualBasis (hS1) (ζ) (hdual) (hcup : cup = J) (hint : ∀ y, ModPotential (ζ y))` | new | 0.5k |
| N9 | neck dual `η` with periods and Poincaré-dual identity `∫ η ∧ β = ±∫_core β` | new | 0.4k |
| N10 | `chordRealizable_near (γ : ChartLoop S) (U : Set M) (hU : IsOpen U) (himg : image γ ⊆ U) : ∃ Γ, Γ.chordPeriodL = chainIntegral S γ ∧ chord supports ⊆ U` (adapt `ChordRealize`); open-path version | new | 0.5k |
| N11 | closed chord loop `Γ` for `bNew` (exterior chords plus the neck chord `[τ/r, r]`); `ν`; periods; core period `±1` | new | 0.4k |
| N12 | dual basis on `X` and cup matrix `= J` (§4.3) | new | 0.6k |
| N13 | **`levelAnalytic_of_hodge`**: eventually (α′) ∧ (β′) ∧ (γ′) for every `TowerFay3` level | new (assembly) | 0.2k |
| N14 | chord **path** to poles: `F_c` zero/pole orders, removability of `ρ` and `ρ₂`, `∂̄`-pairing for paths | new | 0.6k |
| N15 | **`liftBilinearMarked_of_hodge`** (exact R2, §5), including `regularCrossingLimit` matching | new | 0.4k |
| N16 | data: `TowerFay3 := TowerFay2 + hodge : HodgeDecompositionExistsSmooth L.S + avoidance fields`; restate `LevelAnalytic2` with `LevelLatticePeriods` (only lattice periods are consumed: `stepInput` calls `levelLatticePeriods_of`); propagate `hodge` and avoidance in `next2` | new / refactor | 0.5k |

Total ≈ 7.6k new lines. Rough calendar: 3–5 weeks of focused work.

The critical path is N3 → N5 → N6 (with S1) → N8/N12 → N13. N10/N11 and N14/N15 can run in
parallel, since they reuse theta's chord files.

## 7. Risks

1. **Hypothesis gap (correctness, high).** Old loops are only exterior, and `arcB` avoids only the
   radial segments `[0, r)` of its own pair and lies in the exteriors of the reserved pairs. For the
   statements to hold, and for `StepRestrict` / `StepArcProps` to propagate, require:
   - (i) `T.mB` loops avoid the radial segments `[0,1)` (in both charts) of the base pair and of every
     reserved pair;
   - (ii) `arcB` and the `arcR k` avoid the radial segments of the *other* pairs.

   At the next level the new core lies in the old neck, which is disjoint from the reserved charts.
   The new `b_new` is the arc plus the neck, so it satisfies (i) by (ii). The torus base should
   satisfy both (`TowerTorusArcPackage` already proves the analogous `pairSources` disjointness).
   Without this, `LevelAnalytic2` and `LiftBilinearMarked` can be false.
2. **Transfer bookkeeping (N5) (medium).** This is the bulk of the cost. It moves forms between
   `openAtlas`/`plumbingDifferentialAtlas` charts and the base charts, and proves `formWedge`
   compatibility under change of partition (`PartitionIndependence`).
3. **Near chord realization (N10) (medium).** `chordRealizable` subdivides by Lebesgue numbers. The
   near version only needs the cover discs to lie in `U`, which works since the image is compact and
   `U` is open. The neck chord's cutoff must stay in the annulus. This is fine since `τ > 0` is real,
   so the segment `[τ/r, r]` lies on the positive axis.
4. **Signs and orientation (low–medium).** The sign of the 2×2 new block. Cross-check against pair 0
   (`planar_bilinear`, `planar_area_self`).
5. **Singular forms in §5 (medium).** All integrals are of smooth forms (`ρ`, `ρ₂`, the compactly
   supported `∂̄` term). Removability needs the local `ord` structure of `F_c` at the poles (theta's
   `E_local_form`) and the local form of the seed (`seed_first`, `seed_second`).
6. **`IsRealAreaMatrix` conventions (low).** It is stated for `Fin n`-indexed functionals; it must be
   reindexed to `K` and matched with `PeriodMarking`'s `symplPair`.

## 8. Spike

`RequestProject/Jorgenson/Degeneration/TowerIntersectionSpike1.lean` (namespace
`ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike`) contains:

- `SmoothExactRel S γ` ((S1) relative to a family of chart loops);
- `rePeriodMap γ` and `rePeriodMap_injective` ((S1) makes the real period map injective);
- `rePeriodMap_surjective` (by dimension, `card κ = 2 · genus S`);
- **`hodgeDecompositionExistsSmooth_of_smoothExactRel`**.

`#print axioms`: `[propext, Classical.choice, Quot.sound]`. There is no `sorry`, `axiom` or
`local notation`. This confirms that the endgame "(S1) on the fibre ⟹ Hodge on the fibre" is cheap
on the existing theta API. So propagating the Hodge input reduces to the geometric gluing N3–N6, and
needs no elliptic theory.
