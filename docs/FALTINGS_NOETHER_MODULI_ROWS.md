# Faltings 1984 §6 (pp. 412–416): moduli rows N05, N06, N07, N12, N13 (node geometry)

Shared coordination file for the two Deligne-session workers. Each worker edits only its own
sections. Status words: **proved** (Lean, receipted, axioms ⊆ [propext, Classical.choice,
Quot.sound]), **open** (not proved; what remains is listed). A theorem with explicit premises
is proved *relative to those premises*; every such premise is listed as open below.

Row definitions: `FRR_ROADMAP_NOETHER.md` and
`docs/FALTINGS_1984_POST_RR_ALL_ASSERTIONS_2026-10-11.md` on `claude/gifted-allen-66nogn`;
analysis in `M9M_PROBE.md` there.

---

## N05, N06 (Koecher principle, boundary codimension) — worker wK

All files: `RequestProject/Siegel/*.lean` (24 modules, namespace `ArithCoh.Siegel`; the two
consumer theorems are in `ArithCoh.Faltings.Noether`). Receipts:
`verification/universal_weierstrass/RECEIPT_2026-10-31_KoecherK1.txt` (infrastructure, analytic
core, genus one) and `…/RECEIPT_2026-10-31_KoecherK2.txt` (all 24 modules, rows complete).
Audits: `Verification/DeligneKoecherK1Audit.lean`, `Verification/DeligneKoecherK2Audit.lean`.

### K0. Target (pinned from the consumer)

Consumer: `rr/FaltingsIfaceModuli.lean` on `claude/gifted-allen-66nogn`, commit `2bd4baeb4`.
`H_g = faltingsModuliSiegelSpace g = {Z | IsSiegel (Matrix.of Z)}` (symmetric, `Im Z > 0`, in the
coordinates `Fin g → Fin g → ℂ`); `Γ(2) = faltingsModuliGammaTwo g = {γ ∈ Sp_{2g}(ℤ) | γ ≡ 1 mod 2}`;
action `(AZ+B)(CZ+D)⁻¹`; holomorphy is `DifferentiableOn ℂ f H_g` (within-derivative, `H_g` not open).
* **N05** `FaltingsModuliKoecherBounded g`: `2 ≤ g`, `f` holomorphic on `H_g`, `f(γZ) = f(Z)` for
  `γ ∈ Γ(2)` ⇒ `‖f‖` bounded on `{Z ∈ H_g | Im Z - 1 ⪰ 0}`.
* **N06** `FaltingsModuliUnitConstant g`: `2 ≤ g`, `f` holomorphic and zero-free on `H_g`,
  `‖f(γZ)‖ = ‖f(Z)‖` for `γ ∈ Γ(2)` ⇒ `f` constant on `H_g`.

Consumed once, at N09 (p. 414): the θ/Ω isometry is a constant times an algebraic one, i.e. a
zero-free holomorphic function on the theta cover with unitary multipliers is constant.

### K1. Status: **proved** (both rows, in the consumer's exact form)

| row | Lean name | file | statement |
|---|---|---|---|
| N05 | `ArithCoh.Faltings.Noether.faltingsModuliKoecherBounded_proof` | `KoecherFaltingsModuli.lean` | `FaltingsModuliKoecherBounded g` verbatim, with the three consumer definitions replaced by verbatim copies `koecherFMSiegelSpace`, `koecherFMGammaTwo`, `koecherFMSiegelAct` |
| N06 | `ArithCoh.Faltings.Noether.faltingsModuliUnitConstant_proof` | same | `FaltingsModuliUnitConstant g` verbatim, same substitution |

Axioms: `[propext, Classical.choice, Quot.sound]`; source scan clean (receipt K2).
**Import check**: `Verification/DeligneKoecherK2Audit.lean` re-declares the consumer's
`IsSiegel`, `faltingsModuliSiegelSpace`, `faltingsModuliGammaTwo`, `faltingsModuliSiegelAct`,
`FaltingsModuliKoecherBounded`, `FaltingsModuliUnitConstant` verbatim (audit-only namespace) and
proves `FaltingsModuliKoecherBounded g` / `FaltingsModuliUnitConstant g` by the bare terms
`faltingsModuliKoecherBounded_proof g` / `faltingsModuliUnitConstant_proof g` (definitional match,
exit 0). The consumer can therefore close its rows with `exact`.

Core theorem: `ArithCoh.Siegel.siegel_koecher_const` (`KoecherMain.lean`): for `g ≥ 2`, `N > 0`,
`f` holomorphic on `𝔥_g` (`SiegelHolo`) and invariant under `Γ_g(N)` up to unimodular constants
(`IsSiegelMultInv N f`: `∀ M ∈ Γ_g(N), ∃ c, ‖c‖ = 1 ∧ f(M·Z) = c f(Z)`), `f` is constant on `𝔥_g`.
N05 follows (constant ⇒ bounded; multipliers 1). N06 follows via `siegel_ratio_const`
(`‖f∘M‖ = ‖f‖`, `f` zero-free ⇒ `f∘M = c f`, `‖c‖ = 1`; maximum modulus on complex lines).

### K2. Proof route (all steps proved)

1. **Siegel action** (`SiegelSpace`, `SiegelAction`, `SiegelGamma`): for `M ∈ Sp_{2g}(ℝ)`,
   `det(CZ+D) ≠ 0` and `M·Z ∈ 𝔥_g` (`siegelAct_mem`), composition law (`siegelAct_mul`),
   conjugation `P Γ_g(ND²) P⁻¹ ⊆ Γ_g(N)` for `D`-integral `P` (`siegel_conj_gamma`).
2. **Holomorphy** (`SiegelHolo`): action holomorphic via adjugate; compositions stay holomorphic.
3. **One-variable Fourier** (`KoecherFourier*`): height-independence of coefficients (Cauchy on
   rectangles), Fourier uniqueness on `AddCircle`, boundedness at `i∞` when negative coefficients
   vanish.
4. **Koecher's vanishing** (`Koecher2Var*`, `KoecherTwoVar`): on the genus-2 slice
   `(z,w) ↦ f(koecherZ i j z w)` the unipotent `1 + nN E_{ij}` maps the `(k,l)` coefficient to
   `(k, l-2knN)` with factor `exp(2π(k m² - l m)/N)`; with height independence in both variables
   (Fubini) this forces coefficients with `k < 0` to vanish, so `τ ↦ f(base τ)` is bounded on
   `Im τ ≥ 1` (`koecher_base`). This is the analytic content of N05 ("boundary of codim g ≥ 2"):
   no growth condition at the cusp is assumed.
5. **Multipliers on translations are roots of unity** (`SiegelPeriodic`): commutator relations of
   unipotents force them; `2N³` is a true period. (Multipliers on other elements are arbitrary
   unimodular constants; only their modulus is used.)
6. **Genus one, modulus-invariant** (`KoecherGenusOne.koecher_genusOne_const`): `h` holomorphic on
   `ℍ`, `‖h∘γ‖ = ‖h‖` for `γ ∈ Γ(M)`, each `h∘σ` periodic and bounded at `i∞` ⇒ `h` constant
   (cusp functions, `exists_one_half_le_im_smul`, finitely many cosets, maximum modulus).
7. **Rational curves** (`KoecherCurve.siegel_curve_const`): `τ ↦ f(P·base τ)` is constant for
   `D`-integral symplectic `P` (step 6 with `H σ = f ∘ (Pι(σ)) ∘ base`, step 4 for each cusp).
8. **Density** (`SiegelRational`, `KoecherDensity`): rational `(A, X)` dense in `det A ≠ 0`, `f`
   continuous ⇒ `f(A base(t) Aᵀ + X + Xᵀ) = f(A (i·1) Aᵀ + X + Xᵀ)` for all real data.
9. **Global** (`KoecherGlobalMoves`, `KoecherMain`): spectral theorem twice (for `Im Z` and for
   `A⁻¹ (Re Z) A⁻ᵀ`) reduces every `Z` to `i·1`.

### K3. Genus one (the analogue of N06), **proved**

* `ArithCoh.Siegel.siegelG1_levelOne_const` (`KoecherLevelOne.lean`): from Mathlib's
  `ModularFormClass.levelOne_weight_zero_const` — an `SL(2,ℤ)`-invariant holomorphic `h` on `ℍ`
  bounded at `i∞` is constant.
* `ArithCoh.Siegel.siegelG1_const`: the same for any finite-index `Γ ⊆ SL(2,ℤ)`, bounded at all
  cusps (`ModularForm.eq_const_of_weight_zero`).
* `koecher_genusOne_const` (step 6) is the modulus-invariant version.
In genus one boundedness at the cusps is a genuine hypothesis: `exp ∘ j` is holomorphic,
zero-free, `SL(2,ℤ)`-invariant and not constant, and Siegel units give zero-free modulus-invariant
non-constant functions at level `Γ(N)`. Hence `g ≥ 2` in N05/N06.

### K4. What remains open

* Nothing for the consumed forms of N05 and N06.
* Not proved, and **not consumed** by the interface: the literal geometric statements
  "the Satake compactification of `A_g(ℂ)` adds an analytic set of codimension `g`" (N05 as
  printed) and "an analytic isomorphism of algebraic line bundles on `A_g` is a constant times an
  algebraic one" via GAGA/Hartogs (N06 as printed). The tree has no `A_g`, no Satake
  compactification and no GAGA; the interface replaced them by the Siegel-space statements above,
  which are what the consumer uses (S3–S4 of M9M_PROBE.md).
* Merge note: this file was created on branch `wK` from `wN` commit `677658fd4`; on rebase take
  `wN`'s version and replace only this section.

---

## N07 — theta-divisor and theta-characteristic covers (worker wN)

### N07-F2: the finite fibre (proved)

Statement (fibre of `P → M_g` and of `Q → A_g` as a set with its `Sp(2g)`-action):
the quadratic refinements `q(u+v) = q(u) + q(v) + ω(u,v)` of the Weil form `ω` on
`𝔽₂^{2g} = (Fin g → ZMod 2)²` are exactly the forms `q_{[a;b]}(x,x') = Σ xᵢx'ᵢ + aᵢx'ᵢ + bᵢxᵢ`;
there are `2^{2g}` of them; the Arf invariant (sign of the Gauss sum `Σ(−1)^q = ±2^g`) of
`q_{[a;b]}` is `a·b`; for `g ≥ 1` there are `2^{g−1}(2^g+1)` even and `2^{g−1}(2^g−1)` odd
ones; an even (odd) form has `2^{g−1}(2^g ± 1)` zeros; `Sp(2g, 𝔽₂)` (Mathlib's
`Matrix.symplecticGroup (Fin g) (ZMod 2)`) acts by `q ↦ q ∘ A`, preserving parity.

| Lean name | file |
|---|---|
| `thetaRefinementEquiv`, `card_thetaRefinement` | RequestProject/Deligne/Noether/ThetaRefinementF2.lean |
| `gaussSum_charForm`, `gaussSum_refinement`, `thetaParity_charForm`, `thetaParity_eq_dot`, `two_mul_card_zeros`, `two_mul_card_even_char`, `two_mul_card_odd_char` | RequestProject/Deligne/Noether/ThetaParityF2.lean |
| `card_even_thetaRefinement`, `card_odd_thetaRefinement`, `isThetaRefinement_comp`, `thetaParity_comp_equiv` | RequestProject/Deligne/Noether/ThetaCountF2.lean |
| `f2Symp_eq_J`, `f2Symp_matAct`, `f2SpEquiv`, `thetaRefinement_sp` | RequestProject/Deligne/Noether/ThetaSymplecticF2.lean |

Namespace `ArithCoh.Deligne.Noether`. Receipt:
`verification/universal_weierstrass/RECEIPT_2026-10-31_N07F2_theta_characteristics.txt`,
audit `Verification/DeligneN07F2Audit.lean` (19 declarations, all
[propext, Classical.choice, Quot.sound]).

Link to the Θ lane: `F2Char g` is definitionally the carrier of `ArithCoh.Theta.HalfChar (Fin g)`
(on `claude/gifted-allen-66nogn`), and `f2Dot c.1 c.2 = (HalfChar.dot c : ZMod 2)`; so
`thetaParity_charForm` says the Arf parity of `q_c` is the parity of `θ[c]` in
`HalfChar.theta_neg`. (The adapter lemma is not written, because the two branches do not yet
share a build; it is a one-line cast lemma once they do.)

### N07-HP: half periods (proved)

Statement: for `Ω` with `Im Ω` positive definite (`(Ω.map Complex.im).PosDef`):
`r + Ωs = 0` (r, s real) ⇒ `r = s = 0`; for every `z` with `2z ∈ Λ_Ω = ℤ^g + Ωℤ^g` there is a
unique `[a;b] ∈ F2Char g` with `z − ½(b + Ωa) ∈ Λ_Ω`; and
`½(b+Ωa) + ½(b'+Ωa') − ½((b+b') + Ω(a+a')) ∈ Λ_Ω`.

| Lean name | file |
|---|---|
| `realC_add_mulVec_eq_zero`, `halfPeriod_two_smul`, `halfPeriod_injective`, `halfPeriod_exists`, `halfPeriod_existsUnique`, `halfPeriod_add` | RequestProject/Deligne/Noether/HalfPeriods.lean |

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N07HP_half_periods.txt`, audit
`Verification/DeligneN07HalfPeriodsAudit.lean` (6 declarations, all [propext, Classical.choice, Quot.sound]).

### N07-C: consumer shape and curve-side torsor (proved)

* **Consumer shape** `ArithCoh.Faltings.Noether.FaltingsModuliThetaCharacteristics g`
  (rr/FaltingsIfaceModuli.lean, gifted-allen 2bd4baeb4) is proved as
  `faltingsModuliThetaCharacteristics_proof` (RequestProject/Deligne/Noether/ThetaCharIface.lean),
  stated with `HalfChar (Fin g)` and `HalfChar.dot` unfolded (`HalfChar` is an `abbrev`, `dot` a
  plain def), so the consumer closes the Prop by `faltingsModuliThetaCharacteristics_proof g`
  (definitional unfolding). **N07 pointwise row: proved.**
* **Curve side, algebraic** (RequestProject/Deligne/Noether/ThetaTorsorP1.lean), for any
  `C : P1Cover R`: sections of `L_u` (`sec`), `L_u ≅ L_{u ρ₀α ρ₁β}` (`secEquiv`),
  `L_u ⊗ L_v → L_{uv}` (`secMul_mem`); `PicCT C = A₀₁ˣ / ⟨ρ₀A₀ˣ, ρ₁A₁ˣ⟩`; theta characteristics
  `thetaChars C w = {σ | σ² = [w]}` are a torsor under `PicCT C [2]` (`thetaTorsor`); an actual
  `s` with `s·s = w` is one (`thetaChar_of_sq`; e.g. `hyp_theta_odd` for odd genus).

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N07C_iface_torsor.txt`, audit
`Verification/DeligneN07CurveAudit.lean` (8 declarations; axioms ⊆ [propext, Classical.choice, Quot.sound]).

Still open on the curve side: `secEquiv` is on global sections, not yet an isomorphism of the
`CBun` bundles `C.L u`.

**Correction (wN, 2026-10-31): `PicCT C [2] ≅ 𝔽₂^{2g}` is false in general and is withdrawn as
a target.** `PicCT C = A₀₁ˣ/⟨ρ₀A₀ˣ, ρ₁A₁ˣ⟩` only sees line bundles trivial on *both* charts
`X∖π⁻¹(∞)` and `X∖π⁻¹(0)`. For a generic genus-2 curve `y² = f(x)`, `deg f = 5`, over `ℂ`:
`A₀ˣ = A₁ˣ = ℂˣ` (a unit of `A₁` has divisor supported on `π⁻¹(0) = {P₊,P₋}`, and `P₊ − P₋` is
not torsion), `A₀₁ˣ = ℂˣ × x^ℤ`, so `PicCT ≅ ℤ` and `PicCT[2] = 0 ≠ 𝔽₂⁴`. The classes
`P_i − ∞` of Weierstrass points are nontrivial on the chart `A₀` (`Pic(A₀) ≅ J`). The count
`J[2] ≅ 𝔽₂^{2g}` needs all of `Pic⁰`, i.e. bundles not trivial on the charts (D3c-2 / a
Picard functor); it stays inside N07-pt (curve side) below.

### N07 — what remains open

1. **N07-pt (curve side).** For a compact Riemann surface X: theta characteristics
   (L with L² ≅ K_X) form a torsor under J(X)[2] ≅ 𝔽₂^{2g}, and `L ↦ (α ↦ h⁰(L⊗α) + h⁰(L) mod 2)`
   is a bijection onto the quadratic refinements of the Weil pairing (Atiyah, Mumford,
   Johnson), with parity `h⁰(L) mod 2`. Needs: Jacobian, Weil pairing on J[2], Mumford's
   parity-invariance theorem. Nothing in the tree. **Open.**
2. **N07-pt (ppav side).** *Proved part* (below, N07-HP): half periods of `ℂ^g/Λ_Ω` mod `Λ_Ω`
   ↔ `F2Char g`, additively; `2^{2g}` classes. *Open part:* "a translate `Θ + c` is symmetric
   iff `2c ∈ Λ_Ω`" (needs that Θ has trivial translation stabilizer, i.e. ampleness /
   irreducibility of Θ), and "`div θ[a;b] = Θ + ½(b + Ωa)`" (the Θ lane has
   `thetaChar_eq_shift` on `claude/gifted-allen-66nogn`; adapter not yet written because the
   branches do not share a build).
3. **Riemann's theorem** `Θ = W_{g−1} + κ` identifying (1) and (2) fibrewise — Θ lane T10/T11.
   **Open.**
4. **The covers and the cartesian square over ℤ[1/2].** Algebraic stacks `Q → A_g`,
   `P → M_g`, finite étale of degree `2^{2g}` over ℤ[1/2], Torelli map, cartesian square.
   No stacks, A_g, M_g in Mathlib or any branch (M9M_PROBE §3). **Open, research-scale.**
   The finite combinatorics above is the fibre of these covers.

---

## N13 — one-node geometry (node part; worker wN)

The theta/spin part of N13 (generic vanishing of spin cohomology) belongs to the Θ session.

### N13-node (proved, relative to the listed intersection-theory premises)

Setting: regular model, special fibre `F = Y + Z`, `Y ∩ Z = {p}` a node with local branch
equations `x, y`, `𝔪_p = (x, y)`, `π = x·y` (`Ô_p ≅ Λ[[x,y]]/(xy − π)`, thickness one).

| statement | Lean name | file |
|---|---|---|
| `(Y·Z)_p = ℓ_{O_p}(O_p/(x,y)) = 1` when `(x,y)` is maximal | `node_localIntersection_eq_one` | RequestProject/Deligne/Noether/NodeGeometry.lean |
| `ord_Y(π) = ord_Z(π) = 1` (for `ord_Y x = 1`, `ord_Y y = 0`, sym.), i.e. `div π = Y + Z` | `node_fibreMultiplicity` | same |
| `Y·F = Z·F = 0`, `Y·Z = 1` ⇒ `Y² = Z² = −1` on `IntersectionPairing` | `node_selfIntersection` | same |
| the same with `Y·Z` given as the local length at the single node | `node_geometry_of_local` | same |
| the component matrix with multiplicities `(1,1)` and `M₀₁ = 1` is `!![-1,1;1,-1]` | `nodeMatrix_unique` | same |
| Theorem 4(a) (`fibreIntersection_zero_iff_multiple_of_full_fibre`) applies: radical = `ℝ·F` | `nodeMatrix_radical`, `nodeMatrix_reachable` | same |

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13N12_node.txt`, audit
`Verification/DeligneN13N12NodeAudit.lean` (11 declarations, all [propext, Classical.choice, Quot.sound]).

Model node (non-vacuity of the local premise): in `k[x,y]`, `(x,y) = ker(constantCoeff)` is
maximal and `ℓ(k[x,y]/(x,y)) = 1` — `span_X01_eq_ker`, `modelNode_localIntersection`,
RequestProject/Deligne/Noether/NodeModel.lean; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_N13M_model_node.txt`, audit
`Verification/DeligneN13ModelAudit.lean` (2 declarations, [propext, Classical.choice, Quot.sound]).

### N13-L: local algebra at a rational ordinary double point (proved)

Statements (all for a Noetherian local **domain** `A`; the surface stalks are domains since
`X` is integral):

| statement | Lean name | file |
|---|---|---|
| Noetherian local, `𝔪 = (t)`, `dim ≥ 1` ⇒ domain, `t ≠ 0` | `isDomain_of_maximalIdeal_span_singleton` | RequestProject/Deligne/Noether/Regular2Gr.lean |
| `𝔪 = (x,y)`, `dim A = 2` ⇒ `A/(x)` domain with `ȳ ≠ 0` (`b y^m ∈ (x) ⇒ b ∈ (x)`) | `quot_cancel_of_regular2` | same |
| `spanFinrank 𝔪 = 2` ⇒ `𝔪 = (x,y)`, `x, y ≠ 0` | `exists_regular2_params` | same |
| `(x,y)^{n+1} ⊆ x(x,y)^n + (y^{n+1})`; `(x,y)^d` spanned by `xⁱy^{d−i}` | `pow_succ_le_span_mul_sup`, `exists_form_of_mem_pow` | same |
| colon: `x w ∈ 𝔪^{n+1} ⇒ w ∈ 𝔪^n` | `mem_pow_of_mul_mem_pow_succ` | same |
| **`gr_𝔪 A ≅ κ[X,Y]`** (degreewise: `Σ aᵢxⁱy^{d−i} ∈ 𝔪^{d+1} ⇒ all aᵢ ∈ 𝔪`; with the spanning lemma, `κ^{d+1} ≅ 𝔪^d/𝔪^{d+1}`) | `coeff_mem_of_form_mem_pow_succ` | same |
| `0 → κ^{d+1} → A/𝔪^{d+1} → A/𝔪^d → 0` exact (`formMap`); **`ℓ(A/𝔪^n) = n(n+1)/2`** | `length_pow_succ`, `length_quot_pow` | RequestProject/Deligne/Noether/Regular2Length.lean |
| `φ : A ↠ R`: `ℓ_A(M) = ℓ_R(M)`; `φ(𝔪_A) = 𝔪_R`; `ℓ_R(R/𝔪_R^k) = ℓ_A(A/(𝔪_A^k + ker φ))` | `length_compHom_of_surjective`, `map_maximalIdeal_of_surjective`, `length_quot_maximalIdeal_pow_of_surjective` | RequestProject/Deligne/Noether/LocalLengthTransfer.lean |
| `OrdinaryDoublePointLocal` = consumer's `FaltingsModuliOrdinaryDoublePoint` (verbatim body; adapter is `Iff.rfl`) | `OrdinaryDoublePointLocal` | RequestProject/Deligne/Noether/NodeODP.lean |
| regular dim 2, `A/(π)` an ODP, `π = u f h`, `f,h ∈ 𝔪` ⇒ `u` unit, **`𝔪 = (f,h)`**, `ℓ(A/((f)+(h))) = 1` | `node_presentation_of_odp` | same |
| distinct height-one primes `P = (f)`, `Q = (h)` ∋ `π` ⇒ `P + Q = 𝔪`, `ℓ(A/(P+Q)) = 1`, `π = u f h` | `node_localLength_of_odp` | RequestProject/Deligne/Noether/NodeODPBranches.lean |

Proof of the ODP step: `ℓ(A/𝔪³) = 6` vs `ℓ(R/𝔪_R³) = 5` gives `π ∉ 𝔪³`, so `u` is a unit and
`f, h ∉ 𝔪²`; if `h ≡ γ f mod 𝔪²` then `f² ∈ 𝔪³ + (π)`, and the reduced tangent cone (`n = 1`)
gives `f ∈ 𝔪²`. Only the `n = 2` length and the `n = 1` tangent-cone clause of the ODP are used.
The principal generators `P = (f)`, `Q = (h)` are supplied on the consumer branch by
`ArithCoh.Faltings.Calculus.local_heightOne_principal_of_regular_dim_le_two`.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13L_regular2_odp.txt`, audit
`Verification/DeligneN13LAudit.lean` (24 declarations, all ⊆ [propext, Classical.choice, Quot.sound]).
This closes open premise 3 below (the local presentation), modulo the scheme-side bridge
"stalk of the fibre at x ≅ O_{X,x}/(π)" (open, item 5 below).

### N13-FC: fibre connectedness, end steps (proved)

| statement | Lean name | file |
|---|---|---|
| `S` preconnected, covered by finitely many nonempty closed `Z i ⊆ S` ⇒ any `i, j` joined by a chain of distinct indices with `Z a ∩ Z b ≠ ∅` | `chain_of_isPreconnected` | RequestProject/Deligne/Noether/FibreChain.lean |
| a finite `R`-subalgebra of `Frac R` (`R` integrally closed) is `R` | `subalgebra_eq_bot_of_finite` | same |

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13FC_fibre_chain.txt`, audit
`Verification/DeligneN13FCAudit.lean` (2 declarations, [propext, Classical.choice, Quot.sound]).

### N13-ZF: connected closed fibres, scheme level (proved, relative to `Γ(X,𝒪_X) ↪ K`)

Steps G1–G5 are done. `cech_fibre_not_split` is applied to the actual Čech complex of `𝒪_X` on a
finite affine cover.

| statement | Lean name | file |
|---|---|---|
| (G1) restriction `Γ(W) → Γ(W')` as an `R`-algebra map; the two maps to `Uᵢ ∩ Uⱼ` | `resAlg`, `coverRestrL`, `coverRestrR` | RequestProject/Deligne/Noether/CechCoverRings.lean |
| (G2) `ker cechRingD0 = R` if the cover covers `X` and `Γ(X,⊤)` comes from `R` (gluing) | `cech_H0_of_global` | same |
| (G5) `fromSpec ≫ f = Spec(R → Γ(U))`; `f(fromSpec P) = P ∩ R`; `fromSpec` commutes with restriction | `eq_toSpecΓ_comp`, `fromSpec_comp_structure`, `fromSpec_over`, `comap_res_fromSpec` | same |
| `cechRingD0 = −coordD0` for the tautological frames `unitFrame` of `𝒪_X` (transition functions 1) | `cechRingD0_eq_neg_coordD0`, `cechRingD0_mem` | RequestProject/Deligne/Noether/CechCoverH1.lean |
| (G3) the cocycles `cechO1Z` are `π`-saturated (no `π`-torsion on triple overlaps; from flatness over a domain + separatedness) | `cechO1Z_saturated`, `cechO1Z_saturated_of_flat` | same |
| (G4) the frames identify the actual cocycles `RZ1` with `cechO1Z` and `TwoTermH1 (cechComplexR)` with `cechO1Z / d(C⁰)`; Noetherian for `X ⊂ ℙᴺ_R` | `mem_RZ1_iff_frame`, `cechO1Z_equiv`, `cechO1Z_equiv_comp`, `cechO1Z_quot_equiv`, `cechO1Z_quot_noetherian` | same |
| `R` Noetherian domain of dim ≤ 1, `π ≠ 0`: `V(π) ∖ {𝔭}` is closed (`R/π` is Artinian) | `isClosed_zeroLocus_diff_singleton` | RequestProject/Deligne/Noether/ZariskiFibre.lean |
| **`X` separated and flat over `R`, Noetherian `H¹(𝔘, 𝒪)`, `Γ(X,𝒪_X) = R` ⇒ `f⁻¹(𝔭)` is preconnected for every `𝔭 ≠ 0`** | `fibre_isPreconnected_of_cech` | same |
| the same for `X ⊂ ℙᴺ_R` closed and flat | `fibre_isPreconnected_of_projective` | same |
| `Γ(X,𝒪_X) ↪ ker(cechComplexR)`; **`Γ(X,𝒪_X)` is a finite `R`-module** for `X ⊂ ℙᴺ_R` | `globalToC0_mem`, `globalToCech_injective`, `global_finite` | RequestProject/Deligne/Noether/GlobalSections.lean |
| a finite `R`-algebra with an injective `R`-algebra map to `Frac R` (`R` integrally closed) is `R` | `eq_algebraMap_of_finite_of_embedding` | same |
| **`X ⊂ ℙᴺ_R` closed and flat, `R` Noetherian, integrally closed, dim ≤ 1 (e.g. `𝓞_K`), and an injective `R`-algebra map `Γ(X,𝒪_X) → K`: every closed fibre is preconnected** | `fibre_isPreconnected_of_generic` | same |
| a quasi-compact scheme has a `FiniteAffineCover` | `exists_finiteAffineCover` | same |

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13ZF_zariski_fibres.txt`, audit
`Verification/DeligneN13ZFAudit.lean` (27 declarations, all [propext, Classical.choice, Quot.sound],
source scan clean).

### N13-GI: `H⁰(X_K, 𝒪) = K` from geometric irreducibility; connected fibres (proved)

| statement | Lean name | file |
|---|---|---|
| `T/K` finite, `T ⊗[K] T` a domain ⇒ `[T:K] = 1` | `finrank_eq_one_of_isDomain_tensor` | RequestProject/Deligne/Noether/GenericDegree.lean |
| `T/K` finite separable, `Spec(T ⊗[K] T)` irreducible ⇒ `T ⊗[K] T` domain (reduced: formally unramified) | `isDomain_tensor_of_irreducible` | same |
| **`g : Y → Spec K` geometrically irreducible, `g = (Y ↠ Spec T) ≫ (Spec T → Spec K)`, `T/K` finite separable ⇒ `[T:K] = 1`** (base change along `Spec T → Spec K`, cartesian pasting, `Y_T ↠ Spec(T⊗T)`) | `finrank_eq_one_of_geometricallyIrreducible` | same |
| a point of `X` over `(0)` ⇒ `R → Γ(X,𝒪_X)` injective | `algebraMap_ΓR_injective_of_generic` | RequestProject/Deligne/Noether/GenericSections.lean |
| `A ⊇ R` domain ⇒ `K ⊗[R] A` domain, `A ↪ K ⊗[R] A` (localization) | `tensor_frac_injective_isDomain` | same |
| **`X` integral, `Γ(X,𝒪)` finite over `R`, `char K = 0`, generic fibre geometrically irreducible ⇒ injective `R`-algebra map `Γ(X,𝒪_X) → K`** | `exists_injective_global_toFrac` | same |
| geometrically irreducible generic fibre ⇒ some `x` with `f x = (0)` | `exists_mem_generic_of_geometricallyIrreducible` | same |
| **`X ⊂ ℙᴺ_R` closed, integral, flat; `R` Noetherian, integrally closed, dim ≤ 1, `char K = 0`; generic fibre geometrically irreducible ⇒ every fibre over `𝔭 ≠ 0` is connected** (nonempty: proper + dominant) | `fibre_isConnected_of_geometricallyIrreducible` | same |
| the same for `C : ProjectiveFlatRelativeCurve K`, `IsIntegral C.X`, `GeometricallyIrreducible (pullback.snd C.f (Spec.map (algebraMap (𝓞 K) K)))` (= `genericFibreMap C` by definition; geometrically integral implies it) | `curve_fibre_isConnected` | same |

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13GI_generic_irreducible.txt`, audit
`Verification/DeligneN13GIAudit.lean` (9 declarations, all [propext, Classical.choice, Quot.sound],
source scan clean).

### N13-CF: chain form of fibre connectedness (proved; consumer adapter uncompiled)

| statement | Lean name | file |
|---|---|---|
| chart rings of `C.X` are of finite type over `Γ(Spec 𝓞_K)` / over `𝓞_K`; `C.X` locally Noetherian | `curve_chart_finiteType`, `curve_chart_finiteType_O`, `curve_isLocallyNoetherian` | RequestProject/Deligne/Noether/FibreCover.lean, FibreResidue.lean |
| `dim 𝒪_{X,x}` = height of the chart prime | `stalk_dim_eq_height` | FibreCover.lean |
| **cover**: `C.X` integral with a point over `(0)`; every `x` over a nonzero prime is a specialization of a codimension-one `c` with `f c = f x` (Krull PIT in a chart) — the vertical primes over `v` cover `f⁻¹(v)` | `exists_codimOne_specializes` | FibreCover.lean |
| `closureIdealAt U x hx p` (= consumer's private `actualRRPrimeIdealAt C p x` on `actualRRStalkChart`); on a chart ∋ p it is the chart prime of `p` | `closureIdealAt`, `vanishingIdeal_closure_ideal`, `chart_prime_le_of_specializes` | RequestProject/Deligne/Noether/FibreMeet.lean |
| **`actualRRPrimeIdealAt` is a height-one prime of the stalk** (`p ⤳ x`, `dim 𝒪_p = 1`); distinct `p, q` give distinct ideals | `closureIdealAt_prime_height`, `closureIdealAt_ne` | same |
| **`log #κ(x) > 0`**: `p ≠ q` codim one, `x ∈ closure p ∩ closure q` over `v ≠ 0`, stalk dims ≤ 2 ⇒ `x` closed, `κ(x)` finite, `#κ(x) ≥ 2` (Zariski's lemma over `𝓞_K/v`) | `residue_finite_card_ge_two` | FibreResidue.lean |
| meeting term `ℓ(𝒪_x/(I_p+I_q)).toNat · log #κ(x)` is `≥ 0`, and `> 0` at a meeting point (N13ML + residue) | `meetTerm`, `meetTerm_nonneg`, `meetTerm_pos` | RequestProject/Deligne/Noether/FibreChainForm.lean |
| **chain form**: `C.X` integral, stalk dims ≤ 2, generic fibre geometrically irreducible; any finite `supp p q = closure p ∩ closure q`, any chart choice ⇒ any two codim-one points over `v` are joined by a chain of distinct ones with `0 < Σ_{x∈supp} meetTerm` | `fibre_chain_of_geometricallyIrreducible` | same |

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13CF_chain_form.txt`, audit
`Verification/DeligneN13CFAudit.lean` (16 declarations, all [propext, Classical.choice, Quot.sound],
source scan clean).

**Consumer adapter (uncompiled):** `docs/consumer_patches/FaltingsHodgeFibreConnectedDischarge.lean`
(for `rr/` on `claude/gifted-allen-66nogn` b27b572d0):
`faltingsHodgeFibreConnected_of_geometricallyIrreducible (F) (hGI : GeometricallyIrreducible
(genericFibreMap C)) : FaltingsHodgeFibreConnected F` — the exact shape the FRR session asked for —
instantiating `supp` with the private `actualRRDistinctPrimeMeeting_support` (coe =
`closure p ∩ closure q` via `support_coe`, `Scheme.Pullback.range_fst_comp`,
`actualRRPrimeImmersion_range`) and the chart with `actualRRStalkChart`; the rest is definitional
unfolding of `actualRRDistinctPrimeFiniteIntersection`, `actualRRPrimeIdealAt`,
`surfacePointResidueCard`. **Not compiled**: the import closure of `FaltingsHodgeFibre` is 2079
modules (`FaltingsRRActualIntersection` alone 1087) against ~4 GB free, and 77 of the 203 modules
in our `GenericSections` closure differ on gifted-allen (23 absent), so the adapter can only be
checked there after the drr merge. Open (verification only) until then.

### N13-NG: `FaltingsModuliNodeGeometry` — node geometry on the actual surface (proved; consumer adapter uncompiled)

All on `C : ProjectiveFlatRelativeCurve K` (our tree), with the consumer's definitions restated
verbatim (`fibreBasePoint`, `fibreSingularSet`, `fibreNodeCount` = their
`faltingsNoetherBasePoint`, `faltingsNoetherFibreSingularSet`, `faltingsNoetherNodeCount`).

| statement | Lean name | file |
|---|---|---|
| kernel of a ring pushout of a surjection; kernel of a localized surjection | `pushout_ker_of_surjective`, `ker_localized_of_surjective` | RequestProject/Deligne/Noether/FibreStalkKernel.lean |
| closed immersion `j`, affine charts: `ker(𝒪_{X,jx} → 𝒪_{F,x})` = germ-image of the chart kernel | `stalkMap_ker_of_appLE`, `appLE_surjective_of_eq` | same |
| `ker(Γ(X,U) → Γ(X_y,U_y)) = I_y(W)·Γ(X,U)` (affine pushout of sections); `U_y = j⁻¹U` | `fiberι_appLE_ker`, `fiber_chart_eq` | same |
| `ker(𝒪_{X,x} → 𝒪_{X_y,x}) = I_y(W)·𝒪_{X,x}` | `fiberι_stalkMap_ker` | same |
| `R` Dedekind, `ψ` inverting `R ∖ m`: `m·A = (ψ ϖ)` for every `ϖ ∈ m ∖ m²`; `ker(Γ(Spec R) → κ(s)) = s` | `map_maximal_eq_span_of_isUnit`, `mem_ker_fromSpecResidueField_app` | RequestProject/Deligne/Noether/FibreStalkBridge.lean |
| **stalk bridge** `𝒪_{X,x} ↠ 𝒪_{X_v,x}` with kernel `(ϖ)`, `ϖ ∈ v ∖ v²` (the `φ`, `hker` of `node_localLength_of_odp`) | `fiber_stalk_bridge` | same |
| regular local, dim `≤ 1` ⇒ domain; two distinct height-one primes through `π` ⇒ `A/(π)` not regular | `isDomain_of_regular_dim_le_one`, `not_regular_of_two_primes` | RequestProject/Deligne/Noether/NodeBranchSingular.lean |
| a meeting point has `dim 𝒪_x = 2` and is closed; `π_x ≠ 0` (flatness), `π_x ∈ I_Y`; `#κ` preserved by surjective local maps; `#κ(x) = q_v^d`, `d ≥ 1` | `meet_dim_two_isClosed`, `nodePi`, `nodePi_ne_zero`, `nodePi_mem`, `natCard_residue_eq_of_surjective`, `residue_card_eq_pow` | RequestProject/Deligne/Noether/NodeMeetPoint.lean |
| **a point of `Y ∩ Z` is a singular closed point of `X_v`** | `meet_mem_fibreSingularSet` (+ `fibreBasePoint`, `fibreSingularSet`, `fibreNodeCount`) | RequestProject/Deligne/Noether/NodeFibreSingular.lean |
| `Y, Z` all components over `v` ⇒ `Y ∩ Z ≠ ∅` (connected fibre); summand of the node count at a meeting point is `d ≥ 1` | `meet_fibre_point`, `meet_nonempty`, `meet_residue_log` | RequestProject/Deligne/Noether/NodeMeetUnique.lean |
| **`nodeCount v = 1` ⇒ `Y ∩ Z = {x}`, `#κ(x) = q_v`** | `meet_unique_of_nodeCount` | RequestProject/Deligne/Noether/NodeMeetSum.lean |
| **`Σ_{x ∈ Y∩Z} ℓ(𝒪_x/(I_Y+I_Z)) · log #κ(x) = log q_v`** (finite part of `(Y,Z)`) | `node_meet_sum_eq_log` | same |
| `A` local dim `≤ 1`, `A ↠ R` reduced with kernel `(π)` ⇒ `(π) = 𝔪_A`; **`X_v` reduced ⇒ `𝔪_{X,Y} = (ϖ)`** (multiplicity one) | `span_eq_maximalIdeal_of_reduced`, `component_maximalIdeal_eq_span` | RequestProject/Deligne/Noether/NodeMultiplicity.lean |

Hypotheses of `node_meet_sum_eq_log`: `IsIntegral C.X`, regular, stalk dims `≤ 2`, generic fibre
geometrically irreducible, height-one primes of stalks principal (`hprinc`), ODP at the singular
points of `X_v`, `nodeCount v = 1`, `Y ≠ Z` all the codimension-one points over `v`. Every one is
a field of `FaltingsModuliSurface` or a hypothesis of `FaltingsModuliNodeGeometry`, except
`hprinc`, which is the consumer's proved `local_heightOne_principal_of_regular_dim_le_two`.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13NG_node_geometry.txt`, audit
`Verification/DeligneN13NGAudit.lean` (29 declarations, all [propext, Classical.choice,
Quot.sound], source scan clean).

**Consumer adapter (uncompiled):** `docs/consumer_patches/FaltingsModuliNodeGeometryDischarge.lean`:
`faltingsModuliNodeGeometry_proof N X : FaltingsModuliNodeGeometry N X` (no extra hypotheses).
`(Y,Z)`: `faltingsHodge_pair_vertical_ne` (vertical Green terms vanish) + `node_meet_sum_eq_log`.
`(Y,Y) = (Z,Z) = −log q_v`: row zero `faltingsHodge_fibreMatrix_row_zero` for the consumer's built
A01 instance `actualRRFibreHodgeInput` (**consumer-side input, consumed as given**: its field
`restrictionDegree_zero` is their `actualRRFibre_restrictionDegree_zero`; `(Y,F_v) = 0` is not
ours to prove), with components `{Y, Z}` and multiplicities `1`
(`faltingsModuli_fibreMult_eq_one`, from `component_maximalIdeal_eq_span`,
`IsDiscreteValuationRing.irreducible_iff_uniformizer`, their `frrCanonicalOrd_irreducible`,
`actualRRConst_eq_algebraMap`). Uses the sibling patch's `faltingsHodge_meetingSupport_coe`.
Open (verification only) until it is compiled on `claude/gifted-allen-66nogn` after the merge.

### Fibre connectedness (`FaltingsHodgeFibreConnected`) — what remains open

1. **The generic-fibre input `Γ(X,𝒪_X) ↪ K` (i.e. `H⁰(X_K, 𝒪) = K`): proved (N13-GI below)** from
   geometric irreducibility of the generic fibre. **Caution (still valid): it does not follow from
   the hypotheses `ProjectiveFlatRelativeCurve` + `IsIntegral C.X` + regular, dim ≤ 2 alone.**
   Counterexample: a smooth projective curve over `𝓞_L`, `L ⊋ K`, seen over `𝓞_K` (integral,
   regular, flat, `Γ = 𝓞_L`; over a place `v` split in `L` the fibre is a disjoint union, so the
   chain condition fails). The FRR session agreed; the discharge is stated as
   `GeometricallyIrreducible (genericFibreMap C) → FaltingsHodgeFibreConnected F`.
2. **Zariski connectedness: proved** (N13-ZF above) given item 1.
3. Components: the closures of the vertical primes over `v` cover `f⁻¹(v)`. **Proved**
   (`exists_codimOne_specializes`, N13-CF), assembled with `chain_of_isPreconnected`.
4. Meeting ⇒ positive term: `x ∈ Y ∩ Z` ⇒ `ℓ(O_x/(I_Y+I_Z))` finite and `≥ 1`.
   *Algebra proved*: `length_quot_sup_finite_pos` (RequestProject/Deligne/Noether/NodeMeetLength.lean;
   Noetherian local, `dim ≤ 2`, distinct height-one primes ⇒ `ℓ < ∞`, `toNat ≥ 1`; receipt
   `verification/universal_weierstrass/RECEIPT_2026-10-31_N13ML_meet_length.txt`, audit
   `Verification/DeligneN13MLAudit.lean`, 1 declaration, [propext, Classical.choice, Quot.sound]).
   **Proved** (N13-CF): `log #κ(x) > 0` (`residue_finite_card_ge_two`) and
   `actualRRPrimeIdealAt C p x` (= `closureIdealAt`) is a height-one prime of `O_{X,x}`
   (`closureIdealAt_prime_height`). Only the uncompiled consumer adapter remains.

### N13-node — what remains open

The abstract premises of N13-node (`IntersectionPairing`, component matrices) are superseded by
N13-NG, which works on the actual pairing `actualRRIntersection` of the consumer:
1. `C·F = 0`: consumer-side A01, built there (`actualRRFibreHodgeInput`); consumed.
2. `Y·Z` as the local length at the meeting points: this is the consumer's definition of
   `actualRRDistinctPrimeFiniteIntersection`; computed by `node_meet_sum_eq_log`. **Proved.**
3. Local presentation at the node: **proved** (N13-L, with the stalk bridge `fiber_stalk_bridge`).
4. Multiplicities (`ord_Y ϖ = 1`): **proved** (`component_maximalIdeal_eq_span`; the
   `frrCanonicalOrd` translation is in the adapter).
5. Stalk bridge `𝒪_{X_v,x} ≅ 𝒪_{X,x}/(ϖ)`: **proved** (`fiber_stalk_bridge`).

Remaining: compile `docs/consumer_patches/FaltingsModuliNodeGeometryDischarge.lean` (and the
sibling `FaltingsHodgeFibreConnectedDischarge.lean`) on `claude/gifted-allen-66nogn` after the merge.

---

## N12 — boundary coefficients c_j = 1 (worker wN)

### N12 — proved (relative to the listed premises)

| statement | Lean name | file |
|---|---|---|
| separating node, `p_a(Y)=j`, `p_a(Z)=g−j`, adjunction, `2𝓛 = ω+Y`: `ω·Y = 2j−1`, `ω·Z = 2(g−j)−1`, bidegree of 𝓛 is `(j−1, g−j)`, `deg 𝓛 = g−1` | `node_spin_bidegree` | RequestProject/Deligne/Noether/N12NodeLocal.lean |
| Deligne-RR quadratic term `4⟨𝓛, 𝓛−ω⟩ = Y² − ω²` | `node_spin_quadratic` | same |
| `ord_{Δ_j} = c_j + Y²`, `ord_{Δ_j} = 0` ⇒ `c_j = 1` (j ≥ 1) | `boundaryCoeff_sep_eq_one` | same |
| Δ₀: `λ₁₃ = λ₂ + ΣΔ_i`, `λ₁₃ = λ₂ + Σc_iΔ_i` in a ℚ-space, `c_i = 1` (i ≥ 1), `Δ₀ ≠ 0` ⇒ `c₀ = 1` | `boundaryCoeff_zero_eq_one` | same |

Same receipt/audit as N13-node.

### N12-ORD: framework item 1 and the algebraic core of item 3 (proved)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N12ORD_orders.txt`, audit
`Verification/DeligneN12ORDAudit.lean` (29 declarations, axioms ⊆ [propext, Classical.choice, Quot.sound]).

| statement | Lean name | file |
|---|---|---|
| PID `R`, `f` injective endo of finite free `M`: `ℓ_R(M/fM) = ord_R(det f)` (Smith normal form) | `length_quotient_range_eq_ord_det` | Noether/OrdDet.lean |
| finite free `R`-algebra `A`, `a` non-zero-divisor: `ord_R(N_{A/R} a) = ℓ_R(A/aA)` | `ord_norm_eq_length` | same |
| colengths add under composition (`g` injective) | `length_coker_comp` | same |
| order of a section `lineOrd s = ℓ(L/Rs)`, of a morphism `homOrd f = ℓ(L'/fL)`; frame formulas, iso-invariance, `homOrd (g∘f) = homOrd f + homOrd g`, `homOrd e = 0` | `lineOrd_frame`, `lineOrd_equiv`, `homOrd_frame`, `homOrd_comp`, `homOrd_equiv` | Noether/OrdLine.lean |
| DVR: `ord ϖ = 1`, `ord ϖⁿ = n`, `ord = v` on `R∖0`, finite | `ord_uniformizer`, `ord_pow_uniformizer`, `ord_eq_addVal`, `ord_ne_top_of_ne_zero` | same |
| generic isomorphisms `ϖ^{-n}f` of lines over a DVR: `genOrd f n = ℓ(L'/fL) − n`; independent of the representative, additive under `∘` and `⊗`, `0` on isomorphisms | `genOrd_smul_pow`, `genOrd_comp`, `genOrd_tensor`, `genOrd_equiv` | same |
| norm line `N_{A/R}(M)` (Deligne §6.1) of a framed `M`: `lineOrd N(a·τ1) = ℓ_R(A/aA)` | `lineOrd_normOf_smul` | Noether/OrdPairing.lean |
| a section `φ` of `⟨𝒪(D), M⟩` (`pairDet`) sent by `pairDetGDiv` (and an identification with `N_{A/R}(V)`) to `N(a·τ1)` has `lineOrd φ = ℓ_R(A/aA)` | `lineOrd_pairDetGDiv` | same |

Reading of the last row: `A = 𝒪_D` (`D` horizontal), `V = 𝒪(Y)|_D` framed by `t⁻¹`; the canonical
section `1 = t·t⁻¹` of `𝒪(Y)` gives a section of `⟨𝒪(D), 𝒪(Y)⟩` of order `ℓ(𝒪_D/t) = (Y·D)`.
**Not proved here**: that the identification `e` and the frame exist for a vertical `Y` on an
actual regular model, and `(Y·D) = deg(𝒪(D)|_Y)` (surface intersection theory, item 2).

### N12-LR: lengths over the DVR vs. over surface stalks (proved)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N12LR_length_residue.txt`, audit
`Verification/DeligneN12LRAudit.lean` (8 declarations, axioms ⊆ [propext, Classical.choice, Quot.sound]).
File `RequestProject/Deligne/Noether/LengthResidue.lean`.

| statement | Lean name |
|---|---|
| `ℓ_R = ℓ_S` along a surjective algebra map `R ↠ S` | `length_restrictScalars_of_surjective` |
| `ℓ_B(B/(I+J)) = ℓ_{B/I}((B/I)/J̄)` (local intersection number read on either branch) | `length_quot_sup_eq` |
| local hom `R → B`, finite residue extension, `N` of finite `B`-length: `ℓ_R(N) = [κ_B:κ_R]·ℓ_B(N)` | `length_eq_finrank_mul_length` |
| `ℓ_R(N)·log #κ_R = ℓ_B(N)·log #κ_B` | `length_mul_log_card` |

Use: an order over `𝒪_{K,v}` (N12-ORD), times `log q_v`, equals the consumer's local pairing term
`Σ_x ℓ_{𝒪_{X,x}}(·)·log #κ(x)`, once the `R`-module is split over the points `x` (a finite-length
module over the semi-local ring of the fibre is the direct sum of its localizations; **not proved**).

### N12-C: logical content of the consumer statement (proved)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N12C_content.txt`, audit
`Verification/DeligneN12CAudit.lean` (19 declarations, axioms ⊆ [propext, Classical.choice, Quot.sound]).
Files `RequestProject/Deligne/Noether/N12Content.lean`, `N12FreeLambda.lean`. Consumer adapter
`docs/consumer_patches/FaltingsModuliBoundaryCoefficientsOneContent.lean` (uncompiled: the
closure of `FaltingsIfaceModuli` does not fit on disk; its proofs were checked on a mock with the
consumer's bodies, `Verification/DeligneN12CConsumerMock.lean`, same receipt).

`N12PerCurve L n d c` := `∃ s ≠ 0, (∀ v, count_v(s·L⁻¹) = n v) ∧ ∀ w, −(log w(s) + log‖1‖_w) = d w + c`
(the consumer's `faltingsNoetherSectionOrd`/`…LogNorm` bodies verbatim). The adapter's
`faltingsModuliBoundaryCoefficientsOne_iff_perCurve` is `Iff.rfl`: the row is
`∃ c, ∀ K X, genus g → N12PerCurve (faltingsMumfordLine (N.lambdaOmega K X) (N.lambdaOmega2 K X)) (nodeCount X) (δ_N X) c`.

| statement | Lean name | file |
|---|---|---|
| the condition forces `{v : nodeCount v ≠ 0}` finite | `n12PerCurve_support_finite` | N12Content |
| `count_v(∏ᶠ v^{n v}) = n v` for finitely supported `n` | `count_n12NodeIdeal` | N12Content |
| **characterization**: condition ⇔ `n` finitely supported ∧ `∃ s ≠ 0`, `L.lattice = s·(∏ v^{n v})⁻¹`, `log‖1‖_w = −log w(s) − d_w − c` | `n12PerCurve_iff` | N12Content |
| **rigidity**: if it holds for `L`, then for `L` with metric `+φ` and constant `c'` ⇔ `∃ u ∈ 𝓞_K^×, φ_w = −log w(u) + (c − c')` | `n12PerCurve_shift_iff` | N12Content |
| depends on `L` only through lattice and metric | `n12PerCurve_congr` | N12FreeLambda |
| node line `O(Σ n_v v)`, metric `exp(d)`: condition with `s = 1`, `c = 0` | `n12PerCurve_nodeLine` | N12FreeLambda |
| `𝟙^{⊗13} ⊗ T^{∨∨}` behaves as `T` | `n12PerCurve_mumford_unit_dual` | N12FreeLambda |
| **free λ-fields**: `λ₁ = 𝟙`, `λ₂ = n12FreeLambda2 n d` ⇒ condition ⇔ `n` finitely supported | `n12PerCurve_freeLambda_iff` | N12FreeLambda |
| (adapter) `{N with lambdaOmega := 𝟙, lambdaOmega2 := dual node line}`: row ⇔ every genus-g `X` has finitely many singular fibres | `faltingsModuliBoundaryCoefficientsOne_freeLambda_iff` | consumer patch |

**What this says about N12 (honest reading).**
1. The row is a Prop of the normalization `N`, and its truth depends on the λ-fields: at free
   λ-fields it reduces to "finitely many singular fibres" (no δ, no Mumford isomorphism); for a
   λ-line whose metric is perturbed by anything other than `log|unit| + const` it fails
   (`n12PerCurve_shift_iff`). So there is no proof of it independent of the definition of the
   canonical `N`, and the canonical `N` does not exist in the tree: `lambdaOmega`,
   `lambdaOmega2` (Theorem-1 metrized `λ(p_*ω)`, `λ(p_*ω^{⊗2})`, rows M8c/M5d, T1-N), `thetaNorm`,
   `detNorm` (D02, G01/G05) are free fields of `FaltingsModuliNormalization`. **The target
   "N12 at the canonical N" is not yet a formal statement.** Citing the free-λ instance as N12
   would be vacuous and must not be done.
2. At the canonical `N` the row splits as (a) the ord part `div(s) = Σ nodes`, which for the
   Mumford section is exactly d4's `ord` field (Mumford's isomorphism over the regular
   semistable model; the handoff's items 2, 3a–3c), and (b) the per-place norm part
   `−log‖s‖_w = δ(X_w) + c` with `c` independent of `K`, `X`, `w`. By (a) and rigidity, `s` is
   pinned to `±μ·u` (`u` a unit), so neither `s` nor `c` can absorb per-curve variation: (b) is
   Faltings' p.416 comparison *per place*, strictly stronger than the summed d8. It is a theorem
   about the function `X_w ↦ −log‖μ‖_w − δ(X_w)` on `M_g(ℂ)` being constant (Faltings: via
   `M̄_g`, boundary orders `c_j = 1`, and N05/N06). There is no per-curve shortcut.
3. New necessary sub-item at ANY `N`: finiteness of the nodal places of a `FaltingsModuliSurface`
   (smooth generic fibre ⇒ smooth over a dense open of `Spec 𝓞_K`). **Open** (route: openness of the
   smooth locus plus properness of `X → Spec 𝓞_K`; the consumer's singular set is defined through
   non-regular local rings of the fibre, so also needs regular ⇔ smooth over the perfect `κ(v)`).

### N12-S: logical content of the SUMMED row (proved)

FRR (gifted-allen 4f2c6391a) made the summed form `FaltingsModuliBoundaryCoefficientsOneSummed g N`
(rr/FaltingsIfaceModuliSummed.lean) the target: N14 consumes only d8, and summed N12 ⇒ d8 there.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N12S_summed_content.txt`, audit
`Verification/DeligneN12SAudit.lean` (13 declarations, standard axioms). Files
`RequestProject/Deligne/Noether/N12Summed.lean`, `N12SummedDegree.lean`; adapter
`docs/consumer_patches/FaltingsModuliBoundaryCoefficientsOneSummedContent.lean` (uncompiled,
mock-checked in `Verification/DeligneN12SConsumerMock.lean`).

| statement | Lean name |
|---|---|
| same orders ⇒ sections differ by a unit of `𝓞_K` | `n12_unit_of_sameOrd` |
| `Σ_w ε_w log w(u) = 0` for units | `n12_sum_log_unit` |
| the summed infinite term depends only on the divisor of `s` | `n12_sum_logNorm_indep`, `n12Summed_iff_of_section` |
| `log N(J) = Σᶠ count_v(J) log q_v`; `deg L = Σᶠ n_v log q_v + Σ_w ε_w(−log‖s‖_w)` for `div s = Σ n_v v` | `n12_log_absNorm_eq_finsum`, `n12_degree_eq_of_ord` |
| **summed ⇔ (∃ s, div s = Σ n_v v) ∧ deg L = Σᶠ n_v log q_v + Σ_w ε_w (δ_w + c)** | `n12Summed_iff_degree` |
| then `c·[K:ℚ] = deg L − Σᶠ n_v log q_v − Σ_w ε_w δ_w` | `n12Summed_const_eq` |
| per-place ⇒ summed; summed forces finitely many nodal places; free λ-fields ⇒ only finiteness | `n12Summed_of_perCurve`, `n12Summed_support_finite`, `n12Summed_freeLambda_iff` |

**Reading (checked, as the coordinator asked).** Summing over places does *not* open per-curve
room. Per place, rigidity left exactly the units `u` (and one constant); the sum kills the units
by the product formula, so `s` matters only through its divisor, and `c` is fixed by each curve
via the degree. The summed row is therefore: (i) the class condition `[Mumford line] =
[O(Σ nodes)]` with a section realising it (the ord part, = d4's `ord` at the canonical lines),
and (ii) `(deg(λ₁^{13}⊗λ₂^∨) − Σ_v δ_v − Σ_w ε_w δ(X_w)) / [K:ℚ]` is one constant for all `K`, `X`.
With FRR's `hdeg1`, `hdeg2` (deg λ₁ = χ(ω̂), deg λ₂ = χ(ω̂+ω̂)), (ii) is the arithmetic Noether
formula `12χ(ω̂) = (ω̂,ω̂) + Σ δ_v + Σ ε_w(δ(X_w) + c)` (via Theorem 3 RR). It is not provable
per curve: its content is the universality of `c`, i.e. Faltings' p.416 comparison (or
Moret-Bailly's proof of the Noether formula). The product formula is exactly what removes the
freedom, not what supplies a proof.

### N12-F1: finiteness of nodal places — local algebra (proved)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N12F1_smooth_regular.txt`, audit
`Verification/DeligneN12F1Audit.lean` (6 declarations, standard axioms). Files
`RequestProject/Deligne/Noether/N12FinSmooth.lean`, `N12FinRegular.lean`.

| statement | Lean name |
|---|---|
| `S` formally smooth over `R₀`, test algebra `C` (`ϖ² = 0 ≠ ϖ`, `R₀`-map `S → C/(ϖ)` killing `I`) ⇒ `ϖ ∉ I²` | `n12_not_mem_sq_of_formallySmooth` |
| Noetherian local: `dim_κ 𝔪/𝔪² ≤ spanFinrank 𝔪` | `n12_finrank_cotangent_le` |
| `ϖ ∉ 𝔪²` ⇒ `𝔪 = (ϖ, x₁..x_{d−1})` | `n12_exists_gens_insert` |
| `R` regular (consumer's sense), `ϖ ∈ 𝔪` nonzerodivisor, `ϖ ∉ 𝔪²`, `R ↠ A` local with kernel `(ϖ)` ⇒ `A` regular | `n12_regular_of_quotient` |
| combined: formally smooth point ⇒ regular fibre stalk (given the test algebra) | `n12_regular_fibre_of_formallySmooth` |

**Remaining for finiteness of nodal places** (in order):
1. Test algebra: for `R₀` a DVR with uniformizer `ϖ` and `k/κ₀` finite simple (finite fields:
   primitive element), `C = (R₀/ϖ²)[T]/(f̃)`, `f̃` a monic lift of the minimal polynomial; `ϖ ≠ 0`
   in `C` (`Monic.not_dvd_of_natDegree_lt`), and an `R₀`-map `k → C/(ϖ)`. Small–medium.
2. Generic fibre ⊆ `f.smoothLocus` (Mathlib `Scheme.Hom.smoothLocus`, open): transfer
   `SmoothOfRelativeDimension 1 (genericFibreMap C)` to stalk maps of `X → Spec 𝓞_K` at points
   over the generic point (stalks of `X ×_B Spec K` there equal those of `X`). Medium–large.
3. Closed points `x` over `v` in the smooth locus: `𝒪_{B,v} → 𝒪_{X,x}` formally smooth; with
   N13's `fiber_stalk_bridge` (`𝒪_{X_v,x} ≅ 𝒪_{X,x}/ϖ`), `X.regular`, `ϖ` a nonzerodivisor (X integral,
   flat), N12-F1 gives: `x ∉ faltingsNoetherFibreSingularSet`. Medium.
4. Image of the closed non-smooth locus is closed (X proper over B), misses the generic point,
   hence a finite set of closed points of `Spec 𝓞_K`; outside it `nodeCount v = 0`. Medium.

### N12 — what remains open

1. **The order formula** `ord_{Δ_j}(comparison) = c_j + Y²` near a generic point of Δ_j:
   family Deligne–Riemann–Roch `λ(𝓛)^2 = λ(O)^2 ⊗ ⟨𝓛, 𝓛⊗ω^{-1}⟩` over a disc/DVR through Δ_j,
   with `ord⟨O(Y),O(Y)⟩ = Y²`; Faltings' extended isomorphism with coefficients `c_i`. **Open**
   (needs DRR in families over a degenerating base and Deligne pairings of vertical divisors).
2. **The order is 0**: spin cohomology of `𝓛|_{Y∪Z}` vanishes generically (Θ session, N13 spin
   part) and `θ[κ_Y]·θ[κ_Z] ≠ 0` for the limit period matrix `diag(Ω_Y, Ω_Z)` (Fay/Jorgenson
   block limits; separating plumbing not yet in the tree). **Open.**
3. The geometric premises of N13-node (above). **Open.**
0. **Prerequisite (N12-C)**: the canonical normalization (FRR: `lambdaOmega`, `lambdaOmega2`,
   `thetaNorm`, `detNorm`, `P`, `A`, `ν0`) must be defined before the row can be proved; and the
   finiteness of nodal places (N12-C item 3). **Open.**
4. **Global Δ₀ inputs**: Mumford's relation on M̄_g (GRR on M̄_g), Faltings' extension of his
   isomorphism to M̄_g with *some* `c_i ∈ ℚ` (needs N05/N06 and M̄_g), and `Δ₀ ≠ 0` in
   `Pic(M̄_g) ⊗ ℚ` (e.g. a complete test curve with `deg Δ₀ ≠ 0`). **Open, research-scale**
   (M9M_PROBE §2(b), §3: no M̄_g in Mathlib or any branch).

---

## Handoff (worker wN, 2026-10-31)

Local commits on branch `wN` (worktree `scratchpad/drr-i`, base `origin/codex/mumford-branch`
f37d4a427), not pushed (waiting for the drr merge): N07F2, N13N12, N07HP, N13M.

No consumer shape for these rows exists yet on `claude/gifted-allen-66nogn` (polled `rr/`:
Iface{Admissible,Audit,Delta,LambdaMetric,Mumford,OmegaMetric,Pairing}; no `FaltingsIfaceModuli`).
When it appears, the adapters are: `F2Char g` = `HalfChar (Fin g)` (definitional),
`f2Dot = (HalfChar.dot : ZMod 2)`; node numbers on `IntersectionPairing` /
component matrices as in `node_geometry_of_local`, `nodeMatrix_unique`.

Next steps, in order of feasibility:
1. (small) Adapter lemmas to the Θ lane once branches share a build: `f2Dot` vs `HalfChar.dot`;
   `div θ[a;b] = Θ + halfPeriod Ω [a;b]` from `thetaChar_eq_shift`.
2. (medium) Weil pairing on `½Λ/Λ` from the Riemann form `E(r+Ωs, r'+Ωs') = r·s' − s·r'`, and
   `e₂(halfPeriod c, halfPeriod c') = (−1)^{f2Symp c c'}` — ties N07-HP to N07-F2.
3. (medium) Separating plumbing family (Jorgenson `Degeneration/PlumbingFamily` is non-separating)
   and the block limit `Ω_t → diag(Ω_Y, Ω_Z)`; then `θ[κ_Y ⊕ κ_Z](diag) = θ[κ_Y]θ[κ_Z]` (product
   formula for Riemann theta of a block-diagonal period matrix) — the "order = 0" input of N12.
4. (large) Intersection theory on an actual regular arithmetic surface (removes the N13-node premises).
5. (research) Stacks `P → M_g`, `Q → A_g`, `M̄_g`, GRR on `M̄_g`, `Δ₀ ≠ 0` — N07 covers/square, N12 global.

## Consumer shapes (rr/FaltingsIfaceModuli.lean, gifted-allen 2bd4baeb4): status and plan (wN)

* `FaltingsModuliThetaCharacteristics g` — **proved** (`faltingsModuliThetaCharacteristics_proof`).
* `FaltingsModuliNodeGeometry N X` — **proved on our side, adapter uncompiled** (fifth session,
  N13-NG: `faltingsModuliNodeGeometry_proof`; the list below is the original plan). It is about `actualRRIntersection` (their branch):
  `(Y,Z) = Σ_{x∈Y∩Z} ℓ(O_x/(I_Y+I_Z))·log #κ(x) + Σ_w ε_w·Green(Y,Z)` and
  `(Y,Y) = actualRRVerticalSelfRestrictionDegree`. A proof needs, on their objects:
  1. vertical Green terms vanish (their H02 says this is shown in FaltingsHodgeFibre);
  2. `Y ∩ Z = {x}`: two components meet only at singular points of the fibre, and **connectedness
     of the fibre** (Zariski/Stein; not in the tree, and needed: without it Y could carry the
     node and miss Z, giving `(Y,Z) = 0`);
  3. `ℓ(O_x/(I_Y+I_Z)) = 1` at a rational node of a *regular* surface whose fibre has an ordinary
     double point in their sense (Hilbert–Samuel multiplicity 2, reduced tangent cone). This is
     the commutative algebra "regular 2-dim local ring, `π = u·f·h`, `e(O/π) = 2`, distinct
     tangents ⇒ `(f,h) = 𝔪`"; it needs `gr_𝔪 O ≅ κ[X,Y]` for regular local rings (not in Mathlib).
     Our `node_localIntersection_eq_one` is the last step of it;
  4. `(Y,F_v) = 0` for `F_v = Y + Z`: their `FaltingsHodgeFullFibreInput.restrictionDegree_zero`
     is itself a typed hypothesis (row A01, not built), plus additivity of the native restriction
     degree, so `(Y,Y) = −(Y,Z)` follows as in our `node_selfIntersection`.
  Delivery: a worktree on `origin/claude/gifted-allen-66nogn` (their definitions are private
  macros there), once 2 and 3 exist; on our branch only the numeric/local parts can be proved.
* `FaltingsModuliBoundaryCoefficientsOne g N` — **open, research-scale**. It is Faltings's
  isomorphism on M̄_g evaluated at every X with all `c_j = 1` (needs N05/N06, the stacks, GRR on
  M̄_g, and the analytic θ/δ comparison at the canonical `N`, whose fields `thetaNorm`, `detNorm`,
  `lambdaOmega*` are not yet defined on their side). Our N12 lemmas are the local and Δ₀
  algebraic steps of its proof.
* `FaltingsModuliSemistable` — its ODP clause is consumed by `node_localLength_of_odp`
  (N13-L, proved): at a singular point of `X_v` lying on two components, `ℓ(O_x/(I_Y+I_Z)) = 1`
  and `𝔪 = (f,h)`, `π = u f h`. Remaining: the stalk bridge (N13-node item 5), item 2 of the
  connectedness list (Zariski), and the private-API identifications (connectedness items 3, 4).

## Handoff (worker wN, second session, 2026-10-31)

New local commits on `wN` (not pushed): N13L (`252f1d48d`), N13FC + docs (`bc120d835`), N13ML (`f218b8e2e`), N13ZC.
Order-of-work status: (1) local algebra **done** (N13-L). (2) connectedness: end steps done
(N13-FC); Zariski connectedness itself is open and large (formal functions). (3) the hyperelliptic
`PicCT[2] ≅ 𝔽₂^{2g}` is **false** as stated (see the N07 correction) — not attempted further;
`secEquiv` → `CBun` iso not started. (4) the `FaltingsModuliNodeGeometry` patch needs (2), so it
was not started (the vertical Green term vanishing is already on their branch:
`faltingsHodge_greenIntersection_vertical`). (5) N12 order formula: not started (needs family
DRR over a degenerating base).

## Handoff (worker wN, third session, 2026-10-31)

New local commit on `wN` (not pushed): N13ZF (G1–G5 + global sections), see N13-ZF above.
Built: the 178 dependency modules of `RequestProject.Deligne.CurveCoherence` are now built in this
worktree (about 1.1 GB; disk is down to about 4.6 GB free).
Next, in order: (1) item 1 of the open connectedness list (`H⁰(X_K) = K` from `geomIrred`). The
consumer's `FaltingsHodgeFibreConnected` must take that hypothesis (see the caution there).
(2) The chain translation (`chain_of_isPreconnected` + N13ML) on the consumer branch. (3) Then the
N13 consumer patch. (4) N12 order formula: not started.

## Handoff (worker wN, fourth session, 2026-10-31)

New local commits on `wN` (not pushed): N13GI (`b48a2eec4`), N13CF (this commit).
* Order-of-work (1) `H⁰(X_K,𝒪) = K` and connected closed fibres: **done** (N13-GI).
* (2) chain form: **done on our side** (N13-CF); the consumer adapter
  `docs/consumer_patches/FaltingsHodgeFibreConnectedDischarge.lean` is written against
  b27b572d0's private names but **uncompiled** (disk: 2079-module closure; and our Noether modules
  are not on gifted-allen until the drr merge). FRR confirmed the statement shape
  `GeometricallyIrreducible (genericFibreMap C) → FaltingsHodgeFibreConnected F`; their
  `FaltingsModuliSurface.geomIrred` supplies `hGI`.
* (3) `FaltingsModuliNodeGeometry` patch: of its listed identifications, `log #κ(x) > 0` and
  "`actualRRPrimeIdealAt` is a height-one prime of the stalk" are now proved (N13-CF). **Open**:
  the stalk bridge `O_{X_v,x} ≅ O_{X,x}/(π_v)` (`φ`, `hker` of `node_localLength_of_odp`), with
  `π_v` a local generator of `v·O_{X,x}` (exists: `O_{X,x}` is over the DVR `(𝓞_K)_v`); `Y ∩ Z = {x}`
  (meeting only at the node — from the ODP being the only singular point on `Y ∩ Z`); `(Y,F_v) = 0`
  (their typed A01 `restrictionDegree_zero`, a field of `FaltingsHodgeFullFibreInput`, so it is
  consumed, not proved); assembly with N13L. Not started.
* (4) N12 order formula: not started (needs family Deligne–RR over a degenerating base).

## Handoff (worker wN, fifth session, 2026-10-31)

New local commits on `wN` (not pushed): N13NG (this commit).
* Order-of-work (1) `FaltingsModuliNodeGeometry`: **done on our side** (N13-NG): stalk bridge,
  `Y ∩ Z = {x}` from `nodeCount = 1`, `(Y,Z) = log q_v`, multiplicity one from reducedness;
  `(Y,Y) = (Z,Z) = −log q_v` in the adapter from the consumer's A01 row zero (consumed as given).
  Adapter `docs/consumer_patches/FaltingsModuliNodeGeometryDischarge.lean` uncompiled (disk).
* Order-of-work (2) N12 order formula `ord_{Δ_j} = c_j + Y²`: **not proved; analysed, still
  open.** What the tree has: `drr_curve_ii` / `drr_curve_theta` (DRRCurve.lean) are `R`-linear
  isomorphisms for a `P1Cover R` with `PrincipalTraceDual P` (and Mumford `μ`) over an arbitrary
  base ring `R`. Over a DVR `R` they are isomorphisms over all of `Spec R`, so their order at the
  closed point is `0`. The `Y²` term cannot come from them. It is the order of the canonical
  rational section of `⟨O(Y), O(Y)⟩` on the **regular** model, and the `P1Cover` charts of a
  degenerating `y² = f(x)` (MonogenicHyperelliptic) are not regular at a separating node whose
  thickness is `> 1`. The minimal framework the formula needs:
  1. orders of generic isomorphisms of invertible modules over a DVR, additive under `⊗`/`∘`
     (algebra, small);
  2. a regular semistable model over the DVR with fibre `Y ∪ Z` (blow-up of the node of the
     hyperelliptic chart model to thickness one, or a model given abstractly), with `ω_{X/S}`
     and DRR for it (our `drr_curve` is only for the chart model);
  3. Deligne pairings of vertical divisors: `ord⟨O(Y), M⟩ = deg(M|_Y)`, hence
     `ord⟨O(Y),O(Y)⟩ = Y² = −1` (N13-NG gives `Y² = −1` on the actual arithmetic surface);
  4. Faltings' extension with coefficients `c_i`, which needs `M̄_g` (N12 global, research-scale).
  Items 2–4 are each a separate large development; none was started.

## Handoff (worker wN, sixth session, 2026-10-31)

New local commits on `wN` (not pushed): N12ORD (`2c122a376`), N12LR (this commit).

**Item 1 (orders of generic isomorphisms over a DVR): done** (N12-ORD, `OrdLine.lean`):
`lineOrd`, `homOrd`, `genOrd` with frame formulas, `ord = v` on a DVR, additivity under `∘`
and `⊗`, independence of the representative `ϖ^{-n}f`, isomorphisms have order 0.

**Item 3 (`ord⟨O(Y),M⟩ = deg(M|_Y)`): algebraic core done, geometric part open.**
Done: `ord_R(N_{A/R} a) = ℓ_R(A/aA)` (`ord_norm_eq_length`, via `ord det = colength`,
`length_quotient_range_eq_ord_det`); on the tree's norm lines `lineOrd N(a·τ1) = ℓ_R(A/aA)`
(`lineOrd_normOf_smul`); through `pairDetGDiv` for a section of `⟨𝒪(D), M⟩`
(`lineOrd_pairDetGDiv`); `ℓ_R = f·ℓ_B` and the log form (N12-LR); the local intersection number
on either branch (`length_quot_sup_eq`). Open, in order:
  3a. splitting a finite-length module over the semi-local ring of `D` (or of the fibre) into
      its localizations at the points `x ∈ Y ∩ D` (so `ℓ_R(𝒪_D/t) = Σ_x f_x ℓ(𝒪_{X,x}/(t,f))`);
  3b. the frame data of `lineOrd_pairDetGDiv` on an actual model: `V_𝒪 ≅ 𝒪_D`, `V_{𝒪(Y)} ≅ 𝒪(Y)|_D`
      framed by `t⁻¹` — needs the model as a `CBun`/`GDiv` (item 2);
  3c. `M` general: `M = 𝒪(D − E)` by the moving lemma (`MovingLemma.lean`) plus biadditivity
      (`pairDetBiadd`), giving `ord⟨𝒪(Y), M⟩ = deg(M|_Y)`; then `M = 𝒪(Y)`:
      `deg(𝒪(Y)|_Y) = Y² = −1` (N13-NG gives `(Y,Y) = −log q_v`; divide by `log q_v`).

**Item 2 (regular semistable model with DRR for ω): not started; precise route.**
The consumer's `FaltingsModuliSurface` is already regular and semistable, and N13 proved its
node structure (`node_presentation_of_odp`: `π = u·f·h`, `𝔪 = (f,h)`, so thickness 1). What is
missing is that the tree's DRR (`drr_curve`, only for `P1Cover R` + `PrincipalTraceDual` + Mumford `μ`)
applies to it over `R = 𝒪_{K,v}`. Direct route: show the model over `R` **is** a `P1Cover R`:
  2a. a finite morphism `X_R → ℙ¹_R` (a rational function nonconstant on every fibre component);
  2b. flatness: finite morphism of 2-dimensional regular schemes (miracle flatness; not in Mathlib);
  2c. `π_*𝒪_X` free on `R[x]`, `R[y]`, `R[x^±]`: projectives over `R[x]`, `R[x^±]` for a PID `R`
      are free (Seshadri / Quillen–Suslin–Swan; not in Mathlib);
  2d. `PrincipalTraceDual`: `ω_{X/R}` trivial on both charts (choose `π` so a rational section of
      `ω` has divisor supported over `0, ∞`; needs a moving argument on the surface);
  2e. Mumford `μ` for it (a hypothesis of `drr_curve` for genus ≥ 2 everywhere in the tree).
The alternative (resolve the hyperelliptic chart model `xy = ϖ^k` by blow-ups) needs blow-ups of
schemes, crepancy of `A_{k−1}` resolutions and `R f_* 𝒪 = 𝒪`; not shorter. Each of 2a–2e is a
separate large development.

**Item 4 (Faltings' extension with coefficients `c_i`, via `M̄_g`): research-scale; plan only.**
Needed: (i) `M̄_g` as a proper Deligne–Mumford stack over `ℤ` with boundary divisors `Δ_i`
(normal crossings); (ii) `λ`-lines on `M̄_g` and Mumford's `λ₂ ≅ λ₁^{13}(−δ)` (GRR on `M̄_g`);
(iii) N05/N06 (Koecher, boundary codimension) to extend Faltings' metric isomorphism with *some*
`c_i ∈ ℚ`; (iv) `Δ₀ ≠ 0` in `Pic(M̄_g)⊗ℚ`. None of (i)–(iv) exists in Mathlib or any branch
(M9M_PROBE §2(b), §3). A route avoiding `M̄_g` would prove the consumed per-curve form directly
(`ord_v s = nodeCount v` for the Mumford section on a regular semistable model over `𝒪_{K,v}`):
that is Saito's discriminant theorem, i.e. the arithmetic Noether formula's local term — not
shorter than the target. **Nothing built for item 4.**

Status of `FaltingsModuliBoundaryCoefficientsOne`: **open**. Its proof needs items 2–4 and N12
open items 2–4 above.

## Handoff (worker wN12, seventh session, 2026-10-31)

New commit on `codex/mumford-branch`: N12C (see N12-C). Checked the consumer statement's logical
content first, as instructed. Result: `FaltingsModuliBoundaryCoefficientsOne g N` is not provable
in the tree as intended, because its content lies in the canonical λ-lines and θ/det norms, which
are undefined slots of `FaltingsModuliNormalization` (free-λ instance: trivial modulo finiteness of
nodal places; perturbed instance: false). Not done: items 2, 3a–3c (the ord part = d4's `ord`
at the canonical lines) and item 4 (the per-place norm comparison, research-scale; M̄_g or an
analytic family argument on M_g plus a defined δ). Recommended order:
1. FRR defines the canonical `N` (or at least `lambdaOmega*` as the Hodge determinant lattices
   with Theorem-1 metrics); restate N12 there, and ask whether the per-place form is required or
   the summed d8 form suffices (d8 is all N14 consumes; N12 per place is stronger than needed).
2. Finiteness of nodal places (N12-C item 3): medium, independent of `N`, needed at every `N`.
3. Items 2, 3a–3c for the ord part, as in the sixth-session handoff.

Status of `FaltingsModuliBoundaryCoefficientsOne`: **open (not closed)**.

Update (same session, after FRR's 4f2c6391a): target switched to the summed row; N12-S proves
its content (class condition + one degree equation; `c` pinned per curve; no per-curve room).
Next N-independent items, as directed: (1) finiteness of nodal places (route: `f.smoothLocus`
is open (Mathlib `Scheme.Hom.isOpen_smoothLocus`); generic fibre ⊆ smooth locus; image of the
closed complement is closed (proper) and misses the generic point, hence finite; smooth at `x`
over the DVR ⇒ `ϖ ∉ 𝔪_x²` ⇒ the fibre stalk `𝒪_{X,x}/ϖ` is regular. The last step needs
"formally smooth over a DVR ⇒ ϖ ∉ 𝔪²" (the conormal sequence; Mathlib has
`retractionKerCotangentToTensorEquivSection` but no regular-local-ring theory), plus the
transfer from `genericFibreMap` smoothness to stalks of `X`. Not started. (2) Items 2a–2e, 3a–3c.

## Handoff (worker wN12, end of seventh session, 2026-10-31)

Pushed to `codex/mumford-branch`: N12C (868993919), N12S (57735298f), N12F1 (51f8f88d3).
* Summed row (FRR's new target): content analysed and proved (N12-S). It is NOT per-curve
  provable: the product formula removes the unit freedom, and `c` is fixed per curve by the degree,
  so the row is the class condition (ord part) plus universality of `c` (the Noether formula).
* Finiteness of nodal places: local algebra done (N12-F1); steps 1–4 of § N12-F1 remain.
* Not started: λ₁ = det H⁰(X, ω) with the L² metric (FRR's request (a)); the archimedean summed
  comparison with N's fields as parameters; handoff items 2a–2e, 3a–3c (the ord part).
Status of `FaltingsModuliBoundaryCoefficientsOne` and `…Summed`: **open (not closed)**.

## Handoff (worker wN12, eighth session, 2026-10-31) — paused by the user

Stopped on request. **No new milestone was receipted or pushed; N12 stays open.** This note is
the only thing pushed. The work in progress sits in one local commit on `wN12` ("WIP N12F2"),
**not pushed**. Its three modules each compiled once as scratch files (`lake env lean`, no
errors) but have **no receipt**: they were never built under `lake build`, and there is no
audit file. Treat them as unverified until receipted.
* `N12FinTest.lean`: `n12_testAlgebra` (§ N12-F1 item 1; local base with `𝔪₀ = (ϖ)`, finite
  residue field of `S`), `n12_not_mem_sq_of_formallySmooth_local`.
* `N12FinResidue.lean`: `n12_finite_baseResidueField`, `n12_finite_fibreResidueField`
  (closed points of `X_v` have finite residue fields; Jacobson + `IsFinite`).
* `N12FinGeneric.lean` (item 2): `n12_stalkMap_bijective_of_flat_preimmersion`,
  `n12_genericBaseMap_isPreimmersion`, `n12_genericBaseMap_flat`,
  `n12_locallyOfFinitePresentation`, `n12_formallySmooth_stalkMap_of_generic` (points over the
  generic point lie in `C.f.smoothLocus`, given `Smooth (genericFibreMap C)`).
Not written (items 3–4), planned in `N12FinPlaces.lean`:
* `n12_baseStalk_maximal`: `𝔪_{R₀} = (ϖ₀)` and `ϖ₀ ∉ (ϖ₀²)` at a closed point. Route: the stalk
  is `IsLocalization.AtPrime` via `Spec.algebraMap_stalkIso_inv`, then `map_maximal_eq_span_of_isUnit`.
* `n12_not_mem_fibreSingularSet_of_formallySmooth`: `fiber_stalk_bridge` +
  `n12_regular_of_quotient` + the test algebra.
* `n12_finite_nodalPlaces`: the image of the closed complement of the smooth locus is closed
  (proper), misses `⊥`, so it equals `zeroLocus I` with `I ≠ 0`; then `Ideal.finite_factors`.
  Gives `{v | fibreNodeCount C v ≠ 0}.Finite`.
To resume: receipt the three modules, then write `N12FinPlaces`. Order-of-work items 2–4 (λ₁ with
the L² metric, the ord part, uniformity of `c`) were not started.
