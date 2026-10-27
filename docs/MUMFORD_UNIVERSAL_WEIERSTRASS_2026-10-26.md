# MUM for the universal Weierstrass family over ℤ[a₁,a₂,a₃,a₄,a₆]: closing theorem

Date: 2026-10-26. Branch: `codex/mumford-branch`.
Route: `docs/MUM_GLOBAL_ROUTE_SELECTION_2026-10-04.md` §0.4 and §5 (route (iii), rigidity over a
polynomial base); `docs/D1_EFIM_INTEGRALITY_ANALYSIS_2026-10-04.md` §0 (the integral statements
available today are for explicit families). This is **not** MUM in general, and not DRR.

**Status.** First committed (ed9df6ad) as a statement only, uncompiled. The closing theorem
`ArithCoh.UniversalWeierstrass.universalWeierstrass_mumford` in
`RequestProject/Mumford/UniversalWeierstrass/Closing.lean` is now **proved and checked** with the pinned
Lean 4.28.0 / Mathlib 8f9d9cff, axioms `propext`, `Classical.choice`, `Quot.sound` only. The evidence
(source sha256s, exact commands, exit codes, `#print axioms` output) is
`verification/universal_weierstrass/RECEIPT_2026-10-26.txt` (first packet: Charts, Cech, Scaling,
Closing) and `RECEIPT_2026-10-26_v2.txt` (current packet, all nine files including Lambda, Transport,
Translation, BaseChange). A file whose sha256 differs from the receipt is not covered by it. "Proved" means the statement of §3, which is (MUM) for this family
**modulo the interfaces of §4**; it is not (MUM) in general.

## 1. Family and base, and why

* Base: `RUniv = ℤ[a₁,a₂,a₃,a₄,a₆]` (`MvPolynomial (Fin 5) ℤ`), units `±1`.
* Family: the universal Weierstrass cubic `E ⊂ ℙ²_RUniv`,
  `Y²Z + a₁XYZ + a₃YZ² = X³ + a₂X²Z + a₄XZ² + a₆Z³`, including all singular fibres.

Chosen over plane curves of degree `d ≥ 4` because:
1. genus one: `⟨ω,ω⟩` is canonically trivial (`ω ≅ π^*π_*ω`, fibre degree 0), so MUM is
   `λ(𝒪)^{12} ≅ 𝒪(Δ)` and only one line comparison remains;
2. the curve is covered by two affine charts `D₊(Z)`, `D₊(Y)` whose equations are **monic cubics in
   the X-coordinate** over a one-variable polynomial ring, for every coefficient ring. So the Čech
   complex of `𝒪` is a complex of free modules with explicit monomial bases, the restriction maps
   send basis vectors to basis vectors, and `H⁰`, `H¹` are computed exactly, with no smoothness,
   no inverted primes, and no Proj/sheaf-cohomology API (which the pinned Mathlib lacks for this);
3. Mathlib already has the integral discriminant and its variable-change law
   (`WeierstrassCurve.variableChange_Δ`).

## 2. Objects (all actual, none bundled with the conclusion)

For any commutative ring `k` (nontrivial) and Weierstrass curve `W` over `k`
(`RequestProject/Mumford/UniversalWeierstrass/`):

* `ZRing W = k[y][x]/(F)`, `YRing W = k[z][x']/(G)`, `OvRing W = k[y^{±1}][x]/(F)`: the coordinate
  rings of `D₊(Z)`, `D₊(Y)`, `D₊(Y) ∩ D₊(Z)`; `resZ`, `resY` the restriction maps
  (`x' ↦ x/y`, `z ↦ 1/y`).
* `cechD W : ZRing × YRing → OvRing`, `(f,g) ↦ f| − g|`, the Čech differential.
* `H0 W = ker (cechD W)`, `H1 W = OvRing W ⧸ range (cechD W)`.
* `xi W = [x²/y] ∈ H1 W`.
* `lambdaO W = H0 W ⊗ Dual (H1 W)`: the determinant of cohomology in the constitution's
  cohomological indexing, `λ = det H⁰ ⊗ (det H¹)^∨` (COHFORM), using that the determinant of a free
  rank-one module is the module itself.
* `ell W = (1,1) ⊗ xi^∨ ∈ lambdaO W` and the **Mumford section**
  `mumfordSection W = Δ_W • ell^{⊗12} ∈ ⨂^{12} lambdaO W` (`TensorPower`).
* `scaleCurve u W = (u,0,0,0) • W` (Mathlib variable change, `aᵢ ↦ u^{-i} aᵢ`), with the actual
  ring isomorphisms of the three chart rings `x ↦ u²x`, `y ↦ u³y`, `x' ↦ u^{-1}x'`, `z ↦ u^{-3}z`,
  the induced map of Čech complexes, and the induced map `lambdaPow12Scale W u` on `⨂^{12} λ`.

## 3. The closing theorem

As first committed (ed9df6ad), the closing theorem had clauses (1), (2) and (3) below. The checked
version (`Closing.lean`) adds clauses (2′) and (2″).

```lean
theorem universalWeierstrass_mumford :
    -- (1) λ(𝒪)^{⊗12} ≅ 𝒪(Δ_W), 𝒪(Δ_W) trivialised by the equation Δ_W; Mumford section ↦ Δ_W
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k),
      ∃ μ : TensorPower k 12 (lambdaO W) ≃ₗ[k] k, μ (mumfordSection W) = W.Δ) ∧
    -- (2) 𝔾ₘ-equivariance (scalings (u,0,0,0))
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (u : kˣ),
      lambdaPow12Scale W u (mumfordSection W) = mumfordSection (scaleCurve u W)) ∧
    -- (2′) invariance under translations (1,r,0,0)
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (r : k),
      lambdaPow12Shift W r (mumfordSection W) = mumfordSection (shiftCurve r W)) ∧
    -- (2″) base change: the H¹ generator and Δ are compatible with every f : k → k' ...
    (∀ (k k' : Type) [CommRing k] [Nontrivial k] [CommRing k'] [Nontrivial k'] (f : k →+* k')
        (W : WeierstrassCurve k),
      h1BC f W (xi W) = xi (W.map f) ∧ (W.map f).Δ = f W.Δ) ∧
    --      ... and every Weierstrass curve is a pullback of the universal one
    (∀ (k : Type) [CommRing k] (W : WeierstrassCurve k), Wuniv.map (classify W) = W) ∧
    -- (3) rigidity over ℤ[a₁,…,a₆]
    mumfordSection Wuniv ≠ 0 ∧
    (∀ τ : TensorPower RUniv 12 (lambdaO Wuniv),
      Submodule.span RUniv {τ} = Submodule.span RUniv {mumfordSection Wuniv} →
        τ = mumfordSection Wuniv ∨ τ = (-1 : RUniv) • mumfordSection Wuniv)
```

The transport maps `lambdaPow12Scale` and `lambdaPow12Shift` are built in `Transport.lean` from the
actual overlap ring isomorphisms (`ovScale`: `x ↦ u²x, y ↦ u³y`; `ovShift`: `x ↦ x + r`). It is
PROVED, not assumed, that these isomorphisms carry functions regular on each chart to functions
regular on the same chart. Hence they extend uniquely over the charts (restrictions are
injective), and the chart maps, the `H⁰` map, the `H¹` map, the map on `λ = H⁰ ⊗ (H¹)^∨` (with
the contragredient on the dual factor) and the map on `⨂^{12}` are all induced.

Where the 12 comes from: the induced map on `H¹` sends `xi ↦ u • xi`. This is computed from the
ring map: `x²/y ↦ u⁴x²/(u³y)`, and the `x²y⁻¹`-coordinate of every other monomial vanishes. So
`ell ↦ u⁻¹ ell`, `ell^{⊗12} ↦ u⁻¹² ell^{⊗12}`, and Mathlib's `variableChange_Δ` gives
`Δ_W = u¹² Δ_{scaleCurve u W}`. Invariance in (2) is exactly this weight identity; with any other
exponent it fails. For translations the coordinate is unchanged, because the correction terms
`2r·x/y` and `r²/y` are regular on `D₊(Y)`, and `Δ` is invariant.

## 4. What this does NOT prove (explicit interfaces and remaining blockers)

1. **`⟨ω,ω⟩`.** Not constructed. For genus one it is canonically `𝒪_S`; the statement above is
   (MUM) after that identification. The project's Deligne pairing is not available on this
   projective family.
2. **I2: `𝒪(Δ) = ⟨c₂(T_π)⟩`.** The constitution defines `𝒪(Δ_π) := ⟨c₂(T_π)⟩`. Here `𝒪(Δ)` is
   `𝒪(div Δ_W)` of the Weierstrass discriminant, trivialised by `Δ_W`. Their identification is a
   separate open local theorem.
3. **CLOSED on 2026-10-27 by M2** for the glued curve and Mathlib's derived-functor (`Ext`) sheaf
   cohomology in degrees 0 and 1 (see §6). Gap 3 was: Čech versus derived pushforward.
4. **CLOSED on 2026-10-27 by M1** (see §5). Gap 4 was: coordinate changes `y ↦ y + s x + t`, and
   base change of `λ` itself.
5. **Uniqueness from equivariance.** (3) uses "same divisor" (same generated submodule). The memo's
   stronger form (any equivariant isomorphism over `D(Δ)` is `±` this one) needs `Δ` prime in
   `ℤ[a]`, which is not proved.
6. **Standing hypothesis.** All rings `k` are assumed nontrivial (`[Nontrivial k]`), which is used
   to index the monomial bases by `Fin 3` (`natDegree = 3`). The zero ring is excluded, which loses
   nothing.

## 5. M1 (2026-10-27): the whole change-of-variables group, and base change of `λ`

Checked. Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_M1.txt`. Closing theorem
`universalWeierstrass_mumford_M1` (`Closing.lean`):

```lean
theorem universalWeierstrass_mumford_M1 :
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k),
      ∃ μ : TensorPower k 12 (lambdaO W) ≃ₗ[k] k, μ (mumfordSection W) = W.Δ) ∧
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)
        (C : WeierstrassCurve.VariableChange k),
      changeTransport C W (mumfordSection W) = mumfordSection (C • W)) ∧
    (∀ (k k' : Type) [CommRing k] [Nontrivial k] [CommRing k'] [Nontrivial k'] [Algebra k k']
        (W : WeierstrassCurve k),
      lambdaPow12BCIso (k' := k') W (1 ⊗ₜ mumfordSection W) = mumfordSection (W.baseChange k')) ∧
    (∀ (k : Type) [CommRing k] (W : WeierstrassCurve k), Wuniv.map (classify W) = W) ∧
    mumfordSection Wuniv ≠ 0 ∧
    (∀ τ : TensorPower RUniv 12 (lambdaO Wuniv),
      Submodule.span RUniv {τ} = Submodule.span RUniv {mumfordSection Wuniv} →
        τ = mumfordSection Wuniv ∨ τ = (-1 : RUniv) • mumfordSection Wuniv)
```

**Cover independence (`Glue.lean`, `Shear.lean`).**
- A shear `y ↦ y + sx + t` moves `D₊(Y)`. The two Čech models are compared through the refinement
  `T = O(D₊Z ∩ D₊Y ∩ D₊Y'') = B[1/(z g)]`, where `B = O(D₊Y)` and `g = Y''/Y = 1 − s x' − t z`.
- Ingredients:
  - `IsCoprime z g` (`D(z) ∪ D(g) = Spec B`), proved from `x'³ = z q`;
  - the sheaf condition of `Spec B` for `{D(z), D(g)}` (`glue_two`, proved here);
  - the actual ring maps `jz`, `jpp`, `jg`, the coordinate map `psi` of the common chart, and the
    infinity chart `beta` of the sheared curve on `D₊Y ∩ D₊Y''`, together with all compatibility
    squares;
  - `x²/y'' − x²/y = (s q + t x'²)/g`, which is regular on `D₊Y ∩ D₊Y''`.
- Results:
  - `coeffXi_eq_of_rel`: classes that agree on the refinement have equal `H¹` coordinates;
  - `exists_rel`: every class has a partner on the sheared cover;
  - `h1Shear_mk_of_rel` and `h1Shear_unique`: the comparison `h1Shear` is THE unique linear map
    compatible with the refinement.

**Whole group (`Group.lean`).**
- Factorisation: `C = shear(s u⁻¹, t u⁻³) * shift(r u⁻²) * scale(u)` (`change_decomp`).
- `changeTransport C W` is the composite of the three induced maps.
- Mathlib's `variableChange_Δ` supplies the weight of `Δ`.

**Base change (`BaseChangeIso.lean`).**
- Maps: `zBC` (chart base change), `h0BC` (induced on `H⁰`, `h0BC_chart`), and `dualBC` (the unique
  functional restricting to `φ` along `h1BC`: `dualBC_spec`, `dualBC_unique`).
- `lambdaBCIso : k' ⊗[k] λ(W) ≃ₗ[k'] λ(W_{k'})`, characterised by
  `1 ⊗ (h ⊗ φ) ↦ h0BC h ⊗ dualBC φ` (`lambdaBCIso_tmul`).
- `lambdaPow12BCIso` is its twelfth tensor power (`lambdaPow12BCIso_tprod`) and sends
  `1 ⊗ σ_W ↦ σ_{W_{k'}}`.
- These isomorphisms are constructed from the bases. The theorems above characterise them as the
  maps induced by the base-change maps of Čech complexes.

**Engineering note.** A first version of `changeTransport` unfolded `abbrev`-level transports and
hit a kernel deterministic timeout. It was replaced by opaque `def` steps with their own lemmas;
there is no `rfl` across large terms.

## 6. M2 (2026-10-27): Čech versus Mathlib's sheaf cohomology of the actual curve

Checked. Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_M2.txt`. File
`RequestProject/Mumford/UniversalWeierstrass/SchemeCohomology.lean`:

```lean
theorem universalWeierstrass_M2 (W : WeierstrassCurve k) :
    Nonempty ((OAb W).H' 1 ⊤ ≃+ H1 W) ∧ Nonempty ((OAb W).H' 0 ⊤ ≃+ H0 W) ∧
      Nonempty ((OAb W).H' 1 ⊤ ≃+ k)
```

with the explicit equivalences `H1_curve_equiv`, `H0_curve_equiv` and the characterisation
`H1_curve_equiv_apply`: the Mayer–Vietoris class of a section `v` over `D₊Z ∩ D₊Y` goes to the Čech
class of `v`.

- **The scheme.** `curve W` (`SchemeModel.lean`) is the pushout in Mathlib's category of schemes of
  `Spec(O(D₊Y∩D₊Z)) → Spec(O(D₊Z))` and `Spec(O(D₊Y∩D₊Z)) → Spec(O(D₊Y))`.
  - Both maps are open immersions: they are localisations at `y` and at `z` (`ovRing_isLocalization`,
    `ovRing_isLocalizationY`).
  - Mathlib provides these pushouts (`IsLocallyDirected` gluing).
  - Proved: the charts cover (`UZ_sup_UY`), they meet in the image of the overlap (`UZ_inf_UY`), and
    the section isomorphisms are compatible with restriction (`sq_Z`, `sq_Y`).
- **Cohomology.** `OAb W` is `𝒪_{E_W}` as an abelian sheaf, and `(OAb W).H' n U` is Mathlib's
  `Ext`-based sheaf cohomology.
  - Affine vanishing of `H¹` on the two charts comes from the project's `SchemeCech`.
  - The two-open comparison comes from the project's `MayerVietorisSections`, built on Mathlib's
    Mayer–Vietoris sequence.
- **Reuse and repairs.**
  - Four reused project files import facades that pull in all of `Mathlib`. They are used as
    attributed verbatim copies in `RequestProject/Mumford/UniversalWeierstrass/Reuse/`, with narrow
    imports and namespace `ArithCoh.UWReuse`.
  - The branch's `RequestProject/SheafCohomology/AffineCech.lean` **does not compile** at this pin
    (three missing imports). The copy adds those imports only.
  - One `rw` in the `MayerVietorisSections` copy is replaced by an `erw`.
  - No other changes, and no original file is edited. The receipt hashes the copies and the
    unmodified project files they import.
- **Not covered.** Nothing here constructs `Rπ_*` as an object over the base, or proves compatibility
  of these equivalences with the transport maps of §5. Both are additive comparisons over a fixed `k`.

## 7. M3 (2026-10-27): the Deligne pairing in the norm convention, for finite divisors

**Status: the pairing for sections and multisections is checked. `⟨ω,ω⟩ ≅ 𝒪` (gap 1) is NOT
proved,** because `ω = det T^∨` is not constructed (see "Precise missing piece" below). Receipt:
`verification/universal_weierstrass/RECEIPT_2026-10-27_M3.txt`.

Files: `RequestProject/Mumford/UniversalWeierstrass/NormLine.lean` and `Deligne.lean`.

- **Norm line** (`NormLine.lean`). For a `k`-algebra `B` free of rank `n` and a `B`-module `L`:
  - `normLine k B L n := TopForms k L n →ₗ[k] TopForms k B n`. This is `Hom_k(det B, det L)`
    written with top forms, which is the convention of `DRR/Divisor/NormLine.lean`
    (`N_{D/S}(L) = Hom(det π_*𝒪_D, det π_*L)`).
  - `normOf n m` is the canonical element defined by `b ↦ b • m`; no basis is chosen.
  - `normOf_smul`: `N(u • m) = Nm_{B/k}(u) • N(m)`, the norm rule.
  - `normOf_generator`: if `b ↦ b • m` is bijective, every element of the norm line is a unique
    `c • N(m)`.
- **Pairing** (`Deligne.lean`).
  - `FiniteDivisor R` is an ideal `J` of a chart ring `R` together with a `k`-basis of `R ⧸ J` of
    size `d`. In other words, `D = V(J)` is finite free of degree `d` over `S = Spec k`.
  - `pairing D M := normLine k (R⧸J) ((R⧸J) ⊗[R] M) d`. This is the norm convention
    `⟨𝒪(D), M⟩ = N_{D/S}(M|_D)`.
  - `pairingOf D m := N(1 ⊗ m)`.
  - Theorems: `pairingOf_smul` (`N_D(a•m) = Nm_{O_D/k}(ā) • N_D(m)`), `pairingOf_const_smul`
    (degree factor `c^{deg D}`), `pairing_trivial` (`⟨𝒪(D), 𝒪⟩ ≅ 𝒪`, free on `N_D(1)`) and
    `pairingOf_unit`.
- **Divisors of the actual charts**, each with an explicit basis over every nontrivial `k`:
  - `zeroSection W`, the section `O` in `D₊(Y)`: the kernel of `x' ↦ 0, z ↦ 0`; degree 1.
  - `yLevelDivisor W c`, the multisection `V(y − c) ⊂ D₊(Z)`: degree 3 (`yLevelDivisor_d`), and
    `y − c ∈ J` (`yLevelDivisor_mem`).
  - `zPowDivisor W m`, `V(z^{m+1}) ⊂ D₊(Y)`, which is `3(m+1)·O`: degree `3(m+1)`, and
    `z^{m+1} ∈ J`.
  - All three come from the general `chartDivisor`: base change of a monic chart along a surjection
    `k[t] → A` onto a finite free `A`, with basis `bA.smulTower (powerBasis')`.
- **Summary theorem** `universalWeierstrass_M3_pairing W c m`: the three degrees, `⟨𝒪(D),𝒪⟩`
  free on `N_D(1)` for `D = O` and for `D = 3(m+1)O`, and the norm rule.
- **Not proved here.**
  - `J = (y − c)` and `J = (z^{m+1})` as equalities of ideals. Only `⊇` is proved; the basis
    pins the degree.
  - The Cartier (invertibility) property of `J`.
  - The extension to arbitrary line bundles as the first argument: Deligne's symbols
    `⟨f, g⟩` and Weil reciprocity.

**Precise missing piece for gap 1.** `ω_π = det T_π^∨` is the determinant of the cotangent
complex of the lci morphism `E_W → S`. On a chart `B = P/(F)`, `P = k[x,y]`, it is
`Hom_B(I/I², B ⊗_P Ω²_{P/k})`, with generator `F ↦ dx∧dy`. The pinned Mathlib (`8f9d9cff`) has the
following pieces:
- `KaehlerDifferential` and `KaehlerDifferential.mvPolynomialBasis` (bases for `MvPolynomial` over
  its base ring only);
- `Ideal.Cotangent`;
- `Algebra.Extension.CotangentSpace` / `Cotangent`;
- `exteriorPower`.

It does **not** have:
1. a determinant of the cotangent complex, or any `det` of a two-term complex of finite free
   modules;
2. the canonical isomorphism `det(Ω_{P₁}⊗B) ⊗ det(I₁/I₁²)^∨ ≅ det(Ω_{P₂}⊗B) ⊗ det(I₂/I₂²)^∨` for two
   presentations of the same lci algebra, compatible with localisation;
3. a relative dualizing sheaf.

Statement (2) is the missing lemma. The project's `RelativeCanonical/Hypersurface{Conormal,Determinant}.lean`
supplies the chart-level conormal (`I/I² ≅ B·[F]`), but not (2). Its global `omegaAdj` route lives on
`Scheme.{0}` over `O_K` and is partly uncompiled (BRANCH_STATUS, October 12 entries).

The expected answer is not in doubt. Under `x = x'/z, y = 1/z, G = z³F` one has
`dx∧dy = −z^{-3} dx'∧dz` and `F^∨ = z³ G^∨`, so the chart generators differ by `−1`, and the
invariant differential `η` trivialises `ω`. Hence `⟨ω,ω⟩ ≅ ⟨𝒪,𝒪⟩ ≅ 𝒪`. Formalising it needs one of
two things:
- (2) itself;
- a hand-built gluing: `Ω_{k[y][x]/k}` bases through the tower `k → k[y] → k[y][x]`, Kähler
  differentials of the localisations at `y` and `z`, and the coordinate change. The estimate is
  1000+ lines.

Neither was attempted in this run.

## 8. M4 (2026-10-27): `𝒪(Δ) = ⟨c₂(T_π)⟩` node by node. BLOCKED

**Not started. Nothing is claimed.**

- The constitution defines `𝒪(Δ_π) := ⟨c₂(T_π)⟩`, the localised second Chern class of the virtual
  tangent bundle, made into a line on `S`.
- Neither the pinned Mathlib nor this project defines Chern classes of vector bundles or perfect
  complexes on schemes. A repository grep for Chern-class or `c₂` definitions finds only
  docstrings and analytic files.
- There is also no localised `c₂` line (`⟨c₂(V)⟩` as an `𝒪_S`-line for `V` exact off a finite
  set) and no Bloch/Deligne construction of it.
- So the left-hand object of gap 2 does not exist.
- The minimal missing piece, at a semistable node `xy = π` (local ring `R[[x,y]]/(xy − π)`), is the
  local symbol `⟨c₂⟩_node`. It is `Hom(det(L_{B/R} ⊗ k(node)), …)`, in Deligne/Saito form: the
  Artin-conductor line, with `−Art = 1` (multiplicity one) per split semistable node. The claim to
  prove is that it equals `𝒪(div Δ)` at the node.
- That requires items (1)–(2) of §7 as well as the localised Chern-class formalism. M4 therefore
  depends on the missing piece of M3, and on more.

## 9. M5 (2026-10-27): VAR2. NOT STARTED (depends on M3 and M4)

- VAR2, `λ(L)^{12} ≃ λ(𝒪)^{12} ⊗ ⟨L, L⊗ω^{-1}⟩^6`, involves `ω` in the second argument. By the
  coordinator's order it comes after M1–M4. It is not started, and nothing is claimed.
- What is already in place:
  - the norm-convention pairing `⟨𝒪(D), M⟩` for `D = 3(m+1)·O = V(z^{m+1})` (§7);
  - the Čech/`λ` machinery (§§2, 5, 6).
- What extending to VAR2 for `L = 𝒪(nO)` needs:
  1. `ω|_D`. This needs §7(2), or the hand-built gluing.
  2. `λ(𝒪(3NO))`. **Formalised and checked** in `Twist.lean` (receipt
     `RECEIPT_2026-10-27_M5input.txt`), as `universalWeierstrass_twist`:
     - the Čech differential `(f,g) ↦ f| − y^N·g|` (chart module `z^{-N}·O(D₊Y)`);
     - `H¹ = 0` for `N ≥ 1` (`cechTw_range_eq_top`);
     - `H⁰` free with basis `x^i y^m`, `m + i ≤ N`, `i < 3` (`h0TwBasis`);
     - `3N` elements (`h0Tw_card`).

     Not included: comparison with `Ext` cohomology (the analogue of M2) and transport maps.
  3. The isomorphism itself, for a general `n`, not only `n = 3m`. It needs the restriction
     sequences `0 → L(−O) → L → L|_O → 0` and their determinant isomorphisms, and the norm rule
     for `⟨𝒪(O), −⟩`.
- The DRR branch's checked D2 work (`H⁰/H¹`, Cartier kernel, insertion) was inspected read-only
  at `0d892b5f`. It is Picard-class-level over `O_K`, on `Scheme.{0}`, and does not apply to these
  `k`-algebra objects. Only its norm convention is reused (§7).
- Going beyond VAR2 to DRR for arbitrary regular arithmetic surfaces would additionally need:
  1. Deligne pairings of arbitrary line bundles (symbols, Weil reciprocity);
  2. `det Rπ_*` for projective flat families (perfect complexes, the Knudsen–Mumford determinant);
  3. the localised `c₂` of §8.

  None of these is in Mathlib at this pin.

## 10. I1 (2026-10-27): determinant of the cotangent complex, presentation-independent (general infrastructure)

**Status (part a): checked.** Receipt: `verification/infrastructure/RECEIPT_2026-10-27_I1a.txt`.
Directory `RequestProject/Infrastructure/`. Everything there is stated for arbitrary commutative
rings: `R → S`, with `S` nontrivial.

- **`DetLine.lean`** (module level).
  - `DetLine B E F := Hom(det^∨ F, det^∨ E) = det F ⊗ (det E)^∨` for finite free `E`, `F`.
  - Generators `gen eb fb` (`genBasis`: free of rank one) and the change-of-bases rule
    `gen_change`.
  - A `Complement u v d m` of a map of two-term complexes `(u, v)` with target differential `d`:
    vectors `ℓ` completing `u(E)`, whose differentials `d ℓ` complete `v(F)`, together with
    coordinates satisfying `πF ∘ d = πE`.
  - `iota` / `iotaEquiv : DetLine E F ≃ DetLine E' F'`.
  - **`iota_gen`**: for every complement and all bases, `iota (gen eb fb) = gen (adapted eb)
    (adapted fb)`. So `iota` depends on no choice. The proof is the block-triangular
    determinant `Split.det_append`.
  - **`iota_comp`**: transitivity for composable split inclusions of complexes
    (`Complement.comp`).
- **`CotangentDet.lean`** (presentations).
  - `cotangentDetLine P := DetLine S (I/I²) (S ⊗ Ω_{R[X]/R})` for `P : Algebra.Generators R S ι`.
    This is `det(Ω_P ⊗ S) ⊗ det(I/I²)^∨`, the determinant of the naive cotangent complex.
  - For an inclusion of presentations `e : ι ↪ κ`, `inclComplement` constructs the complement
    from three ingredients:
    - the classes `[X_t − s_t]` of the new variables;
    - the retraction `Q → P`, which shows `I_P/I_P² → I_Q/I_Q²` is split injective;
    - the congruence `q ≡ f(ρ q)` modulo the new relations.

    This gives `inclIso : cotangentDetLine P ≃ cotangentDetLine Q`, independent of the lifts
    `s_t` (`inclIso_gen`).
  - `cotangent_free_of_incl`: if `I_P/I_P²` is finite free, so is `I_Q/I_Q²`.
  - `inclIso_trans`: transitivity along towers.
  - **`canonicalIso P₁ P₂`**, through the joint presentation `P₁.extend P₂.val`:
    - `canonicalIso_eq_via`: it can be computed through any larger presentation;
    - **`canonicalIso_trans`**: the cocycle condition for three presentations;
    - `canonicalIso_self`: `canonicalIso P P = id`.
- **Hypotheses.** `I/I²` is finite free (a relative complete intersection presentation), and the
  presentations have finitely many variables. No injectivity of `I/I² → Ω ⊗ S` is needed for
  these isomorphisms. (The comparison only uses the explicit complements.)
- **Part b (checked; receipt `RECEIPT_2026-10-27_I1b.txt`): change of rings and localisation.**
  - `DetLineBC.lean`: `SplitBC` / `ComplementBC` over a ring map `B → B'`. Here the `B'`-span of
    `u(E)` is free on the images of `B`-bases.
  - `iotaBC` (semilinear) with `iotaBC_gen`, and the base-change isomorphism of determinant lines
    `iotaBCEquiv : B' ⊗[B] DetLine E F ≃ DetLine E' F'` with `iotaBCEquiv_tmul`. Both hold for
    every complement.
  - `CotangentLocalization.lean`: for `T = S[1/g]` and Mathlib's localised presentation
    `locPres T g P = (localizationAway T g).comp P`, `locComplement` is built from:
    - Mathlib's splitting `J/J² ≃ T ⊗ I/I² × K/K²`;
    - the `F`-coordinate `g⁻¹ · (dY-coordinate)`.
  - This gives **`locIso : T ⊗[S] cotangentDetLine P ≃ cotangentDetLine (locPres T g P)`**, with
    `locIso_tmul`.
- **Part c (checked; receipt `RECEIPT_2026-10-27_I1c.txt`): morphisms of presentations.**
  - `CotangentDetMap.lean`, **`canonicalIso_map`**: if `φ : P → P'` is a morphism of
    presentations whose maps on `I/I²` and on `Ω ⊗ S` are bijective, then
    `canonicalIso P P' (gen eb fb) = gen (φ eb) (φ fb)`.
  - Proof: compare two complements of `P ↪ P.extend P'.val`, both with vectors
    `[X_i − φ(X_i)]`. Mathlib's homotopy formulas `Hom.sub`, `Cotangent.map_sub_map` and
    `CotangentSpace.map_sub_map` make the two adapted bases differ by unitriangular matrices
    (`Split.det_append_add`).
  - Inclusions now accept any datum of lifts (`NewVars`, `inclComplementOf`), and `locComplement`
    any lift `f` of `g`. Explicit computations can therefore choose convenient lifts.
- **Still open in I1:**
  - the naturality square `locIso ∘ (T ⊗ canonicalIso) = canonicalIso ∘ locIso`;
  - base change along `R → R'`;
  - the gluing of `ω` on the Weierstrass charts;
  - the trivialisation by the invariant differential.

## 11. I1 (2026-10-27): `ω = det T^∨` for the Weierstrass family, and its trivialisation

**Status: checked.** Receipts:
- `verification/infrastructure/RECEIPT_2026-10-27_I1d.txt` (infrastructure);
- `verification/universal_weierstrass/RECEIPT_2026-10-27_I1omega.txt` (the full packet, rebuilt,
  60 axiom reports, all `[propext, Classical.choice, Quot.sound]`).

- **New general infrastructure.**
  - `Hypersurface.lean`: `hypersurfaceBasis`. If `ker = (f)` with `f` a non-zero-divisor, then
    `I/I²` is free on `[f]`.
  - `AdjoinRootPres.lean`: `adjoinRootPres p`, the two-variable presentation of `R[t][x]/(p)`.
    Its kernel is `(eqnMv p)` (`adjoinRootPres_ker`), and `I/I²` is free when `p` is monic
    (`adjoinRootPresBasis`).
  - `DetCompute.lean`: `det_two_of`, `det_three_of`, explicit `Basis.det` of 2- and 3-element
    families.
- **The Weierstrass objects** (`RequestProject/Mumford/UniversalWeierstrass/Omega.lean`).
  - Charts: `PZ W` (`k[x,y] → O(D₊Z)`, equation `Fmv`) and `PY W` (`k[x',z] → O(D₊Y)`,
    equation `Gmv`).
  - `ω(D₊Z) := cotangentDetLine (PZ W)` with generator `ηZ = gen [F] (dx, dy)`, i.e.
    `dx∧dy⊗F^∨`; similarly `ηY = dx'∧dz⊗G^∨`.
  - Overlap: `Zloc W` and `Yloc W` are Mathlib's localised presentations of `O(D₊Y ∩ D₊Z)`.
    `locIso_ηZ` and `locIso_ηY` compute the localisations of the generators.
- **`omega_transition`**: `canonicalIso (Yloc W) (Zloc W) (gen ebYl fbYl) = −gen ebZl fbZl`.
  - The proof applies `canonicalIso_map` to the substitution `φ : (T', x', z) ↦ (y, xT, T)`.
  - On `I/I²`, `φ[G] = T³[F] + c₁[yT−1]` (exact polynomial identity `φ_G`) and
    `φ[zT'−1] = [yT−1]`, with determinant `T³`.
  - On `Ω ⊗ O`, the Jacobian determinant is `−T³`.
  - Hence the factor is `−T³ · T⁻³ = −1`.
- **`omega_trivialization`**: under the gluing
  `Ov ⊗ ω(D₊Y) ≅ ω(Yloc) ≅ ω(Zloc) ≅ Ov ⊗ ω(D₊Z)` (by `locIso` and the presentation-independent
  `canonicalIso`), `ηY ↦ −ηZ`. So `(−ηZ, ηY)` is a nowhere-vanishing global section of `ω`,
  classically the invariant differential `dx/(2y+a₁x+a₃)`. The identification with
  `dx/(2y+a₁x+a₃)` needs the residue map `ω → Ω` on the smooth locus, which is **not**
  formalised; this is a remark only.
- **Not yet done:**
  - the localisation naturality square for general `canonicalIso`;
  - base change along `R → R'` (e.g. `ℤ[a] → k'`) of the cotangent determinant;
  - compatibility of `η` with the change-of-variables group. Classically `η` has weight `1`
    under `u`.

## 12. I2 (2026-10-27): divisor ideals, the Cartier property, and `⟨ω,ω⟩ ≅ 𝒪`

**Status: checked**, with the scope stated below. Receipt:
`verification/universal_weierstrass/RECEIPT_2026-10-27_I2.txt` (68 axiom reports, all
`[propext, Classical.choice, Quot.sound]`). Files: `DivisorIdeals.lean`;
`RequestProject/Infrastructure/AdjoinRootQuot.lean`.

- **Equalities of ideals** (replacing the inclusions of §7):
  - `chartDivisor_J`: in general, `J = (ker ρ)·O(chart)`. This uses Mathlib's
    `quotAdjoinRootEquivQuotPolynomialQuot` (`mk_mem_map_ker_iff`).
  - `yLevelDivisor_J : J = (y − c)`.
  - `zPowDivisor_J : J = (z^{m+1})`.
- **Cartier property.** `yLevelDivisor_cartier` and `zPowDivisor_cartier`: the generators are
  non-zero-divisors of the chart rings (`of_mem_nonZeroDivisors`; monic presentations are free
  over the base ring). So both divisors are effective Cartier divisors.
  - Not done: the zero section `O`, whose ideal `(x', z)` is only locally principal (by `x'`,
    after inverting `1 + a₁x' + a₃z − a₂x'² − a₄zx' − a₆z²`).
- **`⟨ω,ω⟩ ≅ 𝒪` (`omega_omega_trivial`).**
  - By `omega_trivialization`, `ω = 𝒪(div η)` with `div η = ∅`. In the norm convention,
    `⟨ω,ω⟩ = ⟨𝒪(∅), ω⟩ = N_{∅/S}(ω|_∅)`.
  - This line is free of rank one on `N_∅(η)` (`pairing_empty_generator`).
  - The generator is independent of the section (`pairingOf_empty`), because the norm along the
    empty divisor is trivial; this is `deg ω = 0`.
  - **Scope:** this is the norm-convention pairing evaluated on the divisor of the
    trivialisation. It is not Deligne's pairing for an arbitrary representative of `ω`; that is I3.

## 13. I3 (2026-10-27): Deligne pairing with an arbitrary first slot, and VAR2. Blocked; one scoped weight check

**Status.**
- The general construction is **blocked**.
- VAR2 is **not proved**.
- One scoped statement is **checked**, with receipt
  `verification/universal_weierstrass/RECEIPT_2026-10-27_I3weight.txt` (71 axiom reports, all
  `[propext, Classical.choice, Quot.sound]`) and file `Var2Weight.lean`.

**What is checked.**
- `ovScale_twSec`: the scaling `x ↦ u²x`, `y ↦ u³y` acts on the basis `x^i y^m` of
  `H⁰(E_W, 𝒪(3N·O))` (`twSec`, from `Twist.lean`) diagonally with weight `3m + 2i`. This is
  computed on the overlap, where sections of `H⁰` are determined by their `D₊(Z)` component.
- `twWeight_sum`: `2·Σ_p (3m+2i) = 9N² + 3N − 2` for `N ≥ 1`. This is the `𝔾_m`-weight of
  `λ(𝒪(3N·O)) = det H⁰` (here `H¹ = 0`).
- `var2_weight_balance`: `12·w(λ(L)) = 12·(−1) + 6·n(n+1)` with `n = 3N`. This is only the
  integer identity of weights that VAR2 would force, with `w(λ(𝒪)) = −1` and
  `w(⟨L, L⊗ω⁻¹⟩) = n(n+1)` taken as the classical values. **Neither weight on the right-hand side
  is formalized**, and no isomorphism is constructed. It is a consistency check of the
  cohomological side only.

**Exact missing lemmas.**
1. *Deligne symbols in relative dimension one.* We would need a line `⟨L, M⟩` for an arbitrary
   line bundle `L` on the glued curve over a general base, built from symbols `⟨f, g⟩` and divisor
   representatives. The key lemma is **Weil reciprocity for a smooth proper relative curve**:
   `N_{div f / S}(g) = N_{div g / S}(f)` for rational functions `f, g` with disjoint divisors
   finite flat over `S`.
   - Missing ingredients (neither in Mathlib nor here): rational functions or meromorphic
     sections on the glued scheme; the divisor map `f ↦ div f` as a relative Cartier divisor;
     and the norm along a finite flat Cartier divisor as a functor on line bundles, not just on
     the chart modules `R/J` of M3.
2. *The pairing for `L = 𝒪(nO)` in the norm convention.* This needs `𝒪(O)` to be Cartier
   **globally**. §12 shows only that `V(z^{m+1}) = 3(m+1)O` is Cartier on `D₊(Y)`. The zero
   section `O = V(x', z)` is only locally principal; making it principal needs the explicit
   unit `1 + a₁x' + a₃z − a₂x'² − a₄zx' − a₆z²`. That is not done.
3. *The restriction sequences* `0 → L(−O) → L → L|_O → 0` as exact sequences of Čech complexes
   with determinant compatibility. `Twist.lean` computes `H⁰`/`H¹` for `N ≥ 1` only at multiples
   of `3·O`. The intermediate twists `𝒪(nO)` with `3 ∤ n` are not modelled.

## 14. I4 (2026-10-27): the localized second Chern class at a node. Blocked

**Status: not started in Lean.** The honest definition needs inputs that do not exist here:
- the cotangent complex of the *family* at a node (the morphism `E → S` is not smooth there);
- its determinant as a perfect complex with support on the singular locus, with a
  localized-class (Bloch / Deligne "discriminant") construction;
- at minimum, the local computation at `xy = π`: `L_{B/A}` is `[ (xy−π) ] → B dx ⊕ B dy`, with
  cokernel `Ω` and torsion supported at the node, giving the line `(π)`, with multiplicity 1.

I1 builds `DetLine` only for presentations whose `Ω_P ⊗ B` and `I/I²` are free and which fit in a
*split* exact sequence with free `Ω_B`, that is, the smooth case. The node is exactly where
`Ω_B` is not projective, so the determinant of the two-term complex (not of the module `Ω_B`) is
needed. That is the missing lemma:

> **Missing lemma (I4).** Let `0 → I/I² → Ω_P ⊗ B → Ω_B → 0` hold with `Ω_P ⊗ B`, `I/I²` free of
> ranks `n, n−1`, and with `Ω_B` of rank one away from a closed subset `Z` of codimension ≥ 2 in
> the total space. Then the determinant `det(I/I²)^∨ ⊗ det(Ω_P⊗B)` compared with `det Ω_B^{**}`
> defines an ideal (the localized `c₂`) supported on `Z`. For `B = A[x,y]/(xy−π)` with `A` a DVR
> or `π` a non-zero-divisor, this ideal is `(π)` on the base.

Until that exists, `𝒪(Δ)` cannot be defined independently of `Δ`. The DRR assembly
`λ(L)^{12} ≃ 𝒪(Δ) ⊗ ⟨ω,ω⟩ ⊗ ⟨L, L⊗ω⁻¹⟩^6` is therefore **not proved**, for any `L`. The available
pieces are:
- MUM for `L = 𝒪` (§§1–6), whose `Δ` is the Weierstrass discriminant used as the *target*, not as
  a `c₂`;
- `⟨ω,ω⟩ ≅ 𝒪` (§12);
- the weight check for `L = 𝒪(3N·O)` (§13).

## 15. (A) Twists `𝒪(n·O)`, restriction sequences, the zero section, the norm pairing, VAR2 (2026-10-27)

**Status: checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_A_var2.txt`
(106 axiom reports, all `[propext, Classical.choice, Quot.sound]`; no `sorry` in the source scan).
This supersedes the blockers listed in §13, items 2 and 3, and the weight-only statement there.

**Files:** `Weight.lean`, `TwistN.lean`, `LambdaN.lean`, `LambdaVar.lean`, `ZeroSection.lean`,
`PairingN.lean`, `Var2.lean`, `Adjunction.lean`; `Infrastructure/SubBasis.lean`,
`Infrastructure/DetSES.lean`.

**The zero section (`ZeroSection.lean`).**
- `IO_eq_span`: `I_O = (x', z)`.
- `span_v_xp_zY`: `(v, x', z) = (1)`, where `v = 1 + a₁x' + a₃z − a₂x'² − a₄zx' − a₆z²` and
  `zY_mul_vY : z·v = x'³`.
- `IO_cartier`: on `D(v)`, `I_O` is generated by the non-zero-divisor `x'`; on `D(x')` and `D(z)` it
  is `(1)`. So `O` is an effective Cartier divisor. This closes the gap of §12.
- `zY_mem_IO_pow_three`: `z ∈ I_O³`, by the local-global principle.
- `mem_IO_pow_iff`: `g ∈ I_O^j ⇔` pole order of `g` at `O` is `≤ −j`.
- `IO_pow_smul_MtwY`: `I_O^j·𝒪((n+j)O) = 𝒪(nO)`.
- `nODiv n`: the divisor `n·O = V(I_O^n)`, finite free of rank `n`.
- `norm_nODiv`: `Nm_{O_{nO}/k}(u) = u(O)^n`.

**Twists for every `n` (`Weight.lean`, `TwistN.lean`).**
- `𝒪(n·O)` on `D₊(Y)` is defined as the fractional ideal `I_O^{-n} = {h : h·I_O^n ⊆ O(D₊Y)}`
  (`Mtw`), with no reference to weights.
- `Mtw_eq_Fil`: it equals the pole-order filtration `Fil n`. The proof uses the multiplicativity of
  leading coefficients (`lc_mul`).
- `range_dN_eq_top`: `H¹(𝒪(nO)) = 0` for all `n ≥ 1`, including `3 ∤ n`.
- `h0Basis`: `H⁰` is free on the monomials of weight `0, 2, …, n`.
- For `n = 0` the complex is the Čech complex of `𝒪` (`h0NZeroEquiv`, `h1NZeroEquiv`).

**Restriction sequences `0 → L(−O) → L → L|_O → 0` (`LambdaN.lean`, `LambdaVar.lean`).**
- `L|_O = 𝒪((n+1)O)/𝒪(nO)` (`QN`). It is free of rank one (`qEquiv`), and
  `IO_pow_smul_MtwY` identifies it with `L/I_O L`.
- `restrictIso_gen`: for `N ≥ 1`, `λ(𝒪((N+1)O)) ≃ λ(𝒪(NO)) ⊗ L|_O`. It sends
  `det(b, ℓ) ↦ det(b) ⊗ ℓ|_O` for **every** basis `b` and every complement `ℓ`.
- For `N = 0`, the iso goes through the connecting isomorphism `δ : 𝒪(O)|_O ≅ H¹(𝒪)`
  (`deltaEquiv_eq`; `δ[x²/y] = −[x²/y]`).
- `mulIso_tprod`: `T^{⊗(n+1)} ≃ 𝒪((n+1)O)|_O` (with `T = 𝒪(O)|_O`) is the product of local
  sections, for all sections.
- `lamNormal`: `λ(𝒪(nO)) ≃ λ(𝒪) ⊗ T^{⊗ n(n+1)/2}`.

**The pairing `⟨𝒪(nO), 𝒪(nO) ⊗ ω⁻¹⟩` in the norm convention (`PairingN.lean`, `Var2.lean`).**
- It is `pairing (nODiv n) (𝒪(nO) ⊗ ω⁻¹)`, with `ω = det T^∨` (I1).
- `restrict_generator`: `M|_{jO}` is free on `e_n ⊗ θ^∨`.
- `normIso_smul`: `⟨𝒪(nO), M⟩ ≃ (M|_O)^{⊗n}`, `N(m) ↦ (m|_O)^{⊗n}`, for every local generator.
- `fibreIso_tmul`: `M|_O ≃ T^{⊗(n+1)}`. It sends `(h⊗ψ)|_O ↦ ψ(θ)(O) · μ⁻¹(h|_O) ⊗ t₀`.

**Adjunction (`Adjunction.lean`).**
- `adjO : O_O ⊗ ω → I_O/I_O²` is base change of `det` (I1) followed by `detCoker`. The latter is the
  determinant of the conormal sequence, independent of adapted bases (`detCoker_gen`).
- `derivO_cotangentComplex`: the derivative at `O` kills `d(I/I²)`.
- `adjO_ηY`: `adjO(η_Y|_O) = [x']`.
- `t₀_dual`: `t₀ = [x²/y]` is dual to `η_Y|_O` under the pairing `([h],[g]) ↦ (hg)(O)` (`opair_mk`).

**VAR2 (`Var2.lean`).**
- `var2Iso m : λ(L)^{⊗2} ≃ λ(𝒪)^{⊗2} ⊗ ⟨L, L ⊗ ω⁻¹⟩` for `L = 𝒪((m+1)O)`. It is the composite of
  the maps above.
- `var2Iso_gen`: in coordinates, `det^{⊗2} ↦ det₀^{⊗2} ⊗ N_{nO}(e_n ⊗ θ^∨)`.
- The exponent-12 form is assembled in the DRR section.

**Scope.**
- The canonicity statements are the intrinsic characterizations listed above.
- For the `N = 0` restriction step, only the coordinate formula is proved, not an every-basis
  statement.
- Equivariance under the change-of-variables group is not proved here.

## 16. (B) The localized second Chern class `𝒪(Δ) = ⟨c₂(T_π)⟩` (I4) (2026-10-27)

**Status: checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_B_DRR.txt`.
This supersedes the blocker of §14.

**General infrastructure.**
- `Infrastructure/Fitting.lean`: Fitting ideals, defined intrinsically.
  - For a surjection `p : F → N` from a finite free module, `fitt j p` is the ideal of all minors
    `det[φ_a(v_b)]` of size `rank F − j`, where `v_b ∈ ker p` and `φ_a ∈ F^∨`.
  - **Fitting's lemma** `fitt_eq_of_surjective`: `fitt j p = fitt j q` for any two presentations.
    So `FittingIdeal R N j` is well defined (`FittingIdeal_eq`).
  - `minorIdeal_range_mulVec`: for a square matrix `P`, the top minor ideal of `range P` is
    `(det P)`.
- `Infrastructure/SingularLocus.lean`. The cotangent complex `I/I² → Ω_P ⊗ S` need not split, and
  `Ω_{S/R}` need not be projective; this replaces the determinant of I1.
  - `singIdeal R S n := Fitt_{n−1}(Ω_{S/R})`, a Fitting ideal of the cokernel of the two-term
    complex. It is independent of the presentation.
  - `singIdeal_eq`: for a hypersurface presentation in `n ≥ 1` variables with equation `f`, it is
    the Jacobian ideal `(∂f/∂X_i)`.
- `Infrastructure/Node.lean`: the node `B = A[x, y]/(xy − π)`.
  - `node_singIdeal`: `Fitt₁ Ω_{B/A} = (x, y)`.
  - `node_c2`: **`Fitt₀^A(B/Fitt₁ Ω) = (π)`**. A node contributes `(π)`, with multiplicity one.

**The Weierstrass family** (`C2Weights.lean`, `C2Data.lean`, `C2Det.lean`, `C2.lean`).
- `singIdealZ := Fitt₁(Ω)` on `D₊(Z)`. `singIdealZ_eq`: it equals `J = (F_x, F_y)`.
- `decompZ`, `indepZ`: `O(D₊Z) = ⊕_j k·m_j ⊕ H·O(D₊Z)`, where `m = (1, x, x², y, xy, x²y)` and
  `H = x³ − a₄x + a₃y − 2a₆`. The proof is a pole-order argument at `O`. `H_mem_JZ`: `H ∈ J`.
- `MxZ_eq`, `MyZ_eq`, `PmZ_eq`: multiplication by `F_x`, `F_y` on the basis `m`, and a `6 × 6`
  matrix `P` with `range P = J ∩ ⊕ k m_j`. The entries were found with Macaulay2. Every identity
  is checked in Lean; nothing is assumed from the computer algebra.
- `mem_JZ_iff`: `π_* O_Z` has the square presentation `0 → k⁶ --P--> k⁶ → O_Z → 0`.
- `PmZ_det`: **`det P = −Δ`**, by iterated Laplace expansion along sparse rows (22 explicit minors).
- `c2Ideal := Fitt₀^k(π_* O_Z)`. `c2Ideal_eq`: **`c2Ideal = (Δ)`**.
- `c2Line := c2Ideal^∨`, with canonical section the inclusion (`c2Section`). Both are defined with
  no reference to the discriminant.
- `c2LineEquiv_section`: `⟨c₂(T_π)⟩ = 𝒪(div Δ)`, compatibly with the canonical sections.

**Scope.**
- `Fitt₀` is taken on the affine chart `D₊(Z)`. The singular locus does not meet `O`, since
  `∂G/∂z(O) = −1`. That this places `Sing` inside `D₊(Z)` is proved in §20.

## 17. DRR for `L = 𝒪(n·O)` on the universal Weierstrass family (2026-10-27)

**Status: checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_B_DRR.txt`.

**Files:** `LambdaCompare.lean`, `DRRIso.lean`, `DRR.lean`; `Infrastructure/RankOneDet.lean`,
`Infrastructure/LinePowers.lean`.

**Comparison of the two models of `λ(𝒪)` (`LambdaCompare.lean`).**
- `rankOneIso`: the canonical `DetLine E F = det F ⊗ (det E)^∨ ≅ F ⊗ E^∨` for rank-one `E`, `F`.
  `rankOneIso_gen` shows it is independent of all bases.
- `lam0Equiv : lam W 0 ≃ λ(𝒪) = H⁰ ⊗ (H¹)^∨` is `rankOneIso` followed by the Čech identifications
  of §15. `lam0Equiv_gen` is basis independence.
- `lam0Equiv_lamGen0`: `lamGen0 ↦ ell`. `lam0Pow12_mumford`: `Δ • lamGen0^{⊗12}` is the Mumford
  section of §3.

**The isomorphism (`DRRIso.lean`).**
- `mumC2`: `λ(𝒪)^{⊗12} ≃ c2Line`. It is the Mumford isomorphism `λ(𝒪)^{⊗12} ≅ 𝒪(div Δ)` (§3,
  `mumford_iso`), followed by `c2LineEquiv`. It needs `Δ` to be a non-zero-divisor, so that
  `𝒪(div Δ)` is a line.
  - `mumC2_section`: the Mumford section goes to the canonical section of `⟨c₂(T_π)⟩`.
- `⟨ω, ω⟩ := N_∅(ω|_∅)` with generator `⟨η, η⟩` (`ωωLine`, `ωωGen`; §12). This uses
  `ω = 𝒪(div η)` with `div η = ∅`.
- `drrIso n : λ(𝒪(n·O))^{⊗12} ≃ (𝒪(Δ) ⊗ ⟨ω,ω⟩) ⊗ ⟨𝒪(n·O), 𝒪(n·O) ⊗ ω⁻¹⟩^{⊗6}`, for every `n ≥ 0`:
  - `n ≥ 1`: VAR2 (`var2Iso`, §15) raised to the sixth power, then `mumC2`;
  - `n = 0`: `mumC2` and the trivial pairing along `0·O`.

  The regrouping of tensor powers of lines is `drrAssemble` (`Infrastructure/LinePowers.lean`).

**The theorems (`DRR.lean`).**
- `drrIso_section n`: **`Δ • det(𝒪(n·O))^{⊗12} ↦ (c₂-section ⊗ ⟨η,η⟩) ⊗ N_{nO}(e_n ⊗ θ^∨)^{⊗6}`**.
- `universalWeierstrass_drr n`: the same for the universal curve over `ℤ[a₁, a₂, a₃, a₄, a₆]`,
  with `Δ` a non-zero-divisor (`Wuniv_Δ_mem`).

**Scope.**
- `L` ranges over `𝒪(n·O)`, `n ≥ 0`. For general `L` the general Deligne pairing is needed (§20).
- `⟨ω, ω⟩` is the norm along `div η = ∅`, not Deligne's pairing of two arbitrary representatives.
- The isomorphism is assembled from the canonical pieces above. The lines are free of rank one,
  so the content is the identification of canonical sections.

## 18. (C) Equivariance of `η` under changes of variables (2026-10-27)

**Status: checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_B_DRR.txt`.
File: `EtaChange.lean`.

Let `C = (u, r, s, t)` and `W' = C • W`. Mathlib's convention is `x = u²x' + r`,
`y = u³y' + u²s x' + t`.
- `σEquiv`: the substitution as an automorphism of `k[x, y]`.
- `σ_Fmv`: **`σ(F_W) = u⁶ F_{W'}`**.
- `PC C W`: the presentation of `O(D₊Z)_{W'}` by the coordinates `(x, y)` of `W`.
  `PC_ker`: its kernel is exactly `(F_W)`.
- `ηC = dx ∧ dy ⊗ F_W^∨`: the generator of `ω` written in the coordinates of `W`.
- `eta_change`: **`canonicalIso (PC C W) (PZ W') ηC = u⁻¹ • ηZ W'`**. The proof applies
  `canonicalIso_map` to `σ`. On `I/I²` the determinant is `u⁶`, and the Jacobian is `u⁵`. So `η`
  has weight one.

## 19. (C) Naturality of the cotangent determinant: localisation square and base change (2026-10-27)

**Status: checked.** Receipt: `verification/infrastructure/RECEIPT_2026-10-27_C_naturality.txt`
(55 axiom reports, all `[propext, Classical.choice, Quot.sound]`). This closes the open I1 items
of §§10–11, except the scope note on base change below.

**Composition over a change of rings (`DetLineBCComp.lean`).**
- `Complement.compBC`: a complement over `B` followed by one over `B → B'`.
- `ComplementBC.compRight`: a complement over `B → B'` followed by one over `B'`.
- The adapted bases compose (`Split.top_compBC`, `SplitBC.top_compRight`). This gives
  `iotaBC_compLeft` (`iotaBC ∘ iota`) and `iotaBC_compRight` (`iota ∘ iotaBC`).

**Embedding independence (`InclAut.lean`).**
- `Complement.map` and `Split.top_map`: transport of complements along isomorphisms.
- `gen_mapBasis_aut`: an automorphism `σ` of a presentation (bijective on `I/I²` and `Ω ⊗ S`) acts
  trivially on the determinant line. The proof uses `canonicalIso_map` and `canonicalIso_self`.
- `inclIso_aut`: two inclusions of presentations related by such an automorphism give the same
  comparison isomorphism.

**The localisation naturality square (`CotangentNaturality.lean`).**
- `locIso_incl`: localisation commutes with inclusions of presentations. Both composites are
  `iotaBC` of composite complements. Their maps of cotangent complexes come from equal morphisms
  of presentations (`loc_incl_u`, `loc_incl_v`).
- **`locIso_canonicalIso`**:
  `locIso P₂ ∘ (T ⊗ canonicalIso P₁ P₂) = canonicalIso (locPres P₁) (locPres P₂) ∘ locIso P₁`,
  for any two presentations with finite free conormal modules and any `T = S[1/g]`.
  - The joint presentation of the two localisations has two variables `Y₁`, `Y₂` with value
    `g⁻¹`. The embeddings `Y ↦ Y₁` and `Y ↦ Y₂` are related by the swap automorphism
    (`swapHom`), so they give the same comparison map (`inclIso_aut`).

**Change of rings (`CotangentBaseChange.lean`).**
- `bcIso φ : S' ⊗ det(P) ≃ det(Q)` for a morphism of presentations `φ : P → Q` over
  `(R → S) → (R' → S')` whose map of naive cotangent complexes has a complement over `S → S'`.
  For a base change `R → R'` with `Q` the base-changed presentation, this condition says the
  conormal module base-changes (true for flat `R → R'`, or for hypersurfaces whose equation
  stays a non-zero-divisor).
- `bcIso_incl`: change of rings commutes with inclusions.
- **`bcIso_canonicalIso`**: `bcIso φ₂ ∘ (S' ⊗ canonicalIso P₁ P₂) = canonicalIso Q₁ Q₂ ∘ bcIso φ₁`,
  where the joint presentations are compared by `jointHom φ₁ φ₂`.
- **Scope.** The statement assumes the complement condition for `jointHom φ₁ φ₂` as well as for
  `φ₁` and `φ₂`. Deriving the first from the other two is not done.

With §18 (`eta_change`), this completes item C of the 2026-10-27 request.

## 20. The singular locus lies in `D₊(Z)` (2026-10-27)

**Status: checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_A_divisors.txt`.
File: `SingY.lean`.

- `singIdealY := Fitt₁(Ω_{O(D₊Y)/k})` is the singular locus of the chart at infinity.
- **`singIdealY_sup_z`**: `Fitt₁ Ω + (z) = (1)` on `D₊(Y)`. So `Sing ∩ V(z) = ∅` and
  `Sing ⊂ D₊(Y) ∩ D₊(Z) ⊂ D₊(Z)`. The localized `c₂` of §16, computed on `D₊(Z)`, is therefore
  the global one.
- Proof: `G_z = −1 + w + z·c` with `w = x'(a₂x' − a₁)`, and `w³ ∈ (z)` since `x'³ = z·v`.

## 21. (A) The norm functor, divisors of functions, the Deligne symbol; what remains (2026-10-27)

**Status: checked** (for the items listed as proved). Receipt:
`verification/universal_weierstrass/RECEIPT_2026-10-27_A_divisors.txt`.

**Proved.**
- **Norm functor** (`Infrastructure/NormFunctor.lean`):
  - `normMap e : N_{B/k}(L) ≃ N_{B/k}(L')` for `e : L ≃ L'`, with `normMap_normOf`
    (`N(m) ↦ N(e m)`), `normMap_refl` and `normMap_trans`;
  - `normTensor : N(L) ⊗ N(L') ≃ N(L ⊗_B L')` for invertible `L`, `L'`. By `normTensor_normOf` it
    sends `N(m) ⊗ N(m') ↦ N(m ⊗ m')` for every pair, so it is independent of the generators;
  - along a finite divisor: `pairingMap`, `pairingMap_pairingOf`, `pairingMap_trans`.
- **Divisors of functions** (`DivisorZ.lean`):
  - For `f ∈ O(D₊Z)` with pole order `w ≥ 2` at `O` and leading coefficient one (`MonicPolar`),
    `decompF` and `indepF` give `O(D₊Z) = ⊕_{j<w} k·m_{s(j)} ⊕ f·O(D₊Z)`, with
    `s(j) ∈ {0, 2, …, w−1, w+1}`.
  - `zeroDivisor f`: `V(f)` is finite free of rank `w`, so `div f = V(f) − w·O` is a relative
    divisor of degree zero with finite flat parts.
  - `symbolOf f g = N_{V(f)}(g)`: the norm-convention symbol `⟨div f, g⟩` on the affine part.
    `symbolOf_mul_right` is the norm rule in `g`.
  - `norm_mul_divisor` (`DivisorNorm.lean`, targeted receipt
    `RECEIPT_2026-10-27_A_divisorNorm.txt`): `Nm_{V(fg)}(h) = Nm_{V(f)}(h)·Nm_{V(g)}(h)`. It comes
    from `0 → O/(g) --f--> O/(fg) → O/(f) → 0` and `LinearMap.det_eq_det_mul_det`. With the
    previous item, the symbol is multiplicative in both slots.
- Already available from §15: the zero section is Cartier on `D₊(Y)` and absent from `D₊(Z)`
  (`IO_cartier`); twists `𝒪(n·O)` for all `n`; the restriction sequences with their determinant
  isomorphisms; VAR2 as an isomorphism; DRR for `L = 𝒪(n·O)` (§17).

**Not proved (remaining lemmas, stated precisely).**
1. **Weil reciprocity.** For `f, g` with `MonicPolar f w`, `MonicPolar g w'`:
   `Nm_{V(f)}(g) = (−1)^{w w'} · Nm_{V(g)}(f)`.
   - The contribution of `O` is trivial for monic polar parts.
   - Checked by hand for `(x − c, y − d)`, `(x − c, x − c')`, `(y − d, y − d')`.
   - Proof plan:
     - (a) Transitivity of norms along `x : E → 𝔸¹` gives `Nm_{V(h(x))}(f) = Res(h, N(f))`,
       with `N = Nm_{A/k[x]}`.
     - (b) The characteristic polynomial of `x` on `A/f` is `N(f)`. This needs the identity
       `Nm_{(k[x]/h)/k}(q) = Res(h, q)` (not in Mathlib at this pin), and gives reciprocity for
       `(h(x), f)` via `resultant_comm`.
     - (c) For general `f = f₀ + f₁y`, `g = g₀ + g₁y` with `Res(N f, f₁)` invertible, use
       `A/f ≅ k[x]/(N f)` and the resultant identities `f₁² N(g) ≡ g₁² N(f) mod (g₀f₁ − g₁f₀)`.
     - (d) Extend to all `f`, `g` by specialisation from the universal coefficient ring, a domain,
       where `Res(N f, f₁) ≠ 0`.
2. **The Deligne pairing with an arbitrary first slot.** Define `⟨L, M⟩ := N_{div s}(M)` for a
   rational section `s` of `L` with finite flat divisor. Independence of `s` is item 1.
3. **The zero section as an ideal sheaf on the Mathlib scheme `curve W`.** The ideal is
   `(zeroSection).ker`, via `Scheme.Hom.ker`. Identifying it with `IO` on `UY` and with `⊤` on `UZ`
   needs `QuasiCompact` of the section, i.e. quasi-separatedness of `curve W`. That is not proved.

## 22. (R1) Norm = resultant (2026-10-27, resumed round)

**Status: checked.** Receipt: `verification/infrastructure/RECEIPT_2026-10-27_R1_normResultant.txt`.
File: `Infrastructure/NormResultant.lean`.

- **`norm_mk_eq_resultant`**: for a commutative nontrivial ring `R`, monic `h` and `deg q ≤ n`,
  `Algebra.norm R (AdjoinRoot.mk h q) = Polynomial.resultant h q h.natDegree n`, using Mathlib's
  Sylvester-matrix resultant.
- Proof: the Sylvester map factors as `T ∘ E`.
  - `T(a, b) = a + h b`; its matrix is upper unitriangular (`det_tMap`).
  - `E` is block-triangular, with the identity on `0 × R[X]_n` (`eMap_inr`). On the quotient it is
    multiplication by `q` on `R[X]_m ≅ R[X]/(h)` (`eMap_fst`, `det_eMap`, `det_mulMod`).

## 23. (R2) Weil reciprocity on the Weierstrass family (2026-10-27)

**Status: checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_R2_weil.txt`.
Files: `WeilReciprocity.lean`, `Infrastructure/BlockSwapSign.lean`. This supersedes item 1 of
§21.

- **`weil_reciprocity`**: for `f`, `g` with monic polar parts of orders `w`, `w'` at `O`,
  `Nm_{V(f)}(g) = (−1)^{w w'} · Nm_{V(g)}(f)`.
  - No disjointness hypothesis is needed.
  - The sign is the tame symbol at `O`; the leading coefficients are one.
- **`weil_reciprocity_rational`**: the same for rational functions `φ = f₁/f₂`, `ψ = g₁/g₂`,
  cleared of denominators. The sign is `(−1)^{(w₁+w₂)(w₁'+w₂')}`, i.e. `(−1)^{ord_O φ · ord_O ψ}`.
- **Proof** (no resultants needed; this replaces the plan (a)–(d) of §21):
  - In `Q = O/(fg)`, the family `v = (g m_i) ⊔ (f m'_j)` is the image of the standard bases of
    `O/(f) ⊕ O/(g)` under `(a, b) ↦ g a + f b`.
  - In the basis `U₁` adapted to `0 → O/(g) --f--> Q → O/(f) → 0`, `v` is block triangular, so
    `U₁.det v = Nm_{V(f)}(g)` (`basisU_det_vFam`). The other sequence gives `U₂.det v = Nm_{V(g)}(f)`.
  - Both bases are unitriangular in the standard monomial basis of `Q`, ordered by pole order, up
    to explicit permutations (`det_uFam`). This uses the refined decomposition `decompF_le` and
    the coordinate lemmas `stdBasis_repr_vanish` and `stdBasis_repr_lead`.
  - So `U₁.det U₂` is the sign of `σU`, a block swap conjugated by two transpositions. Its sign is
    `(−1)^{w w'}` (`sign_σU`, `sign_blockSwap`).

## 24. (R3) The Deligne pairing with an arbitrary first slot, from Deligne symbols (2026-10-27)

**Status: checked.** Receipt:
`verification/universal_weierstrass/RECEIPT_2026-10-27_R3_deligneSymbols.txt`. Files:
`DeligneSymbols.lean`, `Infrastructure/HomLine.lean`.

**What is represented.**
- First slot. A rational section `l = (f/f₂)·1_a` of `𝒪(a·O)` (`RSec`), with `f`, `f₂` monic
  polar of orders `w`, `w₂` and `a = w − w₂` (`RSec.deg`). Its divisor is `div l = V(f) − V(f₂)`,
  which misses `O`. Every `𝒪(a·O)`, `a ∈ ℤ`, has such sections. Two sections of the same bundle
  differ by a rational function `χ` of degree zero at `O`, with `χ(O) = 1`.
- Second slot. A bundle `M`, given near `D₊Z` by an `O(D₊Z)`-module with a frame
  `τ : O(D₊Z) ≃ M`, and its rational sections `m = (g/g₂)·τ 1`.
- Only `M` near `div l ⊂ D₊Z` enters the norm convention.

**The pairing.**
- `dLine l M = Hom(N_{V(f₂)}(M), N_{V(f)}(M)) = N_{V(f)}(M) ⊗ N_{V(f₂)}(M)^{−1}`.
- `pairing_rankOne`: `N_{V(f)}(M)` is free of rank one on `N_{V(f)}(τ 1)`.
- So `dLine l M` is free of rank one on the frame symbol `dGen l τ = ⟨l, τ 1⟩` (`dBasis`,
  `Infrastructure/HomLine.lean`).

**Deligne symbols.**
- `dSym l τ g g₂ hu = ⟨l, m⟩` for `m = (g/g₂)·τ 1`. The hypothesis `hu` says that `div m` misses the
  poles of `l` and `m` is invertible near `div l`: `IsUnit (Nm f g₂ · Nm f₂ g)`.
- `dSym_spec`: the symbol sends `N_{V(f₂)}(m)` to `N_{V(f)}(m)` (cross-multiplied).
- `dSym_unique`: it is the only element that does.

**Independence of the sections.** For `l`, `l'` of the same degree, `dTrans l l' τ` identifies the
two models.
- `dTrans_symbol`: Deligne's relation `⟨χ l, m⟩ = χ(div m) ⟨l, m⟩`, with `χ = l'/l`, holds for every
  admissible `m` with `g`, `g₂` monic polar. Here
  `χ(div m) = Nm_{V(g)}(χ) / Nm_{V(g₂)}(χ)`, cross-multiplied. The proof is eight applications
  of `weil_reciprocity`; the signs cancel because `deg l = deg l'`.
- `dTrans_trans`, `dTrans_refl`: the cocycle condition.
- `dTrans_frame`: frames that differ by a unit of the base give the same identification.

**Bilinearity.**
- First slot, on norm lines: `normMulEquiv_pairingOf`,
  `N_{V(ff')}(m) ↦ N_{V(f)}(m) ⊗ N_{V(f')}(m)` for **every** `m` (`norm_mul_divisor`).
- First slot, on symbols: `dMul_symbol`, `⟨l·l', m⟩ ↦ ⟨l, m⟩ ⊗ ⟨l', m⟩`.
- Second slot, on norm lines: `normTensorEquiv_pairingOf`, `N_D(m₁ ⊗ m₂) ↦ N_D(m₁) ⊗ N_D(m₂)` for
  every `m₁`, `m₂` and every finite divisor `D`.
- Second slot, on symbols: `dTensor_symbol`, `⟨l, m₁ ⊗ m₂⟩ ↦ ⟨l, m₁⟩ ⊗ ⟨l, m₂⟩`.

**Symmetry.** `dSymm l m : ⟨𝒪(div l), 𝒪(b·O)⟩ ≃ ⟨𝒪(div m), 𝒪(a·O)⟩`.
- `dSymm_symbol`: `⟨l, m⟩ ↦ ⟨m, l⟩` for disjoint `l`, `m`. This is `weil_reciprocity_rational`.
- On the frame symbols it is `⟨l, 1_b⟩ ↦ (−1)^{(w+w₂)(v+v₂)} ⟨m, 1_a⟩ = (−1)^{ab} ⟨m, 1_a⟩`, the
  tame symbol at `O`.
- `dSymm_symm`: it is an involution.

**`⟨ω, ω⟩`.** `ω|_{D₊Z}` has the frame `η_Z` (`τω`). For a degree-zero rational section `l = χ η`
of `ω`, `ωωAgree l : ⟨𝒪(div l), ω⟩ ≃ ωωLine`, the `η`-based `⟨ω, ω⟩ = N_∅(ω|_∅)` of §17.
- `ωωAgree_gen`: it sends `⟨l, η⟩` to `⟨η, η⟩ = ωωGen`.
- `ωωAgree_symbol`: `⟨l, m⟩ ↦ χ(div m)·⟨η, m⟩` for every admissible `m`, as Deligne's relation
  requires. Here `⟨η, m⟩ = ⟨η, η⟩` for every `m` (`ωω_eta`, because `div η = ∅`).

**Limits.**
- Bundles are represented by their rational sections of the form above. Divisors through `O` are
  not used in the first slot; `⟨𝒪(n·O), M⟩ = N_{nO}(M)` is compared in §26.
- Symbols require disjointness (`IsUnit` hypotheses). No moving lemma is proved: we do not show
  that disjoint sections exist over an arbitrary base.
- `dTrans_frame` covers frames that differ by constants. Frames that differ by a non-constant unit
  of `O(D₊Z)` are not treated; over a reduced base there are none.

## 25. (R4) `curve W` is quasi-separated; the zero section as a Mathlib ideal sheaf (2026-10-27)

**Status: checked.** Receipt:
`verification/universal_weierstrass/RECEIPT_2026-10-27_R4_zeroSectionIdeal.txt`. Files:
`ZeroSectionIdeal.lean`, `Infrastructure/TwoChartQS.lean`.

- `quasiSeparatedSpace_of_two_affine` (Infrastructure): a scheme that is the union of two affine
  opens with affine intersection is quasi-separated.
- `quasiSeparatedSpace_curve` (instance): `curve W` is quasi-separated, since `D₊Z ∩ D₊Y = UO` is
  affine.
- `σO W : Spec k ⟶ curve W` is the zero section `Spec k → D₊Y → E_W`, built from
  `σ_O : O(D₊Y) → k`. It is quasi-compact, so `(σO W).ker` is computed on affine opens by Mathlib's
  `Scheme.Hom.ker_apply`.
  - `zeroSection_ker_support`: the support is the closure of the image of `σ_O`.
  - `zeroSection_preimage_UZ`: `σ_O⁻¹(D₊Z) = ∅`. If `O` were in `D₊Z`, it would lie in the
    overlap, where `z` is a unit; but `z(O) = 0`.
  - `zeroSection_ker_UZ`: on `D₊Z` the ideal is `⊤`.
  - `zeroSection_ker_UY`: on `D₊Y`, pulled back along
    `O(D₊Y) ≅ Γ(Spec O(D₊Y), ⊤) ≅ Γ(E_W, D₊Y)`, the ideal is `I_O = ker σ_O`. This is the ideal used
    by `nODiv`, `pairingN` and VAR2. The proof uses Mathlib's
    `ker_ideal_of_isPullback_of_isOpenImmersion` and `ΓSpecIso_naturality`.
- So the divisor `O` used in the chart computations is the closed subscheme `V((σO W).ker)` of the
  Mathlib scheme. Its powers `I_O^n` are not compared with the Mathlib ideal-sheaf powers here.

## 26. (R5) DRR for `L = 𝒪(D)`, `D` the divisor of a rational section (2026-10-27)

**Status: checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_R5_drrDivisor.txt`
(10 reports, standard). File: `DRRDivisor.lean`.

**Covered.**
- `L = 𝒪(n·O)` with `n ≥ 0`, presented as `𝒪(D)` for **any** rational section
  `l = (f/f₂)·1_n` of degree `n` (`RSec`, `l.w = n + l.w₂`), where `D = div l = V(f) − V(f₂)`.
- Such sections exist for every `n ≥ 0`, for example `zmon (n+2)/x`.

**Not covered.**
- `n < 0`: `λ(𝒪(n·O))` is only built for `n ≥ 0`.
- Bundles not isomorphic to some `𝒪(n·O)`, for example `𝒪(P − O)` for a section `P ≠ O`.
- First-slot divisors meeting `O`, other than `n·O` itself (that case is `drrIso`, §17).
- `λ(𝒪(D))` is `λ(𝒪(n·O))`, since `𝒪(D) = 𝒪(n·O)` with rational section `l`. The new content is
  the pairing in the divisor-`D` model.

**Second slot `M = L ⊗ ω⁻¹`.**
- On `D₊Y`: `Mn W n`, with generator `m0 = e_n ⊗ θ^∨`.
- On `D₊Z`: `ω_Z⁻¹` (`ωZinv`), with the frame `τM 1 = −η_Z^∨`. This is the frame `1_n ⊗ η^∨` for
  the global `η = (−η_Z, η_Y)` of `omega_trivialization`.
- A test section `m = (g/g₂)(1_n ⊗ η^∨)` that is regular near `O` is given by `g`, `g₂` monic polar
  of orders `n + v₂`, `v₂`, and its value `g_Y ∈ 𝒪(n·O)(D₊Y)`. They are glued by
  `resZ g = g_Y · resZ g₂`.

**Results.**
- `pairingOf_nODiv_lc`: `N_{nO}(h ⊗ θ^∨) = lc_n(h)^n · N_{nO}(m0)` for every `h ∈ 𝒪(n·O)(D₊Y)`.
- `lc_glue`: the gluing forces `lc_n(g_Y) = 1`.
- `cmpN l n : ⟨𝒪(n·O), M⟩ ≃ ⟨𝒪(D), M⟩`, with `N_{nO}(m0) ↦ (−1)^n ⟨l, 1_n ⊗ η^∨⟩`.
- `cmpN_symbol`: Deligne's relation `⟨l, m⟩ = χ(div m) ⟨1_n, m⟩`, with `χ = f/f₂`, for **every**
  test section `m` (cross-multiplied). The proof is rational Weil reciprocity; `(−1)^n` is the tame
  symbol at `O`.
- `cmpN_symbol_zmon`: explicit test sections for every `n ≥ 2` (`g = zmon n · y`, `g₂ = y`,
  `g_Y = e_n`).
- `cmpN_trans`: `cmpN l' = cmpN l ≫ dTrans l l'`.
- **`drrIsoD`**: `λ(𝒪(D))^{⊗12} ≃ (𝒪(Δ) ⊗ ⟨ω, ω⟩) ⊗ ⟨𝒪(D), 𝒪(D) ⊗ ω⁻¹⟩^{⊗6}`, for `Δ` a
  non-zero-divisor.
- **`drrIsoD_section`**: `Δ • det^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ ⟨l, 1_n ⊗ η^∨⟩^{⊗6}`. The sign
  `(−1)^{6n}` is `1`.
- **`drrIsoD_trans`**: changing `l` to `l'` composes with `dTrans l l'`, so the canonical sections
  correspond.
- `universalWeierstrass_drr_divisor`: the statement over `ℤ[a₁, …, a₆]`.
- The factor `⟨ω, ω⟩` may also be taken in the divisor model through `ωωAgree` (§24).

**Limits.** These are the limits of §24 and the coverage above. No moving lemma is proved, and
first-slot divisors through `O` other than `n·O` are not treated.

## 27. (S1) `H⁰`, `H¹` and `λ` of `𝒪(−m·O)`, `m ≥ 1` (2026-10-27)

**Status: checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_S1_lambdaNeg.txt`
(8 reports, standard). File: `LambdaNeg.lean`.

**The model.** On `D₊Z` the bundle is `O`. On `D₊Y` it is `I_O^m`:
- `mem_negY_iff`: `h ∈ Fil(−m) ⟺ h = resY g` for some `g ∈ I_O^m`. This rests on `mem_IO_pow_iff`.
- The Čech differential is `dNeg W m : O(D₊Z) × I_O^m → O(D₊Y ∩ D₊Z)`, `(f, h) ↦ f| − h`.

**Results.**
- `H0Neg_trivial`: `H⁰ = 0`.
- `h1NegEquiv : H¹ ≃ k^m`, with coordinates the coefficients of the monomials of weight
  `1, −1, …, −(m−1)`. These are the monomials with negative `y`-exponent and weight `> −m`, which
  neither chart reaches (`ker_h1Coord`, `h1Coord_surjective`).
- `finrank_H1Neg`, `finrank_H0Neg`: `χ = −m = deg`.
- `lamNeg W m = det H⁰ ⊗ (det H¹)^∨` (cohomological indexing), free of rank one on `lamNegGen`
  (`lamNegBasis`).

**Not included.** The restriction sequences for negative degrees, and the VAR2 / DRR
isomorphisms for `n < 0`. See §31 for what is assembled.

## 28. (S2) A bundle not of the form `𝒪(n·O)`: `𝒪(O − Q)` for a section `Q = (x₀, 0)` (2026-10-27)

**Status: checked.** Receipt:
`verification/universal_weierstrass/RECEIPT_2026-10-27_S2_pointBundle.txt` (8 reports, standard).
File: `PointBundle.lean`.

**The section and its ideal.**
- `evQ : O(D₊Z) → k` is evaluation at an affine section `Q = (x₀, y₀)`.
- Its kernel `mQ` is the ideal of `Q`.

**The case `y₀ = 0`.** Then `Q` does not meet `D₊Y`:
- `mQ_overlap`: `mQ` generates the unit ideal on the overlap;
- `not_mem_UY`: `y` is a unit there.

**The bundle `𝒪(O − Q) ⊂ 𝒪(O)`.**
- It is `mQ` on `D₊Z` and `𝒪(O) = Fil 1` on `D₊Y`.
- Its Čech differential is `dQ`.

**Results.**
- `H0Q_trivial`: `H⁰ = 0`; `range_dQ_eq_top`: `H¹ = 0`.
- `lamQ` is free of rank one on the canonical `lamQGen`.
- `evH0_bijective`: `H⁰(𝒪(O)) ≅ k_Q`. This is the long exact sequence of
  `0 → 𝒪(O − Q) → 𝒪(O) → k_Q → 0`.
- `WQ` gives a base with such a `Q`; see Amendment S2b for its final form, on which `Q` is
  smooth. `WQ_cohomology` states the vanishing there.

**Comparison with `𝒪(n·O)`.** `χ = 0` and `H⁰ = 0`, while `H⁰(𝒪) = k`. So the cohomology is not
that of any `𝒪(n·O)`. Bundle isomorphisms are not defined in the chart model, so only cohomology is
compared.

**Not formalized.**
- `𝒪(P − O) ≅ 𝒪(O − Q)` for `P = −Q`, via `x − x₀`.
- Sections `Q` with `y₀ ≠ 0`, which meet both charts.

**Amendment S2b (2026-10-27, checked).** Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-27_S2b_pointInvertible.txt` (7 reports,
standard). File: `PointInvertible.lean`. The S2 receipt was regenerated for the amended
`PointBundle.lean`.

*Correction to S2.* `m_Q` is invertible only where `Q` is a smooth point of the fibre. So
`𝒪(O − Q)` is a line bundle only then. Without that condition, the `H⁰`/`H¹` computation of S2 is
for the rank-one torsion-free module.

*Results.*
- `weqZ`: the Weierstrass equation in `O(D₊Z)`.
- `y_mul_eq`: `y(y + a₁x + a₃) = (x − x₀)g(x)`.
- `mQ_eq_span`: `m_Q = (x − x₀, y)`.
- `mQ_mul_JQ`: if `u = a₁x₀ + a₃` (`= ∂F/∂y` at `Q`) is a unit, then `m_Q · J_Q = (x − x₀)`, where
  `J_Q` is the ideal of `−Q`.
- `monicPolar_x_sub`: `x − x₀` is a non-zero-divisor.
- Hence `m_Q` is invertible, and `𝒪(P − O) ≅ 𝒪(O − Q)` for `P = −Q` via `x − x₀`, at the level of
  ideals.

*Changed base.* `WQ` is now `ℤ[a₁, a₂, a₄, x₀]` with `a₃ = 1 − a₁x₀` (so `u = 1`) and
`a₆ = −(x₀³ + a₂x₀² + a₄x₀)`. `WQ_mQ_invertible` states the invertibility there.

## 29. (S3) Symbols without disjointness; a first-slot divisor through `O` (2026-10-27)

**Status: checked.** Receipt:
`verification/universal_weierstrass/RECEIPT_2026-10-27_S3_effectiveSymbols.txt` (6 reports,
standard). File: `EffectiveSymbols.lean`.

**No moving lemma, by design.** Over `ℤ[a₁, …, a₆]` the units are `±1`. So disjointness means
that a resultant equals `±1`, which is rare. A moving lemma in the classical form is therefore not
the right tool over this base, and none is proved. Instead the disjointness hypotheses are
removed:
- For an effective first slot `D`, the symbol `⟨𝒪(D), m⟩ = N_D(m)` is an element of `N_D(M)` for
  every `m`.
- Weil reciprocity holds without disjointness (§23).

**Results.**
- `effTrans_symbol`: for `V(f)`, `V(f')` of the same degree, the canonical transport satisfies
  `Nm_{V(g)}(f') · effTrans(N_{V(f)}(m)) = Nm_{V(g)}(f) · N_{V(f')}(m)` for **every** `m = g·τ1`,
  with no unit hypothesis. `effTrans_trans`, `effTrans_refl`: the cocycle condition.
- `dTrans_eq_conj`: the rational-section identification `dTrans` of §24 is conjugation by the
  effective transports of numerator and denominator. So it is pinned down without disjointness.
- **Through `O`.** `effCmp hf : N_{nO}(M) ≃ N_{V(f)}(M)` for `M = 𝒪(n·O) ⊗ ω⁻¹` and `f` monic polar
  of order `n`.
  - `effCmp_symbol`: `N_{V(f)}(m) = Nm_{V(h)}(f) · effCmp(N_{nO}(m))` for every global section
    `m = h·(1_n ⊗ η^∨)`, with `h` monic polar of order `n`. Here `n·O` is a first-slot divisor
    through `O`, and no disjointness is assumed. The tame sign is `(−1)^n`.

**Not done.**
- First-slot divisors `V(f) + c·O` with both parts nonzero.
- Rational second-slot test sections whose denominators meet `div l`. These are not elements of
  `M`, so a symbol for them needs the denominator to be invertible.

## 30. (S4) Gluing the chart modules; `I_O^n` against the Mathlib ideal sheaf (2026-10-27)

**Status: checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_S4_glue.txt`
(9 reports, standard). Files: `ChartGlue.lean`, `ZeroSectionPow.lean`,
`Infrastructure/IdealComapPow.lean`.

**Ideal powers.** Let `𝓘 = (σO W).ker` be the Mathlib ideal sheaf of the zero section (§25).
- `zeroSection_ker_pow_UY`: `𝓘^n` (power in Mathlib's `IdealSheafData` semiring), pulled back
  along `O(D₊Y) ≅ Γ(E_W, D₊Y)`, is `I_O^n`. This is the ideal of `nODiv`, `pairingN` and VAR2.
- `zeroSection_ker_pow_UZ`: on `D₊Z`, `𝓘^n = ⊤`.
- The general lemma is `comap_pow_of_bijective`.

**Gluing data.** On the two-chart curve, a quasi-coherent sheaf is two chart modules with an
isomorphism over the overlap ring. There is no triple overlap.
- `𝒪(n·O)`:
  - `isLocalizedModule_MtwY`: `I_O^{-n} → O_ov` is the localization at `z`.
  - `ovMtwEquiv`: `O_ov ⊗ I_O^{-n} ≅ O_ov`.
  - `glueN` is the transition, and `mem_glueN_iff` describes its sections.
  - `glueN_H0N`: the Čech `H0N` is exactly `H⁰` of the glued sheaf.
- `𝒪(n·O) ⊗ ω⁻¹`:
  - `glueM` identifies the frames `1_n ⊗ η^∨`, `τM 1` on `D₊Z` and `1 ⊗ θ^∨` on `D₊Y`.
  - `glueM_frames_dual`: these frames are dual to the global `η = (−η_Z, η_Y)` of
    `omega_trivialization`. So `glueM` is the twisted dual of the transition of `ω`.
  - `mem_glueM_iff`: `(τM h, g_Y ⊗ θ^∨)` glue iff `resZ h = g_Y`. This is exactly the hypothesis
    `hglue` of `effCmp_symbol` and `cmpN_symbol`.

**Not done.**
- Converting the gluing datum into a Mathlib `SheafOfModules` on `curve W`.
- The direct construction of the dual of the `ω` transition through base change of duals. The
  frames are used instead, with `glueM_frames_dual`.

## 31. (S5) Adjunction at a smooth section `Q`; DRR for `L = 𝒪(O − Q)` (2026-10-27)

**Status: checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_S5_drrPoint.txt`
(18 reports, standard). Files: `AdjunctionQ.lean`, `DRRPoint.lean`.

**Hypotheses.** `Q = (x₀, 0)` is an affine section and `u = a₁x₀ + a₃` is a unit, so `Q` is smooth
on every fibre (§28, S2b).

**Adjunction at `Q`** (`AdjunctionQ.lean`).
- `derivQ` is the derivative at `Q`. `derivQ_cotangentComplex`: it kills `d[F]`, by the explicit
  identity `Fx_Fy_identity`.
- `adjQ : O_Q ⊗ ω → m_Q/m_Q²` is the base change of `det` followed by the determinant of the conormal
  sequence. `adjQ_gen`: it does not depend on the adapted bases.
- `adjQ_ηZ`: `adjQ(η_Z|_Q) = u⁻¹ [x − x₀]`.
- `tanQ : O(D₊Z) → k[ε]` is the tangent vector at `Q`, and `ψcoordQ` is the induced coordinate.
  `ψQ_eq_smul` with `ψcoordQ_xCot`: `m_Q/m_Q²` is free of rank one on `[x − x₀]`.

**The pairing** (`DRRPoint.lean`). With `M = L ⊗ ω⁻¹`:
- `pairL = ⟨𝒪(O), M⟩ ⊗ ⟨𝒪(Q), M⟩^∨`, the norm convention for the first-slot divisor `O − Q`.
- `⟨𝒪(O), M⟩ = pairingN W 1`: near `O` the bundle `L` is `𝒪(O)`.
- `pairQ = N_Q(M|_Q)` with `M|_{D₊Z} = m_Q ⊗ ω_Z⁻¹`. `pairQ_generator`: it is free of rank one.
  This uses `eq_smul_gQ0` and `mulBy_gQ0_bijective`.
- `valueQ_adj`: `valueQ(1 ⊗ (h ⊗ ψ)) = ψ(w)` for every `w` with `adjQ w = [h]`. So `valueQ` is the
  pairing through adjunction.
- `φQ` is the functional induced by `valueQ` (`φQ_pairingOf`), and `kToDual_one` shows it generates
  the dual of `pairQ`.

**λ.**
- `lamLQ : λ(L) ≃ λ(𝒪(O))`, with `lamLQ_gen`: the canonical generator `det(∅)` maps to
  `lamGen 0`.
- `evH0_h0b`: the section defining `lamGen 0` evaluates to `1` at `Q`. So `lamLQ` is the
  determinant of `0 → L → 𝒪(O) → k_Q → 0`.

**DRR.**
- **`drrIsoQ hΔ : λ(L)^{⊗12} ≃ (𝒪(Δ) ⊗ ⟨ω, ω⟩) ⊗ ⟨L, L ⊗ ω⁻¹⟩^{⊗6}`**.
- **`drrIsoQ_section`**: `Δ • det(∅)^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ (N_O(e₁ ⊗ θ^∨) ⊗ φQ)^{⊗6}`.
- **`universalWeierstrass_drr_point`**: the statement over the universal curve with a smooth
  section, `ℤ[a₁, a₂, a₄, x₀]` with `a₃ = 1 − a₁x₀` and `a₆ = −(x₀³ + a₂x₀² + a₄x₀)`.
  `WQ_Δ_ne_zero` holds because the specialisation `y² + y = x³ − x` has `Δ = 37`.

**Limits.**
- Only sections `Q` with `y₀ = 0` (so that `Q ∉ D₊Y`) and `u` a unit.
- The isomorphism is assembled from DRR for `𝒪(O)` and the canonical comparisons above. It is not
  derived from a general VAR2 for `L`.
- The identification `⟨𝒪(O − Q), M⟩ = ⟨𝒪(O), M⟩ ⊗ ⟨𝒪(Q), M⟩^∨` is the norm-convention definition
  for the divisor `O − Q`.

## 32. Coverage of DRR on the branch (2026-10-27)

DRR is proved, with canonical sections, for these line bundles:

| `L` | Theorem | Section |
|---|---|---|
| `𝒪(n·O)`, `n ≥ 0`; pairing in the `n·O` model | `drrIso`, `drrIso_section`, `universalWeierstrass_drr` | §17 |
| `𝒪(D)` with `D = V(f) − V(f₂)` the divisor of any rational section `(f/f₂)·1_n` of `𝒪(n·O)`, `n ≥ 0`; pairing in the divisor-`D` model, compatible with changing the section | `drrIsoD`, `drrIsoD_section`, `drrIsoD_trans`, `universalWeierstrass_drr_divisor` | §26 |
| `𝒪(O − Q)` for an affine section `Q = (x₀, 0)` with `a₁x₀ + a₃` a unit. This bundle is not isomorphic to any `𝒪(n·O)` | `drrIsoQ`, `drrIsoQ_section`, `universalWeierstrass_drr_point` | §31 |

Represented but **without** DRR:
- `𝒪(−m·O)`, `m ≥ 1`. `H⁰`, `H¹` and `λ` are built (§27). Still missing:
  - the restriction sequences in negative degree, with their connecting maps;
  - the norm `N_{mO}` for the negative twists `I_O^m ⊗ ω⁻¹`;
  - the resulting VAR2.
- `𝒪(O − Q)` without smoothness at `Q` (a torsion-free module, §28).

Not represented:
- sections `Q` with `y₀ ≠ 0`;
- `𝒪(n·O − Q)` for `n ≠ 1`;
- general elements of `Pic(E/S)`.

## 33. DRR for `L = 𝒪(−m·O)`, `m ≥ 1` (2026-10-27, round T, item 1)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_T1_drrNeg.txt`. It has 23 axiom
reports, all `[propext, Classical.choice, Quot.sound]`. Files:
- `Infrastructure/LineDual.lean`;
- `UniversalWeierstrass/RestrictNeg.lean`, `PairingG.lean`, `Var2Neg.lean`, `DRRNeg.lean`.

Write `S = 𝒪(−O)|_O` (the conormal line) and `FQ w = 𝒪(w·O)|_O = Fil w / Fil (w−1)`.

**Restriction sequences** (`RestrictNeg.lean`).
- `deltaNeg m : 𝒪(−m·O)|_O → H¹(𝒪(−(m+1)·O))`, `[h] ↦ −[h]`, is the connecting map of
  `0 → 𝒪(−(m+1)·O) → 𝒪(−m·O) → 𝒪(−m·O)|_O → 0`. Since `H⁰ = 0` in negative degree, the long
  exact sequence is `0 → FQ(−m) → H¹(−(m+1)) → H¹(−m) → 0`, split by `splitNeg`.
- `restrictNeg m : λ(𝒪(−m·O)) ≃ λ(𝒪(−(m+1)·O)) ⊗ FQ(−m)`.
  `restrictNeg_gen`: for **every** splitting `s` of `δ`, every basis `bF` and `b = π ∘ s.ℓ`, it maps
  `det(b)^∨ ↦ det(δ bF, s.ℓ)^∨ ⊗ bF`. So it is the determinant of the sequence, with no choice.
- `restrictNegZero : λ(𝒪) ≃ λ(𝒪(−O)) ⊗ 𝒪|_O`, with `restrictNegZero_gen` for every basis.
- `h1NegBasis_det_h1Ad`: the adapted basis has determinant `(−1)^{m+1}` against the reference
  basis. Hence `restrictNeg_lamNegGen`: `det ↦ (−1)^{m+1} det ⊗ [e_{−m}]`.

**Twists of every weight** (`PairingG.lean`).
- `FilY w` is `𝒪(w·O)` on `D₊Y` for `w ∈ ℤ`. `IO_pow_smul_FilY`: `I_O^j · 𝒪((w+j)·O) = 𝒪(w·O)`.
- `MG w = 𝒪(w·O) ⊗ ω⁻¹`, with the local generator `m0G w = e_w ⊗ θ^∨`.
- `restrictG_generator`: `M|_{jO}` is free of rank one on `1 ⊗ m0G w`, for all `j` and `w`.
- `pairingG w j = N_{jO}(MG w)`; `pairingG_generator`.

**VAR2** (`Var2Neg.lean`).
- `mulS j : S^{⊗j} ≃ FQ(−j)`. `mulS_tprod`: `h₁|_O ⊗ ⋯ ⊗ h_j|_O ↦ (h₁⋯h_j)|_O`.
- `lamNormalNeg m : λ(𝒪) ≃ λ(𝒪(−(m+1)·O)) ⊗ S^{⊗ m(m+1)/2}`. It is built from `restrictNegZero`,
  `restrictNeg` and `mulS⁻¹`. `lamNormalNeg_gen` gives it on generators, up to the sign `negSign m`,
  which squares to one.
- `normIsoG : N_{jO}(M) ≃ (M|_O)^{⊗j}`. `normIsoG_smul`: `N(m) ↦ (m|_O)^{⊗j}` for every local
  generator `m`.
- `fibreIsoG : M|_O ≃ FQ(w+1)`. `fibreIsoG_tmul`: `(h ⊗ ψ)|_O ↦ ψ(θ)(O)·[h·t]`, where `t = x²/y`
  is dual to `x'`, as in §15.
- `pairingNormalNeg m : N_{(m+1)O}(L ⊗ ω⁻¹) ≃ S^{⊗ m(m+1)}`, for `L = 𝒪(−(m+1)·O)`.
- `var2NegRaw m : λ(𝒪)^{⊗2} ≃ λ(L)^{⊗2} ⊗ N_{(m+1)O}(L ⊗ ω⁻¹)`, with `var2NegRaw_gen`.
- **`var2Neg m : λ(L)^{⊗2} ≃ λ(𝒪)^{⊗2} ⊗ ⟨L, L ⊗ ω⁻¹⟩`**, with
  `⟨L, L ⊗ ω⁻¹⟩ = pairNeg m = N_{(m+1)O}(L ⊗ ω⁻¹)^∨`. This is the norm convention
  `⟨𝒪(−D), M⟩ = N_D(M|_D)^∨`, as in §31.
  - It is `var2NegRaw` transposed by `transposeLine`, which uses the coevaluation
    `k ≃ P ⊗ P^∨`. `coevLine_indep`: the coevaluation does not depend on the basis.
  - `var2Neg_gen`: `det^{⊗2} ↦ det₀^{⊗2} ⊗ N(e ⊗ θ^∨)^∨`.

**DRR** (`DRRNeg.lean`).
- **`drrIsoNeg hΔ m : λ(L)^{⊗12} ≃ (𝒪(Δ) ⊗ ⟨ω, ω⟩) ⊗ ⟨L, L ⊗ ω⁻¹⟩^{⊗6}`**, for `L = 𝒪(−(m+1)·O)`.
- **`drrIsoNeg_section`**: `Δ • det^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ (N(e ⊗ θ^∨)^∨)^{⊗6}`.
- **`universalWeierstrass_drr_neg`**: the universal family over `ℤ[a₁, …, a₆]`.

**Limits.**
- The pairing is computed in the `(m+1)·O` model. The comparison with `⟨𝒪(D), ·⟩` for other
  divisors `D` linearly equivalent to `−(m+1)·O` is not built here. `drrIsoD` (§26) covers that
  only in nonnegative degree.
- The isomorphisms are defined basis-to-basis. Their canonicity is carried by the
  characterization theorems listed above.

## 34. `𝒪(n·O − Q)` for every `n ∈ ℤ`, `Q = (x₀, 0)` (2026-10-27, round T, item 2)

The receipt is `verification/universal_weierstrass/RECEIPT_2026-10-27_T23_uniform.txt`, together
with §35. The files are:
- `Infrastructure/CechPointStep.lean`, `DetStep.lean`, `PointStepBases.lean`;
- `UniversalWeierstrass/TwistQ.lean`.

**Point steps** (`CechPointStep.lean`). A `PointStep d' d F` is a subcomplex `C' ⊂ C` of two-term
complexes with `C/C' ≃ F[0]`. Its fields say that `H⁰(C/C') = F` via `e` and `H¹(C/C') = 0`. The
long exact sequence `0 → H⁰(C') → H⁰(C) → F → H¹(C') → H¹(C) → 0` is proved there, with the
connecting map `conn`. Two regimes follow:
- `H⁰(C) → F` onto ⇒ `H¹(C') ≅ H¹(C)`;
- `H⁰(C) → F` zero ⇒ `H⁰(C') ≅ H⁰(C)` and `conn` is injective.

**Determinants** (`DetStep.lean`, `PointStepBases.lean`).
- `detStepS : DetLine E M ≃ DetLine E N ⊗ L` for `0 → N → M → L → 0`.
- `detStepZ : DetLine M F ≃ DetLine M' F ⊗ L` for `0 → L → M' → M → 0`.
- `detCongr` transports `DetLine` along isomorphisms.
- Each is characterized for **every** splitting and basis: `detStepS_gen`, `detStepZ_gen`,
  `detCongr_gen`.
- `kerBasis` gives the basis `h_{j+1} − c_j h_0` of the kernel.
- `det_rotate_unipotent` computes the sign `(−1)^r` of the adapted basis.

**The bundle** (`TwistQ.lean`). `Q = (x₀, 0)` misses `D₊Y`, so `𝒪(n·O − Q)` is `m_Q` on `D₊Z` and
`𝒪(n·O)` on `D₊Y`.
- The Čech differentials are `dQP n` (`n ≥ 0`) and `dQN m` (`n = −m`).
- `stepP` and `stepN` are the restriction sequences `0 → L(−Q) → L → k_Q → 0`, with `e` the
  evaluation at `Q`.

The cohomology:
- `n ≥ 0`: the section `1` evaluates to `1`, so `h1QPEquiv : H¹(L(−Q)) ≅ H¹(L)`. `h0QPBasis` is the
  basis `s_j − s_j(Q)·1`.
- `n < 0`: `H⁰ = 0` and `0 → k → H¹(L(−Q)) → H¹(L) → 0`. `splitQN` splits it by the classes of
  the weight-`w_j` monomials, and `h1QNBasis` is the resulting basis.

`rQP n` and `rQN m` are the determinant isomorphisms `λ(L) ≃ λ(L(−Q)) ⊗ k`:
- `rQP_gen`: `det ↦ (−1)^{h⁰−1} det' ⊗ 1`;
- `rQN_gen`: `det ↦ det' ⊗ 1`.

## 35. A uniform VAR2, and DRR from it (2026-10-27, round T, item 3)

Files: `Infrastructure/Var2Step.lean`, `DualStep.lean`; `UniversalWeierstrass/Var2Uniform.lean`,
`DRRUniform.lean`.

**The step lemma** (`Var2Step.lean`). Take `0 → L(−S) → L → F → 0` along a section `S`, with
- `r : λ(L) ≃ λ(L(−S)) ⊗ F`, and
- `q : ⟨L, L ⊗ ω⁻¹⟩ ≃ ⟨L(−S), L(−S) ⊗ ω⁻¹⟩ ⊗ F^{⊗2}`.

Then `var2Up` turns VAR2 for `L(−S)` into VAR2 for `L`, and `var2Down` does the reverse. `var2Down`
cancels the line `F^{⊗2}` (`cancelLine`). Both track generators (`var2Up_apply`,
`var2Down_apply`).

**Induction on the divisor** (`Var2Uniform.lean`, `DRRUniform.lean`). Every VAR2 below is built
from VAR2 for `𝒪` (the identity, `vP0`) by these two operations only.

| class | VAR2 | `r` | `q` |
|---|---|---|---|
| `𝒪(n·O)`, `n ≥ 0` | `vP` | `restrictStep` | `qP`: regrouping `N_{nO} ≅ T^{⊗n(n+1)}` with `L|_O ≅ T^{⊗(n+1)}` |
| `𝒪(−(m+1)·O)` | `vM` | `restrictNegZero`, `restrictNeg` | `qM0`, and `qM = dualStep(qN)`, where `qN` regroups `N_{jO} ≅ S^{⊗j(j−1)}` |
| `𝒪(n·O − Q)`, `n ≥ 0` | `vQP` | `rQP` | `qQ`: `⟨𝒪(Q), M⟩^∨ ≅ k` by the adjunction functional `φQ` |
| `𝒪(−(m+1)·O − Q)` | `vQN` | `rQN` | `qQ` |

The pairing is in the norm convention: `⟨𝒪(n·O − Q), M⟩ = ⟨𝒪(n·O), M⟩ ⊗ N_Q(M|_Q)^∨`. Near `O`,
`𝒪(n·O − Q) = 𝒪(n·O)` because `Q ∉ D₊Y`, and on `D₊Z`, `M = m_Q ⊗ ω_Z⁻¹` for every `n`.

**DRR.** `drrP`, `drrM`, `drrQP` and `drrQN` come from the uniform VAR2 together with Mumford
(`mumC2`). Each has a section theorem:
`Δ • det^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ p^{⊗6}`, where `p` is the canonical pairing generator.

Universal instances:
- `universalWeierstrass_drr_uniform`: `𝒪(n·O)` for all `n ∈ ℤ`, over `ℤ[a₁, …, a₆]`;
- `universalWeierstrass_drr_twistQ`: `𝒪(n·O − Q)` for all `n ∈ ℤ`, over `WQ = ℤ[a₁, a₂, a₄, x₀]`.

**Limits.**
- The pairing steps `qP` and `qN` regroup normal forms in `T = 𝒪(O)|_O` and `S = 𝒪(−O)|_O`. Their
  ingredients `normIso`, `fibreIso`, `mulIso` and `mulS` are characterized intrinsically; the
  regrouping itself is on generators.
- `qM0` identifies three canonically trivial lines on their generators.
- Only one section `Q`, with `y₀ = 0`, is covered here.

## 36. Sections `Q = (x₀, y₀)` with `y₀` a unit; `𝒪(n·O − Q)` for every `n ∈ ℤ` (2026-10-27, round T, item 2b)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_T2b_sectionY.txt` (28 axiom reports, all `[propext, Classical.choice, Quot.sound]`).

**The section on `D₊Z`** (namespace `PtY`; files `PointGeneral.lean`, `AdjunctionQY.lean`,
`PairQY.lean`). These generalize §28–§31 from `y₀ = 0` to arbitrary `y₀`, with
`u = −F_y(Q) = 2y₀ + a₁x₀ + a₃` a unit.
- `m_Q = (x − x₀, y − y₀)`.
- Adjunction at `Q`: `adjQ_ηZ : η_Z|_Q ↦ u⁻¹[x − x₀]`, with `adjQ_gen` showing it does not
  depend on the adapted bases.
- The tangent vector is `y ↦ y₀ + u⁻¹F_x(Q)ε`.
- `pairQ = N_Q(m_Q ⊗ ω_Z⁻¹)` is free of rank one. Its functional `φQ` is the adjunction pairing
  (`valueQ_adj`).

**The bundle.** Since `y₀` is a unit, `Q` lies in the overlap.
- `TwistQY.lean`: `evOv` is evaluation at `Q` on `O(D₊Y ∩ D₊Z)`, and `evOv_resZ` says it extends
  `evQ`. `𝒪(n·O − Q)` is `m_Q` on `D₊Z`, `𝒪(n·O)(D₊Y) ∩ ker evOv` on `D₊Y`, and `ker evOv` on the
  overlap. `stepPY` and `stepNY` are the restriction sequences.
- `TwistGen.lean` reuses the §34 constructions for any point step. It gives `rPY_gen` and
  `rNY_gen`.

**Near `O`** (`CmpQY.lean`). `gY = 1 − (y₀z)^{j+1}` vanishes at `Q` and is `≡ 1 mod I_O^j`.
- `baseChange_bijective_mod` (`Infrastructure/BaseChangeIncl.lean`) shows that `L(−Q) ⊂ L`
  becomes an isomorphism on `j·O`.
- `cmpPY_eq` and `cmpNY_eq`: the resulting comparison of norms is the functoriality map
  `pairingMap` (`NormMap.lean`).

**VAR2 and DRR** (`DRRUniformY.lean`). The pairing is in the norm convention:
- `pairPY n = N_{nO}(L(−Q) ⊗ ω⁻¹) ⊗ pairQ^∨`;
- `pairNY m = N_{(m+1)O}(…)^∨ ⊗ pairQ^∨`.

`vPY` and `vNY` are `var2Down` steps from the uniform `vP` and `vM`. `drrPY` and `drrNY` come with
section theorems. `universalWeierstrass_drr_twistQY` is over `ℤ[a₁, a₂, a₄, x₀]` with `Q = (x₀, 1)`
(`a₃ = −1 − a₁x₀`); the specialization `y² − y = x³ − x` has `Δ = 37`.

**Coverage after round T.** DRR with canonical sections holds for:
- `𝒪(n·O)`, `n ∈ ℤ`;
- `𝒪(n·O − Q)`, `n ∈ ℤ`, for one smooth affine section `Q` with `y₀ = 0` or `y₀` a unit;
- `𝒪(D)` for divisors of rational sections of `𝒪(n·O)`, `n ≥ 0` (§26).

Not covered:
- several distinct sections;
- positive coefficients at sections other than `O`;
- sections whose `y₀` is neither `0` nor a unit.
