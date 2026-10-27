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
