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
3. **Čech versus derived pushforward.** `H0`, `H1` are the cohomology of the Čech complex of the
   actual standard affine cover; the comparison with Mathlib sheaf cohomology of `Proj` is not
   proved (Mathlib lacks it). That `OvRing` is the localisation of `ZRing` at `y` is proved.
4. **Coordinate changes `y ↦ y + s x + t`, and base change of `λ` itself.** Scalings and
   translations `x ↦ x + r` preserve the standard cover and are done (clauses (2), (2′)). The
   changes with `s` or `t` move the line `Y = 0`, hence `D₊(Y)`. Treating them needs Čech
   independence of the cover (a refinement through `D₊(Y) ∩ D₊(Y + sX + tZ)`), which is not done.
   Base change is proved for the `H¹` generator (an `f`-semilinear map of Čech complexes, clause
   (2″)) and for `Δ`. The `k'`-linear base-change isomorphism `k' ⊗ λ(W) ≅ λ(W.map f)` is not
   constructed.
5. **Uniqueness from equivariance.** (3) uses "same divisor" (same generated submodule). The memo's
   stronger form (any equivariant isomorphism over `D(Δ)` is `±` this one) needs `Δ` prime in
   `ℤ[a]`, which is not proved.
6. **Standing hypothesis.** All rings `k` are assumed nontrivial (`[Nontrivial k]`), which is used
   to index the monomial bases by `Fin 3` (`natDegree = 3`). The zero ring is excluded, which loses
   nothing.
