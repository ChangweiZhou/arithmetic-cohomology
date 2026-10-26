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
`verification/universal_weierstrass/RECEIPT_2026-10-26.txt`. A file whose sha256 differs from the
receipt is not covered by it. "Proved" means the statement of §3, which is (MUM) for this family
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

```lean
theorem universalWeierstrass_mumford :
    -- (1) λ(𝒪)^{⊗12} ≅ 𝒪(Δ_W), 𝒪(Δ_W) trivialised by the equation Δ_W; the Mumford section goes
    --     to the canonical section Δ_W.
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k),
      ∃ μ : TensorPower k 12 (lambdaO W) ≃ₗ[k] k, μ (mumfordSection W) = W.Δ) ∧
    -- (2) 𝔾ₘ-equivariance: the Mumford section is invariant under the scaling isomorphism.
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (u : kˣ),
      lambdaPow12Scale W u (mumfordSection W) = mumfordSection (scaleCurve u W)) ∧
    -- (3) rigidity over ℤ[a]: the universal Mumford section is nonzero and unique up to sign
    --     among elements generating the same submodule.
    mumfordSection Wuniv ≠ 0 ∧
    (∀ τ : TensorPower RUniv 12 (lambdaO Wuniv),
      Submodule.span RUniv {τ} = Submodule.span RUniv {mumfordSection Wuniv} →
        τ = mumfordSection Wuniv ∨ τ = (-1 : RUniv) • mumfordSection Wuniv)
```

Where the 12 comes from: `xi` has scaling weight `+1` (computed from the ring maps:
`x²/y ↦ u⁴x²/(u³y)`), so `ell ↦ u^{-1} ell`, `ell^{⊗12} ↦ u^{-12} ell^{⊗12}`, and
`Δ_W = u^{12} Δ_{scaleCurve u W}`. Invariance in (2) is exactly this weight identity; with any
exponent other than 12 it fails.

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
4. **Unipotent coordinate changes `(r,s,t)` and base change.** Only the `𝔾ₘ` part of the
   coordinate-change group is treated. Translations move the cover `D₊(Y)`, so their action needs
   Čech refinement. Base-change compatibility of the construction is by uniformity of definition,
   not yet a proved map statement.
5. **Uniqueness from equivariance.** (3) uses "same divisor" (same generated submodule). The memo's
   stronger form (any equivariant isomorphism over `D(Δ)` is `±` this one) needs `Δ` prime in
   `ℤ[a]`, which is not proved.
