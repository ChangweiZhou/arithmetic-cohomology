# Faltings 1984 — next bisection iteration: original universal double quotient

Date: 2026-10-12 (America/New_York)
Repository: `ChangweiZhou/arithmetic-cohomology`
Existing branch: `codex/faltings-branch`; no new branch.
Starting head: `b7e0d0809832b92089e27fb97d7cb5c16cff50d0`.
Scope: original ordered parameter family, affine quotient, and first sheaf-gluing inputs.
**No Lean/Lake compilation, GitHub Actions, or executed kernel audit. All new Lean files are U (source candidates), not verified proofs.**

## 1. Exact previous proof boundary

On the genuine complex fibre `X` of the original arithmetic curve:

- Ordered parameter `B=X ×_{Spec(C)} X`.
- Relative total curve `T=X ×_{Spec(C)} B`, with true tautological closed sections `s1,s2:B→T`.
- Global product ideal `I_D=I1 I2` where `I1=s1.ker` and `I2=s2.ker`.
- Genuine original closed subscheme `D=V(I_D)`, and actual finite (source candidate) map `d:D→B`.
- Smoothness of `T→B` from original generic smoothness, regular local equations for both section ideals, their local cancellation `t r∈I1I2 ⇔ r∈I2`, and the four exact degree-zero submodule rows in each order.

None of the above finite-morphism assertions implies that `d_*O_D` has rank two; a diagonal fibre has one underlying point and nonreduced scheme length two.

## 2. This iteration's concrete sources

| New file in `RequestProject/Archimedean/` | Exact source-level mathematical content | Unfinished obligation |
|---|---|---|
| `ComplexFibreOriginalOrderedUniversalAffineQuotientEquiv.lean` | Original-affine `R/I2 ≃ₗ[R] I1/(I1I2)` via `[r]↦[t r]`; proves kernel and surjectivity from actual regular Cartier multiplication | This coordinate comparison depends on a generator |
| `ComplexFibreOriginalOrderedUniversalCartierTransitions.lean` | Regular generators of the same principal ideal differ by a **unique unit**, with the three-frame cocycle; instantiate on both genuine tautological ideals | Full comparison of the units under changing actual opens |
| `ComplexFibreOriginalOrderedUniversalAffineRestrictionSquares.lean` | Actual quotient-ring restriction morphisms for `O_T/I_D`, `O_T/I1`, `O_T/I2`; both quotient projections commute with real affine restrictions | Lift to sheaf-module quotient maps and ensure tensor naturality |
| `ComplexFibreOriginalOrderedUniversalQuotientFrameChange.lean` | In the **actual** intermediate quotient `I1/(I1I2)`, prove `[t' r]=[t(u r)]` when `t'=u t`; similarly for the reverse order | Compatibility with arbitrary cross-open refinements |
| `ComplexFibreOriginalOrderedUniversalTensorQuotient.lean` | **Canonical frame-free** affine `I1⊗_R(R/I2) ≃ₗ[R] I1/(I1I2)` and reverse; proves `I2 • top(I1)=inside(I1 I2,I1)` and uses pinned `TensorProduct.tensorQuotEquivQuotSMul` | Sheafify on `T`, then identify with the restriction line supported on `s2(B)` |

One import/elementary cancellation source was repaired at `ComplexFibreOriginalOrderedUniversalLocalQuotient.lean`; the ring-hom composition orientation of both restriction squares was also corrected in source. None of these corrections was compiled.

### Why the tensor comparison is preferable

The canonical isomorphism

```
I1⊗_R R/I2   ≃   I1/(I1 I2)
```

holds for arbitrary ideals and does not need principal generators, injectivity of multiplication or disjointness. The earlier regular Cartier results remain necessary to show that `s2^* I1` is an invertible line (and to compute its transition and determinant metric), but not to define this canonical algebraic map.

This separates **sheaf naturality** from **local freeness** cleanly and avoids building the eventual global quotient by choosing and patching arbitrary local bases.

## 3. First genuinely missing geometric edge after this iteration

**M-1 — sheafify the original tensor/quotient equivalence.**

Produce an actual isomorphism of `T.Modules`, not just a family of module equivalences on affine section rings,

```
I1 / (I1 I2)   ≅   (s2)_*(s2^* I1).
```

Use the actual universal ideal-sheaf-to-module comparison, tensor with the original second section's structure-sheaf quotient, and the true projection/restriction naturality. The source already has the affine restriction squares and canonical tensor formula; prove compatibility along overlaps, including the diagonal.

**M-2 — line property and rank-two pushforward.**

Prove `I1` is invertible as an actual module/sheaf (the source now constructs local regular Cartier equations at every support point; away from support the ideal is the unit ideal). Then establish

```
0 → (s2)_*(s2^* I1) → (d)_* O_D → (s1)_*O_B → 0
```

with its ACTUAL maps. After identifying section pushforwards with their base module objects and using finite-map pushforward exactness, obtain the extension

```
0 → s2^*I1 → d_*O_D → O_B → 0.
```

Split locally (the quotient is locally free rank one), derive `d_*O_D` locally free rank two and the relative finite-flat property, including nonreduced collision fibres. No `Flat d` or `Free` may be introduced as an assumption.

**M-3 — actual scheme swap and the symmetric square.**

The existing true factor swaps `swap_B` and `swap_T` intertwine tautological sections. Still prove covariance of the product ideal as a **sheaf ideal** under this actual isomorphism; then descend `D` and its quotient line to the genuine `Sym²(X)`, with correct diagonal stabilizer and sign/linearization. The formal quadratic-algebra symmetric-square fixture is a reusable LOCAL model, not the constructed global quotient.

**M-4 — actual determinant and metric.**

Specialize original complex two-term cohomology/connecting maps to these new sheaf sequences and prove the two filtration squares, including H1 and graded signs. Compare honest horizontal arithmetic base-change and the original Green quotient metric, then finish Faltings's determinant insertion isometry. The actual O(p) smooth Hermitian atlas, canonical Bergman area, theta descent and arithmetic RR horizontal increment remain independently open.

## 4. Other independent proof gaps (unchanged)

- **Vertical arithmetic RR:** original `E_v` stalk kernel/base-change equality; finite-field component RR, adjunction and multiplicities.
- **Infinite arithmetic RR:** original metric scaling/infinite intersection normalization; principal-divisor generation invariance.
- **Noether:** intrinsic relative duality/trace; global Mumford section with its own finite orders; Quillen/δ arithmetic-degree metric normalization. Reuse the separate Mumford branch.
- **Divisor Dirichlet zeta:** effective divisor/unit-orbit classification, original Green/L² lattice, fixed-class positive pole and its coefficient, class estimates and covering geometry.
- **2021 degeneration:** original analytic/plumbing family, uniform Green-to-graph asymptotics with bounded error, period/δ/determinant normalization and general dual graph aggregation. Graph Poisson calculations alone do not finish the 2021 paper.

## 5. Source-only evidence and acceptance

Static source inspection of the five new files found their direct RequestProject imports in the current branch, no explicit declaration-level `sorry`, `admit`, or `axiom`, and no inserted imports into Parshin modules. This is **not** a typecheck, a Lean proof acceptance report, an axiom audit, or a source-bound compiler receipt.

No previously verified result is reclassified as failing; no downstream Faltings Theorem 1/3/6/8/9 endpoint is reclassified as proved by these modules. The **mathematical frontier**, not compilation, is M-1 then M-2.
