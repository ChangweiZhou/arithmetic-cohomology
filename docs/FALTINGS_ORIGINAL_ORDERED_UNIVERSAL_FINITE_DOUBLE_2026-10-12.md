# Faltings forward iteration — original universal ordered divisor and finite morphism

**Date:** 2026-10-12  
**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Branch:** `codex/faltings-branch` (pre-existing; no new branch)  
**Starting inspected commit:** `99418887774c60aa7beb636171f5804734d54f0c`  
**Validation:** NO Lean compilation, Lake build, GH Actions run, or executed axiom audit. All new declarations are **U (source drafts)**, not certified Lean theorems.

## Major advance: an actual original universal ORDERED two-point closed subscheme

Instead of treating the formal universal quadratic symmetric-square fixture as if it were already attached to the original genus-g curve, the new source constructs the actual original curve and its ordered parameter space:

```text
S := Spec ℂ
X := original complex fibre of C
f : X → S
B := X ×_S X                       -- actual scheme fibre product
g : B → S                           -- original structure map
T := X ×_S B                       -- actual base-changed curve
π : T → B
s1,s2 : B → T                      -- ACTUAL tautological sections
I := ker(s1) · ker(s2)              -- ORIGINAL ideal sheaf on T
D2 := I.subscheme                   -- ACTUAL global closed subscheme of T
i : D2 → T                          -- the original closed immersion
d : D2 → B := i ≫ π                 -- relative double-point morphism
```

These are not independent chosen gluing data. The two sections are produced using the categorical `pullback.lift`, satisfy `s_i≫π=id_B`, and are closed immersions because π is separated (the original complex curve is proper). The multiplication of their **actual sheaf ideals** is pinned Mathlib's `Scheme.IdealSheafData.mul`, hence all genuine affine restriction compatibilities follow from the sheaf-ideal construction. The global subscheme `D2` and its immersion `i` therefore exist on the ENTIRE original ordered parameter scheme **as actual Scheme objects**.

Sources:
- `Archimedean/ComplexFibreOriginalOrderedUniversalDoubleDivisor.lean`
- `Archimedean/ComplexFibreOriginalOrderedUniversalDoubleSections.lean`
- `Archimedean/ComplexFibreOriginalOrderedUniversalInsertion.lean`

## Proper and finite (source-level) relative morphism

The original complex curve is proper, so T→B is proper by genuine base change; D2→T is a closed immersion and therefore proper. Thus d:D2→B is **proper**.

The original sheaf support identity is
```text
range(i) = range(s1) ∪ range(s2).
```
Both s_i are actual closed immersions, so `support(s_i.ker)=range(s_i)`. The source constructs two actual canonical lifted sections `j1,j2:B→D2`, each factoring its original s_i. Monicity of i implies the true fibre over any b∈B is a subset of the finite set `{j1(b),j2(b)}`. Even on the diagonal, at most one underlying topological point is allowed; this says NOTHING about scheme-theoretic length, and no reducedness assumption is introduced.

The pinned Mathlib theorem `LocallyQuasiFinite.of_finite_preimage_singleton` applied to this **real finite-fibre** proof, followed by `IsFinite.of_isProper_of_locallyQuasiFinite`, then derives that **d is finite**.

Sources:
- `Archimedean/ComplexFibreOriginalOrderedUniversalDoubleProper.lean`
- `Archimedean/ComplexFibreOriginalOrderedUniversalDoubleFinite.lean`

**Critical caution:** finiteness and `#underlying points≤2` are NOT **finite flat of degree two**. The missing module-theoretic flatness and local `O_B`-rank calculation are separately identified below.

## Original fixed-pair and affine-model bridge

For any genuine original complex points p,q, the independently constructed global fixed-pair ideal `p.val.ker*q.val.ker` defines an actual closed subscheme on the entire X and its genuine global sheaf insertion `0→N(-p-q)→N→i_*i^*N→0`. The source constructs actual inclusions `D_p→D_{p+q}←D_q` commuting with the maps to X.

The original affine-chart comparison uses the PREVIOUSLY CONSTRUCTED geometric `affinePointEvaluation_ker_eq_sectionIdeal` to show actual point ideals on a suitable basic open W coincide with original algebra evaluation kernels E_z,E_w; the product thus coincides with the real local quadratic doubled-point algebra kernel. It constructs the quotient-ring equivalence and a scheme map from `Spec Q_{z,w}` to the **genuine global fixed-pair** subscheme, commuting with its immersion into X. The existence of a principal equation on this W remains a **local assumption** as appropriate for a local Cartier trivialization, not an assumed global equation on every affine genus-g curve.

Sources:
- `Archimedean/ComplexFibreOriginalTwoPointGlobalDivisor.lean`
- `Archimedean/ComplexFibreOriginalTwoPointGlobalInsertionDiagram.lean`
- `Archimedean/ComplexFibreOriginalDoublePointGlobalAffineComparison.lean`
- `Archimedean/ComplexFibreOriginalDoublePointGlobalSubschemeChart.lean`

## Diagonal geometry and true order reversal

The original diagonal `X→B` is defined by the actual pullback lift of two identity maps. On its image the genuine tautological s1,s2 are equal as maps into T, and their two lifts j1,j2 into D2 are equal as scheme morphisms. This is consistent with nonreduced double-point fibres and is **not** a statement that the diagonal ideal product is radical or that the scheme length drops.

The source also constructs a genuine involution `swap_B:B→B` from the two reversed original pullback projections, its induced involution `swap_T:T→T` preserving the original curve coordinate and permuting parameter points, and actual covariance of s1 and s2 under these maps. Invariance of the whole ideal sheaf and resulting Sym² descent are NEXT theorem obligations, not automatic numerical consequences.

Sources:
- `Archimedean/ComplexFibreOriginalOrderedUniversalDoubleDiagonal.lean`
- `Archimedean/ComplexFibreOriginalOrderedUniversalDoubleSwap.lean`

## Three TRUE universal ordered sheaf insertion sequences

For any locally rank-one actual original sheaf N on T, the existing DRR.Divisor kernel-sequence mechanism is specialized to **each** of the actual three closed immersions s1, s2, i. This constructs and claims short exactness for:

```text
0 → N(-s1) → N → s1_*s1^*N → 0
0 → N(-s2) → N → s2_*s2^*N → 0
0 → N(-D2) → N → i_*i^*N → 0.
```

These are genuine original sheaf complexes ON T; they do not assert an integral arithmetic S6 determinant isometry.

## Smallest REMAINING mathematical gate: FLATNESS / rank two

Now that `d:D2→B` is finite as a source theorem, the next original-geometric task is to show its finite algebra sheaf `d_* O_{D2}` is **locally free of rank 2 over O_B**. A precise non-circular route is the actual filtration of original ideals `I_1 I_2 ⊂ I_1 ⊂ O_T` and the sheaf exact sequence

```text
0 → I_1/(I_1 I_2) → O_T/(I_1 I_2) → O_T/I_1 → 0.
```

The necessary original geometry is:

1. Prove each TRUE closed section `s_i:B→T` of the smooth relative dimension-one map `π` has an **invertible effective Cartier ideal sheaf**, including on arbitrary original affine overlaps of T.
2. Identify the genuine quotient `I_1/(I_1 I_2)` with `s_{2,*}(s_2^* I_1)` using the actual sheaf tensor/restriction and multiplication maps (not just ideal inclusion). The latter is an invertible sheaf on B.
3. Identify `O_T/I_1 ≅ s_{1,*}O_B`, push the exact original filtration along finite d, and derive that `d_*O_{D2}` is an extension of two locally free rank-one O_B-modules. Locally split the extension, obtaining rank 2/flatness and the **actual determinant transition**. Compare with the already constructed original fixed-pair quadratic quotient under base change.
4. Prove scheme-theoretic swap covariance of **I_1 I_2**, then descend to the actual symmetric-square base when available.

Do not replace item 1 or 2 with an assumed `Flat d`, a rank-two model unrelated to the original curve, or the previously checked universal Mumford formal quadratic polynomial.

### Further remaining paper-level gates

- **Theorem 1:** genuine original complex two-degree H0/H1 filtration squares for the above two one-point and combined insertion sequences, including connecting maps, then their original `DRR.Divisor.arithmeticInsertion` base-change comparison for actual horizontal arithmetic Cartier divisors. Attach the original Green quotient-fibre metric, adjacent-swap/normalization, theta/Abel–Jacobi curvature and line descent. The original Green `O(p)` smooth atlas and Faltings canonical Bergman area remain **U/M**.
- **Theorem 3:** horizontal increment after insertion, original vertical stalk kernel base change and finite-field component RR/adjunction, archimedean increment and principal-divisor generation.
- **Noether:** global Mumford section with finite orders, intrinsic dualizing/trace and normalized metric, coordinated with the separate Mumford branch.
- **Divisor zeta:** original effective Cartier divisor/unit-orbit classification, actual arithmetic Green/L2 norm and classwise positive pole, uniform global class estimates and covering geometry.

## Source checks and limitations

All 11 new Lean files were found on the existing branch. A static check inspected source presence, verified their literal direct `RequestProject.*` imports are present, checked the absence of direct new-file import cycles and obvious unmatched structural delimiters, and found no explicit `sorry`, `admit`, or `axiom` outside comments. The required pinned Mathlib library paths (Lean 4.28.0, `mathlib` revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`) were inspected as source where relevant. **NO Lean compiler, Lake, axiom report or GitHub Actions command ran.** Source-only statements are unverified and must be compiled/axiom-audited in a separate authorized pass before counting them as kernel-checked milestones.

**Next narrow bisection after user authorization:** first check `OriginalTwoPointGlobalDivisor` and `OriginalOrderedUniversalDoubleDivisor` independently, followed by `OriginalOrderedUniversalDoubleSections`, `OriginalOrderedUniversalDoubleProper`, `OriginalOrderedUniversalDoubleFinite`, `OriginalOrderedUniversalInsertion`, `OriginalOrderedUniversalDoubleDiagonal` and `OriginalOrderedUniversalDoubleSwap`. The pinned Mathlib Zariski-main theorem should be imported narrowly; do not build the full project or touch Parshin.
