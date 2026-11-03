# DRR Round 30: square-zero quotient shear and determinant reduction

**Branch:** `codex/drr-branch`  
**Certification:** The accompanying Lean modules are committed source candidates.
No Lean compilation, transitive axiom audit, or CI was executed.

## The genuine remaining D2 setup

Let `R = 𝓞 K`, the ring of integers of a number field. Let
`Q_EF = H0_S6(Q_{E,F}(N))` and `Q_FE = H0_S6(Q_{F,E}(N))`,
both finite-projective `R`-modules by the original finite-flat
supported quotient cohomology construction.

The original R28 forced geometric coordinate transition is an
integral equivalence

```
T : Q_EF ≃ₗ[R] Q_FE
  := theta_EF ≫ geometricCokernelSwap ≫ theta_FE.symm.
```

The R29 actual strict finite-model quotient transition is an
independently constructed integral linear map `U : Q_EF →ₗ[R] Q_FE`.
The difference `Δ = U - T` is the genuine nonacyclic connecting-image
discrepancy:

`Δ(x) = Ω(δ_EF(x))`.

It is **not valid** to conclude `Δ=0` merely because it vanishes
on the image of ambient `H0(N)`.

## New R30 results (as uncompiled Lean source)

1. The original geometric sheaf/S6 E/F cokernel order swap commutes
   with the full original Snake connecting map, including integral
   torsion; this is proved from the original total-kernel S6 exact
   rows and the actual geometric double-kernel sheaf isomorphism.
2. The real staged/direct finite-model connecting map is transported
   to the original geometric connecting map by its *actual*
   `theta_EF` correction and the original finite-model H1
   augmentation.
3. Combining this with the R24 lifted finite double-kernel
   comparison proves that the **forced** quotient map `T`
   is natural for the full original finite Snake boundary:
   `δ_FE ∘ T = a_H1 ∘ δ_EF`.
4. R29 already proved `δ_FE ∘ U = a_H1 ∘ δ_EF`.
   Consequently the ACTUAL discrepancy `Δ=U-T` lands in
   `ker δ_FE`. R29 also proved that `Δ` vanishes on
   `ker δ_EF`.
5. Thus the original integral endomorphism
   `S := T.symm ∘ (U-T)` on `Q_EF` satisfies:
   - `S(Q_EF) ⊆ ker δ_EF`;
   - `S|_{ker δ_EF} = 0`;
   - therefore **`S²=0`** on the FULL original quotient,
     without assuming `Ω=0` or `δ=0`.
6. The genuine strict quotient map factors
   **`U = T ∘ (id+S)`** as an equality of integral maps.
   Its source-written inverse is the true integral
   `(id-S)` followed by `T.symm`.
   Hence `U` is itself an integral equivalence
   without a false H0-surjectivity hypothesis.

## Mathematical determinant consequence — proof in ordinary algebra

The following fact is a standard finite-projective linear algebra
consequence; **its attachment to the project's Lean determinant
functor is NOT yet formalized**.

> **Lemma.** Let `R` be an integral domain, `P` a finite-projective
> `R`-module, and `S : P→P` an `R`-linear map with `S²=0`.
> Then `det_R(id_P + S)=1`.

**Proof.** Extend scalars to the fraction field `F=Frac(R)`.
On the finite-dimensional `F`-vector space `P_F`, the
operator `S_F` has `im S_F ⊆ ker S_F`. Choose a basis adapted
to this filtration and lift the basis of `im S_F` to vectors
outside `ker S_F`. In this basis `S_F` is strictly upper
triangular, so `id+S_F` is upper triangular with every diagonal
entry `1`. Its determinant is `1`.
For finite-projective `P`, the determinant endomorphism of the
invertible line `det_R P` commutes with extension of scalars,
and the map `R→F` is injective. Hence its scalar is already
`1` over `R`. □

Applied to the original quotient, this proves **mathematically**
that the strict finite quotient transition and the forced
theta/geometric quotient transition act by the **same determinant
line isomorphism**. Importantly, the map `Ω` itself can be
nonzero on non-torsion connecting classes and yet be determinant
invisible. It need not be proved zero to finish the DRR
determinant comparison.

## Exact remaining formalization and geometry

- **R30.D2-g1 — Lean integral determinant shear:** prove and
  instantiate `det_R(id+S)=1` in the repository's existing
  `IntegralDeterminantData` / `LambdaLine` conventions for
  the actual finite-projective `Q_EF`, without choosing a
  global free basis.
- **R30.D2-g2 — graded filtration attachment:** identify the
  strict E/F↔F/E finite quotient equivalence on BOTH original
  supported E/F and F/E integral determinant rows, with
  the true total-cokernel isomorphism and both upper-right
  degree-one extension blocks.
- **R30.D2-g3 — Koszul quotient-factor permutation:** calculate
  the exact signed interchange of the two genuine
  finite-flat-supported determinant factors, using the
  repository's existing graded determinant convention.
- **R30.D2-g4 — published endpoint:** combine g1–g3 with
  the R24 per-order published normalizations and actual
  source/kernel order swap to establish equality of
  the two original published nonacyclic
  `arithmeticTwoStageInsertion` maps.
- **R30.D2-g5 — universal/integral geometry:** CUBE/VAR,
  presentation/embedding independence, geometric base
  change, and the independent D1 universal moving/vertical
  derived support requirement.

No full DRR, CUBE/VAR or published two-order insertion equality
is claimed. The Lean sources supporting steps 1–6 above remain
uncompiled and unverified.
