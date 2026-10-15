# Faltings reverse gap-5: original finite-field RR — genuine Cartier point step

**Date:** October 14, 2026 (America/New_York)
**Branch:** `codex/faltings-branch`
**Starting HEAD:** `610216eb892173b27af198965e8506ba50b625b8`
**Status:** **U = Lean source candidate ONLY**. Neither `lean` nor `lake` is
present in the execution environment and the GitHub workflow for the Faltings
branch is not a compiler receipt for these modules. The new verification
`#print axioms` probes have been authored, not executed.

## Reverse-scanned donor facts: no ready-made Riemann–Roch

At the pinned Mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`,
search found no available `RiemannRoch` or `arithmeticGenus` theorem.
The actual checked/source donor files from `main`, DRR and Mumford provide
cohomology finiteness, local Cartier exact sequences, smooth-plane residue
adjunction and horizontal RR. They do NOT establish the needed global
finite-field RR on an arbitrary **possibly singular** original vertical
component. In particular, the DRR horizontal `RelEffCartierDivisor`
record cannot represent a full vertical component over the number ring.

A new theorem on finite-field RR must therefore be built from real
geometric primitives, not claimed as a direct consequence of
horizontal RR or generic Picard-class identities.

## Actual unchanged geometric objects

Take Faltings' original `C : ProjectiveFlatRelativeCurve K`, a true
height-one point `x` above the finite ideal `v`, and the actual
original component

```
D := originalVerticalComponentScheme C x v hx
i := originalVerticalComponentImmersion C x v hx : D ⟶ C.X
p := originalVerticalComponentToResidueField C x v hx :
     D ⟶ Spec κ(v)
k := (Spec (CommRingCat.of (O_K))).residueField (originalFiniteBasePrime v)
```

The original reduced component is potentially singular or not
geometrically connected. Its constant field need not equal `k`.
Do NOT substitute P¹, the full fibre, or a smooth plane curve;
do NOT assume `h⁰(D,O_D)=1` without a separate constants theorem.

## New leaf 5-A: projective geometric finiteness of EVERY line on D

`OriginalVerticalComponentAnyLineFiniteness.lean`

The earlier iteration derived finite `O_K`-cohomology only for
`i^*N(D)` using the native surface insertion. That is insufficient
for a RR statement involving the structure sheaf and arbitrary L.

We now use the *same actual original embedding*

```
D --i--> C.X --C.embedding--> P^d_{O_K}.
```

Donors, with exact interfaces:

1. `originalVerticalComponentToResidueField_isProper`
   yields compactness and separatedness of the actual D;
2. `ClosedImmersion.exists_finiteAffineAtlas` constructs an
   actual finite affine atlas from the supplied LOCAL line frames
   of a genuine rank-one module L on D;
3. `ClosedImmersion.projective_pushforward_isFinitePresentation`
   constructs a finite presentation of the actual pushforward
   `(C.embedding ∘ i)_*L` on the same projective space over `O_K`;
4. `ProjectiveFiniteness.projective_fp_sheaf_cohomology_finite`
   derives finite `O_K`-modules in ALL degrees, from genuine
   projective geometry;
5. `ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv`
   transports back to `H^q(D,L)` over the original arithmetic
   base `i≫C.f`, with the literal base map.

**New source conclusion, NO cohomological input assumed:**

```
∀ (L : D.Modules), LocallyRankOne L →
  ∀ q, Module.Finite O_K (HR (baseHom (i≫C.f)) L q).
```

In particular it applies to `O_D` and is genuinely stronger than
the earlier special-positive-line result.

## New leaf 5-B: actual residue field and arithmetic genus

`OriginalVerticalComponentResidueFactorization.lean` extracts
the already repaired typed factorization

```
rho : O_K → k = κ(v)
baseHom (i≫C.f) = (baseHom p).comp rho
```

using the actual `Γ(Spec k)≅k` iso. This is now a LIGHT
geometric module, instead of forcing the uncompiled full Cartier →
insertion → determinant tower into every finite-field argument.
`OriginalVerticalComponentSupportedCohomology.lean` reexports this
same theorem; there is no duplicate declaration.

`OriginalVerticalComponentAnyLineResidue.lean` reuses
`originalCohomology_residueScalar_finite` to get

```
∀ L q, LocallyRankOne L →
  Module.Finite k (HR (baseHom p) L q)
#H^q(D,L) = (#k)^(finrank_k H^q(D,L)).
```

Both `H⁰` and `H¹` are genuinely finite k-vector spaces.
It defines the actual integer Euler dimension

```
chi_D(L) := dim_k H⁰(D,L) − dim_k H¹(D,L)
```

and the **singular arithmetic genus**

```
p_a(D) := 1 − chi_D(O_D).
```

This is the legitimate arithmetic-genus base case for a projective
possibly singular component. It does NOT prove general RR.

`OriginalVerticalComponentAnyLineLogEuler.lean` extends the
earlier positive-twist-only Euler count to *every* actual line:

```
log #H⁰(D,L) − log #H¹(D,L)
  = (dim_k H⁰(D,L)−dim_k H¹(D,L)) · log(Ideal.absNorm v.asIdeal).
```

No imaginary cardinal `q`, no H¹-vanishing, and no
archimedean metric is introduced.

## New leaf 5-C: ACTUAL finite-field six-term Euler additivity

`OriginalFiniteFieldSixTermEuler.lean` is an independent
rank-nullity lemma for a **real six-term k-linear exact sequence**

```
0 → A⁰ → B⁰ → C⁰ → A¹ → B¹ → C¹ → 0.
```

Using the ACTUAL five `LinearMap` arrows, exactness,
and `LinearMap.finrank_range_add_finrank_ker`, it derives

```
(dim B⁰−dim B¹) = (dim A⁰−dim A¹)+(dim C⁰−dim C¹).
```

`OriginalFiniteFieldSheafEulerExact.lean` then reuses the
**existing** DRR Ext-based, k-linear long exact sequence and its
proved exactness, and the actual `H²(F₁)=0`, to instantiate the
rank-nullity result on sheaf cohomology. No determinant/cohomology
new definitions are substituted for the existing `HR` objects;
no Euler identity is an input.

## New leaf 5-D: genuine Cartier point insertion on the original D

`OriginalVerticalComponentCartierPointEuler.lean` works with
a *literal* closed immersion `a:Z⟶D` subject to the appropriate
**geometric** conditions:

- `Z` is affine, as a finite zero-cycle is;
- the ACTUAL `immersionIdealSheaf a` is locally rank-one,
  i.e. Z is a Cartier subscheme at its genuine points.
  This is a premise for a chosen Z, not a false statement that
  ALL points on an arbitrary singular D are Cartier.

Given any genuine line L on the ACTUAL D, the donors

- `DRR.Divisor.twistDownIdealTensorIso` and
  `locallyRankOne_twistDown`;
- `DRR.Divisor.closedImmersion_unit_epi` and
  `TwistGeneration.abelianKernelSequence_shortExact`;
- `SheafCoh.finite_H_X₃_of_short_exact` (all Hq on L and
  L(-Z) already proven finite by 5-A/5-B);
- `SerreLambda.locallyRankOne_isQuasicoherent` for the
  affine supported Z;
- `DRR.Divisor.restrictQuot_H_subsingleton` **only for the
  AFFINE support Z**, never for all of D;
- the new 5-C six-term rank identity,
- the earlier actual H²(D,L(-Z)) vanishing from the
  two-affine curve cover,

give the genuinely useful source theorem

```
chi_D(L) − chi_D(L(-Z)) = dim_k H⁰(Z,a^*L).
```

The middle H¹(D,L) and H¹(D,L(-Z)) are **retained**.
Only H¹(Z,a^*L) vanishes because Z is affine.

`OriginalVerticalComponentCartierPointLogEuler.lean` combines
this with 5-B to give the *actual finite-place* increment

```
(log#H⁰(D,L)−log#H¹(D,L))
 −(log#H⁰(D,L(-Z))−log#H¹(D,L(-Z)))
  = dim_k H⁰(Z,a^*L) · log(absNorm(v)).
```

This is not a tautological definition of geometric degree.

## The donor needed for actual degree independence

`OriginalFiniteFieldSemilocalLineDegree.lean` uses
the PINNED Mathlib `RingTheory.PicardGroup` instance
`[Finite (MaximalSpectrum A)] : Subsingleton (Pic A)`,
which proves an actually invertible A-module M is free rank one.
For compatible k-scalar actions, it derives

```
M ≃ₗ[k] A,  finrank_k M = finrank_k A.
```

The next **real geometric bridge** is to instantiate it with

```
A := Γ(Z,O_Z),
M := Γ(Z,a^*L),
k := κ(v),
```

proving from the original finite affine Cartier Z that
`A = Γ(Z,O_Z)` is a finite-dimensional κ(v)-algebra and that
`M = Γ(Z,a^*L)` is *actually invertible as an A-module*.
Semilocality then follows automatically from the already authored
finite-k-algebra Artinian/Picard donor, with no extra hypothesis.
Then

```
dim_k H⁰(Z,a^*L) = dim_k Γ(Z,O_Z) = degree_k(Z).
```

This is NOT silently asserted in the current source.
Neither is the statement that every original line L may be
expressed by Cartier zero-cycles avoiding the singular locus.

## Remaining mathematical RR and arithmetic leaves

1. **Exact affine Cartier Z sections:** derive the finite
   κ(v)-algebra structure of `Γ(Z,O_Z)`, the actual invertible
   module structure of `Γ(Z,a^*L)` over it, and the SAME
   original κ(v)-scalar compatibility, including nonreduced
   finite 0-cycles. The finite-algebra → semilocal theorem
   is already authored and need not be rebuilt.
2. **Move/generate divisors on the actual D:** express
   arbitrary line bundles by rational Cartier divisors,
   or differences of effective divisors, with valid
   treatment of singular points and constants.
   Combine with 5-D and `chi_D(O_D)=1-p_a(D)`
   to prove the real finite-field RR:
   `chi_D(L)=deg(L)+1-p_a(D)`.
3. **Original surface adjunction:** relate `deg L` and
   the arithmetic genus to the same original vertical
   intersection pairing / conormal / dualizing sheaf,
   allowing singular components and original fibre
   multiplicities. The Mumford smooth-plane residue
   adjunction DOES NOT automatically cover this.
4. **Metrized finite/infinite determinant:** connect the
   finite-place log count to the original metrized
   determinant line, archimedean correction and genuine
   Hodge–Green normalization; the existing Pic(O_K)
   class equality alone cannot do this.
5. **Terminal original Faltings RR:** horizontal same-insertion,
   principal-divisor relations and decomposition; then
   Noether, divisor-zeta, covering density and separate
   2021 degenerating-curve analysis. Parent gap families
   4 (Green), 3 (Sym²), 2 (nonaffine quotient), 1 (invariant
   arbitrary-open equalizer) were NOT advanced in this round.

## Verification and integration inventory

Nine new Lean source modules:
- `OriginalVerticalComponentAnyLineFiniteness`
- `OriginalVerticalComponentResidueFactorization`
- `OriginalVerticalComponentAnyLineResidue`
- `OriginalFiniteFieldSixTermEuler`
- `OriginalFiniteFieldSheafEulerExact`
- `OriginalVerticalComponentCartierPointEuler`
- `OriginalVerticalComponentAnyLineLogEuler`
- `OriginalVerticalComponentCartierPointLogEuler`
- `OriginalFiniteFieldSemilocalLineDegree`

Nine focused `Verification/Faltings...Audit.lean` source files were
created and **not executed**. The unsupported extra Mathlib
import in the original rank-nullity file was removed after
checking the pinned repository tree. The earlier
`OriginalVerticalComponentSupportedCohomology` now reexports
the isolated actual residue-factorization API and
`OriginalVerticalComponentAnyLineFiniteness` no longer imports
the heavy arithmetic amplitude tower solely for a local
frame conversion.

Static scans are not Lean kernel receipts; all nine
new modules are marked **U**, not certified **R**.
No changes to main, DRR, Mumford or Parshin branches.
No compiler job or 2021 proof was claimed.
