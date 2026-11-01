# Faltings iteration — actual length-two algebra and coordinate descent

**Date:** 2026-10-12 (third local length-two iteration).  
**Repository:** `ChangweiZhou/arithmetic-cohomology`.  
**Branch:** `codex/faltings-branch` (unchanged).  
**Starting commit:** `617a2b8371d406e342c467d8a782a7674e09f795`.  
**Toolchain pinned in branch:** Lean 4.28.0, Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.  
**User constraint:** NO Lean compilation, Lake build or GitHub Actions execution, and NO new branch. Honored.

## Exact scope

Six new source files were added directly to the existing branch. Every new declaration is **U: unverified source**, not a Lean kernel-accepted theorem. A static source scan checked all six files for existing direct RequestProject imports, balanced structural delimiters, new-file dependency cycles and literal proof placeholders (`sorry`, `admit`, `axiom`) outside comments. All such static checks were clean; this does **not** establish elaboration or correctness.

## 1. Original length-two quotient is an algebra, not merely a vector space

Source: `RequestProject/Archimedean/ComplexFibreOriginalLengthTwoAlgebra.lean`.

The existing original geometric map
```
T_{z,w} : Γ(W,O) →_ℂ ℂ × ℂ
s ↦ (E_z(s), dslope(E_·(s),z,w))
```
is proved to preserve the explicit multiplication
```
(a,b) ⋆_{w-z} (c,d) = (ac,ad+bc+(w-z)bd).
```
Commutativity, associativity, distributivity and the original unit `(1,0)` are given in local source proofs. The distinguished second frame vector `ε=(0,1)` satisfies `ε²=(w-z)ε`. Thus at collision the *same* original normalized quotient specializes to the dual-number multiplication, whereas away from collision it represents the product of two distinct original evaluations. The `(w-z)bd` term is essential and was not suppressed.

No claim of a constructed global finite-flat relative subscheme is made.

## 2. Exact original insertion filtration quotient carriers

Source: `RequestProject/Archimedean/ComplexFibreOriginalLengthTwoQuotientFiltration.lean`.

For the already constructed actual inclusions
```
A=ker T_{z,w} ⊆ B=ker E_z ⊆ Γ(W,O),
```
three quotient carriers are identified with geometric original maps:
```
Γ(W,O)/B →_ℂ ℂ                    [s] ↦ E_z(s)
B/(A viewed in B) →_ℂ ℂ           [s] ↦ second(T_{z,w}(s))
Γ(W,O)/A →_ℂ ℂ²                  [s] ↦ T_{z,w}(s).
```
The key new equality `ker(second insertion on B) = A.comap B.subtype` is derived directly from the first coordinate vanishing on `B`; it is *not* supplied as a geometric exactness premise. The middle quotient becomes the actual conormal/Kähler derivative on the diagonal.

The original S6 determinant-of-cohomology line is still a DIFFERENT, unattached object.

## 3. Genuine normal form in the original affine sheaf ring

Source: `RequestProject/Archimedean/ComplexFibreOriginalLengthTwoNormalForm.lean`.

With `x` the original restricted algebraic coordinate and `τ_z=x-E_z(x)·1`, the original normalized evaluation sends
```
T(1)=(1,0), T(τ_z)=(0,1).
```
For each original section s, its geometric quotient remainder is
```
rem(s) = (T(s)).1 · 1 + (T(s)).2 · τ_z,
s-rem(s) ∈ m_z m_w.
```
The two coefficients are unique modulo the true kernel. The original section `τ_z` satisfies
```
τ_z²-(w-z)τ_z ∈ m_z m_w.
```
This is a normal-form theorem **modulo** the already proved original product ideal, **not** the unsupported assertion that the single quadratic polynomial globally generates that ideal in the entire affine section ring.

## 4. Actual original coordinate changes and cocycles through collision

Sources:
- `RequestProject/Archimedean/ComplexFibreOriginalLengthTwoCoordinateCovariance.lean`
- `RequestProject/Archimedean/ComplexFibreOriginalLengthTwoCoordinateCocycle.lean`

An actual regular-function section `y` whose original Kähler derivative at z is nonzero supplies a new normalized evaluation
```
T_y(s)=(E_z(s),dslope(E_·(s),z,w)/dslope(E_·(y),z,w)).
```
Analyticity of original section evaluations and Mathlib divided differences produce an open neighborhood through the collision on which the denominator stays nonzero. The original quotient kernel and surjectivity remain unchanged. For two original sections `y1,y2`, the map-level transition is
```
(a,b) ↦ (a, [dslope(y1,z,w)/dslope(y2,z,w)]·b).
```
Its transition scalar obeys a genuine three-frame cocycle for three original regular parameters. At collision the factor becomes `y1'(z)/y2'(z)`, the ratio of the actual Kähler evaluations. The normalized original jet determinant consequently transforms by the inverse Jacobian, again without hypothesizing the desired quotient isometry.

These comparisons occur on one original affine principal open. Next, use common affine refinements to transport the same map-level cocycle between *different* original affine opens and complete global gluing of the length-two quotient family.

## 5. Faltings diagonal Green residue cancels arbitrary parameter normalization

Source: `RequestProject/Faltings/Calculus/Theorem1OriginalJetGreenCoordinateCovariance.lean`.

Combine the previously constructed original Green coefficient H_t and actual original first-jet determinant with arbitrary original regular coordinate y. The new proposed original-geometric identity is
```
H_t(p)·|y'(p)|·|det_y J_p(1,t)|
       = exp(-Re R_p(p)).
```
Here `det_y J_p(1,t)=t'(p)/y'(p)` comes from the actual quotient, so no separately chosen diagonal residue scalar is introduced. It gives exact coordinate independence at the pole by canceling the geometric Jacobian against the Green denominator. **It is not the equality of the Faltings metric and a Quillen metric.**

## Genuine remaining critical path

1. **Global length-two divisor geometry:** construct the finite-flat rank-two relative closed subscheme and its original sheaf quotient on the complex-fibre two-point family (including collision), gluing the local `(1,x)` normal-form frames via actual affine restrictions. The present work provides fibrewise presentations and same-open cocycles, not this global scheme.
2. **Two-term original insertion:** produce actual four original exact sheaf/cohomology rows in both degrees for `L(-p-q)→L(-p),L(-q)→L`; identify the original quotient determinant with this geometric length-two sheaf; compare to `DRR.Divisor.arithmeticInsertion` through the relevant base change; prove the two-degree `FiltrationSquare`, including all H¹/torsion signs. Do not substitute scalar frame recurrences.
3. **Green metric and theta descent:** transport the original smooth O(p) dual norm and the just-proved local jet/Green residue covariance through the actual sheaf insertion maps; derive adjacent swap/order independence and the original Abel–Jacobi/theta determinant line comparison and curvature identity. Identify the supplied positive area with the correct genus-normalized canonical Arakelov area.
4. **Arithmetic RR:** close the original vertical and infinite-place increment geometry and generation/principal-relation descent. Theorem 3 is NOT complete.
5. **Noether:** global canonical Mumford isomorphism/section and all finite orders, integral descent, archimedean normalized delta comparison. Local cotangent node calculations alone do not give Theorem 6.
6. **Divisor zeta:** actual effective-Cartier-divisor/unit-orbit correspondence including exceptional vertical components, original Green/L² arithmetic section norm, fixed-class pole and covolume, class quotient, uniform coercivity and covering geometry. Local counting and number-field ideal-class residue alone do not prove Theorems 8–9.

## Verification policy

No Lean compilation or CI runs occurred. These six sources should be typechecked in a future *separately authorized* focused run, in the order Algebra → QuotientFiltration → NormalForm → CoordinateCovariance → CoordinateCocycle → JetGreenCoordinateCovariance. They are NOT folded into any statement claiming a kernel-checked Faltings theorem.
