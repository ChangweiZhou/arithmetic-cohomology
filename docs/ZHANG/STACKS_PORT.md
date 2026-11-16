# Discharging the Stacks inputs: feasibility note

Branch `zhang/phase1`, 2026-11-16. Source: Axiom Math's Stacks library,
commit `c496df0d9` ("feat: refine existing formalizations (#17)"), Lean
`v4.35.0`, Mathlib `v4.35.0` (rev `56a00585…`). This repository: Lean
`v4.28.0`, Mathlib `v4.28.0`.

The Zhang development states the algebraic-geometry facts it needs as
named input `Prop`s in `RequestProject/Zhang/StacksInputs.lean`, each
mirroring a Stacks declaration. This note records what it would take to
replace them by proofs.

## 1. The inputs and their Stacks sources

| Input (Lean) | Stacks tag(s) | Stacks declaration | File (under `StacksFrontier/AlgebraicGeometry/`) |
|---|---|---|---|
| `StacksSerreVanishingDivisor` | 0B5T (4) | `ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist` | `ProperAmpleCohomology/Basic.lean` |
| (ampleness step of the same input) | 0B5Y | `isAmple_iff_forall_invertibleCurveDegree_reducedComponent_pos` | `AmpleDegreeCriterion/ComponentCriterion.lean` |
| (fibre ⇒ neighbourhood) | 0D2N | `AmpleFibreNeighbourhood.exists_mem_isRelativelyAmple_of_isAmple_fibre` | `AmpleFibreNeighbourhood/RelativelyAmpleNeighbourhood.lean` |
| (relative ⇒ absolute over affine base) | 01VK, 01VH | `isRelativelyAmple_iff_isAmple`, `RelativeAmple.IsRelativelyAmple` | `RelativeAmpleAffineBase/Basic.lean`, `RelativeAmple/Basic.lean` |
| (degree = intersection number) | 0AYR, 0BS0, 0BS1 | `invertibleCurveDegree`, curve intersection numbers | `Variety/Curve/Degree.lean`, `CurveIntersectionNumber/Basic.lean` |
| `StacksProperCohomologyFinite` | 0B5T (3), 02O6 | `ProperAmpleCohomology.moduleFinite_cohomology`, `moduleFinite_cohomology_of_isProper` | `ProperAmpleCohomology/CohomologyFinite.lean` |
| cohomology comparison (used by both) | 03FD | `moduleSheafCohomologyIsoUnderlying`; `ModuleComparison.rightDerivedSectionsIsoCohomologyPresheaf` | `StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparison.lean`; `StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/CohomologyPresheafComparison.lean` |

Other Stacks results surveyed but not needed as inputs in Phase 1:

* 0BDJ (`isLocallyConstant_chiDerivedFibre`, `Perfect/DerivedFibreEulerCharacteristic.lean`)
  and 0BDN (`Perfect/FibreBettiNumbersCohomologyBaseChange.lean`): the
  "conservation of number" they would give (fibre degree = generic degree)
  is already PROVED on this branch for the actual fibres
  (`faltingsHodgeFibreDegreeActual_holds`, rr/FaltingsHodgeFibreDegreeHorizontal.lean).
* 0BS6 (Gorenstein curve Riemann–Roch, `Curves/VanishingResults/GorensteinCurveRiemannRoch.lean`):
  the generic-fibre vanishing `h¹(X_K, O(nD)) = 0` used by Theorem 2.1 is
  already available (`frrR08_rank_eventually_of_facts`, from the branch's
  own Riemann–Roch on `X_K`).
* 0B5U/0B5P (cohomological ampleness criterion), AmpleFiniteSurjective,
  AmpleThickening*, AmpleReducedDimensionOne, Duality/: relevant to Zhang
  §§3–4 (Tian's theorem, relative dualizing sheaf); not used yet.

## 2. `HR` versus `Hgroup`

On this branch `HR (baseHom C.f) F q` (RequestProject/BaseLinear/SchemeActionCore.lean)
is **derived-functor** cohomology: Mathlib's `Sheaf.H'` of the underlying
abelian sheaf, i.e. `Ext^q` in `Sheaf (Opens X) Ab` out of the free abelian
sheaf on `yoneda.obj ⊤`, with the `R`-action through `baseHom`. (It is not
Čech cohomology.) Stacks's `Hgroup X.ringCatSheaf ⊤ p F` is the right
derived functor of `Γ(⊤, -)` on `𝒪_X`-modules.

Stacks already proves the comparison needed to move statements between the
two models:

* Tag 03FD, `moduleSheafCohomologyIsoUnderlying`: deriving `Γ` on module
  sheaves and then forgetting agrees with forgetting and deriving on
  abelian sheaves;
* `Stacks.Cohomology.ModuleComparison.rightDerivedSectionsIsoCohomologyPresheaf`
  composes this with `SiteSections.cohomologyIsoRightDerivedSections` to
  land exactly in Mathlib's `cohomologyPresheaf`, i.e. `Sheaf.H'`, and
  `isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf` transports
  vanishing. This file has a small closure: 60 Stacks modules, about 29k
  lines.
* For Čech cohomology Stacks also has Tag 01XD
  (`isIso_cechCohomologyToCohomology_app_of_isAffineOpen`,
  `Cohomology/Cech/AffineIntersectionComparison.lean`): Čech = derived for
  quasi-coherent modules and an affine cover with affine finite
  intersections. This would be needed only for the repository's Čech
  computations (e.g. on `ℙ¹`), not for the Zhang inputs.

What remains on the repository side: the `R`-module structure. Stacks puts
the `R`-structure on `Hgroup` by `restrictScalars (specAlgebraRingHom R f)`;
the repository uses `baseAction` (multiplication by `φ(r)` as a sheaf
endomorphism). Vanishing transfers without this; `Module.Finite` needs the
comparison iso to be `R`-linear, which is a short naturality argument
(the action is by `𝒪_X`-module endomorphisms, and the comparison is natural).

## 3. Porting the proofs to Lean 4.28 / Mathlib 4.28

Import closures inside Stacks (counted from `import` lines, Stacks modules
only, Mathlib not counted):

| Target | Stacks modules | Lines |
|---|---:|---:|
| `ProperAmpleCohomology/Basic` (0B5T(4)) | 2613 | ≈ 756k |
| `ProperAmpleCohomology/CohomologyFinite` (0B5T(3)) | 2946 | ≈ 855k |
| `AmpleDegreeCriterion/ComponentCriterion` (0B5Y) | 3794 | ≈ 1.10M |
| `AmpleFibreNeighbourhood/RelativelyAmpleNeighbourhood` (0D2N) | 6502 | ≈ 1.93M |
| `RelativeAmpleAffineBase/Basic` (01VK) | 963 | ≈ 250k |
| `ModuleComparison/CohomologyPresheafComparison` (03FD bridge) | 60 | ≈ 29k |
| `Variety/Curve/Degree` (0AYR) | 24 | ≈ 7k |
| all inputs together | 6960 | ≈ 2.07M |

(Stacks has 64k Lean files in total; the repository about 9.5k.) Porting
the closures of the actual inputs backwards seven Mathlib releases is not
realistic. Only the two small files (the 03FD bridge, the curve degree) are
portable in isolation, and neither discharges an input on its own.

## 4. Moving the repository to Lean 4.35 / Mathlib 4.35

This is the realistic route: depend on Stacks as a Lake package
(`[[require]] name = "Stacks"`) and replace each input by the cited
theorem plus a translation lemma. Work items:

1. **Toolchain bump of this repository** (the dominant cost). Mathlib
   moves from `v4.28.0` to `v4.35.0`; the repository has ≈ 9.5k Lean files
   (`RequestProject/`, `rr/`), most of which touch Mathlib's algebraic
   geometry, sheaf, measure-theory and manifold APIs, all of which changed in
   that window (renames, `module`/`public` system changes, `Scheme.Modules`
   API). Expect a multi-week migration, best done library by library with
   the Zhang closure (≈ 11k modules including Mathlib, through `rr/`) first.
2. **Build cost.** Stacks's closure for the inputs is ≈ 7k modules on top
   of Mathlib; together with this repository's FaltingsRR closure this is
   a ≈ 20k-module build, which needs the Mathlib cache (blocked in this
   container) or a large machine.
3. **Translation lemmas** (small, once both are on 4.35):
   * `IsInvertibleModule`/`SheafOfModules.IsInvertible` for
     `RR.divisorSheaf` (from `LocallyRankOne`);
   * `O(nD + E) ≅ O(E) ⊗ O(D)^{⊗ n}` with Stacks's
     `Stacks.SheafOfModules.Invertible.tensorPower` and
     `Stacks.RelativeVeryAmple.tensorModules` (the repository already has
     the tensor-line algebra for divisor sheaves on the surface);
   * native vertical degree = `invertibleCurveDegree` on the reduced
     component (both are `χ(L) − χ(O)` on the component, or via 0BS0/0BS1);
   * the fibre `f.fiber y` of `C.f` over a closed point versus the
     repository's vertical component immersions;
   * `HR ≅ Hgroup` as `𝓞_K`-modules (section 2).
4. **Gluing the ampleness chain** (0B5Y on every fibre, 0D2N at every
   point of `Spec 𝓞_K`, quasi-compactness of `Spec 𝓞_K`, locality of
   relative ampleness, 01VK, then 0B5T(4)) is a short proof once the
   pieces are importable; Stacks does not state the arithmetic-surface
   version directly.

Estimated size of the Zhang-specific part after the bump: a few hundred
lines (the translation lemmas and the gluing). The bump itself is the
blocker.
