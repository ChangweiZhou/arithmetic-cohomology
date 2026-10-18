# Round 4C Report: finite affine covers, Čech cohomology, finite free models for line bundles on relative curves

Build: a full `lake build` succeeds (8159 jobs). `RequestProject/` contains no `sorry`, `admit`, user `axiom` or `unsafe`.
Every Round 4C declaration in `RequestProject/Audit.lean` (73 `#print axioms` lines under `-- Round 4C`, also recorded in
`AXIOM_AUDIT.txt`) depends only on `[propext, Classical.choice, Quot.sound]`.

Throughout, `H^q(U, F)` is **Mathlib's derived-functor sheaf cohomology** (`Sheaf.H'`). It is never defined as Čech cohomology.

## Results (all in `RequestProject/Curves/`)

| Item | Lean name | File | Status / scope |
|---|---|---|---|
| III | `FiniteAffineCover`, `ModuleTrivialOn`, `LineBundleAtlas`, `Trivializes` | FiniteAffineCover | structures. The cover contains no acyclicity data. |
| C1 | `isAffineOpen_inf_of_isSeparated` | FiniteAffineCover | proved for any separated scheme |
| C2 | `affine_vanishing_H1`, `affine_vanishing_H2`, `inter_vanishing` | FiniteAffineCover | proved for q = 1, 2, **only for modules trivialized on the affine open** (the fallback scope the request allows) |
| C3 | `mayerVietoris_exact`, `mayerVietoris_H0_left_exact` | MayerVietorisGeneral | proved for any two opens and any abelian sheaf, in all degrees |
| C4 | `mayerVietoris_H0_equiv`, `mayerVietoris_H1_equiv`, `mayerVietoris_H2_eq_zero(_of_isSeparated)` | MayerVietorisGeneral | proved (H⁰ = ker δ, H¹ = coker δ) |
| C5 (Route A) | `cechD1_cechD0`, `cechH0_equiv_sheafH0`, `cechH1_equiv_sheafH1`, `cover_cechH0_equiv`, `cover_cechH1_equiv` | FiniteCech, FiniteAffineCover | proved for **arbitrary finite covers** in degrees 0 and 1. Only H¹(Wᵢ) = 0 is needed, and C2 supplies it for trivializing affine covers. |
| C6 | `transFn`, `transFn_cocycle`, `TransitionCocycle`, `coordD0/D1`, `coordD1_coordD0`, `TrivializedLineBundleCechComplex`, `frameC1_cechD0`, `frameC2_cechD1`, `coordH0/H1_equiv_sheaf…`, `frameChangeC0/C1`, `frameChangeC1_coordD0` | LineBundleCech | proved: cocycle identity, agreement with the actual sheaf differential, frame-change chain isomorphism |
| Level 3 / C8 | `FiniteFreeModel`, `exists_finiteFreeModel`, `exists_geomModel` | FiniteFreeModel, GeometricModel | proved. Torsion in H¹ is preserved. |
| C9 | `comparison`, `cmpEquiv0/1/2`, `cmp_eq_of_over`, `cmpEquiv_refl/trans`, `arithCohomology_model_independent` | FiniteFreeModel, GeometricModel | proved (canonical comparison, uniqueness, functoriality) |
| Principal | `ProperFlatRelativeCurve`, `ProperFlatRelativeCurve.curve_finiteModel`, `curveModel`, `curveH0ar/H1ar/H2ar`, `curveArith_independent` | RelativeCurve | proved, **with C7 as an explicit hypothesis** |
| Refinement | `cover_refine_isQuasiIso`, `GeomModel.refine`, `arithCohomology_refine_independent` | Refinement | proved |
| C7 | `p1_finite_H0`, `p1_finite_H1` | P1Tests | proved **for ℙ¹ only**. The general case is blocked (see below). |

### Tests (`P1Tests.lean`)
1. `p1_recover_previous`, `p1Model_Har` (`rfl`): ℙ¹ with O(n) gives back the earlier rounds' H^i_ar. `p1_transition` shows the transition function is the expected twist unit.
2. `p1_refined_cover_agrees`: the three-open refinement {U₀, U₁, U₀∩U₁} gives the same arithmetic cohomology.
3. Trivial family C × Spec 𝓞_K: **not formalized separately**. Mathlib has no ready-made projective curve over a base, and ℙ¹ over 𝓞_K is the available example.
4. `p1_Ominus2_H1_nonzero`: H¹(ℙ¹, O(−2)) ≠ 0, both in sheaf cohomology and in every model.
5. `finiteFreeModel_retains_torsion`: an **algebraic** example (ℤ →×2 ℤ). No geometric torsion example was formalized.

## Limitations and precise blockers
* **C7 (coherence / finiteness).** Mathlib has no theorem that higher direct images of coherent sheaves along proper morphisms are coherent. It has no notion of coherent sheaf and no finiteness theorem for the cohomology of proper schemes (see `CoherenceAudit.lean`). The principal theorem therefore takes `Module.Finite ℤ (H⁰(X, L))` and `Module.Finite ℤ (H¹(X, L))` as theorem hypotheses, not structure fields. This is the main remaining hard blocker.
* **C2** is proved only for sheaves that are trivial on the affine open, and only for q = 1, 2. Vanishing for general quasicoherent sheaves on affine schemes (Serre's theorem) is not proved.
* **ℙ¹ over 𝓞_K is not shown to be a `ProperFlatRelativeCurve`.** Properness, flatness and relative dimension of Proj are not proved. The ℙ¹ tests use the general cover, Čech and model machinery directly.
* Models are finite free over **ℤ**, not over 𝓞_K. This is enough for the compact-cone construction, but 𝓞_K-linearity is not tracked.
* Route A (general Čech) is implemented in degrees 0 and 1, with C² used only for d¹ ∘ d⁰ = 0. For curves this is the amount needed.

## LOC (new files)
| File | Lines |
|---|---|
| Curves/CochainAlgebra.lean | 62 |
| Curves/CoherenceAudit.lean | 71 |
| Curves/FiniteAffineCover.lean | 166 |
| Curves/FiniteCech.lean | 397 |
| Curves/FiniteFreeModel.lean | 233 |
| Curves/GeometricModel.lean | 165 |
| Curves/H1Coker.lean | 92 |
| Curves/LineBundleCech.lean | 356 |
| Curves/MayerVietorisGeneral.lean | 95 |
| Curves/P1Tests.lean | 255 |
| Curves/PerfectModel.lean | 209 |
| Curves/Refinement.lean | 204 |
| Curves/RelativeCurve.lean | 156 |
| **Total** | **2461** |

`Audit.lean` was extended with 13 imports and 73 `#print axioms` lines.
