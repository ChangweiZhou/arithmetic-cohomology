# Round 4D Report: base-linear geometric models over 𝓞_K

Build: a full `lake build` succeeds (8168 jobs). `RequestProject/` contains no `sorry`, `admit`,
user `axiom`, `unsafe` or `implemented_by`. Every Round 4D declaration listed in `RequestProject/Audit.lean`
(section `-- Round 4D`, 71 declarations) depends only on `[propext, Classical.choice, Quot.sound]`.

Throughout, `H^j(X, L)` is **Mathlib's derived-functor sheaf cohomology** `(modAb L).H' j ⊤`. It is never defined as
Čech cohomology. The Round-4C `ℤ`-linear layer (`GeomModel`, `FiniteFreeModel`, `curve_finiteModel`, …) is unchanged and is
kept as a regression/comparison layer.

**C7 is not solved.** Finiteness of `H⁰(X, L)`, `H¹(X, L)` is still an explicit hypothesis. In the principal 𝓞_K-linear
statements it now takes its correct form, `Module.Finite (𝓞 K) H^j(X, L)`.

## Results (all in `RequestProject/BaseLinear/`)

| Item | Lean name(s) | File | Status / scope |
|---|---|---|---|
| II (action) | `baseHom f`, `baseSec`, `baseAct`, `baseAction φ L : SheafRAction R (modAb L)`, `HR φ L j` | SchemeAction | For **any scheme** `X` with `φ : R →+* Γ(X, ⊤)` (for `f : X ⟶ Spec R` this is `baseHom f`) and any `L : X.Modules`: `r` acts on `Γ(W, L)` by multiplication by `φ(r)|_W`. This is an actual endomorphism of the abelian sheaf. The module structure on `H^j(X, L)` comes from functoriality of `Ext` (the Round-4B `SheafRAction.h'Module`, reused). |
| B1 | `rres`, `RH_restrict` | SheafAction | restriction maps on sections and on sheaf cohomology are `R`-linear |
| B2 | `mayerVietoris_δR`, `twoOpenDR`, `mayerVietoris_H0_linearEquiv`, `mayerVietoris_H1_linearEquiv` | SheafAction | the Mayer–Vietoris maps and identifications are `R`-linear |
| B3 | `cechH0_linearEquiv`, `cechH1_linearEquiv`, `cechComplexR_H0_sheaf`, `cechComplexR_H1_sheaf` | SheafAction, SchemeAction | the Round-4C Čech-to-sheaf `H⁰`/`H¹` equivalences are `R`-linear. `H¹` uses the derived-category naturality of the connecting map (`extClass_naturality`, `cechH1_equiv_sheafH1_naturality`, file CechNaturality) |
| B4 | `cechRefineR`, `cechRefineR_restrictZ`, `cechRefineR_isQuasiIso` | SchemeAction | the refinement chain map is `R`-linear, restricts to the Round-4C `cechRefine` (`rfl`), and is a quasi-isomorphism |
| B5 | `cechD0R`, `cechD1R`, `cechD0ZR`, `cechComplexR φ L 𝔘 : C⁰ →ₗ[R] Ž¹` | SheafAction, SchemeAction | the `R`-linear actual Čech complex |
| B6 | `cechD0ZR_restrictScalars`, `cechComplexR_restrictScalars` | SheafAction, SchemeAction | `(cechComplexR φ L 𝔘).restrictScalars ℤ = cechComplex L 𝔘` holds by **`rfl`**. The Čech theory is not duplicated. |
| III (coords) | `trivializedCechComplexR`, `frameC0R`, `frameC1R`, `frameC1R_cechD0R`, `frameChangeC0R/C1R`, `frameChangeC1R_coordD0R` | SchemeAction | the trivialized line-bundle Čech complex, its frame identification and the frame changes are `R`-linear |
| B7 | `FiniteProjectiveModel R δ`, `projective_of_finite_torsionFree_dedekind`, `exists_finiteProjectiveModel`, `H0_equiv`, `H1_equiv` | ProjectiveModel | Over a Dedekind domain: if `H⁰(C)` is finite and torsion-free and `H¹(C)` is finite, a finite **projective** model exists. `H¹` is **not** assumed projective or torsion-free. The construction follows the suggested one: `H⁰` is projective, take a free presentation of `H¹`, lift through projectivity. The quasi-isomorphism is proved on kernel and cokernel. |
| B8 | `projectiveModel_comparison`, `_spec`, `_isQuasiIso`, `_unique`, `projectiveModel_cmp_refl`, `projectiveModel_cmp_trans`, `cmpEquiv0/1/2`, `cmp_eq_of_over`, `cmpEquiv_refl/trans` | ProjectiveModel | comparison chain maps over the complex, quasi-isomorphisms, uniqueness up to `R`-linear homotopy, identity and composition coherence |
| B9 | `OKGeomModel φ L 𝔘`, `exists_OKGeomModel`, `OKGeomModel.H0_sheaf`, `OKGeomModel.H1_sheaf`, `isTorsionFree_ΓR_of_flat`, `cechComplexR_H0_torsionFree`, `finite_int_of_finite_OK` | OKModel | `OKGeomModel := FiniteProjectiveModel (𝓞 K) (cechComplexR φ L 𝔘)`. It exists given the C7 input over 𝓞_K and 𝓞_K-torsion-free section rings, which come from flatness. Then `ker d ≃ₗ[𝓞_K] H⁰(X,L)` and `coker d ≃ₗ[𝓞_K] H¹(X,L)`, with torsion retained. The ℤ-finiteness is **derived** from 𝓞_K-finiteness. |
| B9 (curves) | `ProperFlatRelativeCurve.isTorsionFree_ΓR`, `curve_OKModel`, `curveOKModel`, `curve_finiteModel_of_OK` | OKModel | for a proper flat relative curve, only the 𝓞_K-finiteness of `H⁰`, `H¹` is assumed |
| VII / B10 | `FiniteProjectiveModel.toFiniteFreeModel` (terms finite free over ℤ by `free_int_of_projective`), `cmpEquiv_eq_Z`, `OKGeomModel.toGeomModel`, `toGeomModel_Har`, `okModel_compactCone_equiv` | OKModel | Restricting an 𝓞_K-model to ℤ gives a valid Round-4C model. Its compact cohomology is literally the same type (`rfl`). The 𝓞_K-comparison maps are the Round-4C ℤ-comparison maps, so it is canonically equivalent to the compact cohomology of every old ℤ-model. |
| B11 | `codiffDuality_h0/h1/h2`, `geometricModel_codifferentDuality`, `codiffDuality_h1_symm_apply`, `revTerm_projective/finite`, `dinv_isTorsionFree` | OKDuality | `ContChar(H^i_cmp(P_L)) ≃+ H^{2-i}(RHom_{𝓞_K}(P_L, d_K⁻¹)[1])` for i = 0, 1, 2. These are **the actual Round-1 maps** `compactCone_pontryagin_duality_h0/h1/h2` applied to the 𝓞_K-linear differential `M.d`, with `Dinv` the Round-4B number-field codifferent (projective by `NF.dinv_projective`). There is no ℙ¹ specialization. |
| B12 | `geometricModel_codifferentDuality_independent`, `revCmpEquiv0/1`, `CodiffIndependenceStatement`, `codiffIndependenceStatement_holds` | OKDuality | For two 𝓞_K-models and their comparison `u`, the degree-1 and degree-2 duality squares commute. `χ ↦ χ∘u_*` is bijective, `H(u†)` are 𝓞_K-linear isomorphisms, and degree 0 is trivial. This uses the Round-4A theorem `compactCone_duality_quasiIso_natural`. |
| Principal | `ProperFlatRelativeCurve.curve_OK_codifferentDuality` | OKDuality | For a proper flat relative curve, `L` trivialized on a finite affine cover, and C7 over 𝓞_K, there is an 𝓞_K-model `P_L → Č(𝔘, L)` with `ker ≃ₗ H⁰`, `coker ≃ₗ H¹`. It satisfies B11 in all three degrees (`CodiffDualityStatement`) and B12 against **every** other 𝓞_K-model (`CodiffIndependenceStatement`). The two statements are packaged as `Prop`-valued definitions (discrete topologies on the terms) to keep elaboration fast. |
| B13 | `p1Base`, `baseAct_p1Base`, `p1HR_linearEquiv`, `p1OKModel`, `p1DualIdent1/0`, `p1_regression_h0/h1/h2` | P1Regression | `p1Base R : R →+* Γ(ℙ¹_R, 𝒪)` is the constant functions, glued from the chart constants. The general base action on `O(n)` **equals** the Round-3B scalar action (`baseAct_p1Base`). `p1OKModel K n` is the Round-3B complex `P_n`, made into an `OKGeomModel` of the actual 𝓞_K-linear Čech complex. **Commutative comparison (`rfl`):** `p1NFDuality_h1 K n χ = p1DualIdent1 K n (codiffDuality_h1 (p1OKModel K n) χ)` and the same in degree 2 (degree 0: both groups are 0). Here `p1NFDuality_h*` are the isomorphisms of `p1_numberField_arithmetic_duality` and `p1DualIdent*` is the already proved identification of the reversed dual with `H^{2-i}(ℙ¹, O(-n-2) ⊗ d_K⁻¹)`. |
| B13 (any model) | `p1CmpDual1/2`, `p1_regression_anyModel_h1/h2` | P1RegressionModels | for **every** 𝓞_K-model `M` of `O(n)` on ℙ¹: `p1NFDuality_h1 (χ ∘ u_*) = p1DualIdent1 (H¹(u†) (Φ¹_M χ))`, and likewise in degree 2 |

## Semantic cleanup (XI)
`Curves/RelativeCurve.lean` now has a hypothesis audit. Only comments and docstrings changed; no statement changed.
* `proper` is used only to obtain separatedness (`isSeparated`). This is used by `curve_inter_vanishing` and
  `curve_mayerVietoris_H2`; `curve_finiteModel` does not use it.
* `flat` is used only for torsion-freeness of sections (`isTorsionFree_sections`, and the Round-4D `isTorsionFree_ΓR`).
* `relDimOne` is **not used** by any theorem of Rounds 4C/4D. It was not deleted; it is reserved for the dualizing/Serre stage.
* The ℤ-finiteness hypotheses there belong to the Round-4C regression layer. The principal 𝓞_K-linear statements
  (`curve_OKModel`, `curve_OK_codifferentDuality`) take `Module.Finite (𝓞 K) H^j(X, L)`.

## Tests (`Round4DTests.lean`, XII)
1. **R = ℤ.** `FiniteFreeModel.ofFiniteFree` turns every Round-4C model into a finite projective ℤ-model with the same `d`
   and compact cohomology (`rfl`). `FiniteProjectiveModel.free_of_int` shows the terms of every finite projective ℤ-model
   are free, so for R = ℤ the new notion is the old one.
2. **Nonfree rank-one module.** `dinvModel K`: the codifferent `d_K⁻¹` (`Module.Invertible`, free iff its ideal class is
   trivial) is accepted as a term with no basis chosen, and B11 applies to it. No specific field with a nonfree codifferent
   was formalized; Mathlib offers no easy one.
3. **Torsion in H¹.** For `δ = 2 : ℤ → ℤ`, B7 gives a model (`twoMul_model`), and in **every** model `coker d` has a nonzero
   2-torsion class (`torsion_visible`).
4. **O_K → Z, same compact cone.** `H1arGeom (p1OKModel K n).toGeomModel = H1cmp ((p1OKModel K n).d.restrictScalars ℤ)`
   (`rfl`). `okModel_compactCone_equiv` instantiated for an arbitrary Round-4C model of `O(n)` (for example `p1Model`)
   gives the canonical identification.
5. **O(0):** the model is `𝓞_K --0--> 0` (`rfl`), and B13 holds.
6. **O(−2):** the model is `0 --0--> 𝓞_K`, and B13 holds in degrees 1 and 2.
7. **O(2)/O(−4):** the terms are `𝓞_K³` (`rfl`), and B13 holds for the dual pair.
8. **B11 in all three degrees:** for the ℙ¹ models (all `n`, and `n = −2`), and for any `OKGeomModel` on any scheme over
   Spec 𝓞_K.
9. **B12 for a nontrivial model change:** `FiniteProjectiveModel.stabilize M = M ⊕ [R --id--> R]` is a model with
   different terms (quasi-isomorphic via a chain-homotopy equivalence). B12 is checked for `p1OKModel K n` against its
   stabilization (all `n`, and `n = −2`).
10. **B13 against `p1_numberField_arithmetic_duality`:** `p1_regression_h1/h2` (n = 0, −2, 2, −4), and
    `p1_regression_anyModel_h1` for the stabilized model.

## Limitations
* **C7 is not proved.** The O_K-finiteness of `H⁰`, `H¹` is an explicit hypothesis (it is proved only for ℙ¹ in Round 4C).
* **B11 is abstract duality of the model.** `RHom_{𝓞_K}(P_L, d_K⁻¹)[1]` is **not** identified with a cohomology model of
  `ω ⊗ L⁻¹ ⊗ d_K⁻¹` (Round 5). For ℙ¹ the identification is the earlier-round `p1DualIdent*`.
* ℙ¹ over 𝓞_K is still not shown to be a `ProperFlatRelativeCurve`. The ℙ¹ regression uses the general machinery on the
  actual scheme `Proj 𝓞_K[X₀,X₁]` with the ring map `p1Base`, defined directly by gluing. It is not shown to be `baseHom` of
  Mathlib's structure morphism `Proj → Spec`.
* The C7 input in `exists_OKGeomModel` is stated for the cohomology modules `HR φ L j`. These are Mathlib's sheaf
  cohomology groups with the canonical R-action.
* In B12 the target groups carry the discrete topology (topologies on the terms are parameters; the Round-1 theorem
  requires `P¹` discrete).
* Performance: `P1RegressionModels.lean` takes about 3–4 minutes to build. Most of the time goes to exporting the public
  theorem statements, which instantiate the model with concrete ℙ¹ data.

## LOC (new files, `RequestProject/BaseLinear/`)
| File | Lines |
|---|---|
| CechNaturality.lean | 249 |
| SheafAction.lean | 271 |
| SchemeAction.lean | 327 |
| ProjectiveModel.lean | 291 |
| OKModel.lean | 325 |
| OKDuality.lean | 242 |
| P1Regression.lean | 227 |
| P1RegressionModels.lean | 57 |
| Round4DTests.lean | 296 |
| **Total** | **2285** |

Modified: `Curves/RelativeCurve.lean` (comments only). `Audit.lean` was extended with 9 imports and the `-- Round 4D`
`#print axioms` block (B1–B13, the principal endpoint and the tests).

## Build / axiom gate
* `lake build` (all of `RequestProject`, including `Audit.lean`): success, 8168 jobs, no warnings in the new files.
* Escape search `rg "sorry|admit|axiom|unsafe|implemented_by" RequestProject`: the only hits are prose in comments
  ("admits", "sheaf axiom") and the `#print axioms` lines of `Audit.lean`.
* `#print axioms`: 71 Round-4D declarations (B1–B13, the principal endpoint, tests). All depend only on
  `[propext, Classical.choice, Quot.sound]`. The output is appended to `AXIOM_AUDIT.txt` under `-- Round 4D`.
