# Finite-thickening comparison and naturality: scope and axiom report

## Environment
* Lean **4.28.0** (`x86_64-unknown-linux-gnu`, commit `7e01a1bf5c70`), Mathlib tag **`v4.28.0`**
  (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`).
* This has **not** been checked under your pinned 4.32 toolchain. Lemma names used from Mathlib's
  `AdicCompletion` API (`map_exact`, `ofTensorProduct_surjective_of_finite`,
  `ofTensorProduct_naturality`, `evalₐ`, `evalₐ_of`, `evalₐ_mk`, `mk_surjective`) may have moved.

## Files
| file | role | SHA256 |
|---|---|---|
| `RequestProject/FiniteThickening.lean` | new: everything below (namespace `GateAKernels.FiniteThickening`) | `6a7a690729c3b5483705901ad716d61e9b09a9536e81ce8a072011de6abf313b` |
| `RequestProject/GateAK2Completion.lean` | existing, reused unchanged: generic `completionMap`, `levelMap`, `eq_completionMap_of_levels` | `d5bbc4f2204b77262928bbbb9ee0f9cb42f533390b4f5caded334f78d9e01e1a` |
| `RequestProject/GateAK2.lean` | existing, imported by the previous file (not used here) | `b9db740254ca0ae108d5700f91fb46067be54b4be9bf49530c18bc7395efb38b` |

Imports of the new file: `public import Mathlib` and `public import RequestProject.GateAK2Completion`.
Compiling with `lake build RequestProject.FiniteThickening` (and `lake env lean RequestProject/FiniteThickening.lean`)
gives no errors, no warnings and no output. The file contains no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.
For every exported declaration listed below, `#print axioms` gives exactly
`[propext, Classical.choice, Quot.sound]`.

## Objects (Lean names)
* `S = MvPolynomial (Fin 2) R`, `X = X 0`, `Y = X 1`; `nodePoly a = X 0 * X 1 - C a`.
* `J I = I.map C`; `SHat I = AdicCompletion (J I) S`; `fHat I q = of (nodePoly q)`.
* `CNode I q = SHat I ⧸ span {fHat I q}`; `K I q = I.map (algebraMap R (CNode I q))`.
* `Thick I q r = CNode I q ⧸ K I q ^ r`;
  `PolyThick I q r = MvPolynomial (Fin 2) (R ⧸ I ^ r) ⧸ span {nodePoly (mk q)}`.
* `iotaS I q r : S →+* Thick I q r`, the canonical map \(S\to\hat S\to C\to C/K^r\).

## Results (all with `[IsNoetherianRing R]` where needed)
1. **Kernel of completion reduction.** `ker_evalₐ_eq`: for Noetherian `A`,
   `ker (evalₐ J n : Â → A ⧸ J^n) = (J.map (algebraMap A Â))^n`.
   Proof: the sequence \(0\to J^n\to A\to A/J^n\to0\) stays exact after completion (`map_exact`). The
   completed image of an element killed at level \(n\) in \(\widehat{A/J^n}\) is zero (`cauchy_mem_sup`).
   The completion of \(J^n\) is a quotient of \(\hat A\otimes J^n\), so its image in \(\hat A\) lies in \(J^n\hat A\).
2. **Ideal comparison.** `K_pow_eq_map`: \(K^r\) is the image of \((J\hat S)^r\) in \(C\).
   `iotaS_surjective`: every element of \(C/K^r\) comes from \(S\).
3. **Comparison isomorphism.** `thickEquiv I q r : Thick I q r ≃ₐ[R] PolyThick I q r`, for every `r`
   (also `r = 0`). Explicit formulas:
   * `thickEquiv_mk`: \([x]\mapsto\) the class of the reduction of \(x \bmod J^r\) with coefficients in \(R/I^r\),
     for every \(x\in\hat S\). This is the completion-reduction formula.
   * `thickEquiv_iotaS`, `thickEquiv_algebraMap` (\(a\mapsto C(\bar a)\)), `thickEquiv_X` (\([X]\mapsto X\)),
     `thickEquiv_Y` (\([Y]\mapsto Y\)).
   * Inverse: `thickEquiv_symm_C` (\(C(\bar a)\mapsto a\)), `thickEquiv_symm_X` (\(X_i\mapsto[X_i]\)).
4. **Uniqueness.** `thickEquiv_unique`: any `R`-algebra map `Thick I q r →ₐ[R] PolyThick I q r` sending
   \([X]\mapsto X\) and \([Y]\mapsto Y\) equals `thickEquiv`. The ring-map extensionality behind it is
   `thick_ringHom_ext` / `thick_ringHom_ext'`.
5. **Reduction maps.** `thickTrans h : Thick r → Thick s` and `polyTrans h : PolyThick r → PolyThick s`
   for `h : s ≤ r`. `thickEquiv_thickTrans`: `thickEquiv s (thickTrans h z) = polyTrans h (thickEquiv r z)`.
6. **Naturality.** Data: `φ : R →+* R'`, `hφ : I.map φ ≤ I'`, `k : ℕ`, `q' : R'`, `hq : φ q = q'^k`.
   * `powMap φ k`: \(\varphi\) on coefficients, \(X\mapsto X'^k\), \(Y\mapsto Y'^k\). `powMap_J`: \(J\mapsto J'\).
   * `hatMap`: the extension \(\hat S\to\hat S'\).
     - `hatMap_algebraMap`: it extends `powMap`.
     - `evalₐ_hatMap`: it is continuous, in the sense that at each level \(n\) it is the reduction of `powMap` mod \(J^n\to J'^n\).
     - `hatMap_unique`: it is the unique map with this level description.
   * `powMap_nodePoly`: \(X'Y'-q' \mid \mathrm{powMap}(XY-q)=(X'Y')^k-q'^k\), using `sub_dvd_pow_sub_pow`.
     There is no cancellation of \(k\) and \(k=1\) is not assumed.
   * `cMap : C → C'` is the descent. `cMap_algebraMap` states \(a\mapsto\varphi(a)\).
   * `thickMap r : C/K^r → C'/K'^r`. `thickMap_iotaS` states that it is `powMap` on \(S\).
   * `polyPowMap r`: the polynomial quotient map. `polyPowMap_C` gives \(C(\bar a)\mapsto C(\overline{\varphi a})\)
     and `polyPowMap_X` gives \(X_i\mapsto X_i'^k\).
   * **`thickEquiv_naturality`** (with `[IsNoetherianRing R] [IsNoetherianRing R']`):
     `thickEquiv I' q' r (thickMap … r z) = polyPowMap … r (thickEquiv I q r z)` for every `r`.
7. **Special fibre.** `specialFibreEquiv I q hq : Thick I q 1 ≃ₐ[R] (R ⧸ I)[X,Y] ⧸ (XY)` for `hq : q ∈ I`.
   `specialFibreEquiv_X` gives \([X_i]\mapsto X_i\). When `I` is maximal, `R ⧸ I` is the residue field (Mathlib
   instance `Ideal.Quotient.field`), so this is \(\kappa[X,Y]/(XY)\). No separate statement is made for that case.

## Hypotheses
* Noetherianity is used only through `ker_evalₐ_eq`, applied to `R[X,Y]`. Mathlib supplies the Hilbert basis theorem.
* The requested hypotheses `q ∈ I`, `q' ∈ I'` and `k ≥ 1` are **not needed** for results 1–6.
  Those statements therefore hold without them, which makes them strictly more general. `q ∈ I` is used only in result 7.
  No principal-ideal or uniformizer hypothesis appears anywhere. So the DVR case \(q=u\pi^e\), with any \(e\ge1\), is covered.

## What is not formalized / informal points
* **Continuity.** Mathlib's `AdicCompletion` carries no topology in the API used here. "Continuous extension" is
  formalized as compatibility with all level maps (`evalₐ_hatMap`), together with uniqueness under that property
  (`hatMap_unique`). For maps of completions this is the standard algebraic meaning of \(J\)-adic continuity.
  The topological reformulation is not formalized.
* `S ⧸ J^r ≅ (R ⧸ I^r)[X,Y]` is not built as a separate isomorphism. Only the reduction map `polyReduce` is used.
  The isomorphism property of the final comparison is proved directly. Mathlib separately has
  `MvPolynomial.quotientEquivQuotientMvPolynomial` for this.
* Out of scope, and not inferred from this ring comparison: flatness, sheaf gluing, Picard
  classification, \(H^1\) vanishing, inverse-limit effectivity, line marking, and any completed-node
  quotient equivalence.
