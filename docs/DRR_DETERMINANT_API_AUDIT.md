# DRR determinant API audit (S5-DRR-A, section I)

**Status: source-reading audit. Nothing in this document was compiled.**
The sandbox network policy denied `release.lean-lang.org`, so elan could not install the
`leanprover/lean4:v4.28.0` toolchain in this session. Statements below are therefore of the form
"this declaration is / is not in the source text at this `file:line`". Claims about instance
resolution, universe behaviour or elaboration are **unverified** and are marked as such.

| Item | Value |
|---|---|
| Repository tree audited | `ChangweiZhou/arithmetic-cohomology` @ `eb1ca9d` (tip of `iteration-6-sparkie-s4-c7`; accepted S4/C7 tree) |
| Mathlib | rev `8f9d9cff6bd728b17a24e163c9402775d9e6a365` (`lake-manifest.json`, `inputRev v4.28.0`), read from a depth-1 checkout of exactly that commit |
| Toolchain | `leanprover/lean4:v4.28.0` (`lean-toolchain`) |
| Mathlib pin changed? | No |

Evidence legend used in this and the companion documents:
**[S]** read in source (file:line given); **[P]** read in the supplied preprint source
(arXiv 2509.05077v2, label given); **[T]** read in `zhou_arithmetic_cohomology.tex`;
**[D]** derived by hand in the companion documents, not machine checked;
**[M]** recalled from the literature, not checked against a source in this session.

---

## 1. Pinned Mathlib

| Need | Present [S] | Absent or unusable [S] | Consequence |
|---|---|---|---|
| **Exterior powers** | `⋀[R]^n M` is an `abbrev` for a **submodule of `ExteriorAlgebra R M`**, namely `(range ι)^n` (`LinearAlgebra/ExteriorAlgebra/Basic.lean:79`). `ιMulti` (`ExteriorPower/Basic.lean:56`), universal property `alternatingMapLinearEquiv` (:209), functoriality `exteriorPower.map` with `map_id` (:290), `map_comp` (:295), `zeroEquiv` (:411), `oneEquiv` (:430), `Module.Finite` (`ExteriorPower/Basis.lean:30`), `Module.Free` and `finrank_eq` **for free modules** (:152, :161), ℕ-grading `GradedAlgebra (fun i ↦ ⋀[R]^i M)` (`ExteriorAlgebra/Grading.lean:72`), `pairingDual` (`ExteriorPower/Pairing.lean:64`), functor `ModuleCat.exteriorPower` | `⋀^n` of a direct sum; any `Module.Projective` or invertibility instance for `⋀^n P`; localisation or base change of `⋀^n`; bijectivity of `pairingDual` beyond bases | Everything about `⋀^r P` for projective `P` must be built. See G2–G4 |
| **Base change of Clifford / exterior algebras** | `CliffordAlgebra.equivBaseChange` (`CliffordAlgebra/BaseChange.lean:183`) | It sits under `variable [Invertible (2 : R)]` (:40). That fails for `R = 𝓞_K` in general (e.g. `ℤ`) | Not usable for `𝓞_K`. A direct proof from `ExteriorAlgebra.lift` is needed |
| **Exterior algebra of a sum** | `CliffordAlgebra.equivProd : CliffordAlgebra (Q₁.prod Q₂) ≃ₐ evenOdd Q₁ ᵍ⊗ evenOdd Q₂` (`CliffordAlgebra/Prod.lean`, the Koszul-signed graded tensor product); the file's `variable` block (:33–36) has no `Invertible 2` | It is only ℤ/2-graded (file TODO: "upgrade to a graded algebra equivalence"), so the bidegree `(a,b)` piece `⋀^a ⊗ ⋀^b → ⋀^{a+b}` is not extracted | The wedge isomorphism for `P ⊕ Q` must be built (G3); `equivProd` is a possible sign cross-check, not a shortcut |
| **Determinant** | `LinearMap.det` (`LinearAlgebra/Determinant.lean:172`), `Basis.det` | `LinearMap.det` is an endomorphism invariant and is defined as the junk value `1` when `M` has no finite basis (definition and docstring, `Determinant.lean:168–174`), in particular for nonfree projective `M`. No determinant **line** of a module | Do not use `LinearMap.det` for nonfree projective modules |
| **Invertible modules, Picard group** | `Module.Invertible` (`RingTheory/PicardGroup.lean:78`); evaluation `Module.Invertible.linearEquiv : Dual R M ⊗ M ≃ₗ R` (:84); instances for `R`, `Dual`, `⊗` (:169, :171); `free_iff_linearEquiv` (:237); `CommRing.Pic` (:407) with `mk_tensor` (:480), `mk_dual` (:487), `mapRingHom` (:554), `ClassGroup.equivPic`; fractional-ideal units are invertible (:697). **`tensorProductComm_eq_refl` (:605): the swap on `M ⊗ M` is the identity for invertible `M`** | The converse "finite projective of constant rank one ⇒ `Module.Invertible`" is an explicit **TODO** in the file header (:51–58) | Invertibility of `⋀^r P` needs a local-to-global proof (G2). Ingredients exist: `bijective_of_isLocalized_maximal` (`LocalProperties/Exactness.lean:72`), `free_of_flat_of_isLocalRing` (`LocalRing/Module.lean:301`) |
| **Rank of a finite projective module** | `Module.rankAtStalk` (`Spectrum/Prime/FreeLocus.lean:184`), `isLocallyConstant_rankAtStalk` (:225, hypotheses `FinitePresentation`, `Flat`), `PrimeSpectrum.irreducibleSpace` for domains (`Spectrum/Prime/Topology.lean:275`), `IsLocallyConstant.apply_eq_of_preconnectedSpace` (`Topology/LocallyConstant/Basic.lean:137`) | `Module.finrank` is junk for nonfree modules | For a domain, irreducible ⇒ preconnected ⇒ one constant rank `r`. Use `rankAtStalk`, never `finrank`, for nonfree `P` |
| **Evaluation / coevaluation** | evaluation (above) | named coevaluation `R → M ⊗ Mᵛ`; triangle identities | Derive from the inverse of evaluation and `TensorProduct.lid` |
| **Complexes, determinant functors** | `HomologicalComplex`, `ShortComplex`, `HomotopyCategory`, `DerivedCategory`, `HomologicalComplex.eulerChar` (`Homology/EulerCharacteristic.lean`, ℤ-valued, uses `finrank`) | any determinant functor, Picard category, virtual category, Knudsen–Mumford construction, `K₀` of a ring | The project's own two-term calculus (section 2.1) is the only usable homological layer |
| **Sheaves of modules** | `Scheme.Modules := SheafOfModules` (`AlgebraicGeometry/Modules/Sheaf.lean:37`), abelian, pushforward ⊣ pullback, `restrict`; `tilde` (`Modules/Tilde.lean`); **presheaf** tensor `PresheafOfModules.tensorObj` (`ModuleCat/Presheaf/Monoidal.lean:54`) | monoidal structure on `SheafOfModules` (no `Sheaf/Monoidal.lean`), internal Hom, dual, invertible-sheaf predicate, `Ext` sheaves, dualizing sheaf | `L ⊗ M`, `L^∨`, `ω` on `X` must be constructed by the project (G1) |
| **Cotangent complex, lci, regularity** | `Algebra.Extension.cotangentComplex` (`RingTheory/Extension/Cotangent/Basic.lean:62`), `Algebra.Generators`, `Algebra.Presentation`, `Kaehler/JacobiZariski.lean`; morphism properties `Smooth`, `Etale`, `Flat`, `FinitePresentation`, `ClosedImmersion`, `Proper`; weakly regular sequences (`RingTheory/Regular/*`) | lci morphisms, Koszul-regular immersions, **regular local rings** (no `IsRegularLocalRing`), scheme-level cotangent complex | "regular + flat ⇒ lci" is true mathematically [M] but not derivable from the pin. See `DRR_MUMFORD_ROUTE_AUDIT.md` |
| **Steinitz / structure of projective modules over Dedekind rings** | none | `Steinitz` appears only in field theory (`PrimitiveElement.lean`) | no shortcut `P ≅ 𝔞 ⊕ 𝓞^{r-1}` |

## 2. The accepted S4 tree

### 2.1 Two-term calculus (`Arith/TwoTermQuasiIso.lean`) [S]

`TwoTermHom dP dQ` (:40, fields `f0 f1 comm`), `id`/`comp` (:66/:72), `H0map`/`H1map` with
`_id`/`_comp` (:88–117), `TwoTermHomotopy f g` (:129, a map `h : P¹ → Q⁰` with
`f⁰-g⁰ = h∘d` and `f¹-g¹ = d∘h`) with `refl/symm/trans/compRight/compLeft` (:148–181),
`H0map_eq_of_homotopy`/`H1map_eq_of_homotopy` (:197/:206), `IsQuasiIso` (:218, both induced maps
bijective), `IsQuasiIso.comp`/`.of_homotopy`, `TwoTermHomotopyEquiv` (:266).

**Absent**: direct sums of two-term complexes (a `stabilize` of a model exists only in
`BaseLinear/Round4DTests.lean:79`), the algebraic mapping cone of a chain map, three-term
complexes, short exact sequences of complexes with connecting data, any horseshoe lemma.
(`Arith/TwoTermCone.lean` is the *compact arithmetic cone* `Cone(P• → P•_ℝ)[-1]`, not the
algebraic cone.)

### 2.2 Finite projective models (`BaseLinear/ProjectiveModel.lean`) [S]

`FiniteProjectiveModel R δ` is a two-term complex `d : P0 →ₗ[R] P1` of finite projective
modules, with `toC : TwoTermHom d δ` and `quasiIso : IsQuasiIso toC`. Existence over a Dedekind
domain: `exists_finiteProjectiveModel`. Comparison: `projectiveModel_comparison` is **defined as
the `choose` of an existence statement** (`exists_comparison`), so it is *not* a canonical map. The
canonical content is: `projectiveModel_comparison_unique` (any chain map over `C` is homotopic to
it), `projectiveModel_cmp_refl`, `projectiveModel_cmp_trans` (both **up to homotopy**), and for
compact cohomology `cmp_eq_of_over`, `cmpEquiv_refl`, `cmpEquiv_trans`.

> **Consequence (G6).** A determinant isomorphism built from `projectiveModel_comparison` is only
> canonical once one proves that it depends only on the homotopy class of the chain map. That lemma
> does not exist and is not a formality (see `docs/DRR_PROOF_ARCHITECTURE.md`, step A2).

### 2.3 Geometric inputs [S]

* `ProjectiveFlatRelativeCurve K` (`Round4E/ProjectiveCurve.lean:84`) has exactly the fields
  `X, f, dimension, embedding, closed, overBase, flat, relDimOne` (the last is
  `∀ s, topologicalKrullDim (f.fiber s) = 1`). **No** regularity, integrality, reducedness,
  geometric connectedness, lci or Gorenstein data. Disjoint unions and non-Cohen–Macaulay fibres
  satisfy it. DRR cannot be stated at this generality (`ω` need not be invertible).
* An invertible sheaf is not a Mathlib notion here: `LineBundleAtlas L 𝔘 := ∀ i, ModuleTrivialOn L (𝔘.U i)`
  (`Curves/FiniteAffineCover.lean`), i.e. *frames on a finite affine cover*.
* S4 endpoints: `arithmeticCurve_Hq_finite` (`ProjectiveFiniteness/ArithmeticCurve.lean:17`),
  `projectiveCurve_OKModel` (`ArithmeticModel.lean:19`), `projectiveCurveOKModel` (:28, a `choose`),
  `projectiveCurve_OK_codifferentDuality` (:34). The model type is
  `OKGeomModel φ L 𝔘 := FiniteProjectiveModel (𝓞 K) (cechComplexR φ L 𝔘)` (`BaseLinear/OKModel.lean:151`).
* Torsion in `H¹` is retained (`FiniteProjectiveModel.H1_equiv`), as required for `λ_π`.

### 2.4 Coefficient tensoring and the P¹ benchmark [S]

* `projectiveCoefficient φ F P` (`TwistGeneration/ProjectiveCoefficientSheaf.lean:50`) is the module
  sheaf `P ⊗_R F` for finite projective `P`; `P1TwistCoeff` (`SheafCohomology/P1TwistCoeff.lean`)
  gives `H^j(ℙ¹_R, 𝒪(n) ⊗ M) ≃ H^j(ℙ¹_R, 𝒪(n)) ⊗_R M`. This is what makes the base-twist
  regression (`DRR_NORMALIZATION_AUDIT.md`, section 6) formalisable without any new sheaf tensor.
* `p1OKModel K n` (`BaseLinear/P1Regression.lean`) is the explicit complex
  `[𝓞_K^{(n+1)₊} --0--> 𝓞_K^{(-n-1)₊}]`, free with **zero differential**.

### 2.5 Existing group-level DRR shadow [S]

`Lattice/DeligneRR.lean`: `quad_zero`, `quad_neg`, `relative_drr` (`q` quadratic with cross-effect `b`
and Serre symmetry `q(ω-L)=q(L)` ⇒ `2•q L = b L L - b ω L`), `quad_zsmul`, `quad_zsmul_degree`,
`absolute_drr_degree` (Mumford input carries `degΔ`). `Lattice/Determinant.lean`: R.01 torsion
calibration. These are *numerical shadows* over abelian groups, with no coherence. They fix the
sign `+6` (see `DRR_NORMALIZATION_AUDIT.md`).

## 3. Gaps, ranked

| ID | Gap | Needed for | Size | Notes |
|---|---|---|---|---|
| G1 | `L ⊗ M`, `L^∨`, `O(D)` for line bundles on `X` as `X.Modules` with atlases and Čech models | Deligne pairing `⟨L,M⟩`, `ω^{-1} ⊗ L` | **large** | No sheaf tensor in the pin. Čech-cocycle level construction (tensor = product of transition data) is the likely route |
| G2 | `⋀^r P` invertible for `P` finite projective of constant rank `r` | Part II | medium | Local-to-global over maximal ideals; needs `⋀` localisation (G2a) |
| G2a | `⋀^n` commutes with localisation / base change without `Invertible 2` | G2 | medium | Direct proof from `ExteriorAlgebra.lift`; `equivBaseChange` cannot be used |
| G3 | wedge isomorphism `⋀^a P ⊗ ⋀^b Q ≃ ⋀^{a+b}(P ⊕ Q)` with Koszul sign bookkeeping | `det(P ⊕ Q)` | medium | Prove for free modules over local rings, then localise |
| G4 | `det(P^∨) ≃ (det P)^∨` | duality, `λ` of dual complex | medium | Via `pairingDual` + local freeness |
| G5 | cone and short-exact calculus for two-term complexes (acyclic ⇒ trivialisation; quasi-iso ⇒ induced iso; horseshoe) | DET1, additivity | **large** | New; modelled on `exists_lift_of_quasiIso` |
| G6 | independence of the induced determinant iso from the homotopy class | DET1 canonicity | medium–large | See architecture step A2 |
| G7 | relative effective Cartier divisor `D ⊂ X` finite flat over `S`, norm functor, sequence `0→M→M(D)→M(D)|_D→0` | cube structure / `⟨O(D),M⟩ = N_{D/S}(M|_D)` | **large** | Horizontal divisors are finite flat; vertical divisors are not |
| G8 | chain-level trace and perfect pairing (GD1) | Serre symmetry | **large** | Belongs to DRR-B |
| G9 | `ω_π`, lci data, regular ⇒ lci | `ω` | **large** | Belongs to DRR-B |
| G10 | graded vs ungraded determinant lines (Koszul sign) | coherence | conceptual | See normalization audit, section 3 |

## 4. What this audit changes in the plan

1. **Start with class-level (`CommRing.Pic`) statements, then upgrade.** `Pic` is in Mathlib with its
   group structure, so every identity can first be proved as an equation in the finite group
   `Pic(𝓞_K)`. This is non-vacuous (the class group is finite but not trivial), unlike
   statements in `Pic ⊗ ℚ`. Canonical isomorphisms with coherence come second.
2. **The determinant layer is purely algebraic and self-contained** (G2–G6): it needs no geometry
   and no sheaf tensor. It can be built and tested on `p1OKModel` immediately.
3. **Everything geometric (G1, G7, G8, G9) is the real cost**, and none of it is a formality in
   the pinned library.
