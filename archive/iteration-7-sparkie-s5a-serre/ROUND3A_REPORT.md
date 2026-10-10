# Round 3A report — actual ℙ¹ geometry

All files listed here build with the full `lake build` (8111 jobs, success). They contain no
`sorry`, `admit`, user `axiom`, `unsafe` or `implemented_by`. Every audited declaration depends only
on `propext`, `Classical.choice` and `Quot.sound` (see `AXIOM_AUDIT.txt`). No Round-1/2 file was
changed; only `RequestProject/Audit.lean` and `AXIOM_AUDIT.txt` were extended.

Namespaces: `ArithCoh.Geom` (general two-chart gluing), `ArithCoh.P1Geom` (ℙ¹),
`ArithCoh.MayerVietorisBridge` (T12).

## 1. Mathlib geometry capability audit

The checked file is `RequestProject/Geometry/P1GeometryAudit.lean`.

**Used:** `AlgebraicGeometry.Proj`, `Proj.awayι`, `Proj.opensRange_awayι`, `Proj.basicOpen`,
`Proj.basicOpenIsoAway`, `Proj.basicOpenIsoSpec`, `Proj.iSup_basicOpen_eq_top'`,
`Proj.basicOpen_mul`, `HomogeneousLocalization.Away`, `Away.mk`, `Away.isLocalization_mul`,
`HomogeneousLocalization.awayMap`, `MvPolynomial.homogeneousSubmodule`, `Scheme.Opens`,
`Scheme.Hom.appIso`, `IsOpenImmersion`, `Scheme.Modules` (= `SheafOfModules X.ringCatSheaf`),
`Scheme.Modules.restrict`, `SheafOfModules.unit`, `PresheafOfModules.ofPresheaf`,
`TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing`, `TopCat.Sheaf.existsUnique_gluing'`,
`TopCat.Sheaf.eq_of_locally_eq'`, `KaehlerDifferential`, `KaehlerDifferential.D`,
`KaehlerDifferential.polynomialEquiv`, `LaurentPolynomial.{T, invert, isLocalization}`,
`Sheaf.H'`, `MayerVietorisSquare.{sequence_exact, δ, toBiprod, fromBiprod}`,
`ShortComplex.ab_exact_iff`.

**Present but not used:** `AlgebraicGeometry.tilde`, `SheafOfModules.IsQuasicoherent`,
`Scheme.Modules.pushforward`, `Scheme.GlueData`, `PresheafOfModules.Monoidal.tensorObj` (for
presheaves only), `Sheaf.H`, `cechComplexFunctor`.

**Not found at this Mathlib commit:** a tensor product, internal Hom or dual on `X.Modules`; twisting
sheaves, invertible sheaves or Picard groups; the relative differential sheaf `Ω¹_{X/S}` and
derivations for sheaves of modules on schemes; `H'⁰(U,F) ≅ F(U)`; `Sheaf.H' n ⊤ ≅ Sheaf.H n`;
vanishing of higher cohomology of quasi-coherent sheaves on affine schemes; a comparison between
Čech and sheaf cohomology.

**Route taken:** Proj. Sheaves are built by gluing structure-sheaf sections directly
(`TwoChartGluing.lean`), and the sheaf axiom is proved from the sheaf axiom of `𝒪_X`.

## 2. Model obtained

This is the **Proj model**: `P1Proj R := Proj (P1Grading R)`, where `P1Grading R` is the standard
`ℕ`-grading of `MvPolynomial (Fin 2) R`. No `GluedP1` was needed.

## 3. Standard charts

- `U₀ R`, `U₁ R` are the opens `Proj.basicOpen` of `X₀`, `X₁`. They are the ranges of `Proj.awayι`
  (tested in `P1GeometryTests.lean`).
- Covering: `P1_cover : U₀ R ⊔ U₁ R = ⊤`.
- Ring equivalences: `chartEquiv i j hij : Away (P1Grading R) (Xc i) ≃+* R[X]`, with
  `chartEquiv_chartVar` (`X_j/X_i ↦ X`) and an explicit inverse.
  `overlapEquiv : Away (X₀X₁) ≃+* R[T;T⁻¹]`.
  `overlapEquiv_resLeft` says `f(x) ↦ f(x)`, and `overlapEquiv_resRight` gives the transition
  `y ↦ x⁻¹`.
- Scheme isomorphisms: `chartSchemeIso₀ : U₀ ≅ Spec R[x]`, `chartSchemeIso₁ : U₁ ≅ Spec R[y]`,
  `overlapSchemeIso : U₀ ⊓ U₁ ≅ Spec R[x,x⁻¹]`.
- Section equivalences: `secEquiv₀`, `secEquiv₁`, `secEquiv₀₁`. Restriction maps become
  `secEquiv₀₁_res₀` (`f ↦ f`) and `secEquiv₀₁_res₁` (`g ↦ g(x⁻¹)`).

## 4. The twisting sheaf

The general construction is `twoChartModule U V u : X.Modules`. Its sections over `W` are the pairs
`(a,b) ∈ Γ(W⊓U) × Γ(W⊓V)` with `a = u·b` on `W⊓U⊓V`, i.e. local frames with `e_V = u e_U`. The
sheaf condition is proved (`twoChart_isSheaf`).

`P1Twist R n := twoChartModule U₀ U₁ (x^n)`, where `twistUnit R n = xUnit R ^ n` is a `zpow` of the
unit `x`, so negative `n` uses the actual inverse of `x`.

- **T1** `P1Twist_restrict_U₀ : (P1Twist R n).restrict (U₀ R).ι ≅ SheafOfModules.unit _`
- **T2** `P1Twist_restrict_U₁`, the same statement for `U₁`
- **T3** `P1Twist_transition : overlapCoord₀ R n s = T n * overlapCoord₁ R n s`
- **T4** `P1Twist_zero_iso : P1Twist R 0 ≅ SheafOfModules.unit (P1Proj R).ringCatSheaf`

## 5. Tensor and dual laws (T5/T6): scope weakened

Mathlib has no tensor product and no dual on `X.Modules`, so the isomorphisms
`O(n)⊗O(m) ≅ O(n+m)` and `O(n)∨ ≅ O(-n)` **cannot be stated there**. The file
`P1TwistTensor.lean` proves the following instead:

- `twistMul R n m W`, the `Γ(W,𝒪)`-bilinear multiplication of actual sections
  `Γ(W,O(n)) × Γ(W,O(m)) → Γ(W,O(n+m))`. It commutes with restriction (`twistMul_res`).
- In the frames it is the product of coordinates: `twistMul_sec₀`, `twistMul_sec₁` and
  `twistMul_sec₀₁`.
- Pairing with a frame section gives a linear bijection `Γ(W,O(m)) ≃ Γ(W,O(n+m))` for `W ⊆ U₀`
  (`twistMul_frame_bijective₀`). This is the local invertibility.
- `twistDualPairing R n W : O(n) × O(-n) → O(0)`, where `O(0) ≅ 𝒪` by T4. Its frame formulas are
  `twistDualPairing_sec₀` and `twistDualPairing_sec₁`.
- Tests: `O(1)·O(-1)` and `O(2)·O(-2)` pairings, and the transition-cocycle identities
  `x·x⁻¹ = 1` and `(x²)⁻¹ = x⁻²`.

## 6. Section calculations

`P1TwistSections.lean` gives `twistSec₀ : Γ(U₀,O(n)) ≃+ R[x]`, `twistSec₁ : Γ(U₁,O(n)) ≃+ R[y]` and
`twistSec₀₁ : Γ(U₀⊓U₁,O(n)) ≃+ R[x,x⁻¹]`. These are actual section groups of the sheaf.

- `twist_res₀`: restriction is `f(x) ↦ f(x)`.
- `twist_res₁`: restriction is `g(y) ↦ x^n g(x⁻¹)`.

Global sections `X₀, X₁ ∈ Γ(ℙ¹,O(1))` are `Tests.sectionX₀` and `Tests.sectionX₁`. Their chart
expressions `1, y` and `x, 1` are tested.

## 7. Identification with Round-2 `cechD` (T7)

`geometricCechD R n (s,t) = t|₀₁ − s|₀₁` is built from the actual restriction maps.

**T7** `geometricCechD_eq_cechD`:
`twistSec₀₁ (geometricCechD (s,t)) = P1Cech.cechD R R n (twistSec₀ s, twistSec₁ t)`
(as `ℤ →₀ R`).

## 8. Kähler sheaf and O(-2) (T9)

`P1KaehlerSheaf R := twoChartModule U₀ U₁ κ`. The coefficient `κ = kaehlerCoeff R` is read off the
actual Kähler module `Ω[R[x,x⁻¹]/R]` as the `dx`-coordinate of `dy`, and
`kaehlerCoeff_eq : κ = -T(-2)` is exactly `dy = -x⁻² dx`.

- Chart sections: `kSec₀ : Γ(U₀) ≃+ Ω[R[X]/R]` and `kSec₁`.
- Restriction maps: `kSec₀₁_res₀` and `kSec₀₁_res₁` are the Round-2 maps `res0Ω` and `resInfΩ`.

**T9** `P1Kaehler_iso_twist : P1KaehlerSheaf R ≅ P1Twist R (-2)` uses the chart units `1` on `U₀`
and **`-1` on `U₁`**. That `-1` is the recorded frame difference: `dx ↦ e₀`, `dy ↦ -e₁`.

The universal property (that this sheaf is Ω¹_{ℙ¹/R}) is **not proved**. Mathlib has no derivation
or `Ω¹_{X/S}` API for sheaves of modules on schemes. For the same reason the object is not called
the dualizing sheaf.

## 9. Geometric multiplication (T8)

`geomMul R n (hj : j ≤ k) : P1Twist R n ⟶ P1Twist R (n+k)` is an actual morphism in `X.Modules`
given by the monomial `X₀^{k-j}X₁^j`.

**T8** `geometric_multiplication_agrees_with_P1Multiplication`: on the actual Čech cochains and
under the chart identifications it equals the Round-2 `(mulC0 k j, mulC1 j)`, and
`cechD ∘ mulC0 = mulC1 ∘ cechD` holds. `geomMul_comm_geometricCechD` is the geometric
commutation. The test checks that `·X₁` equals Round-2 `·x`.

## 10. Actual-sheaf Čech complex (T10/T11)

`actualStandardCech R n` is the two-term cochain complex
`Γ(U₀,O(n)) × Γ(U₁,O(n)) → Γ(U₀⊓U₁,O(n))`. Its differential is `geometricCechD`.

- **T10** `actualStandardCechIso : actualStandardCech R n ≅ round2Cech R n`. This is an
  isomorphism in `CochainComplex AddCommGrpCat ℤ`, and `round2Cech` is Round-2 `P1Cech.cechD`.
- **T11** `actualH0Equiv : actualH0 R n ≃+ P1Cech.H0 R R n` and
  `actualH1Equiv : actualH1 R n ≃+ P1Cech.H1 R R n`.

The tests cover n = 0, 1, -1, -2, plus H⁰(O(1)) ≅ R², H¹(O(-2)) ≅ R and H¹(O(-1)) = 0. These are
**Čech** groups of the actual sheaf, not derived sheaf cohomology.

## 11. Mayer–Vietoris / sheaf cohomology (T12): partial

`MayerVietorisBridge.lean` proves, for any Mayer–Vietoris square `S` and abelian sheaf `F`, using
Mathlib's derived-functor `Sheaf.H'`:

- `delta_surjective`: if `H¹(X₂,F) = H¹(X₃,F) = 0` then `δ : H⁰(X₁) → H¹(X₄)` is onto.
- `ker_delta_eq_range` and `range_toBiprod_eq_ker`: exactness.
- **`H1EquivCokernel`**: `H⁰(X₁,F) ⧸ range(H⁰(X₂)⊞H⁰(X₃) → H⁰(X₁)) ≃+ H¹(X₄,F)`.

This is **not instantiated for O(n)**. Three pieces are missing:

1. `H'⁰(U,F) ≅ F(U)`, which Mathlib lacks.
2. The passage from `X.Modules` to the abelian sheaf on the site of opens, plus the construction
   of the Mayer–Vietoris square for `U₀,U₁`.
3. Affine vanishing `H^q(Spec A, M~) = 0`.

No acyclicity was assumed or proved circularly.

## 12. Tests

`RequestProject/Geometry/P1GeometryTests.lean` covers:

- both `awayι` charts;
- the cover;
- the chart variables and `y ↦ x⁻¹`;
- the transitions of O(0), O(1) and O(-1), which are `1`, `x` and `x⁻¹`;
- T3 for O(1);
- the cocycle identities for O(1)⊗O(-1) and O(2)∨, and the actual pairings O(1)×O(-1) and O(2)×O(-2);
- T4;
- `X₀, X₁ ∈ Γ(ℙ¹,O(1))` and their chart expressions;
- `dy = -x⁻² dx`;
- the Ω cocycle equals `-`(the O(-2) cocycle), and T9;
- T10 for n = 0, 1, -1, -2;
- the H⁰ and H¹ computations;
- `·X₁ = ·x`.

## 13. Build and axiom audit

- `lake build` completes successfully (8111 jobs).
- `rg` finds no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by` under `RequestProject/`.
- `Audit.lean` imports all new modules and has `#print axioms` for 43 Round-3A declarations,
  covering T1–T12 and the tests. Every one prints
  `[propext, Classical.choice, Quot.sound]`, and `AXIOM_AUDIT.txt` has been regenerated.
- New Lean code is 2419 lines in 14 files:

| File | Lines |
|---|---|
| TwoChartGluing | 230 |
| TwoChartMorphisms | 139 |
| TwoChartCharts | 277 |
| P1Scheme | 307 |
| P1Charts | 137 |
| P1Twist | 111 |
| P1TwistSections | 163 |
| P1TwistTensor | 214 |
| P1ActualCech | 163 |
| P1GeometricMultiplication | 159 |
| P1KaehlerSheaf | 153 |
| MayerVietorisBridge | 91 |
| P1GeometryAudit | 97 |
| P1GeometryTests | 178 |

  `Audit.lean` gained 58 lines.

**Scope weakened:** T5 and T6 are bilinear pairings, not isomorphisms in `X.Modules`. T12 is
general but degree-1 only, and is not instantiated. The universal property in section VIII is not
proved.

## 14. Prerequisites for Round 3B

1. `Sheaf.H' 0 U F ≅ F(U)`, i.e. left exactness and the identification of Ext⁰ with sections.
2. A functor `X.Modules ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat`, and the
   Mayer–Vietoris square `Opens.mayerVietorisSquare` for `U₀, U₁`, matched with our restriction
   maps.
3. Affine vanishing `H^q(Spec A, M~) = 0` for q > 0 (Serre), plus `O(n)|_{U_i} ≅ (R[x])~`, which is
   available from T1/T2 and `tilde`.
4. For T5/T6 as isomorphisms: a monoidal structure and internal Hom on `X.Modules` (or on
   `SheafOfModules`).
5. For section VIII: a derivation / `Ω¹_{X/S}` API for sheaves of modules.
