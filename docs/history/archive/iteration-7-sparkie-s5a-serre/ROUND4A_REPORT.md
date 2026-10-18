# Round 4A report

The full `lake build` succeeds. Nothing in `RequestProject/` uses `sorry`, `admit`, a user `axiom`, `unsafe` or
`implemented_by`. `AXIOM_AUDIT.txt` was regenerated from `RequestProject/Audit.lean`. Every result
depends only on `propext`, `Classical.choice` and `Quot.sound`.

## New files (2690 lines)

| File | Lines | Content |
|---|---|---|
| `RequestProject/Arith/TwoTermQuasiIso.lean` | 308 | chain maps `TwoTermHom`, `H0map/H1map` with identity and composition laws, homotopies and their invariance, `IsQuasiIso` (bijective on `H⁰ = ker` and `H¹ = coker`), identity and composition of quasi-isomorphisms, `TwoTermHomotopyEquiv` |
| `RequestProject/Arith/CompactConeQuasiIso.lean` | 660 | induced cone chain map (`coneMap0/1/2`, `coneMap_comm0/1`), induced maps `cmp0/1/2` on `H^i_cmp`, agreement with the Round-1 formulas (`cmp1_h1Incl`, `h1Proj_cmp1`, `h2Map_cmp2`), **D1** `compactCone_equiv_of_quasiIso`, equivalences `compactConeEquiv0/1/2`, torsion-extension compatibility, `compactConeEquiv_id`/`_comp`, homotopy-equivalence corollary, homeomorphisms `compactConeHomeomorph1/2` |
| `RequestProject/Arith/QuasiIsoDuality.lean` | 252 | dual maps on continuous characters, duality squares, **D2** `compactCone_duality_quasiIso_natural` |
| `RequestProject/Arith/QuasiIsoTests.lean` | 220 | tests VIII.A 1–5 and the Round-2 ℙ¹ Čech retract as a homotopy equivalence (`p1CechRetract`) |
| `RequestProject/SheafCohomology/CoeffSheaf.lean` | 425 | general coefficient sheaf `Hom_R(N, F)`, its sheaf axiom, and cohomology `H^j(Hom_R(N,F)) ≃ Hom_R(N, H^j(F))` for finite projective `N` |
| `RequestProject/SheafCohomology/CoeffModule.lean` | 172 | the same construction as an actual `X.Modules` object |
| `RequestProject/SheafCohomology/P1TwistCoeff.lean` | 288 | `P1TwistCoeff R M n`, **C1**, chart sections, the Čech differential, H¹/H² affine vanishing, H² vanishing, **C2** |
| `RequestProject/SheafCohomology/P1TwistDinv.lean` | 129 | `P1TwistDinv`, **C3**, **C4**, explicit degree-1 residue/codifferent formula |
| `RequestProject/SheafCohomology/P1ModelIndependence.lean` | 130 | `p1FinitePerfectModel`, **M1**, model dualities and their compatibility lemmas |
| `RequestProject/SheafCohomology/P1Round4ATests.lean` | 106 | tests VIII.B 6–10 and M1 with a contractible summand |

`RequestProject/Audit.lean` now imports these files and prints axioms for the Round-4A results.
One name clash with an existing declaration in `Lattice/Poisson.lean` was resolved by renaming the
new torus maps to `coneTorusMap`/`coneTorusEquiv`.

## Principal results

* **D1** `ArithCoh.compactCone_equiv_of_quasiIso`. The maps `f_*` induced by the cone chain map are
  bijective in degrees 0, 1 and 2. The degree-1 equivalence respects the torsion extension; it is
  not split.
* **Coherence**: `ArithCoh.compactConeEquiv_id` and `ArithCoh.compactConeEquiv_comp`.
* **D2** `ArithCoh.compactCone_duality_quasiIso_natural`.
* **C1** `ArithCoh.P1Geom.P1TwistCoeff_self_iso`: `P1TwistCoeff R R n ≅ P1Twist R n`.
* **C2** `ArithCoh.P1Geom.P1TwistCoeff_sheafH_equiv`: `H^j(O(n) ⊗ M) ≃+ H^j(O(n)) ⊗_R M` for all
  `j`, and `P1TwistCoeff_sheafH2_eq_zero`.
* **C3** `ArithCoh.P1Geom.sheafH_Dinv_geometric`.
* **C4** `ArithCoh.P1Geom.p1_arithmetic_serre_duality_coeff`, with the degree-1 formula
  `p1ArithDualityCoeff_h1_symm_tensorWith`.
* **M1** `ArithCoh.P1Geom.p1_arithmeticCohomology_independent_of_model`.

## Scope limitations

1. **Kähler universal property (Part VI, K1/K2) was not done.** `P1KaehlerSheaf` is still only the
   glued sheaf with `P1KaehlerSheaf ≅ O(-2)`. It is not identified with Ω¹, and no
   `p1_relativeDifferentials_iso_twist_neg_two` exists. Proving K1 would need derivations of the
   structure sheaf on *every* open set, not just the chart opens. That requires extending Kähler
   derivations from `R[x]` to the sections of `𝒪` over arbitrary opens, which is not available.
2. The coefficient sheaf is built as `Hom_R(M^∨, O(n))`, because Mathlib has no tensor product
   on `X.Modules`. For finite projective `M` this is canonically `O(n) ⊗_R M` on sections
   (`tensorToHomDual_bijective`). The chart-section identifications (`coeffSec₀/₁/₀₁`) and the
   differential (`P1TwistCoeff_cechD`) are stated through this identification.
3. C2 and C3 are additive equivalences (`≃+`), not `R`-linear equivalences.
4. C3, C4 and M1 assume `[Module.Projective R (Dinv ℤ R)]`, because projectivity of the inverse
   different over a Dedekind domain is not available in Mathlib.
   `dinv_projective_of_generator` discharges this when `Dinv` is free of rank one. Test 8 is
   stated in that generality rather than for `R = ℤ` specifically: for `R = ℤ` there are two
   competing `ℤ`-module structures on `Dinv ℤ ℤ`, which makes the specialised statement
   ill-behaved.
5. D1, D2 and M1 cover two-term complexes of finitely generated free abelian groups. D2 and M1
   also need discrete degree-1 terms. No general derived-category statement is claimed. No
   localisation category is built; coherence is given by the identity and composition equalities.
6. Equivalence with a contractible summand is tested on the abstract level
   (`contractibleSummandEquiv`, `contractibleIncl_isQuasiIso`, `contractibleProj_isQuasiIso`).
7. No `RΓ` is defined. `p1GlobalCohomologyComplex` is documented through the alias
   `p1FinitePerfectModel` as one finite model.
