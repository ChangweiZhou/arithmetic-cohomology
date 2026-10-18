# Round 3B report: actual sheaf cohomology of O(n) on ℙ¹

**Scope.** Round 3B does the comparison deferred in Round 3A. It proves that the actual
derived-functor sheaf cohomology `H⁰`, `H¹` of the Round-3A sheaf `O(n)` on
`P1Proj R = Proj R[X₀,X₁]` equals the Round-2 groups `P1Cech.H0 R R n` and `P1Cech.H1 R R n`,
`R`-linearly and naturally, that `H²(ℙ¹_R, O(n)) = 0`, and it proves Serre duality (A4), the
absolute codifferent duality (A5) and the principal endpoint (A6) on actual sheaf cohomology.
Sections 1–2 describe the first batch of files; sections 3–8 the second batch.

**Build status.**
- Full `lake build` succeeds (8131 jobs).
- No `sorry`, `admit`, user `axiom`, `unsafe` or `implemented_by` appears under `RequestProject/`.
- In `AXIOM_AUDIT.txt` (regenerated), every audited declaration depends only on `propext`,
  `Classical.choice` and `Quot.sound`. No `sorryAx` appears.
- No Round-1, Round-2 or Round-3A file was changed. `RequestProject/Audit.lean` was extended.

**Cohomology used.** "Sheaf cohomology" below always means Mathlib's `CategoryTheory.Sheaf.H'`,
i.e. `F.H' q U = Ext^q(ℤ[U], F)` in the abelian category of abelian sheaves on the space. It is not
a Čech group under another name. The instances it needs come from one new instance:
`addCommGrpCat_isGrothendieckAbelian : IsGrothendieckAbelian.{u} AddCommGrpCat.{u}`, transported
from `ModuleCat (ULift ℤ)`. Mathlib then provides `HasExt.{u}` and `EnoughInjectives` for sheaves
of abelian groups on a scheme.

## 1. General results

All files are in `RequestProject/SheafCohomology/`, namespace `ArithCoh.SheafCoh`.

**`H0Sections.lean`: H⁰ is sections, on any site.** Round 3A had recorded this as missing from
Mathlib.
- `H0AddEquiv F U : F.H' 0 U ≃+ F(U)`, given by `φ ↦ φ(1_U)`.
- Naturality in the sheaf: `H0AddEquiv_comp_mk₀`.
- Naturality in the open: `H0AddEquiv_naturality`.

**`H1Criterion.lean`: a vanishing criterion.** `H1_subsingleton_of_surjective`: if
`0 → F → I → Q → 0` is short exact with `I` injective and `I(U) → Q(U)` is onto, then
`H¹(U,F) = 0`. The proof uses the long exact `Ext` sequence.

**`CechCriterion.lean`: local Čech condition.** This is for sheaves on a topological space.
- `CechH1Trivial`: every Čech 1-cocycle on a given cover is a coboundary.
- `CechRefinable F U`: every open cover of `U` has a refinement on which Čech `H¹` of `F`
  vanishes.
- `H1_subsingleton_of_cechRefinable`: `CechRefinable F U` implies `H¹(U,F) = 0`.

The argument is not circular: it embeds `F` into an injective sheaf, lifts sections of the
quotient locally, corrects the lifts by the Čech coboundary, and glues. Supporting lemmas:
`sections_exact`, `sections_f_injective`, `locally_liftable`,
`sections_g_surjective_of_cechRefinable`.

**`AffineCech.lean`: affine Čech vanishing.** `affine_cech_cocycle_is_coboundary`: on an affine
open `U`, every Čech 1-cocycle of `𝒪_X` on a finite cover by basic opens `D(f_k)` with
`(f_k) = (1)` is a coboundary. This is the partition-of-unity proof:
- extend `f_k^N c_kl`;
- kill the torsion with `f_k^M`;
- glue with `∑ g_k f_k^{N+M} = 1`.

**`SchemeCech.lean`: affine vanishing of `H¹`.** `TrivialOn F U` is a hypothesis structure: a
trivialisation `F|_U ≅ 𝒪|_U` given as data together with its compatibility with restriction.
- `cechRefinable_of_trivialOn_affine`: such an `F` is Čech-refinable on an affine `U`. Covers are
  refined to finite basic-open covers by quasi-compactness.
- `H1_subsingleton_of_trivialOn_affine`: hence `H¹(U, F) = 0`.

**`TwoOpenSections.lean` and `MayerVietorisSections.lean`: Mayer–Vietoris in sections form.**
- `twoOpenSectionsEquiv`: `F(U ⊔ V) ≃+ ker(F(U) × F(V) → F(U⊓V))`.
- `H0_union_equiv`: `H⁰(U ⊔ V, F) ≃+ ker(F(U) × F(V) → F(U⊓V))`, unconditionally.
- `H1_union_equiv`: if `H¹(U,F) = H¹(V,F) = 0`, then
  `H¹(U ⊔ V, F) ≃+ F(U⊓V) ⧸ range(F(U) × F(V) → F(U⊓V))`.
  This is Round-3A T12 with the `H⁰` groups replaced by actual sections.

## 2. The projective line

Namespace `ArithCoh.P1Geom`. Here `twistAb R n` is the abelian sheaf underlying `P1Twist R n`.

**`P1SheafCohomology.lean`.**
- `trivialOn₀` and `trivialOn₁`: the frames `e₀`, `e₁` trivialise `O(n)` on the opens inside
  `U₀`, `U₁`.
- `isAffineOpen_U₀` and `isAffineOpen_U₁`, via Mathlib's `Proj.isAffineOpen_basicOpen`.
- **`P1Twist_H1_U₀_eq_zero` and `P1Twist_H1_U₁_eq_zero`: `H¹(U_i, O(n)) = 0`.** This is proved
  affine acyclicity in degree 1, not an assumption.
- **`P1Twist_sheafH0_equiv : (twistAb R n).H' 0 ⊤ ≃+ P1Cech.H0 R R n`.**
- **`P1Twist_sheafH1_equiv : (twistAb R n).H' 1 ⊤ ≃+ P1Cech.H1 R R n`.** The proof applies
  Mayer–Vietoris to `ℙ¹ = U₀ ∪ U₁` with the two vanishing theorems above, then the Round-3A
  identification T11.

**`P1SheafCohomologyCorollaries.lean`.**
- `P1Twist_sheafH0_free`: `H⁰(ℙ¹,O(n)) ≃+ R^{max(n+1,0)}`.
- `P1Twist_sheafH1_free`: `H¹(ℙ¹,O(n)) ≃+ R^{max(-n-1,0)}`.
- `P1Twist_sheafH0_eq_zero`: `H⁰(ℙ¹,O(n)) = 0` for `n ≤ -1`.
- `P1Twist_sheafH1_eq_zero`: `H¹(ℙ¹,O(n)) = 0` for `n ≥ -1`.
- For the glued Kähler sheaf, via T9 and `sheafH'_congr`: `P1Kaehler_sheafH0_eq_zero` gives
  `H⁰(ℙ¹,Ω) = 0`, and `P1Kaehler_sheafH1_equiv` gives `H¹(ℙ¹, Ω) ≃+ R`.

**`P1SheafCohomologyTests.lean`.** It checks:
- vanishing on both charts;
- H⁰ of O, O(1) and O(2) are R, R² and R³;
- H¹ of O and O(1) vanish;
- O(-1) is acyclic;
- H¹ of O(-2) and O(-3) are R and R²;
- H⁰ and H¹ of Ω;
- the cases over ℤ.

## 3. Affine acyclicity in degree 2 (A1, continued)

**`Flasque.lean`.** Injective abelian sheaves on a space are flasque
(`injective_sres_surjective`: restriction `I(U) → I(V)` is onto for `V ≤ U`; proved by extending
`ℤ[V] → I` along the mono `ℤ[V] → ℤ[U]`). Consequence: Čech `H¹` of an injective sheaf vanishes on
every cover (`cechH1Trivial_of_flasque`, `cechH1Trivial_of_injective`).

**`AffineCech2.lean`.** `affine_cech2_cocycle_is_coboundary`: on an affine open, every Čech
2-cocycle of `𝒪_X` on a finite cover by basic opens `D(f_k)` with `(f_k) = (1)` is a coboundary
(partition of unity, as in degree 1).

**`H2Vanishing.lean`.** The homological mechanism is dimension shifting through an injective
embedding `0 → F → I → Q → 0`:
- `H2_subsingleton_of_injective_quotient`: `H²(U,F) ≅ H¹(U,Q)` (long exact `Ext` sequence), so
  `H¹(U,Q) = 0` gives `H²(U,F) = 0`.
- `cechRefinable_quotient_of_trivialOn_affine`: if `F` is trivialised on an affine `U`, then `Q`
  is Čech-refinable on `U`. A Čech 1-cocycle of `Q` is lifted locally to `I`; its failure to be a
  cocycle is a Čech 2-cocycle of `F ≅ 𝒪`, which is a coboundary by `AffineCech2`; flasqueness of
  `I` lets the correction be made.
- **`H2_subsingleton_of_trivialOn_affine`: `H²(U, F) = 0` for `F` trivialised on an affine
  open `U`.**

Combined with `H1_subsingleton_of_trivialOn_affine`, this is (A1) for `q = 1, 2` and the line
bundles used here. It is proved with Mathlib's `Sheaf.H'`, not assumed.

## 4. Mayer–Vietoris (A2), naturality, `H²(ℙ¹) = 0`, linearity

**`MayerVietorisNaturality.lean`** (uses Mathlib's `Opens.mayerVietorisSquare` long exact sequence):
- `H2_union_subsingleton`: `H¹(U⊓V) = 0` and `H²(U) = H²(V) = 0` give `H²(U⊔V) = 0`.
- `H'map`: functoriality of `H'` in the sheaf; `H0_union_equiv_naturality`, `δ_naturality`,
  `H1_union_equiv_naturality`: the Mayer–Vietoris identifications `H⁰ = ker δ`, `H¹ = coker δ`
  are natural in the sheaf.

So (A2) holds in this form: if `F` has vanishing `H¹` on `U`, `V` and `U⊓V` and vanishing `H²` on
`U`, `V`, then `H⁰(X,F) = ker δ`, `H¹(X,F) = coker δ`, `H²(X,F) = 0`.

**`P1SheafCohomologyH2.lean`.** `U₀ ∩ U₁` is affine (`isAffineOpen_U₀₁`) and `O(n)` is trivialised
there (`trivialOn₀₁`), so `H¹(U₀₁) = 0`, `H²(U₀) = H²(U₁) = 0`, and
**`P1Twist_sheafH2_eq_zero : Subsingleton ((twistAb R n).H' 2 ⊤)`**.

**`P1ScalarAction.lean`.** Mathlib's `H'` groups are abelian groups. Multiplication by `r ∈ R`
is an endomorphism `scalMul R n r` of the sheaf `O(n)`; functoriality of `H'` gives the instance
`twistH'Module : Module R ((twistAb R n).H' q W)`. `scalMul_C0` and `scalMul_C1` show that it acts
on the Čech cochains as scalar multiplication.

**`P1SheafLinear.lean`.**
- `P1Twist_sheafH0_equiv_naturality` and `P1Twist_sheafH1_equiv_naturality`: the sheaf/Čech
  identifications are natural for sheaf maps acting chart-wise.
- `P1Twist_sheafH0_linearEquiv`, `P1Twist_sheafH1_linearEquiv`: they are `R`-linear.
- `sheafH0_geomMul`, `sheafH1_geomMul`: the sheaf morphism `·X₀^{k-j}X₁^j : O(n) ⟶ O(n+k)` acts on
  actual `H⁰`, `H¹` as the Round-2 maps `mulH0`, `mulH1`.

## 5. (A3), packaging, (A4), (A5) — `P1SheafDuality.lean`

- `sheafH0_coeff`, `sheafH1_coeff`: `R`-linear isomorphisms `H⁰ ≃ R^{(n+1)₊}`, `H¹ ≃ R^{(-n-1)₊}`,
  defined as the sheaf/Čech identification followed by the Round-2 coefficient maps `h0Equiv`,
  `h1Equiv` (`sheafH0_coeff_apply`, `sheafH1_coeff_apply`, both `rfl`).
- (A3): `sheafCohomology_nonneg` (`n ≥ 0`: `H⁰ ≃ R^{n+1}`, `H¹ = H² = 0`),
  `sheafCohomology_neg_one` (all zero), `sheafCohomology_le_neg_two` (`H⁰ = 0`,
  `H¹ ≃ R^{-n-1}`, `H² = 0`).
- (IV): Mathlib has no derived global-section functor, so no name contains `RΓ`.
  `p1GlobalCohomologyComplex R n` is the two-term complex `P_n` (zero differential), and
  `p1GlobalCohomologyComplex_computes_sheafCohomology` proves its `H⁰`, `H¹` are `R`-linearly the
  actual sheaf `H⁰`, `H¹`, and that sheaf `H²` vanishes.
- (A4): `sheafSerrePairing` (the Round-2 residue pairing transported; `sheafSerrePairing_mk` gives
  it on representatives), `sheafSerreDualityH1 : H¹(O(-n-2)) ≃ₗ[R] Hom_R(H⁰(O(n)), R)` with
  `sheafSerreDualityH1_apply` saying it is `η ↦ (s ↦ ⟨s, η⟩)`, i.e. induced by the pairing;
  `sheafSerrePairing_flip_bijective`; complementary `sheafSerreDualityH0` with
  `sheafSerreDualityH0_apply`. Bases `sheafH0Basis`, `sheafH1Basis` and Gram matrix
  `sheafSerrePairing_basis` (`⟨xⁱ, [x^{-1-j}]⟩ = δᵢⱼ`).
- (A5): `sheafAbsoluteSerreDuality : H¹(O(-n-2)) ⊗_R Dinv ≃ₗ[ℤ] Hom_ℤ(H⁰(O(n)), ℤ)`, built from
  A4 and the Round-1 `codifferentDualEquiv`; `sheafAbsoluteSerreDuality_tmul`:
  `η ⊗ d ↦ (s ↦ d(⟨s, η⟩))`.

**Coefficient convention.** Mathlib has no tensor product of a sheaf of modules with an
`R`-module. `H^j(ℙ¹_R, O(m) ⊗ Dinv)` is therefore realised as `sheafH_Dinv R j m :=
H^j(ℙ¹_R, O(m)) ⊗_R Dinv` (base change of actual sheaf cohomology). The flat-base-change theorem
identifying this with the cohomology of a tensored sheaf is **not** proved.

## 6. Arithmetic cohomology and (A6) — `P1SheafArithmetic.lean`

- `H0ar R n`, `H1ar R n`, `H2ar R n`: the Round-1 compact-cone cohomology of
  `p1GlobalCohomologyComplex R n` (as a `ℤ`-linear map). `H0ar_eq`, `H1ar_eq`, `H2ar_eq`: they are
  the Round-2 `p1H0cmp`, `p1H1cmp`, `p1H2cmp` (by `rfl`).
- `p1ArithDuality_h0/h1/h2` and **`p1_arithmetic_serre_duality`** (A6): for `R` finite free over
  `ℤ` and every `n`,
  `ContChar(H^i_ar(ℙ¹_R, O(n))) ≃+ H^{2-i}(ℙ¹_R, O(-n-2)) ⊗_R Dinv` for `i = 0, 1, 2`, where
  `H^{2-i}` is Mathlib's sheaf cohomology of the actual sheaf `O(-n-2)`. The `i = 0` case uses
  `P1Twist_sheafH2_eq_zero`.
- `p1ArithDuality_h1_symm_tmul`: in degree 1, the character attached to `η ⊗ d` sends the class
  of a cone cocycle `(q, x)` to `φ_ℝ(x) mod ℤ` with `φ(c) = d(⟨s_c, η⟩)`, `⟨·,·⟩ =
  sheafSerrePairing`. So the duality is induced by the residue pairing on actual sheaf cohomology,
  not by a rank comparison. Supporting lemma `serrePairing_h1TensorEquiv`.

No hypothesis of affine acyclicity or Čech comparison appears in any of these statements.

## 7. Tests — `P1SheafRound3BTests.lean`

All on actual sheaf cohomology:
- (A3) for `O(0)`, `O(1)`, `O(-1)`, `O(-2)`, `O(-4)`, including `H² = 0`;
- `sheafH1_Ominus2_generator_coeff`, `sheafH1_Ominus2_generator_cech`: the generator of
  `H¹(O(-2))` has coefficient vector `(1)` and Čech class `[x⁻¹]`;
- `sheaf_residue_one_xinv`: `⟨1, [x⁻¹]⟩ = +1`;
- `sheaf_gram_O2_Ominus4`: the `O(2) × O(-4)` Gram matrix is `!![1,0,0;0,1,0;0,0,1]`;
- multiplication naturality on `H⁰` (`·X₀ : O(0) → O(1)`) and on `H¹` (`O(-3) → O(-2)`);
- `sheaf_gaussian_absolute_pairing`: over `ℤ[i]`, the absolute pairing of `a · 1` with
  `[x⁻¹] ⊗ Re` is `Re(a)`;
- (A6) in degrees 0, 1, 2 for `n = 0, 1, -1, -2, -4`, the explicit degree-1 formula at `n = 0`,
  and the case `R = ℤ`.

## 8. What is not done

- **`H^q` for `q ≥ 3`.** Affine vanishing is proved for `q = 1, 2`, and `H^q(ℙ¹_R, O(n)) = 0` is
  proved for `q = 2` only. The general statement for all `q > 0` needs dimension shifting through
  a class of sheaves stable under quotients (e.g. quasi-coherent sheaves), which Mathlib does not
  provide. (A6) only involves `q ≤ 2`, so it is not affected.
- **General quasi-coherent affine acyclicity.** The affine results are for sheaves trivialised on
  the affine open (`TrivialOn`), which covers `O(n)` on `U₀`, `U₁`, `U₀₁`.
- **`O(m) ⊗ Dinv` as a sheaf.** See the coefficient convention in section 5.
- **No derived `RΓ` object.** Only the two-term representative of section 5.

## 9. Size

Lean code under `RequestProject/SheafCohomology/`: 2627 lines in 20 files.

| File | Lines |
|---|---|
| H0Sections | 117 |
| H1Criterion | 46 |
| CechCriterion | 172 |
| AffineCech | 145 |
| SchemeCech | 93 |
| TwoOpenSections | 88 |
| MayerVietorisSections | 75 |
| P1SheafCohomology | 99 |
| P1SheafCohomologyCorollaries | 76 |
| P1SheafCohomologyTests | 57 |
| Flasque | 158 |
| AffineCech2 | 134 |
| H2Vanishing | 193 |
| MayerVietorisNaturality | 148 |
| P1SheafCohomologyH2 | 62 |
| P1ScalarAction | 211 |
| P1SheafLinear | 135 |
| P1SheafDuality | 249 |
| P1SheafArithmetic | 187 |
| P1SheafRound3BTests | 182 |

`Audit.lean` (581 lines) has 81 `#print axioms` lines for Round 3B (26 from the first batch, 55 from
the second) and imports all 20 files. Output is in `AXIOM_AUDIT.txt` (419 lines); every entry
depends only on `propext`, `Classical.choice`, `Quot.sound`.
