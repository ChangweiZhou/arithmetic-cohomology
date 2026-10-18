# Round 2 report: the standard two-chart model of ℙ¹_R wired into the Round-1 core

Round 2 follows **Path B**. Mathlib has no line bundles `O(n)` on `Proj`, and no comparison between affine-cover Čech cohomology and sheaf cohomology. So every cohomology object in this round is the cohomology of the explicit standard Čech complex, and it is named `P1Cech.*`. Nothing is called `RΓ`. Section 13 names the exact missing bridge.

Every theorem listed below is proved and builds without `sorry`. `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

## 1. Mathlib capability audit

The checked file is `RequestProject/Geometry/P1MathlibAudit.lean`, and it is part of the build. Each declaration below is imported and passed to `#check`.

| Topic | Found, type-checked | Usable for ℙ¹ cohomology? |
|---|---|---|
| schemes, `Spec` | `AlgebraicGeometry.Scheme`, `AlgebraicGeometry.Spec` | yes (objects only) |
| projective space / `Proj` | `AlgebraicGeometry.Proj`, `Proj.awayι` (affine charts), `Proj.isSeparated` | `Proj` exists; there is no named `ℙⁿ_R` |
| quasi-coherent sheaves | `Scheme.Modules`, `tilde`, `SheafOfModules.IsQuasicoherent`, `Scheme.Modules.pushforward` | definitions only |
| invertible sheaves / `O(n)` | **not found** | no |
| sheaf cohomology | `CategoryTheory.Sheaf.H` (Ext from constant `ℤ`), Mayer–Vietoris `GrothendieckTopology.MayerVietorisSquare.sequence_exact` | abstract only |
| derived global sections `RΓ` | **not found** as a derived-category object | no |
| Čech cohomology | `CategoryTheory.cechComplexFunctor` (abstract) | no comparison theorem |
| affine acyclicity of quasi-coherent sheaves | **not found** | no |
| locally free / projective direct images | **not found** | no |
| dualizing sheaves, `Ω¹_{X/S}` on schemes | **not found** (the ring-level Kähler differentials exist: `KaehlerDifferential.polynomialEquiv`, `tensorKaehlerEquivOfFormallyEtale`) | ring level only |
| Serre / Grothendieck duality | **not found** | no |

"Not found" means a case-insensitive `rg` over the installed `Mathlib/` sources for `ProjectiveSpace`, `LineBundle`, twisting sheaf, `SerreDuality`, invertible sheaf, affine acyclicity/vanishing, and `cotangentSheaf`/relative differentials returned nothing relevant.

## 2. Build status

- Full `lake build`: **"Build completed successfully (8097 jobs)."**
- Search for `sorry|admit|axiom|unsafe` in all `.lean` files. Apart from the `#print axioms` lines of `RequestProject/Audit.lean`, the only match is the comment "prints the axiom sets" in `Audit.lean`.
- New Lean code: **2322 lines**.
  - 11 new Lean files with 2243 lines:
    - `RequestProject/Geometry/`: `P1MathlibAudit`, `P1Laurent`, `P1Cech`, `P1Cohomology`, `P1Residue`, `P1AbsoluteDuality`, `P1Dualizing`, `P1ArithmeticCohomology`, `P1Multiplication`, `P1Tests`;
    - `RequestProject/Arith/ConeNaturality`.
  - 79 lines added to `RequestProject/Audit.lean`.
- **14 files changed in total**: 11 new Lean files, `Audit.lean`, the regenerated `AXIOM_AUDIT.txt`, and this report.
- Round-1 files were not modified.

## 3. The Čech model (`P1Laurent.lean`, `P1Cech.lean`)

**Cover and coefficients.**
- The cover is `U₀ = Spec R[x]`, `U∞ = Spec R[y]`, `U₀∞ = Spec R[x,x⁻¹]`, with `y = x⁻¹`.
- `R` is any commutative ring, and the coefficients are any `R`-module `M`.
- `M = R` gives `O(n)`; `M = Dinv` gives `O(n) ⊗ Dinv`.

**Fixed convention.** `e∞ = x^n e₀`, i.e. `e₀ = X₀ⁿ`, `e∞ = X₁ⁿ`, `x = X₁/X₀`.

**Cochains and differential.**
- `C⁰ = M[x] e₀ × M[y] e∞`, modelled as `(ℕ →₀ M) × (ℕ →₀ M)`.
- `C¹ = M[x,x⁻¹] e₀`, modelled as `ℤ →₀ M`.
- The differential `cechD n (f, g) = resInf n g − res0 f` is `x^n g(x⁻¹) − f(x)`.
- Coefficient formula (`cechD_coeff`): the coefficient of `x^k` is `[k ≤ n] g_{n−k} − [0 ≤ k] f_k`.

**Laurent infrastructure.**
- coefficient extraction: `res0_apply`, `resInf_apply`;
- uniqueness and finite-support decomposition: `laurent_eq_sum_single`, `laurent_ext_iff`;
- trichotomy of coefficient ranges: `int_trichotomy`;
- kernel criterion: `mem_H0_iff`;
- **image criterion** `mem_range_cechD_iff`: `η ∈ im δ_n ⟺ η_k = 0` for all `n < k < 0`.

**Actual chart rings.** `ringCechD n (f, g) = T^n · g(T⁻¹) − f(T)` is built from `Polynomial R`, `LaurentPolynomial R`, `toLaurent` and `invert`. `ringCechD_eq` proves that it equals the coefficient model. `R[T;T⁻¹] = R[x]_x` is Mathlib's `LaurentPolynomial.isLocalization`.

**Cohomology objects.** `H0 R M n = ker δ_n`, `H1 R M n = coker δ_n`, and `H2 = PUnit` (a two-set cover has no 2-cochains).

## 4. H⁰/H¹ of O(n) (`P1Cohomology.lean`)

Write `(m)₊` for `Int.toNat m`. The following hold for **every** `n ∈ ℤ`.

**Explicit coordinates.**
- `h0Equiv : H⁰ ≃ₗ M^{(n+1)₊}`, `(f,g) ↦ (f₀,…,f_n)`.
- `h1Equiv : H¹ ≃ₗ M^{(−n−1)₊}`, `[η] ↦ (η_{−1},…,η_{n+1})`.

**Explicit bases.** These are actual `Module.Basis` objects, so independence and spanning are proved, not counted.
- `h0Basis_apply`: the `i`-th basis vector is `x^i e₀ = y^{n−i} e∞`.
- `h1Basis_apply`: the `i`-th basis vector is `[x^{−1−i}]`.

**The three regimes.**
- **G1** `cech_O_nonneg`: for `n ≥ 0`, `H⁰ ≃ M^{n+1}` and `H¹ = 0`.
- **G2** `cech_O_neg_one`: for `n = −1`, both vanish.
- **G3** `cech_O_le_neg_two`: for `n ≤ −2`, `H⁰ = 0` and `H¹ ≃ M^{−n−1}`.

**Finite representative and deformation retraction.**
- The finite free representative is `P_n = [M^{(n+1)₊} --0--> M^{(−n−1)₊}]` (`Pn0`, `Pn1`, `PnD`).
- `cech_deformation_retract` gives chain maps `ι = (h0SectionC, h1LiftC)` and `π = (h0CoordC, h1CoordC)` with `π∘ι = id`.
- It also gives an explicit homotopy `homotopyC : C¹ → C⁰` with `ιπ + hδ = id` on `C⁰` and `ιπ + δh = id` on `C¹` (`homotopy_C0`, `homotopy_C1`).
- So `P_n` is a deformation retract of the raw Čech complex.

## 5. Dualizing line (`P1Dualizing.lean`)

This works with Mathlib's actual Kähler differential modules of the chart rings.
- `dx = D(T)` and `dy = D(T⁻¹)`.
- **`dy_eq : dy = −x⁻² dx`**, proved from the Leibniz rule.
- `resInfΩ_D` is the chain rule: pulling back along `y ↦ x⁻¹` sends `dP` to `d(P(T⁻¹))`.

**The Čech complex of Ω¹.** `cechOmega : Ω_{R[x]/R} × Ω_{R[y]/R} → Ω_{R[x,x⁻¹]/R}` is the Čech complex of Ω¹ for the standard cover.

**G4, `cechOmega_frame`.** Under the frames `e₀ ↦ dx`, `e∞ ↦ −dy`, `cechOmega` *is* the O(−2) differential.
- On `C⁰` this uses `polynomialEquiv`.
- On `C¹` it uses `Ω_{R[x,x⁻¹]} ≅ R[x,x⁻¹]`, which comes from formal étaleness of the localization.
- The Ω¹ cocycle `−x⁻²` and the O(−2) cocycle `x⁻²` differ by the unit `−1 ∈ R[y]ˣ`.

**Consequences for cohomology.**
- `omegaH0Equiv`, `omegaH0_eq_bot`: `H⁰(Ω¹) ≃ H⁰(O(−2)) = 0`.
- `omegaH1Equiv` and `omegaTrace : H¹(Ω¹) ≃ R`.
- `omegaTrace_mk`: the trace of `[η dx]` is the residue `η_{−1}`.

## 6. Residue pairing and perfect relative duality (`P1Residue.lean`)

**The pairing (G5).** `serrePairing n : H⁰(O(n)) × H¹(O(−n−2) ⊗ M) → M` is `⟨s,[η]⟩ = Res(f η dx) = Σ_i f_i η_{−1−i}`.
- Bilinear by construction.
- Independent of the Čech representative: it is defined on the quotient, via the image criterion.
- `resPairC_eq_residue`: the pairing is the `T⁻¹` coefficient of the product computed in `R[T;T⁻¹]`.
- `serrePairing_eq_trace`: it equals `omegaTrace[(fη) dx]`.

**Basis pairing.** `serrePairing_basis` gives `⟨x^i, [x^{−1−j}]⟩ = δ_{ij}`. With these orderings the Gram matrix is the **identity**; reversing the order of the H¹ basis makes it the anti-diagonal identity.

**Nondegeneracy.** Left: `serrePairing_left_nondegenerate`. Right: `serrePairing_right_nondegenerate`.

**The equivalences.** Both come from the generic coordinate lemma `bijective_of_coord_pairing`; no duality theorem is invoked.
- **G6** `serreDualityH1 : H¹(O(−n−2) ⊗ M) ≃ₗ Hom_R(H⁰(O(n)), M)`, with bijectivity stated as `serrePairing_flip_bijective`.
- **Complementary** `serreDualityH0 : H⁰(O(−n−2) ⊗ M) ≃ₗ Hom_R(H¹(O(n)), M)`, with bijectivity stated as `serrePairing'_bijective`.

## 7. Codifferent / absolute duality (`P1AbsoluteDuality.lean`)

**G7** `absoluteSerreDuality : H¹(O(−n−2) ⊗ Dinv) ≃ₗ[ℤ] Hom_ℤ(H⁰(O(n)), ℤ)`.
- It is `serreDualityH1` with `M = Dinv`, composed with Round-1 `codifferent­Dual_equiv_zDual = codifferentDualEquiv` (`absoluteSerreDuality_eq`). No second trace-dual construction is introduced.
- Explicit formula (`absoluteSerreDuality_mk`): `[η] ↦ (s ↦ Res(sη dx)(1))`.

**Tensor form.**
- `h1TensorEquiv : H¹(O(m)) ⊗_R M ≃ H¹(O(m) ⊗ M)`, with its value on the basis given by `h1TensorEquiv_basis`.
- `absoluteSerreDuality_tensor : H¹(O(−n−2)) ⊗_R Dinv ≃ Hom_ℤ(H⁰(O(n)), ℤ)`.
- The inverse different enters exactly once, as the coefficient module.

## 8. Instantiation of compact arithmetic cohomology (`P1ArithmeticCohomology.lean`)

**Definition.** `H^i_cmp(ℙ¹_R, O(n)) := H^i_cmp(P_n)` (`p1H0cmp`, `p1H1cmp`, `p1H2cmp`). These are the Round-1 `H0cmp`/`H1cmp`/`H2cmp` of `PnD`; no new cone is built.

**Computed from the definitions**, for `R` free over ℤ, every `n`, and derived from Round-1 AC5–AC7:
- `p1H0cmp_eq_bot`: `H⁰_cmp = 0`;
- `p1H1cmp_equiv`: `H¹_cmp ≃ H⁰(O(n))_ℝ / H⁰(O(n))`;
- `p1H2cmp_equiv`: `H²_cmp ≃ H¹(O(n))_ℝ / H¹(O(n))`.

**The three regimes.**
- **G8** `p1_compact_nonneg`, `n ≥ 0`: `H⁰_cmp = 0`, `H¹_cmp ≃ (R^{n+1})_ℝ/R^{n+1}`, `H²_cmp = 0`.
- **G9** `p1_compact_neg_one`: everything vanishes.
- **G10** `p1_compact_le_neg_two`, `n ≤ −2`: `H⁰_cmp = H¹_cmp = 0` and `H²_cmp ≃ (R^{−n−1})_ℝ/R^{−n−1}`.

Because the ℙ¹ `H¹` is free, there is no torsion contribution in degree 1. This matches the cone conventions: `A = ker 0 = P⁰` and `coker 0 = P¹` is torsion-free.

## 9. Geometric i ↔ 2−i theorem

**G11** `p1Cech_compact_duality`. Let `R` be finite free over ℤ (e.g. `𝓞_K`), let `R` carry any topology (discrete is intended), and let `n ∈ ℤ`. Then

    ContChar(H^i_cmp(ℙ¹_R, O(n))) ≃+ H^{2−i}_Čech(ℙ¹_R, O(−n−2) ⊗ Dinv),   i = 0, 1, 2.

The explicit maps are `p1Cech_compact_duality_h0/h1/h2`. Each is the Round-1 `compactCone_pontryagin_duality_h*` for `P_n`, composed with G6 or its complement, both taken with coefficients `Dinv`.

**The underlying pairing is the residue pairing.**
- `p1Cech_compact_duality_h1_symm_mk`: the character attached to `[η]` is `[(q,x)] ↦ (c ↦ Res(ι⁰(c)·η dx)(1))_ℝ(x) mod ℤ`.
- `p1Cech_compact_duality_h2_symm_mk`: the same statement in degree 2, with the complementary residue pairing.

## 10. Naturality

**G12** `compactCone_pontryagin_duality_natural` (`Arith/ConeNaturality.lean`). Take any commuting square `dQ∘f₀ = f₁∘dP` of R-linear two-term complexes.
- Induced compact-cone maps: `h1cmpMap`, `h2cmpMap`.
- Induced reversed codifferent-dual maps: `revH1Map`, `revH0Map`.
- In degrees 1 and 2, `χ^Q_s(f_* w) = χ^P_{f^* s}(w)`. Degree 0 is trivial.

**ℙ¹ instance** (`P1Multiplication.lean`).
- Monomial multiplication `·x^j : O(n) → O(n+k)` (`j ≤ k`) is a chain map of Čech complexes (`cechD_comp_mulC0`).
- It induces `mulH0`, `mulH1` on Čech cohomology and `mulP0`, `mulP1` on `P_n → P_{n+k}`.
- `p1_multiplication_natural` instantiates G12 for these maps.

## 11. Regression tests (`P1Tests.lean`, in the full build)

1. **O(0):** `h0rank 0 = 1`, `H⁰ ≃ R^1`, `H¹ = 0`, and the basis vector is `(1, 1)`.
2. **O(1):** the basis is `1 = (x⁰, y¹)` and `x = (x¹, y⁰)`; `H¹ = 0`.
3. **O(−1):** both groups vanish.
4. **O(−2):**
   - `H⁰ = 0`, `H¹ ≃ R^1`, and the basis is `[x⁻¹]`.
   - **`residue_one_xinv`: ⟨1, [x⁻¹]⟩ = +1.**
5. **O(2) × O(−4):** **`gram_O2_Ominus4`** proves that the Gram matrix equals `!![1,0,0;0,1,0;0,0,1]`.
6. **Compact cone** for `n = 0, 1, −1, −2, −4` over ℤ, with the explicit torus ranks 1, 2, 0, 1, 3.
7. **i ↔ 2−i** for those `n`:
   - over any ring finite free over ℤ;
   - over every `𝓞_K`;
   - with the explicit residue-formula value.
8. **ℤ[i] (`gaussian_absolute_pairing`):** the absolute pairing of `a·1 ∈ H⁰(O)` with `[re·x⁻¹] ∈ H¹(O(−2) ⊗ Dinv)` is `Re(a)`.
9. **Ω¹:**
   - `dy = −x⁻² dx`;
   - `H⁰(Ω¹) = 0`;
   - `tr[x⁻¹ dx] = 1`.
10. **Naturality** under `·x : O(0) → O(1)`.

## 12. Axiom audit

- `RequestProject/Audit.lean` now imports all new modules and has 66 new `#print axioms` lines.
- `AXIOM_AUDIT.txt` is the exact output of the full build: 289 lines.
- All **66 Round-2 endpoints** print `[propext, Classical.choice, Quot.sound]`.
- Whole repository: 270 × `[propext, Classical.choice, Quot.sound]`, 17 × `[propext, Quot.sound]`, 2 × `[propext]`.
- No user axiom, `sorry` or `unsafe`.

## 13. Exact blockers

### Actual sheaf cohomology of ℙ¹

The explicit model cannot yet be identified with sheaf cohomology. What is missing in Mathlib:

1. **O(n) as an object of `(Proj R[X₀,X₁]).Modules`**, i.e. twisting sheaves or invertible sheaves on `Proj`. Mathlib has `Proj` and its affine charts `Proj.awayι`, but no graded-module-to-sheaf construction `M ↦ M~` on `Proj`.
2. **Affine vanishing**: `Sheaf.H (M~) i = 0` for `i > 0` on `Spec A`.
3. **Čech–derived comparison** for a finite affine cover of a separated scheme, or at least the identification of Mathlib's Mayer–Vietoris sequence (`MayerVietorisSquare.sequence_exact`) for the two-chart cover with `cechD`. Given 1 and 2, the Mayer–Vietoris route would suffice for ℙ¹.
4. **Ω¹_{X/S} as a sheaf of modules**, to upgrade G4 from the chart-level Kähler modules to a statement about the sheaf of relative differentials.

### Arithmetic surfaces (Round 3)

Beyond items 1–3 in general form, a regular proper relative curve over a Dedekind ring needs:

- cohomology of a line bundle via a finite affine cover, with a finite projective two-term replacement. This requires the Čech complex of a quasi-coherent sheaf on a separated scheme, plus finiteness and flatness of `R f_*` (cohomology and base change);
- a relative dualizing sheaf and Grothendieck duality for `X → Spec 𝓞_K`, in place of the explicit residue computation.

None of these exist in the pinned Mathlib. No general theorem was added in their place.
