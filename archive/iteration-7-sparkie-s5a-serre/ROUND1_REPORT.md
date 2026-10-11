# Round 1 Report: audit, arithmetic-curve duality, two-term compact cohomology

## 1. Build status

- Full `lake build` result: `Build completed successfully (8086 jobs).`
- The new modules are all built as part of this, through `RequestProject/Audit.lean`.
- I searched every `.lean` file for `sorry`, `admit`, `axiom` and `unsafe`.
  - There are no proof escapes.
  - The only matches are in `RequestProject/Audit.lean`: the `#print axioms` commands and one comment that contains the word "axiom".
- Created:
  - 11 files in `RequestProject/Arith/`: `Codifferent`, `RealChar`, `TwoTermCone`, `ReversedDual`, `ConeDuality`, `CodifferentDuality`, `TorsionDuality`, `MatrixDuality`, `ConeTopology`, `Tests`;
  - `RequestProject/Lattice/HonestEndpoints.lean`;
  - `RequestProject/Audit.lean`;
  - `AXIOM_AUDIT.txt`, which holds the extracted `#print axioms` output;
  - this report.
- Changed:
  - `RequestProject/Lattice/FreyModel.lean`: corrected docstring, new theorem, regression examples;
  - `RequestProject/Lattice/FiniteDuality.lean`: audit-note docstring only.
- Size: 3246 new Lean lines across 14 `.lean` files, with 3 lines deleted.
- `Audit.lean` has no `module` header, because Lean does not allow `#print axioms` inside a module.

## 2. Audit corrections

- **Frey test tuple.** `frey_exists_stable_test_tuple` only has the hypothesis `0 < a`, so it cannot prove pairwise distinctness: when `b = 0`, the entries `0` and `-b` are equal.
  - I kept the old theorem. Its docstring now states exactly what it proves and carries an AUDIT NOTE.
  - The new theorem `frey_exists_stable_test_tuple_pairwise` assumes `0 < a` and `0 < b` and proves that `![0, a, -b, a-b+j]` is injective for some `j ∈ [0,3]`. It uses the helper `frey_test_value_avoids`.
  - Regression examples cover `b = 0` (where the tuple is degenerate) and `a = 3, b = 5`.
- **Explicit aliases.** `HonestEndpoints.lean` adds five aliases: `relative_drr_from_quadraticity`, `soule_canonical_from_soule_input`, `frey_genus_from_riemann_hurwitz`, `frey_stability_from_max_subline_input` and `quillen_nogo_from_anomaly_formula`. The old names are unchanged.
- **Finite duality.** The old `compact_discrete_torsion_duality` only compares orders. Its docstring now points to the real isomorphism `matrix_torsion_character_equiv`.
- **`Audit.lean`** imports every public module and runs 224 `#print axioms` checks. These cover compact/torus duality, compact cohomology, the Gaussian quotient, soft localization and soft duality, profile/strictness/flag, the DeligneRR numerical endpoint, the Soulé and Frey conditional endpoints, SmallGenerators, and all new endpoints.

## 3. Arithmetic-curve duality (AC1–AC4)

- **AC1: `codifferentDualEquiv`**
  - Statement: `(M →ₗ[R] Dinv S R) ≃ₗ[S] (M →ₗ[S] S)`, where `Dinv S R := R →ₗ[S] S` with `(a•φ)(b) = φ(ab)`.
  - The maps are the ones you specified: forward `f ↦ (m ↦ f m 1)`, backward `g ↦ (m ↦ (a ↦ g (a•m)))`.
  - Does not use a basis. `codifferentDualEquiv_naturality` holds by `rfl`, and `codifferentDualEquiv_smul` gives compatibility with the `R`-actions.
  - `codifferentDual_equiv_zDual` is the case `S = ℤ`.
- **AC2: `torus_character_equiv_dual`**
  - Statement: `ContChar (Torus M) ≃+ (M →ₗ[ℤ] ℤ)` for **any** abelian group `M`.
  - Here `ContChar G = G →ₜ+ AddCircle 1`, and `Torus M = (ℝ ⊗ M)/M` with the module topology and the quotient topology.
  - Supporting results:
    - `torusChar` shows the character is well defined on the quotient;
    - `realChar_lift` lifts every continuous character to an ℝ-linear functional;
    - `integralFunctional` identifies when the lifted functional is integral on `M`.
  - Injectivity and surjectivity are proved explicitly.
- **AC3: `torus_character_equiv_codifferentDual`**
  - Statement: `ContChar (Torus M) ≃+ M†`, obtained by composing AC2 with AC1.
  - It does not assume `M ≃ M†`.
- **AC4: `torsion_character_equiv`**
  - Statement: for `d : P₀ → P₁` injective with `P₁` finitely generated free, `Hom(T, ℝ/ℤ) ≃+ coker(d^∨)`.
  - `torsionPairing_eq` makes the pairing explicit: `⟨[q],[ψ]⟩ = ψ(p)/n` when `n q = d p`.
  - The matrix version is `matrix_torsion_character_equiv`: `Hom(coker A, ℝ/ℤ) ≃+ coker Aᵀ` for `det A ≠ 0`.
  - Transfer to `𝓞_K`: the reversed complex over `R` is identified with its ℤ-model by `revH0_equiv_zModel` and `revH1_equiv_zModel`. These are AC1 applied termwise, using `codifferentDualEquiv_revD`.

## 4. Compact cone cohomology (AC5–AC7)

- **Definition** (`TwoTermCone.lean`): the cone is `P₀ → P₁ ⊕ P₀_ℝ → P₁_ℝ`.
  - Differentials: `compactConeD0 p = (d p, ι p)` and `compactConeD1 (q, x) = ι q − d_ℝ x`.
  - `H0cmp`, `H1cmp = Z1cmp/B1cmp` and `H2cmp` are defined as kernels and quotients of these maps. They do not refer to the answer formulas.
- **AC5: `compactCone_h0`**: `H⁰ = 0` when `P₀` is torsion-free. This uses `realify_eq_zero_iff`: `ι p = 0` exactly when `p` is torsion.
- **AC6: `compactCone_h1_exact`**
  - Maps: `h1Incl : Torus (ker d) → H¹` and `h1Proj : H¹ → torsion(coker d)`.
  - Proved: `h1Incl` is injective, the sequence is exact in the middle, and `h1Proj` is surjective.
  - No splitting is chosen, and the statement holds for arbitrary abelian groups.
- **AC7: `compactCone_h2`**: `H2cmp d ≃ₗ[ℤ] Torus (FreeCoker d)`, where `FreeCoker d = coker d / torsion`.
- **Topology** (`ConeTopology.lean`):
  - `isClosed_range_realify`;
  - `torus_t2Space` and `torus_compactSpace` (for finitely generated free `M`);
  - `continuous_h1Incl`, `continuous_h1Proj`, `continuous_h2Map`;
  - `compactCone_h2_homeomorph : H2cmp d ≃ₜ Torus (FreeCoker d)`;
  - `compactCone_h1_compactSpace`, `compactCone_h1_t2Space`, `compactCone_h2_t2Space`;
  - `h1Incl_isClosedEmbedding`.
  - The Mathlib result used for the homeomorphism is `Continuous.homeoOfEquivCompactToT2`.

## 5. Degree-reversing duality (AC8)

- **Reversed complex:**
  - `revD R d r = −(r ∘ d)` on codifferent duals;
  - `zRevD` is the ℤ-model;
  - `chain_adjoint_d0` and `chain_adjoint_d1` are the chain adjointness relations, with the sign.
- **`H⁰(R•)`:** `revH0_equiv_codifferentDual_free : RevH0 R d ≃ₗ[R] (FreeCokerR R d)†`.
- **`H¹(R•)`:** `revH1_exact` proves `0 → T^∧ → H¹(R•) → A^∨ → 0`, using the maps `revH1TorIncl` and `revH1Restrict`.
- **Duality in each degree:** the explicit isomorphisms are induced by the chain-level pairing, and their inverses are given in closed form by the `_symm_apply` lemmas.
  - `compactCone_pontryagin_duality_h2 : ContChar H²_cmp ≃+ RevH0 R d`, with no hypotheses.
  - `compactCone_pontryagin_duality_h1 : ContChar H¹_cmp ≃+ RevH1 R d`, for `P₁` finitely generated free over ℤ.
    - This is proved directly, with injectivity and surjectivity shown separately. It does not go through a cardinality argument.
    - The finite torsion is included.
    - The proof uses the fact that `ℝ/ℤ` is divisible, hence injective (Baer), projective lifting, and saturation of the kernel as a direct summand.
  - `compactCone_pontryagin_duality_h0 : ContChar H⁰_cmp ≃+ 0`, for `P₀` torsion-free.
- **Headline theorem:** `compactCone_pontryagin_duality` packages all three degrees. It assumes `P₀` free, and `P₁` free and finitely generated, over ℤ; `d` is `R`-linear for any commutative ring `R`.
  - Finite projective `𝓞_K`-modules satisfy these conditions (`free_int_of_projective`).

## 6. Sanity tests (`RequestProject/Arith/Tests.lean`)

1. **Zero complex:** all three groups vanish.
2. **`[ℤ → 0]`:** `dZ0_h1 : ContChar H¹ ≃+ ℤ`.
3. **`[0 → ℤ]`:** `d0Z_h2`.
4. **`[ℤ --n--> ℤ]` with `n ≠ 0`:**
   - `|H¹| = |n|` (`mulN_card_H1`) and `|H¹(R•)| = |n|` (`mulN_card_revH1`);
   - `H² = 0` and `H⁰(R•) = 0`;
   - the pairing gives `⟨[1],[id]⟩ = 1/n` (`mulN_pairing`), and there is a concrete `n = 5` example.
5. **Zero map `[ℤ --0--> ℤ]`:** `dZZ_h1` and `dZZ_h2`; the torsion `T` is 0.
6. **Rectangular map `p ↦ (2p, 0)`:** the cokernel has torsion `[(1,0)] ≠ 0` and a non-torsion class `[(0,1)]`; the pairing value is `1/2`.
7. **Number rings:** AC1 checked by `rfl` over `ℤ[i]`, and AC8 instantiated for a finite projective complex over `𝓞_K`.

## 7. Axiom audit (exact output of Lean's `#print axioms`)

- **`[propext, Quot.sound]`:** `codifferentDualEquiv`, `codifferentDual_equiv_zDual`, `chain_adjoint`.
- **`[propext, Classical.choice, Quot.sound]`:**
  - `torus_character_equiv_dual`, `torus_character_equiv_codifferentDual`;
  - `torsion_character_equiv`, `matrix_torsion_character_equiv`;
  - `compactCone_h0`, `compactCone_h1_exact`, `compactCone_h2`;
  - `compactCone_h1_compactSpace`, `compactCone_h1_t2Space`, `compactCone_h2_compactSpace`, `compactCone_h2_t2Space`, `compactCone_h2_homeomorph`, `h1Incl_isClosedEmbedding`;
  - `chain_adjoint_d0`, `chain_adjoint_d1`;
  - `revH0_equiv_codifferentDual_free`, `revH1_exact`;
  - `compactCone_pontryagin_duality_h0`, `compactCone_pontryagin_duality_h1`, `compactCone_pontryagin_duality_h2`, `compactCone_pontryagin_duality`;
  - `frey_exists_stable_test_tuple`, `frey_exists_stable_test_tuple_pairwise`.
- **Whole repository** (all 224 checks in `Audit.lean`, full list in `AXIOM_AUDIT.txt`):
  - 204 × `[propext, Classical.choice, Quot.sound]`;
  - 17 × `[propext, Quot.sound]`;
  - 2 × `[propext]`.
  - No other axioms appear, and none are user-declared.

## 8. Reduced generality, and blockers for the next stage

- **Groups, not topological groups.** The AC8 isomorphisms are isomorphisms of abstract groups between groups of continuous characters. The character groups are not topologized; Mathlib has no compact-open Pontryagin-duality API for additive `ℝ/ℤ`-valued characters. So "homeomorphism of dual groups" is not formalized.
  - On the cone side, the topology is proved: `H²` is homeomorphic to a torus, and `H¹` is compact Hausdorff with a closed-embedded torus.
- **Working over ℤ.** The cone is built on the underlying abelian groups, since `ℝ ⊗[ℤ] P` does not depend on `R`. The `R`-structure enters only through the codifferent dual, via AC1.
- **Extra hypotheses in two degrees.**
  - Degree 1 needs `P₁` finitely generated free over ℤ, for projective lifting and finiteness of the torsion.
  - Degree 0 needs `P₀` torsion-free.
- **Naturality.** The chain-level constructions are explicit, but naturality of AC8 in morphisms of complexes is not stated as a separate theorem.
- **Out of scope (per the instructions):** constructing `RΓ(X, L)`, the relative dualizing/residue pairing, and all arithmetic-surface geometry.
