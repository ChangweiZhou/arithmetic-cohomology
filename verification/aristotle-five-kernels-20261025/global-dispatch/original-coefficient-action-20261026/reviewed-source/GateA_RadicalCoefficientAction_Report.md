# Generic finite radical coefficient action: report

**Toolchain:** Lean 4.28.0, Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). Not checked under Lean/Mathlib 4.32.

**File:** `RequestProject/RadicalCoefficientAction.lean`, namespace `GateAKernels.RadicalAction`.
- Imports: `public import Mathlib` only. Nothing from the rest of the project is used.
- SHA256: `a6a34e9b3038a3bb67a8a6b297d6d95f59fc0b85f3b55e0cbcad50e75b12b47a`
- Build: `lake build RequestProject.RadicalCoefficientAction` finishes with no errors and no warnings.
- The file contains no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.

**Axiom audit:** `#print axioms` was run on all 45 exported declarations listed below. 44 depend on `[propext, Classical.choice, Quot.sound]`. `aut_rootOfUnity` depends on `[propext, Quot.sound]`.

## Setting (all checked in Lean)

Variables:
- `A` is a `CommRing` with `IsDomain A`.
- `K` is a `Field` with `IsFractionRing A K`.
- `Ω` is a `Field` with `Algebra K Ω`, `Algebra A Ω` and `IsScalarTower A K Ω`.
- `G := Ω ≃ₐ[K] Ω`, the actual group `Aut_K(Ω)`.

The input data is `RadicalSystem A Ω q0`, which consists of:
- `q0_ne_zero : q0 ≠ 0`,
- `r : ℕ → Ω`,
- `pow_eq : ∀ N, 0 < N → r N ^ N = algebraMap A Ω q0`,
- `compat : ∀ N M, 0 < M → N ∣ M → r M ^ (M / N) = r N`.

No other roots are chosen.

Definitions:
- `F K R N := IntermediateField.adjoin K (insert (R.r N) {z | z ^ N = 1})`. This is the field `K(r_N, μ_N)`.
- `O K R N := integralClosure A (F K R N)`.
- `J K R I N := (I.map (algebraMap A (O K R N))).radical`, for an arbitrary `I : Ideal A`.

Note on `N = 0`: every `z` satisfies `z ^ 0 = 1`, so `F_0 = Ω`. The results are meant for `N > 0`. Wherever a statement needs `0 < N`, it is an explicit hypothesis.

## Results

### Part 1: the action on `F_N`
- `phase_pow_eq_one`: `(σ (r N) / r N) ^ N = 1` for `0 < N`. This is derived from `pow_eq`, from `σ` fixing `A`, and from `q0 ≠ 0`.
- `aut_rootOfUnity`: `σ` sends `N`-th roots of unity to `N`-th roots of unity.
- `aut_mem_F`: if `x ∈ F_N` then `σ x ∈ F_N`. The proof writes `σ r_N = (σ r_N / r_N) · r_N` and checks each adjoined generator.
- `restrictF σ N : F_N ≃ₐ[K] F_N` is the restriction of `σ`. Its inverse function is the restriction of `σ⁻¹`.
  - `restrictF_apply_coe`: the underlying value is `σ x`.
  - `restrictF_symm`: `(restrictF σ N).symm = restrictF σ⁻¹ N`.
  - `restrictF_one`, `restrictF_mul`, `restrictF_inv` give the identity, multiplication and inverse laws.
  - `restrictHomF` packages this as a group homomorphism.

### Part 2: the action on `O_N`
- `restrictO σ N : O_N ≃ₐ[A] O_N` is the same field action restricted to the integral closure, with inverse given by `σ⁻¹`.
- `restrictO_apply_coe` gives the underlying value: `↑↑(restrictO σ N x) = σ ↑↑x` in `Ω`.
- `restrictO_apply_val` gives the inclusion formula: `↑(restrictO σ N x) = restrictF σ N ↑x`.
- `restrictO_algebraMap`: the copy of `A` in `O_N` is fixed.
- `algebraMap_O_coe`: the copy of `a ∈ A` in `O_N` has underlying value `algebraMap A Ω a`.
- `restrictO_one`, `restrictO_mul`, `restrictO_inv` and `restrictO_symm` give the group laws, and `restrictHomO` packages them as a group homomorphism.

### Part 3: invariance of `J_N`
- `J_map_le_of_algHom`: every `A`-algebra endomorphism of `O_N` maps `J_N` into `J_N`. It is a general statement about any such endomorphism.
- `J_map_restrictO`: `(J K R I N).map (restrictO R σ N) = J K R I N`. This is an equality of ideals.
- `J_comap_restrictO` states the same invariance with `comap`.
- Only the fact that elements of `A` are fixed is used. There is no Noetherian, finiteness, PID or valuation hypothesis.

### Part 4: the forced phase
- `zeta R N σ := restrictF R σ N (rF R N) / rF R N` is an element of `F_N`, where `rF R N` is `r_N` viewed in `F_N`. `zeta_coe` shows its value in `Ω` is `σ(r_N)/r_N`.
- `zeta_pow`: `zeta R N σ ^ N = 1` for `0 < N`.
- `zeta_isIntegral` and `zeta_inv_isIntegral` show that `ζ` and `ζ⁻¹` are both integral over `A`.
- `zetaUnit hN σ : (O K R N)ˣ` is built from these two integrality facts.
  - `zetaUnit_val` and `zetaUnit_inv_val` give its underlying values.
  - `zetaUnit_pow`: `zetaUnit ^ N = 1`.
- `restrictF_rF` and `aut_r_eq`: `σ(r_N) = ζ_N(σ) · r_N`, both in `F_N` and in `Ω`.
- `zeta_mul`: `ζ_N(στ) = σ(ζ_N(τ)) · ζ_N(σ)`. This holds for every `N`.
- `zetaUnit_mul` is the same law for units: `zetaUnit (σ*τ) = Units.map (restrictO σ N) (zetaUnit τ) * zetaUnit σ`.
- `zeta_one` and `zetaUnit_one` show the phase of the identity is `1`.

### Part 5: change of level `N ∣ M` (with `0 < M`)
- `F_le`: `F_N ≤ F_M`. This uses `r_N = r_M^(M/N)` and `μ_N ⊆ μ_M`.
- `incF : F_N →ₐ[K] F_M` (with `incF_coe`) and `incO : O_N →ₐ[A] O_M` (with `incO_val`) are the inclusions. `incO_injective` shows `incO` is injective.
- `incF_restrictF` and `incO_restrictO`: the inclusions commute with the actions of `σ`.
- `incF_rF`: `r_N ↦ r_M^(M/N)`.
- `incF_zeta`: `ζ_N(σ) ↦ ζ_M(σ)^(M/N)`.
- `incO_zetaUnit` is the unit version: `Units.map incO (zetaUnit_N σ) = zetaUnit_M σ ^ (M/N)`.
- The quotient `M / N` (natural-number division) is kept in every statement and never cancelled.

## Informal / not formalized
- I did not check whether the results hold under Lean/Mathlib 4.32.
- The following are not covered, as instructed: node automorphisms, gluing, line actions, Picard classification, markings, coverings, tempered objects, valuations and eta classes. Nothing here claims that a coefficient phase is an eta class.
