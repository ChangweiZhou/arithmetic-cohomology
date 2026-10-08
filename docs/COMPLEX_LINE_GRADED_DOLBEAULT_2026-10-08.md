# The actual graded line-valued Dolbeault complex

The new implementation and plain-import audit passed their first focused Lean 4.28.0 check. All 28 named axiom closures are exactly `propext`, `Classical.choice` and `Quot.sound`. The adjacent record gives source hashes and actual commands/timings. One missing accepted anti-complex-form dependency was built normally; its established audit was not repeated. No full repository build was run.

## Coefficients extracted from actual one-forms

`complexFibreLine01Coefficient` evaluates the supplied target-restricted one-form at tangent vector 1. Anti-complex linearity proves the literal reconstruction

    form_i(z) = coefficient_i(z) • dbarz.

The extraction is injective and complex-linear. A smooth representative is obtained by evaluating the input's actual smooth form representative at 1. On the full actual overlap its coefficient law is

    a_i(z) = g_ij(z) * a_j(T_ij(z)) * conjugate(deriv T_ij z).

Both frame weight and coordinate pullback are retained. For the already constructed degree-zero dbar, the coefficient is exactly the local Wirtinger derivative of its input representative.

## Genuine degree two and the next differential

`complexFibreLine02Submodule` is defined using actual target-restricted continuous alternating real two-forms, separately anti-complex in the two tangent arguments. Its carrier is not defined by zero values. The existing geometric theorem for a complex tangent line proves these forms vanish; smooth representatives and g-weighted pullback coherence follow.

`complexFibreGlobalLine01Dbar` applies the literal local derivative-and-wedge expression `localDbar01` to a smooth representative of the given one-form's extracted coefficient. The result is bundled into this genuine degree-two target. Its evaluation/wedge formula is proved, and representative independence follows from Fréchet derivative locality on the open target. The theorem that the map is zero is then deduced from geometric degree-two vanishing.

Consequently `complexFibreGlobalLineDbar_comp_Dbar01` proves that the actual degree-zero and degree-one maps compose to zero. No degree-one differential compatibility is assumed from the input.

## Standard cochain complex

`complexFibreLineDolbeaultComplex C σ hSmooth L` has type

    CochainComplex (ModuleCat ℂ) ℕ.

Degrees zero and one are the previously checked smooth line descent spaces. Degree two retains the actual alternating-form model. Degrees at least three are zero modules. The endpoints `complexFibreLineDolbeaultComplex_d_zero_one` and `_d_one_two` identify both successive maps with the constructed differentials, and `_isZero` proves all terms of degree at least two are zero objects.

The hypotheses remain the actual number-field curve, complex embedding and smooth generic fibre. Locally rank-one L supplies the established actual frame-chart covering property. No topological vector-space structure or continuity of the global maps is asserted here.

This is an algebraic complex of actual smooth line-valued sections. Its description as a kernel and full cokernel, local dbar solvability, comparison with holomorphic and algebraic sheaf cohomology, harmonic/Hodge realization, spectral torsion and a Quillen metric remain further steps. The separate holomorphic-kernel checkpoint identifies the actual zero-derivative subspace without asserting GAGA or H¹ comparison.
