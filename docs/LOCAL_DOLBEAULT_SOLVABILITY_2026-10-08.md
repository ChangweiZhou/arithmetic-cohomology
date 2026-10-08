# Genuine local Dolbeault solvability and actual line potentials

All eight new implementation modules and their plain-import audits passed Lean 4.28.0. The 33 named declaration closures are exactly `propext`, `Classical.choice` and `Quot.sound`. Exact source hashes, hypotheses in source, successful commands and timings are recorded beside this report. No full repository build was run.

## The proved fundamental identity

`complexInv_mul_localDbar_integral` takes an actual function φ : ℂ → ℂ with compact support and `ContDiff ℝ 1 φ`. It proves, for ordinary complex Lebesgue area,

    ∫ z, z⁻¹ * localDbar φ z = -(π : ℂ) * φ(0).

No distributional identity or solution operator is supplied as an assumption. The proof derives the Wirtinger product rule for φ/z away from zero, applies the actual real Green formula on four rectangles that exclude the pole, and sums the literal boundary and area integrals. Compact support makes the outer boundary zero. The already checked shrinking-square formula contributes minus 2πi·φ(0), with the minus sign coming from the inner boundary's orientation. Actual local integrability controls the omitted inner square. The ordinary-area coordinate change and uniqueness of the resulting limit give the stated -π normalization.

`ChartCauchyAnnulus` proves the finite boundary/area assembly. `ChartCauchyArea` identifies ordinary complex area with product real area and proves the integral over the shrinking square tends to zero for an integrable function. Every such prerequisite is proved on actual functions and actual integrals.

## The actual normalized right inverse

For compactly supported real C¹ f, `localDbar_cauchyTransform` proves

    localDbar (cauchyTransform f) z = f(z),

where the previously checked transform is the literal integral with kernel1/(πz). The proof combines its actual derivative-under-the-integral formula with the fundamental identity applied to φ(w)=f(z-w). The minus sign in this reflected derivative cancels the fundamental identity's minus sign.

For smooth compactly supported f, the resulting potential is globally smooth on ℂ. This is a plane statement; it does not assert that dbar on a compact curve is globally surjective.

## Arbitrary smooth local data

`exists_smoothCompactSupport_eqOn_ball` constructs a genuine compactly supported globally smooth g agreeing with any `ContDiffOn ℝ ∞ f U` on a positive ball around a point of the open set U. It uses an actual smooth bump. Smoothness at points outside the bump's closed support is proved from eventual equality to zero; no global smooth extension of f is assumed. A stronger endpoint retains `tsupport g ⊆ U`.

`exists_contDiff_localDbar_eqOn_ball` combines that cutoff with the proved transform. For open U, a∈U and smooth f on U, it concludes

    ∃ r > 0, ball a r ⊆ U ∧ ∃ u : ℂ → ℂ,
      ContDiff ℝ ∞ u ∧ ∀ z ∈ ball a r, localDbar u z = f z.

The potential u is constructed, and its local differential equation is proved. Holomorphicity of f is not required.

## Actual coefficient-line application

`complexFibreLine01_exists_localPotential` applies the scalar theorem to the coefficient extracted from an actual smooth line-valued one-form in the checked frame-chart descent space. At a specified actual target point, it gives a positive ball contained in that target, a globally smooth scalar u, and equality of actual continuous real-linear maps

    localDbarForm u w = form.val i ⟨w, hball hw⟩.

The proof uses the actual coefficient's smooth representative and its proved reconstruction of the input one-form. `complexFibreLine01_exists_localPotential_at_complexPoint` additionally takes `LocallyRankOne L`, chooses a genuine frame chart centered at any specified complex point, and solves on a ball about zero. The curve, embedding, smooth generic fibre, module sheaf, frames and transition data remain the previously constructed geometric objects.

## Scope after this checkpoint

This proves local scalar solvability and the frame-local potential statement for actual line-valued forms. It supplies the local analytic ingredient for a Dolbeault resolution. Arbitrary-open restriction presheaves, sheaf gluing and exactness, acyclicity/fineness, algebraic-to-analytic cohomology comparison, harmonic/Hodge realization, spectral torsion and a geometric Quillen metric remain separate constructions. Global H¹ is still the full quotient already described; this local theorem does not make that quotient vanish. No full DRR conclusion is claimed.
