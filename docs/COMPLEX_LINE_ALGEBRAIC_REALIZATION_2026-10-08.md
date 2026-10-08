# Genuine algebraic line sections in the Dolbeault kernel

Both new producers and their plain-import audit passed Lean 4.28.0. All eight named declaration closures are exactly `propext`, `Classical.choice` and `Quot.sound`; the audit also records public declaration types. The adjacent verification record identifies source hashes and actual successful commands. No full repository build was run.

## Actual domain and scalar action

`ComplexFibreAlgebraicLineSection C σ L` is a type synonym of the actual global section module `Γ(complexLine C σ L, ⊤)`. Its complex scalar structure is restriction of the genuine section-module action along `affineSectionScalarMap (complexFibreMap C σ) ⊤`. The theorem `complexFibreAlgebraicLineSection_smul` states this literal action formula.

`sectionEvaluation_affineSectionScalarMap` proves that a geometric scalar section evaluates to its scalar at every actual complex point, including on arbitrary frame opens. The proof uses that point's commutation with the structure map to `Spec ℂ`. No coordinate family or analyticity hypothesis replaces the algebraic domain.

## Genuine evaluation and full-target analyticity

`complexLineSectionAt` restricts a global section to its actual algebraic frame open, applies the actual frame isomorphism, and evaluates at the unique lift of the genuine complex point. `complexLineSectionAt_eq_evaluated` proves compatibility with smaller open neighborhoods. `complexLineSectionAt_overlap` proves the actual frame transformation formula.

`complexFibreAlgebraicLineCoefficient_analyticOnNhd` proves coefficient analyticity on each complete actual frame-chart target. Around every target point, the proof chooses a common principal neighborhood inside the frame and chart and invokes the already constructed analytic inverse evaluation of a regular section. Equality of genuine restricted evaluations transfers that analyticity to the full-target coefficient. Its zero extension outside the target is only a representative.

## Linear realization and closedness

The main constructed maps are

    complexFibreAlgebraicLineRealization C σ L hSmooth :
      ComplexFibreAlgebraicLineSection C σ L →ₗ[ℂ]
        complexFibreSmoothLineZeroSubmodule C σ hSmooth L

and

    complexFibreAlgebraicLineToDbarKernel C σ L hSmooth :
      ComplexFibreAlgebraicLineSection C σ L →ₗ[ℂ]
        LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L).

The first map has exactly the evaluated algebraic coefficients. Smoothness follows from their proved holomorphicity; descent follows from the actual algebraic transition formula; complex linearity follows from evaluation of the genuine scalar action. `complexFibreAlgebraicLineRealization_dbar_zero` proves that the literal global derivative vanishes, then codomain restriction constructs the second map.

The curve/embedding/smoothness hypotheses are the established ones from the actual complex-fibre construction. For locally rank-one L, the frame-chart cover is already proved to cover every complex point.

## Remaining comparison

This is an actual map and a proved kernel factorization. It does not claim injectivity or surjectivity. The named `RSec`/full Čech H⁰ wrapper, GAGA, H¹ comparison, harmonic realization, determinant comparison with the analytic cohomology, and spectral Quillen metric remain separate obligations. In particular the previously accepted integral determinant maps are not yet identified with the determinant of this analytic complex merely by constructing this map.
