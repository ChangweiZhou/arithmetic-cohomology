# Checked actual integral dual and lattice charts

The original lattice-chart, determinant-ideal duality, finite-projective dual-family, and actual integral-dual declarations have been extracted without changing their bodies. Six explicit checks passed under the existing per-source limits; ordinary audits report nine declarations with only `propext`, `Classical.choice`, and `Quot.sound`.

The checked interfaces construct `integralDualBaseChange`, identify its literal integral lattice, prove the dual-basis determinant-ideal product, and produce `IntegralDeterminantData.dualEquiv_evaluation`. Nonfree finite-projective modules are retained. The small chart extraction avoids an unused module-determinant import.

Only one previously checked, source-matched Cauchy–Binet artifact family was reused; no prerequisite or broad facade was built. The four old import-preserving facades are explicitly uncompiled. Reversed-complex quasi-isomorphism naturality, geometric Serre trace, and GAGA attachment remain separate. Detailed source-bound verification stays local.
