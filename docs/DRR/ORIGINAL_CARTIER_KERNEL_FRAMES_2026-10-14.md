# Original Cartier-kernel local frames

The original `locallyRankOne_twistDown` statement is now checked on the same immersion and coefficient sheaf. Its proof directly uses the existing original restriction/frame comparison and the exact unit-kernel/ideal isomorphism. No tensor comparison, replacement sheaf, or extra frame premise is assumed.

The existing restriction and local-frame declaration bodies are preserved in module-compatible cores. Only the internal `kernelSquareIso` helper is made public so the exposed computation can refer to it. The two original unit-isomorphism declarations are moved unchanged from `NormLine`. The original `NormLine` and `TwistTensor` imports and all unmoved bodies are preserved; those broad compatibility facades were not compiled in this focused check.

Two donor producers were checked on 2026-10-14, then the local-frame producer, original statement receiver and ordinary audit of seven declarations passed. The audit reports only `propext`, `Classical.choice` and `Quot.sound`.

This supplies the actual local frames of `N(-F)` needed by the original C/E/F/N inner supported restriction quotient. The following original supported diagram, H0/S6 transport and geometric determinant comparison remain separate receiving obligations.
