# Original section module and pushforward maps checked (2026-10-14)

The original RSec carrier, its two module/group instances and scalar formula were moved unchanged to SectionModuleCore. The existing PushforwardSectionsCore now imports that exact carrier directly; every original section map, scalar comparison, and proof body is unchanged. CechLinearCore re-exports the moved declarations and retains all previous imports and remaining bodies; its broad facade remains uncompiled.

The unchanged section-action producer, narrow RSec core and actual pushforward-map producer passed focused Lean4.28 checks. Ordinary audit4 reports only standard axioms. The direct consumer is the original closed-immersion cohomology transport at degree1 on the actual finite-flat supported quotient, then original supported H0 exactness. No alternative cohomology model or ambient line-bundle vanishing is assumed.
