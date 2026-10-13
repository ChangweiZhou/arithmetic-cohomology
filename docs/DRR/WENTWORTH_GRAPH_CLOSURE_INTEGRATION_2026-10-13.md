# Wentworth joint graph-closure integration check

The existing `WentworthGraphClosureFromTwoRates.mem_closure_of_two_sqrt_rates` now compiles on Lean 4.28.0. Its statement and common value/normal witness hypothesis are unchanged. The repair corrects two squared-norm implication directions, explicitly specializes both error bounds, and normalizes the reciprocal limit. The broad tactic import is replaced by precise Mathlib imports.

The producer and its ordinary-import audit passed, including a zero-error singleton regression. The recursive axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`. Checks retained the 180-second, 6500-MiB, single-thread limits and built no project prerequisites.

This is a prerequisite of the original geometric Fourier-mode closure and H1 DtN graph identification. Those downstream geometric modules were not checked in this round; no full Wentworth theorem or branch-build acceptance is asserted. The synchronized source pin was `99ea82b6f93bc771f8e5d31ce1fce1ba2efd505a`. Detailed bindings, failed attempts, compiler logs and artifact records remain local.
