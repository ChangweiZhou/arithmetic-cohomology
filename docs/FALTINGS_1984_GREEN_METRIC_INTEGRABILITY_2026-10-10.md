# Faltings 1984, Theorem 1(iii): finite Green metric integrability

**Date:** 2026-10-10
**Base:** main@e40dd3ce47be5f304d0c0cf06f3b38767dde3ad7
**Branch:** codex/faltings1984-green-metric-integrability-20261010
**Source:** G. Faltings, *Calculus on Arithmetic Surfaces* (1984), printed pp.390–396, especially Theorem 1(iii) and its order-independence argument on p.396.

## Source-faithful scope and precautions

- On p.390, G(P,Q) for P≠Q is the norm of the canonical section 1 of O(Q) at P; it is positive.
- On p.393 G(P,Q) has a simple zero at P=Q. Its logarithm is singular there. One cannot silently evaluate log G(P,P) in a metric insertion theorem.
- On pp.395–396 the **determinant-of-cohomology metric** is propagated by point insertion; the order of distinct insertions is independent because G(P,Q)=G(Q,P).
- The **geometric analytic input** that G is the canonically normalized Green function (curvature, mean-zero, symmetry) is not proved here. For the present finite numerical theorem, the positive off-diagonal function and its symmetry are named assumptions. This is not an arbitrary insertion-isometry hypothesis.

## Reused infrastructure; zero duplicate proof work

- RequestProject/Faltings/GreenInsertion.lean already proves the two-point insertion commutator, assuming symmetric real kernel. It does NOT construct a unique global potential on all reduced divisors; this branch fills that gap.
- RequestProject/DRR/Divisor/CurveInsertionSequence.lean and CurveInsertionMaps.lean **already construct genuine geometric integral determinant-line maps** for finite-flat Cartier insertion and keep the nonacyclic H1. No counterpart of these algebraic maps is redefined here.
- RequestProject/DRR/Divisor/CurveInsertionKernelCoherence.lean already proves finite-model change compatibility for the existing insertion, but NOT an archimedean metric isometry.
- RequestProject/Archimedean/ConstructedSpectralMetricCandidate.lean produces a norm on a *modeled C-line*, not the geometric Faltings metric. We do not identify them.

## Verified statements

**ReducedGreenMetricPrimitive.lean** (verified):
- Explicit global log potential H(S)=1/2 sum_{p,q in S, p != q} g(p,q) on *finite reduced effective divisors S* (Finset of distinct points).
- H(S∪{p})-H(S)=sum_{q in S} g(p,q), proven from the double sum and symmetric g, never assumed.
- Existence, uniqueness up to one base scalar, and the **necessary** off-diagonal Green symmetry for such a primitive to exist.
- Positive exponential H(S) and its multiplicative insertion recurrence.

**ReducedGreenMetricProduct.lean** (verified):
- When g(p,q)=log G(p,q) for P≠Q, the explicit finite factor C(S)=exp H(S) is strictly positive.
- Point-fibre insertion factor is the literal product over q in S of G(p,q), positive by off-diagonal positivity.
- C(S∪{p})=C(S)∏_{q in S}G(p,q), proven from H and the exponential sum formula. C({p,q})=G(p,q).
- Any other assignment satisfying the same product recurrence is equal to c C(S) for ONE global normalization c. The source's uniqueness up to a common scalar is thus proved on the reduced finite point-divisor system, not for the full Picard group.

**Deliberate restrictions:** all inserted points are new (p∉S). No repeated multiplicities, negative divisors, collisions/diagonal residue norm, or analytic Green construction are included. Hence no claim of the full Theorem 1.

## Precise next hard mathematical gate: Issue #24 remains OPEN

Transport the **actual** arithmeticInsertion map on original geometric H0/H1 determinant lines to each complex embedding (via the genuine scalar extension and GAGA maps), construct Faltings's canonical admissible metric on the point fibre O(D)[P] (including the residue/diagonal normalization), and prove the original exact geometric insertion map is an isometry for THAT metric. Do not choose a metric merely by pullback through the map and then call the map an isometry.

Then prove theta/Jacobian descent and the common-scalar uniqueness for ALL line bundles (1984 Thm1(i,ii)), and only then proceed to the arithmetic H0/H1 Euler characteristic and RR.

## Verification discipline

The branch reuses .github/workflows/faltings-check.yml and its pinned Lean 4.28 Mathlib lock; the acceptance gates are:
- lake build RequestProject.Faltings
- lake env lean RequestProject/Faltings/Audit.lean
- python3 scripts/check_source.py

The original log-potential proof already passed [Actions 38080002912](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38080002912) with standard-only axioms and 2,822 source files clean. The positive-product extension passed [Actions 38080458616](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38080458616) on executable proof-source commit `d0dd3a64e677941e0a9fa936ce440ba6cc1f99db`: combined Faltings build succeeded, selected 66 axiom receipts report only `propext`, `Classical.choice`, and `Quot.sound`, and the 2,823-file source scan found no proof escapes. No full repository build and no external semantic comparator claimed.

## Main reconciliation, latest check

At the final pre-merge check, `main@b909daeb795727414401b4b2701db387e7591c58` added two unrelated Wentworth bounded Fourier-perturbation commits. No `Faltings/Calculus` file or imported Faltings theorem was changed. The existing geometric insertion code is retained unchanged; only these new metric integrability prerequisites should be considered for merge.

The numerical Green insertion metric potential provides an explicit consistent *factor* but does not yet induce a norm on `DRR.Divisor.arithmeticLambdaLine` or prove an isometry of `DRR.Divisor.arithmeticInsertion`. The missing scalar extension to the actual complex determinant line, analytic Green normalization, off-diagonal-vs-diagonal residue metric and theta descent remain genuine proof obligations. Issue #24 stays open.
