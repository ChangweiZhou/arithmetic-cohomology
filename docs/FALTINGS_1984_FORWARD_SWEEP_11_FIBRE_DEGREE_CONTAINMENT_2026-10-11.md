# Faltings 1984 §2 — Forward sweep XI: true special-fibre arithmetic mass and finite quotient containment

Date: 2026-10-11. Isolated branch: `codex/faltings-forward-fibre-degree-20261011`.
Base: `codex/faltings-branch` when the earlier vertical Cartier affine ideal was available.
No accepted umbrella imports, GitHub Actions runs, or main-branch modifications.

**Verification: WIP Lean SOURCE ONLY.** No `lean` or `lake` was found in this agent's runtime. I inspected the pinned Mathlib declarations, verified the new source has no `sorry`, `admit`, or `axiom` tokens, and added narrow check drivers. None of this substitutes for compilation or a kernel axiom audit.

## Critical-path coordination

This branch did not reimplement:
- the genuine finite-flat DRR effective relative Cartier divisor E;
- the canonical original fibre `W_v = (E.ι ≫ C.f).fiber(v)` and `W_v ≅ Spec(B ⊗_R κ(v))`, `B=Γ(E.D,⊤)`;
- the exact global pulled-back Cartier ideal `ker(Γ(E)→Γ(W_v)) = v B`;
- the concurrent branch's actual affine-stalk kernel computation (`ForwardAffineClosedImmersionStalkKernel`), nor its `ForwardVerticalStalkKernelFinalCriterion`.

The contemporary upstream branch narrowed the last horizontal/vertical local kernel obligation to comparing the ORIGINAL surface-fibre ideal's image inside `O_(E,e)` with the localization of `vB`. That geometric gate is NOT solved by this iteration.

## A. New source-level arithmetic degree normalization

File: `RequestProject/Faltings/Calculus/ForwardOriginalFibreCardinalDegree.lean`.

Three declarations:

1. `originalHorizontal_fibreTensor_card_eq_pow_finrank`: on the ORIGINAL special-fibre algebra `T_v=B⊗_R κ(v)`, instantiate pinned `Module.natCard_eq_pow_finrank` with the *derived* finiteness instances. Obtain
   `Nat.card T_v = (Nat.card κ(v)) ^ finrank_(κ(v)) T_v`.
2. `originalHorizontal_fibreTensor_logCard_eq_finrank_logNorm`: take real logarithms and apply the PREVIOUSLY PROVED canonical base-residue cardinality equality. Obtain
   `log(Nat.card T_v) = finrank_(κ(v)) T_v · log(Nat.card(R/v))`.
3. `originalHorizontal_actualFibre_globalLogCard_eq_finrank_logNorm`: transport the cardinality by the ORIGINAL geometric `Γ(W_v,⊤) ≅ T_v) isomorphism. The resulting formula concerns the ACTUAL scheme-theoretic fibre, not a surrogate tensor model.

These identities retain all nonreduced special-fibre contributions in the total algebra dimension. They make **no** false claim that an individual surface residue extension has degree one.

## B. Weaker algebraic criterion for finite composition length

File: `RequestProject/Faltings/Calculus/ForwardVerticalQuotientContainment.lean`.

For every genuinely finite `R=O_K` algebra `B`, nonzero prime `v`, and ideal `J ≥ vB`, the original finite quotient `B/(vB)` surjects onto `B/J`. This proves:
- `Finite (B/J)` by `Ideal.Quotient.factor_surjective`;
- finite `Module.length B (B/J)`, by finiteness and Noetherianity of the original B.

The third theorem specializes the conclusion to the ACTUAL affine horizontal divisor `B=Γ(E.D,⊤)`, with `J` merely containing the already-identified pulled-back original vertical Cartier ideal sheaf on the full affine chart.

This algebraic containment criterion is strictly weaker than knowing a full kernel equality. **It is not yet a proof of finite length at an original SURFACE STALK**: localization of that surface ideal and its comparison with the horizontal stalk still require geometric work.

## Forward critical path after sweep XI

1. Complete the original surface-to-horizontal local ideal comparison:
   `image(I_(X_v/X,x)→O_(E,e)) = (vB)_e`.
   Existing upstream `ForwardVerticalStalkKernelFinalCriterion` makes this precisely equivalent to the unresolved `hKernel` needed for the true numerical H×V local multiplicities. Check the pinned IdealSheafData.comap and affine-germ implementation, not just global support.
2. After that local comparison and focused Lean checks, take the source Artinian local decomposition of `Γ(W_v)` and relate `dim_(κ(v))T_v` to
   `Σ_z length_(O_(X,x_z))(O_(X,x_z)/(I_H+I_v)) · [κ(x_z):κ(v)]`.
   This is a **separate missing numerical mass formula**; the logarithmic total-cardinality theorem from A is only its right-hand endpoint.
3. Interpret the total degree as the horizontal Cartier intersection with the WHOLE special fibre. Keep individual vertical components and multiplicities distinct from the unreduced whole fibre.
4. Proceed to principal divisor invariance, adjunction/diagonal Green normalization, then the source-specific determinant insertion and Faltings RR/Hodge/Noether bridges.

No theorem is being advertised as a full Faltings result until these predecessors are discharged.

## Narrow verification queue (unexecuted)

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreCardinalDegree.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreCardinalDegreeAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalQuotientContainment.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalQuotientContainmentAudit.lean
```

Pinned Lean / Mathlib: Lean 4.28.0, Mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Do not launch blanket project builds or expensive GitHub Actions. Run each file under five minutes, repair any concrete elaboration errors, and only merge if accepted kernel receipts exist.
