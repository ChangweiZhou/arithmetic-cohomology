# Faltings forward sweep XIII — local Artinian length × residue degree

Date: 2026-10-11. Isolated branch: `codex/faltings-forward-local-length-weight-20261011`.
Forked from `codex/faltings-forward-fibre-degree-20261011` at `b728bc0eeabe8728ab5c576d3b4361a930c363b7`.

**VERIFICATION: source-only WIP.** This environment has neither Lean nor Lake nor an offline pinned Mathlib checkout. No files here are counted as Lean kernel-proved until a focused compilation and the committed `#print axioms` audit succeed. Do not import into the accepted Faltings umbrella or merge to main before that. No GitHub Actions were run.

## Critical path before this wave

Upstream `codex/faltings-branch` has the true finite-flat effective relative Cartier divisor `E.D`, original special fibre `W_v`, and a canonical affine model

```
T_v = Γ(E.D,⊤) ⊗[O_K] κ(v)
W_v ≅ Spec(T_v).
```

The separate finite-fibre-degree branch derived the source-level equalities

```
dim_(κ(v)) T_v = Σ_(q∈Spec T_v) dim_(κ(v)) (T_v)_q,
log #Γ(W_v) = dim_(κ(v)) T_v · log #(O_K/v).
```

The missing algebraic step was the local conversion

```
dim_F A_q = length_(A_q)(A_q) · [κ(q):F].
```

Crucially this formula is valid for **nonreduced** Artinian fibres, with arbitrary residue degree. It must not be replaced by the false rule `local length = F-dimension` when the residue extension has degree >1.

## Pinned-Mathlib compatibility finding

Current Mathlib includes `IsLocalRing.length_restrictScalars` in `Mathlib/RingTheory/LocalRing/Length.lean`, but that file/declaration is **not present** at the repository's pinned mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365` (Lean 4.28.0). Therefore importing the current theorem would be a build failure.

The pinned revision DOES contain the required predecessor lemmas: `isFiniteLength_iff_exists_compositionSeries`, `covBy_iff_quot_is_simple`, `isSimpleModule_iff_quot_maximal`, `IsLocalRing.eq_maximalIdeal`, `Module.length_eq_add_of_exact`, and `Module.length_eq_finrank`.

## New module I — local length formula

`RequestProject/Faltings/Calculus/ForwardFiniteLocalLengthResidueDegree.lean` adds:

- `localCovBy_length_restrictScalars`: for a true cover `p ⋖ q` of submodules over a local ring B, the exact sequence has simple quotient isomorphic to `κ(B)`. Consequently restriction to the original base R adds precisely `length_R κ(B)`.
- `finiteLocal_length_restrictScalars`: induction over a **finite B-composition series** proves `length_R M = length_B M · length_R κ(B)`. Unlike the later general Mathlib theorem, only the finite-length case needed here is implemented.
- `finiteFieldLocalAlgebra_finrank_eq_length_mul_residueFinrank`: for a *finite commutative local F-algebra* B, derives finite length and obtains
  `(finrank_F B : ℕ∞) = length_B B · (finrank_F κ(B) : ℕ∞)`.

No Faltings metric, Green pairing, unproven quotient equivalence, or synthetic local length is an input.

## New module II — original fibre pointwise identity

`RequestProject/Faltings/Calculus/ForwardFiniteFibreLocalLengthWeights.lean`:

- specializes the lemma to every genuine localization `A_q` of an arbitrary finite F-algebra A, deriving finiteness of A_q from the existing Artinian localization-surjectivity lemma;
- instantiates it on the actual original `T_v=Γ(E.D)⊗κ(v)`, not on a newly chosen finite ring.

## New module III — actual source finite-fibre degree sum

`RequestProject/Faltings/Calculus/ForwardOriginalFibreLocalLengthDegreeSum.lean` combines the already existing finite-field-algebra dimension decomposition with the new pointwise length formula:

```
(dim_F A : ℕ∞)
  = Σ_(q ∈ Spec A) length_(A_q)(A_q) · (finrank_F κ(q)).
```

Specialization to the TRUE original horizontal Cartier fibre yields

```
(dim_(κ(v)) T_v : ℕ∞)
  = Σ_(q∈Spec T_v)
      length_(T_v,q)(T_v,q) · [κ(q):κ(v)].
```

This is an **algebraic local factor identity**; it does not assume the quotient length at an original surface point has been identified with length_(T_v,q) or that the surface residue fields have been canonically identified with these algebraic residue fields.

## Exact next source-geometric dependency

The concurrent `codex/faltings-forward-ambient-prime-stalk-20261011` branch contains a source-level candidate for

```
ker(O_E,e → O_W,z) = image(I_(X_v/X,x) → O_E,e).
```

That candidate is **not kernel verified**. Only after it is verified should we use the already defined

```
O_(X,x) / (I_H(x) + I_v(x)) ≅ O_(W_v,z)
```

and the true finite-fibre `W_v ≅ Spec T_v` to transport the newly derived algebraic local length into Faltings' actual original surface-local intersection length. In addition, check the induced isomorphism of residue fields and the change-of-rings formula for module lengths along the SURJECTIVE quotient. These are not automatic numerical equations.

Individual vertical components and multiplicities, principal divisor invariance, diagonal adjunction/Green normalization, determinant insertion, and full Faltings RR/Hodge/Noether remain independent.

## Narrow proof check queue — not executed

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardFiniteLocalLengthResidueDegree.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardFiniteFibreLocalLengthWeights.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreLocalLengthDegreeSum.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreLocalLengthDegreeSumAudit.lean
```

Any elaboration errors must be addressed by narrow edits against the pinned revision. Do not run a blanket `lake build`, GitHub Actions or import these WIP files into the root.
