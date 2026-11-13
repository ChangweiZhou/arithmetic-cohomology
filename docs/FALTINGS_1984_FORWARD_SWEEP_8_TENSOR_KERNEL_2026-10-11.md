# Faltings 1984 — forward sweep VIII: actual vertical tensor kernel and finite affine fibres

Date: 2026-10-11. Branch: `codex/faltings-branch`.
No merge to `main`, no GitHub Actions, no broad umbrella import.

**VERIFICATION:** The new files are WIP Lean SOURCE ONLY.
Local runtime has neither `lean` nor `lake`, and external GitHub
clone cannot be resolved. Static source inspection (no `sorry`,
`admit`, user-created `axiom`) does NOT certify the Lean kernel.
`#check` and `#print axioms` are committed as NARROW audit drivers
but have not been executed. Do not report these as checked proofs.

## Avoid rebuilding main or repeating DRR

Latest comparison: `main` remains at `bfffb76655da`.
Earlier Faltings selective reuse already incorporated the 187
relevant existing main Kähler/GAGA/conormal files. Concurrent
Faltings commits concern Theorem 1 Bergman/insertion and
§§7–8 zeta/Poisson. This iteration worked exclusively on
the original §2 H×V vertical base-change geometry and reused:

* `DRR.Divisor.RelEffCartierDivisor` and its genuine finite-flat
  relative Cartier subscheme;
* `DRR.Divisor.isArtinianRing_quotient` for finite algebras;
* Mathlib `Algebra.TensorProduct.quotIdealMapEquivTensorQuot`;
* Mathlib `RingHom.ker_comp_of_injective`;
* Mathlib `Module.Finite.tensorProduct`,
  `Module.Finite.of_restrictScalars_finite`,
  `Module.finite_of_finite`;
* Mathlib finiteness of `O_K/v` and Artinian localization.

## 1. Exact affine vertical base-change kernel is DERIVED

`ForwardVerticalTensorKernel.lean` builds the following theorem
for ANY commutative R-algebra B and ideal I⊂R:

```
ker(B -> B ⊗[R] (R/I), b ↦ b⊗1) = Ideal.map (algebraMap R B) I.
```

This is not an assumption on the intersection or metric.
The proof explicitly composes

```
B -> B/(IB) ->[Mathlib AlgEquiv] B⊗[R](R/I).
```

It then takes the kernel of the injective algebra-equivalence
composition and applies `Ideal.mk_ker`. It specializes this
to a genuine nonzero number-field base prime v:

```
ker(B -> B ⊗[O_K] O_K/v) = v B.
```

The additional
`originalAffineVerticalTensor_ker_of_fibreEquiv` theorem proves
that IF a genuine local fibre ring T has been identified with
the tensor fibre by a compatible ring equivalence, the FULL
kernel equation for B→T follows. The input is an explicit
AFFINE FIBRE RING identification, not the conclusion
`ker=IB` restated as a hypothesis.

## 2. The actual finite algebra's vertical fibre is a FINITE SET

`ForwardVerticalTensorFibreFinite.lean` proves for B finite
as a module over `O_K`, v≠0:

```
Finite (B ⊗[O_K] (O_K/v))
Finite (B/(v B))
Finite ((B ⊗[O_K] O_K/v)/P)    for any ideal P.
```

The proof uses the existing finite residue ring `O_K/v`;
finite generation of the tensor product as an `O_K`-module;
scalar extension to a finite `O_K/v`-module; finiteness of a
finite module over a finite ring; and the original
quotient–tensor equivalence.

No arbitrary finite intersection point set, residue-degree-one
condition, global Arakelov pairing or self-adjunction is
supplied. This begins to discharge the real source's finite
residue-cardinality hypotheses at finite fibres.

`ForwardVerticalAffineLocalArtinian.lean` further derives,
for every prime q of the true affine quotient `B/vB`:

```
IsArtinianRing ((B/vB)_q)
Finite ((B/vB)_q)
Finite (((B/vB)_q)/m_q).
```

It reuses Artinianity of `B/vB` from DRR, the original
Artinian localization theorem, and surjectivity of the
localization map of an Artinian ring. These are concrete
finite algebra properties, not assumed numerical weights.

## 3. One direction of the ACTUAL H×V stalk-kernel equation

`ForwardVerticalKernelInclusion.lean` first proves the
general square lemma for actual ring homomorphisms

```
      A ->f B             g∘f = k∘h
      |    |
      h    g
      v    v
      C ->k D

Ideal.map f (ker h) ⊆ ker g.
```

It names the ORIGINAL commutative scheme square

```
      W = E_v   →   X_v
         ↓             ↓
         E      →      X
```

using the already-constructed `pullback.lift` geometry,
and transports the square through the actual
`Scheme.Hom.stalkMap_comp` to derive

```
image(I_v(x) -> O_E,e)
  ⊆ ker(O_E,e -> O_W,z).
```

The hKernel premise from ForwardVerticalFibreStalkArtinian
is therefore narrowed to the REVERSE containment, whose
algebraic affine version is already the theorem in section 1.

No local Artinianity, finite length, Green symmetry, metric,
RR or Noether formula is assumed for this inclusion.

## 4. Remaining last geometric local bridge

The actual §2 stalk ring is NOT merely an abstract tensor ring:
it is the local ring of `W = (E.ι≫C.f).fiber(v)` at z.
To discharge hKernel unconditionally:

1. Use the existing `E.D.isAffine` to set
   `B = Γ(E.D,⊤)`. Use the actual finite
   scheme morphism over `Spec O_K` to obtain the
   `O_K`-algebra structure and `Module.Finite`.
2. Use the PINNED scheme fibre iso
   `Spec.fiberToSpecResidueFieldIso`, the original
   `Spec.residueFieldIso`, and the number-field
   maximal ideal to identify the genuine W with
   `Spec(B⊗[O_K] O_K/v)`.
3. Localize the true quotient–tensor kernel equality
   at the point z, using the naturality of
   `Scheme.Hom.stalkMap` and the original
   `IdealSheafData.ker_fst_of_isClosedImmersion`.
   That should give the REVERSE inclusion, and hence
   `hKernel`, without a separate hypothesis.
4. Under this real affine/stalk identification, transport
   the newly derived local finiteness and residue
   cardinality to the original surface quotient
   `O_{X,x}/(I_E+I_v)`.
5. Keep individual special-fibre irreducible components
   with multiplicities, arbitrary Weil-to-Cartier
   comparison, diagonal adjunction, and the analytic
   Green normalization as distinct further §2 work.

The main gain of this wave is that the missing kernel
comparison has its **full correct algebraic proof** and
its **one-sided genuine stalk proof**. The sole unresolved
part is no longer an arbitrary arithmetic pairing interface;
it is the honest scheme-affine localization and comparison.

## 5. Narrow audit queue (each <= 280 seconds)

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalTensorKernel.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalTensorFibreFinite.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalAffineLocalArtinian.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalKernelInclusion.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalTensorKernelAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalTensorFibreFiniteAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalAffineLocalArtinianAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalKernelInclusionAudit.lean
```

Only after those actually succeed should the corresponding
`#print axioms` results be counted, and then the exact
closed-immersion affine-stalk bridge can be added to the
accepted Faltings module graph. Never treat source existence
or static scanning as a Lean verification receipt.
