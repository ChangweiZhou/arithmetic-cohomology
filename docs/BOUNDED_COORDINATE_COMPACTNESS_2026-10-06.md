# Bounded-coordinate compactness checkpoint

Date: 2026-10-06. Status: four focused checks passed on the exact reviewed source bytes. This checkpoint proves closed coordinate embeddings, compact coordinatewise unit-bound subsets of the actual standard affine opens, and compact images of those subsets in the actual complex rational-point space. Whole-fibre compactness remains pending. No full-project build was performed.

## Exact mathematical endpoint

### Specified algebra generators

`AffineGeneratorPoint.lean` works with arbitrary types `S` and `ι`, a commutative ring `S`, its specified `ℂ`-algebra structure, and a family `v : ι → S`. The substantial hypothesis is exactly

```lean
hv : Algebra.adjoin ℂ (Set.range v) = ⊤
```

`AffineComplexPoint S` consists of complex-algebra homomorphisms `S →ₐ[ℂ] ℂ`, with the topology induced by evaluation of every element of `S` into the usual complex numbers. The coordinate map is exactly `x ↦ (i ↦ x (v i))`; no alternative generating family is substituted. Its ambient space `ι → ℂ` has the product topology.

The kernel zero set consists of the `z : ι → ℂ` for which every polynomial in the kernel of `MvPolynomial.aeval v` evaluates to zero at `z`. Generation makes this polynomial map surjective. The inverse point map descends evaluation through that surjection, and the two inverse identities are proved. Continuity of the inverse follows by expressing each regular function as a polynomial in the supplied family. Thus `generatorPointHomeomorph` identifies the actual algebra-point space with this entire kernel zero locus. Closedness follows by intersecting the zero sets of all kernel polynomials, and `coordinateEvaluation_isClosedEmbedding` follows from that homeomorphism and the closed subtype inclusion.

`boundedGeneratorCoordinates_isCompact` proves precisely

```lean
IsCompact {x : AffineComplexPoint S | ∀ i, ‖x (v i)‖ ≤ 1}
```

under the same generation hypothesis. Neither `ι` nor the kernel is assumed finitely generated. The generic compact polydisk theorem uses the product of closed complex unit disks, including arbitrary index types; it makes no infinite-dimensional norm-topology assertion. Closedness of the kernel set and continuity of the forward coordinate map require no generation hypothesis. There is no topology assumption on the ring `S` itself and no separate nonemptiness or nontriviality premise.

### Actual complex-base-change charts

`ComplexFibreBoundedCoordinates.lean` has exactly these outer parameters:

```lean
{K : Type} [Field K] [NumberField K]
(C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
(i : Fin (C.dimension + 1))
```

The inherited structure `ProjectiveFlatRelativeCurve K` contains `X : Scheme`, its morphism `f : X ⟶ Spec (𝓞 K)`, `dimension : ℕ`, a projective embedding `embedding : X ⟶ ArithCoh.Projective.space (𝓞 K) dimension`, `closed : IsClosedImmersion embedding`, the equation `overBase : embedding ≫ ArithCoh.Projective.structureMap (𝓞 K) dimension = f`, `flat : Flat f`, and `relDimOne : ∀ s, topologicalKrullDim (f.fiber s) = 1`. Here `C.dimension` is the ambient projective-space dimension, not a new assertion about analytic tangent dimension. These fields are carried by the input structure. No new smoothness or analytic relative-dimension-one premise is added, and smoothness is not inferred from flatness or the Krull-dimension field.

The complex fibre is the actual scheme-theoretic base change of the generic fibre along `σ`. Its standard open is `complexFibreι C σ ⁻¹ᵁ C.curveStandardOpen i`, equivalently the inverse image of the ambient projective standard open under `complexFibreι C σ ≫ C.embedding`. Its ratio section is the genuine pullback of `C.curveCoordinateSection i j`, equivalently the pullback of the ambient `X_j / X_i` section. All indices `j : Fin (C.dimension + 1)` occur in the bound, including the distinguished index `i`.

The scalar action is the existing `affineSectionAlgebra` induced by `complexFibreMap C σ`. The predecessor section-ring equivalence agrees with that scalar map on the left tensor inclusion and with actual pullback on the right inclusion. Consequently the existing theorem `complexFibreCurveCoordinateSection_adjoin_top` proves that these same ratio sections generate over these same complex scalars. The constructed tensor-spectrum isomorphism proves affineness. Neither affineness, coordinate generation, a closed embedding, nor a compactness conclusion is supplied as an extra premise to the new geometric theorems.

`complexFibreCurveCoordinateEvaluation` evaluates those actual sections at genuine scheme morphisms `Spec ℂ → U` over `Spec ℂ`. The affine point topology is induced by section evaluations. The proved homeomorphism to the actual section-algebra points identifies this map with generic generator evaluation. The resulting coordinate embedding lands in the finite product `Fin (C.dimension + 1) → ℂ`. The set cut out by all coordinate norms being at most one is compact.

`complexFibreCurveBoundedCoordinates_image_isCompact` then takes the image under the existing actual inclusion `ComplexFibreAffinePoint.toComplexRationalPoint`. Crucially, its source statement begins with

```lean
letI := complexRationalPointTopology C σ
```

so its conclusion uses the established global analytic point topology, transported from the genuine-point wrapper with its affine final topology. It is not a claim about the Zariski topology or an accidental subtype topology. The global inclusion is continuous; compactness of its image follows without adding a global separation hypothesis.

## Scope and semantic review

No semantic defect was found in the stated endpoints. The actual standard affine opens and their finite ratio-coordinate embeddings are distinct from the previously constructed one-coordinate smooth manifold charts. The generic theorem allows infinite coordinate families only in the product topology; the geometric specialization uses a finite index set determined by the projective embedding.

The missing global step is to prove that every actual global point lies in at least one of these unit-bounded images. A cover by unrestricted affine opens does not establish that bounded-cover statement. A geometric maximal-coordinate argument, tied to the actual ratio evaluations and point inclusions, would provide the needed bridge; only after that bridge can the finite union of these compact images establish whole-fibre compactness.

These two files prove no new manifold theorem, coefficient analytification, smooth forms, Dolbeault differential, current complex, integration pairing, harmonic theorem, spectral construction, regularized determinant, or Quillen statement.

## Focused verification and provenance

The following successful receipts have `success = true`, `terminal = true`, `child_exit_code = 0`, no verification errors, and an empty final owned process group. Current bytes of all four source/audit inputs match their command pins and both before/after receipt pins. The two source logs are empty successful compiler logs.

| Check | Start UTC | RSS limit | Peak sampled RSS | Outcome |
| --- | --- | --- | --- | --- |
| Generic source | 21:38:27 | 4.5 GiB | 1,428,946,944 bytes | Passed |
| Generic downstream audit | 21:47:39 | 4.5 GiB | 2,637,852,672 bytes | Passed |
| Actual-fibre source | 21:55:32 | 4.5 GiB | 3,545,989,120 bytes | Passed |
| Actual-fibre downstream audit | 22:25:22 | 7 GiB | 5,887,414,272 bytes | Passed |

The ordinary actual-fibre audit started at 22:06:49 UTC and failed at its 4.5 GiB RSS limit: its peak sampled RSS was 4,878,913,536 bytes against 4,831,838,208 bytes. That receipt remains a failed resource-limited attempt, not a mathematical or ordinary-profile pass. Its partial log is not substituted for the final audit.

The accepted actual-fibre audit started at 22:25:22 UTC and finished at 22:28:03 UTC under the separately reviewed, one-use 7 GiB exception for exactly this audit source and its 13 targets. Its peak sampled RSS was 5,887,414,272 bytes. The ordinary 4.5 GiB profile was not modified. The exception does not authorize further compiler runs or establish a full build.

Final successful receipt SHA-256:

```text
e0542a3a32638cfcd2a18baec54bc62c516d1cf86a40ade9749f72bc34cef642
```

The generic audit contains 40 ordered type displays and axiom closures: 25 new public declarations and 15 reused interfaces. The actual-fibre audit contains 13: six new declarations and seven reused interfaces. All 53 closures contain exactly `propext`, `Classical.choice`, and `Quot.sound`; none contains `sorryAx` or another axiom. The generic exported-name query `isCompact_closedBall` resolves to `ProperSpace.isCompact_closedBall` in its named axiom closure. That alias is preserved rather than counted as a mismatch or an additional target.

This report reviews existing successful compiler evidence and relevant source definitions; it performs no fresh compilation, full build, or dependency-tree revalidation. Imported predecessor infrastructure is reused under the recorded bindings.

## Publication-relevant files

The mathematical increment is these four files, relative to the existing `hermitian` repository:

- `RequestProject/Archimedean/AffineGeneratorPoint.lean`
- `RequestProject/Archimedean/ComplexFibreBoundedCoordinates.lean`
- `.verification/reset2-bounded-coordinate-audits/AffineGeneratorPointAudit.lean`
- `.verification/reset2-bounded-coordinate-audits/ComplexFibreBoundedCoordinatesAudit.lean`

Retain the four successful log/receipt pairs, the failed ordinary actual-audit pair, and the exception's exact scope, authorization, independent review, and one-use provenance. `verification/BOUNDED_COORDINATE_COMPACTNESS_2026-10-06.json` binds the published sources, full accepted receipts and logs, and preserved failed receipts. Compiler artifact digests are recorded in the original receipts and were rechecked when assembling the checkpoint; binary artifacts remain in its separate preserved restore chain. Reuse prior dependency/checkpoint manifests rather than copying toolchains, mathlib trees, or predecessor source/build trees into this increment. This file list is not a self-contained rebuild archive.

`verification/bounded-coordinate-20261006/DECLARATION_SUMMARY.json` records all 53 display/query/closure correspondences, identifies the 31 new declarations, and records the precise outer assumptions and topology qualifications. The appendix below reproduces the successful logs' declaration displays without rewriting their mathematical contents. Pretty-printer omissions such as `⋯`, inferred typeclass arguments, and the omitted explicit local topology instance remain as printed; the source-level qualifications above are therefore essential.

## Appendix A: exact generic audit type displays

Source log: `20261006T214739.669451Z-51abbc3eaf3f473fa95839d8b209ae9f-generic_audit.log`.

### 1. ArithCoh.Archimedean.coordinateEvaluation

```lean
@ArithCoh.Archimedean.coordinateEvaluation : {S : Type u_1} →
  {ι : Type u_2} →
    [inst : CommRing S] → [inst_1 : Algebra ℂ S] → (ι → S) → ArithCoh.Archimedean.AffineComplexPoint S → ι → ℂ
```

### 2. ArithCoh.Archimedean.coordinateEvaluation_apply

```lean
@ArithCoh.Archimedean.coordinateEvaluation_apply : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S) (x : ArithCoh.Archimedean.AffineComplexPoint S) (i : ι),
  ArithCoh.Archimedean.coordinateEvaluation v x i = x.toAlgHom (v i)
```

### 3. ArithCoh.Archimedean.generator_aeval_surjective

```lean
@ArithCoh.Archimedean.generator_aeval_surjective : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S), Algebra.adjoin ℂ (Set.range v) = ⊤ → Function.Surjective ⇑(MvPolynomial.aeval v)
```

### 4. ArithCoh.Archimedean.generatorKernelZeroSet

```lean
@ArithCoh.Archimedean.generatorKernelZeroSet : {S : Type u_1} →
  {ι : Type u_2} → [inst : CommRing S] → [Algebra ℂ S] → (ι → S) → Set (ι → ℂ)
```

### 5. ArithCoh.Archimedean.GeneratorKernelZeroLocus

```lean
@ArithCoh.Archimedean.GeneratorKernelZeroLocus : {S : Type u_1} →
  {ι : Type u_2} → [inst : CommRing S] → [Algebra ℂ S] → (ι → S) → Type u_2
```

### 6. ArithCoh.Archimedean.eval_coordinateEvaluation

```lean
@ArithCoh.Archimedean.eval_coordinateEvaluation : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S) (x : ArithCoh.Archimedean.AffineComplexPoint S) (p : MvPolynomial ι ℂ),
  (MvPolynomial.eval (ArithCoh.Archimedean.coordinateEvaluation v x)) p = x.toAlgHom ((MvPolynomial.aeval v) p)
```

### 7. ArithCoh.Archimedean.coordinateEvaluation_mem_kernelZeroSet

```lean
@ArithCoh.Archimedean.coordinateEvaluation_mem_kernelZeroSet : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S) (x : ArithCoh.Archimedean.AffineComplexPoint S),
  ArithCoh.Archimedean.coordinateEvaluation v x ∈ ArithCoh.Archimedean.generatorKernelZeroSet v
```

### 8. ArithCoh.Archimedean.generatorToZeroLocus

```lean
@ArithCoh.Archimedean.generatorToZeroLocus : {S : Type u_1} →
  {ι : Type u_2} →
    [inst : CommRing S] →
      [inst_1 : Algebra ℂ S] →
        (v : ι → S) → ArithCoh.Archimedean.AffineComplexPoint S → ArithCoh.Archimedean.GeneratorKernelZeroLocus v
```

### 9. ArithCoh.Archimedean.generatorToZeroLocus_apply

```lean
@ArithCoh.Archimedean.generatorToZeroLocus_apply : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S) (x : ArithCoh.Archimedean.AffineComplexPoint S) (i : ι),
  ↑(ArithCoh.Archimedean.generatorToZeroLocus v x) i = x.toAlgHom (v i)
```

### 10. ArithCoh.Archimedean.generatorKernelZeroLocus_ker

```lean
@ArithCoh.Archimedean.generatorKernelZeroLocus_ker : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S) (z : ArithCoh.Archimedean.GeneratorKernelZeroLocus v),
  RingHom.ker (MvPolynomial.aeval v).toRingHom ≤ RingHom.ker (MvPolynomial.aeval ↑z).toRingHom
```

### 11. ArithCoh.Archimedean.descendAlgebraMap

```lean
@ArithCoh.Archimedean.descendAlgebraMap : {A : Type u_1} →
  {B : Type u_2} →
    [inst : CommRing A] →
      [inst_1 : CommRing B] →
        [inst_2 : Algebra ℂ A] →
          [inst_3 : Algebra ℂ B] →
            (f : A →ₐ[ℂ] B) → (g : A →ₐ[ℂ] ℂ) → Function.Surjective ⇑f → (∀ (p : A), f p = 0 → g p = 0) → B →ₐ[ℂ] ℂ
```

### 12. ArithCoh.Archimedean.descendAlgebraMap_apply

```lean
@ArithCoh.Archimedean.descendAlgebraMap_apply : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A]
  [inst_1 : CommRing B] [inst_2 : Algebra ℂ A] [inst_3 : Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : A →ₐ[ℂ] ℂ)
  (hf : Function.Surjective ⇑f) (hfg : ∀ (p : A), f p = 0 → g p = 0) (p : A),
  (ArithCoh.Archimedean.descendAlgebraMap f g hf hfg) (f p) = g p
```

### 13. ArithCoh.Archimedean.generatorFromZeroLocus

```lean
@ArithCoh.Archimedean.generatorFromZeroLocus : {S : Type u_1} →
  {ι : Type u_2} →
    [inst : CommRing S] →
      [inst_1 : Algebra ℂ S] →
        (v : ι → S) →
          Algebra.adjoin ℂ (Set.range v) = ⊤ →
            ArithCoh.Archimedean.GeneratorKernelZeroLocus v → ArithCoh.Archimedean.AffineComplexPoint S
```

### 14. ArithCoh.Archimedean.generatorFromZeroLocus_aeval

```lean
@ArithCoh.Archimedean.generatorFromZeroLocus_aeval : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S) (hv : Algebra.adjoin ℂ (Set.range v) = ⊤)
  (z : ArithCoh.Archimedean.GeneratorKernelZeroLocus v) (p : MvPolynomial ι ℂ),
  (ArithCoh.Archimedean.generatorFromZeroLocus v hv z).toAlgHom ((MvPolynomial.aeval v) p) = (MvPolynomial.eval ↑z) p
```

### 15. ArithCoh.Archimedean.generatorFromZeroLocus_toZeroLocus

```lean
@ArithCoh.Archimedean.generatorFromZeroLocus_toZeroLocus : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S) (hv : Algebra.adjoin ℂ (Set.range v) = ⊤)
  (x : ArithCoh.Archimedean.AffineComplexPoint S),
  ArithCoh.Archimedean.generatorFromZeroLocus v hv (ArithCoh.Archimedean.generatorToZeroLocus v x) = x
```

### 16. ArithCoh.Archimedean.generatorToZeroLocus_fromZeroLocus

```lean
@ArithCoh.Archimedean.generatorToZeroLocus_fromZeroLocus : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S) (hv : Algebra.adjoin ℂ (Set.range v) = ⊤)
  (z : ArithCoh.Archimedean.GeneratorKernelZeroLocus v),
  ArithCoh.Archimedean.generatorToZeroLocus v (ArithCoh.Archimedean.generatorFromZeroLocus v hv z) = z
```

### 17. ArithCoh.Archimedean.continuous_coordinateEvaluation

```lean
@ArithCoh.Archimedean.continuous_coordinateEvaluation : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S), Continuous (ArithCoh.Archimedean.coordinateEvaluation v)
```

### 18. ArithCoh.Archimedean.continuous_generatorToZeroLocus

```lean
@ArithCoh.Archimedean.continuous_generatorToZeroLocus : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S), Continuous (ArithCoh.Archimedean.generatorToZeroLocus v)
```

### 19. ArithCoh.Archimedean.continuous_generatorFromZeroLocus

```lean
@ArithCoh.Archimedean.continuous_generatorFromZeroLocus : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S) (hv : Algebra.adjoin ℂ (Set.range v) = ⊤),
  Continuous (ArithCoh.Archimedean.generatorFromZeroLocus v hv)
```

### 20. ArithCoh.Archimedean.generatorPointHomeomorph

```lean
@ArithCoh.Archimedean.generatorPointHomeomorph : {S : Type u_1} →
  {ι : Type u_2} →
    [inst : CommRing S] →
      [inst_1 : Algebra ℂ S] →
        (v : ι → S) →
          Algebra.adjoin ℂ (Set.range v) = ⊤ →
            ArithCoh.Archimedean.AffineComplexPoint S ≃ₜ ArithCoh.Archimedean.GeneratorKernelZeroLocus v
```

### 21. ArithCoh.Archimedean.generatorPointHomeomorph_apply

```lean
@ArithCoh.Archimedean.generatorPointHomeomorph_apply : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S) (hv : Algebra.adjoin ℂ (Set.range v) = ⊤)
  (x : ArithCoh.Archimedean.AffineComplexPoint S) (i : ι),
  ↑((ArithCoh.Archimedean.generatorPointHomeomorph v hv) x) i = x.toAlgHom (v i)
```

### 22. ArithCoh.Archimedean.generatorKernelZeroSet_isClosed

```lean
@ArithCoh.Archimedean.generatorKernelZeroSet_isClosed : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S), IsClosed (ArithCoh.Archimedean.generatorKernelZeroSet v)
```

### 23. ArithCoh.Archimedean.coordinateEvaluation_isClosedEmbedding

```lean
@ArithCoh.Archimedean.coordinateEvaluation_isClosedEmbedding : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S),
  Algebra.adjoin ℂ (Set.range v) = ⊤ → Topology.IsClosedEmbedding (ArithCoh.Archimedean.coordinateEvaluation v)
```

### 24. ArithCoh.Archimedean.unitCoordinatePolydisk_isCompact

```lean
ArithCoh.Archimedean.unitCoordinatePolydisk_isCompact : ∀ (ι : Type u_1), IsCompact {z | ∀ (i : ι), ‖z i‖ ≤ 1}
```

### 25. ArithCoh.Archimedean.boundedGeneratorCoordinates_isCompact

```lean
@ArithCoh.Archimedean.boundedGeneratorCoordinates_isCompact : ∀ {S : Type u_1} {ι : Type u_2} [inst : CommRing S]
  [inst_1 : Algebra ℂ S] (v : ι → S),
  Algebra.adjoin ℂ (Set.range v) = ⊤ → IsCompact {x | ∀ (i : ι), ‖x.toAlgHom (v i)‖ ≤ 1}
```

### 26. ArithCoh.Archimedean.AffineComplexPoint.continuous_iff

```lean
@ArithCoh.Archimedean.AffineComplexPoint.continuous_iff : ∀ {S : Type u_1} [inst : CommRing S] [inst_1 : Algebra ℂ S]
  {X : Type u_2} [inst_2 : TopologicalSpace X] (f : X → ArithCoh.Archimedean.AffineComplexPoint S),
  Continuous f ↔ ∀ (s : S), Continuous fun x => (f x).toAlgHom s
```

### 27. ArithCoh.Archimedean.AffineComplexPoint.continuous_eval

```lean
@ArithCoh.Archimedean.AffineComplexPoint.continuous_eval : ∀ {S : Type u_1} [inst : CommRing S] [inst_1 : Algebra ℂ S]
  (s : S), Continuous fun x => x.toAlgHom s
```

### 28. Algebra.adjoin_range_eq_range_aeval

```lean
Algebra.adjoin_range_eq_range_aeval : ∀ (R : Type u_1) {S₁ : Type u_2} {σ : Type u_3} [inst : CommSemiring R]
  [inst_1 : CommSemiring S₁] [inst_2 : Algebra R S₁] (f : σ → S₁),
  Algebra.adjoin R (Set.range f) = (MvPolynomial.aeval f).range
```

### 29. AlgHom.range_eq_top

```lean
@AlgHom.range_eq_top : ∀ {R : Type u_1} {A : Type u_2} {B : Type u_3} [inst : CommSemiring R] [inst_1 : Semiring A]
  [inst_2 : Algebra R A] [inst_3 : Semiring B] [inst_4 : Algebra R B] (f : A →ₐ[R] B),
  f.range = ⊤ ↔ Function.Surjective ⇑f
```

### 30. AlgHom.liftOfSurjective

```lean
@AlgHom.liftOfSurjective : {R : Type u_1} →
  {A : Type u_2} →
    {B : Type u_3} →
      {C : Type u_4} →
        [inst : CommRing R] →
          [inst_1 : CommRing A] →
            [inst_2 : CommRing B] →
              [inst_3 : CommRing C] →
                [inst_4 : Algebra R A] →
                  [inst_5 : Algebra R B] →
                    [inst_6 : Algebra R C] →
                      (f : A →ₐ[R] B) →
                        Function.Surjective ⇑f →
                          (g : A →ₐ[R] C) → RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom → B →ₐ[R] C
```

### 31. AlgHom.liftOfSurjective_apply

```lean
@AlgHom.liftOfSurjective_apply : ∀ {R : Type u_1} {A : Type u_2} {B : Type u_3} {C : Type u_4} [inst : CommRing R]
  [inst_1 : CommRing A] [inst_2 : CommRing B] [inst_3 : CommRing C] [inst_4 : Algebra R A] [inst_5 : Algebra R B]
  [inst_6 : Algebra R C] (f : A →ₐ[R] B) (hf : Function.Surjective ⇑f) (g : A →ₐ[R] C)
  (H : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom) (x : A), (f.liftOfSurjective hf g H) (f x) = g x
```

### 32. MvPolynomial.comp_aeval_apply

```lean
@MvPolynomial.comp_aeval_apply : ∀ {R : Type u_1} {S₁ : Type u_2} {σ : Type u_3} [inst : CommSemiring R]
  [inst_1 : CommSemiring S₁] [inst_2 : Algebra R S₁] (f : σ → S₁) {B : Type u_4} [inst_3 : CommSemiring B]
  [inst_4 : Algebra R B] (φ : S₁ →ₐ[R] B) (p : MvPolynomial σ R),
  φ ((MvPolynomial.aeval f) p) = (MvPolynomial.aeval fun i => φ (f i)) p
```

### 33. MvPolynomial.continuous_eval

```lean
@MvPolynomial.continuous_eval : ∀ {X : Type u_1} {σ : Type u_2} [inst : TopologicalSpace X] [inst_1 : CommSemiring X]
  [IsTopologicalSemiring X] (p : MvPolynomial σ X), Continuous fun x => (MvPolynomial.eval x) p
```

### 34. isClosed_biInter

```lean
@isClosed_biInter : ∀ {X : Type u_1} {α : Type u_2} [inst : TopologicalSpace X] {s : Set α} {f : α → Set X},
  (∀ i ∈ s, IsClosed (f i)) → IsClosed (⋂ i ∈ s, f i)
```

### 35. isClosed_eq

```lean
@isClosed_eq : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y] [T2Space X]
  {f g : Y → X}, Continuous f → Continuous g → IsClosed {y | f y = g y}
```

### 36. Homeomorph.isClosedEmbedding

```lean
@Homeomorph.isClosedEmbedding : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] (h : X ≃ₜ Y), Topology.IsClosedEmbedding ⇑h
```

### 37. IsClosed.isClosedEmbedding_subtypeVal

```lean
@IsClosed.isClosedEmbedding_subtypeVal : ∀ {X : Type u_1} [inst : TopologicalSpace X] {s : Set X},
  IsClosed s → Topology.IsClosedEmbedding Subtype.val
```

### 38. isCompact_pi_infinite

```lean
@isCompact_pi_infinite : ∀ {ι : Type u_1} {X : ι → Type u_2} [inst : (i : ι) → TopologicalSpace (X i)]
  {s : (i : ι) → Set (X i)}, (∀ (i : ι), IsCompact (s i)) → IsCompact {x | ∀ (i : ι), x i ∈ s i}
```

### 39. isCompact_closedBall

```lean
@isCompact_closedBall : ∀ {α : Type u_1} {inst : PseudoMetricSpace α} [self : ProperSpace α] (x : α) (r : ℝ),
  IsCompact (Metric.closedBall x r)
```

Named axiom-closure target: `ProperSpace.isCompact_closedBall`.

### 40. Topology.IsClosedEmbedding.isCompact_preimage

```lean
@Topology.IsClosedEmbedding.isCompact_preimage : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] {f : X → Y},
  Topology.IsClosedEmbedding f → ∀ {K : Set Y}, IsCompact K → IsCompact (f ⁻¹' K)
```

## Appendix B: exact actual-fibre audit type displays

Source log: `20261006T222522.229785Z-f17e65e1849049c69ed0ff1087511b55-actual_audit.log`.

### 1. ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation

```lean
@ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation : {K : Type} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) →
        (σ : K →+* ℂ) →
          (i : Fin (C.dimension + 1)) →
            ArithCoh.Archimedean.AffineSchemePoint (ArithCoh.Archimedean.complexFibreMap C σ)
                (ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i) →
              Fin (C.dimension + 1) → ℂ
```

### 2. ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_apply

```lean
@ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_apply : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (i : Fin (C.dimension + 1))
  (p :
    ArithCoh.Archimedean.AffineSchemePoint (ArithCoh.Archimedean.complexFibreMap C σ)
      (ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i))
  (j : Fin (C.dimension + 1)),
  ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation C σ i p j =
    ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation (ArithCoh.Archimedean.complexFibreMap C σ) p
      (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i j)
```

### 3. ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_eq_coordinateEvaluation

```lean
@ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_eq_coordinateEvaluation : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)),
  ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation C σ i =
    ArithCoh.Archimedean.coordinateEvaluation (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i) ∘
      ⇑(ArithCoh.Archimedean.AffineSchemePoint.homeomorphAffineComplexPoint (ArithCoh.Archimedean.complexFibreMap C σ)
          ⋯)
```

### 4. ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_isClosedEmbedding

```lean
@ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_isClosedEmbedding : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)),
  Topology.IsClosedEmbedding (ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation C σ i)
```

### 5. ArithCoh.Archimedean.complexFibreCurveBoundedCoordinates_isCompact

```lean
@ArithCoh.Archimedean.complexFibreCurveBoundedCoordinates_isCompact : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)),
  IsCompact
    {p |
      ∀ (j : Fin (C.dimension + 1)),
        ‖ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation (ArithCoh.Archimedean.complexFibreMap C σ) p
              (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i j)‖ ≤
          1}
```

### 6. ArithCoh.Archimedean.complexFibreCurveBoundedCoordinates_image_isCompact

```lean
@ArithCoh.Archimedean.complexFibreCurveBoundedCoordinates_image_isCompact : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)),
  IsCompact
    (ArithCoh.Archimedean.ComplexFibreAffinePoint.toComplexRationalPoint C σ
        (ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i) ''
      {p |
        ∀ (j : Fin (C.dimension + 1)),
          ‖ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation (ArithCoh.Archimedean.complexFibreMap C σ) p
                (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i j)‖ ≤
            1})
```

### 7. ArithCoh.Archimedean.affineSectionAlgebra

```lean
@ArithCoh.Archimedean.affineSectionAlgebra : {X : AlgebraicGeometry.Scheme} →
  (X ⟶ AlgebraicGeometry.Spec { carrier := ℂ, commRing := Complex.commRing }) →
    (U : X.Opens) → Algebra ℂ ↑(X.presheaf.obj (Opposite.op U))
```

### 8. ArithCoh.Archimedean.complexFibreCurveCoordinateSection_adjoin_top

```lean
@ArithCoh.Archimedean.complexFibreCurveCoordinateSection_adjoin_top : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)),
  Algebra.adjoin ℂ (Set.range (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i)) = ⊤
```

### 9. ArithCoh.Archimedean.complexFibreCurveChart_isAffineOpen

```lean
@ArithCoh.Archimedean.complexFibreCurveChart_isAffineOpen : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (i : Fin (C.dimension + 1)),
  AlgebraicGeometry.IsAffineOpen (ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i)
```

### 10. ArithCoh.Archimedean.AffineSchemePoint.homeomorphAffineComplexPoint

```lean
@ArithCoh.Archimedean.AffineSchemePoint.homeomorphAffineComplexPoint : {X : AlgebraicGeometry.Scheme} →
  (f : X ⟶ AlgebraicGeometry.Spec { carrier := ℂ, commRing := Complex.commRing }) →
    {U : X.Opens} →
      AlgebraicGeometry.IsAffineOpen U →
        ArithCoh.Archimedean.AffineSchemePoint f U ≃ₜ ArithCoh.Archimedean.AffineSectionComplexPoint f U
```

### 11. ArithCoh.Archimedean.AffineSchemePoint.toAffineComplexPoint_apply

```lean
@ArithCoh.Archimedean.AffineSchemePoint.toAffineComplexPoint_apply : ∀ {X : AlgebraicGeometry.Scheme}
  (f : X ⟶ AlgebraicGeometry.Spec { carrier := ℂ, commRing := Complex.commRing }) {U : X.Opens}
  (hU : AlgebraicGeometry.IsAffineOpen U) (p : ArithCoh.Archimedean.AffineSchemePoint f U)
  (s : ↑(X.presheaf.obj (Opposite.op U))),
  (ArithCoh.Archimedean.AffineSchemePoint.toAffineComplexPoint f hU p).toAlgHom s =
    ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation f p s
```

### 12. ArithCoh.Archimedean.complexRationalPointTopology

```lean
@ArithCoh.Archimedean.complexRationalPointTopology : {K : Type} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) →
        (σ : K →+* ℂ) → TopologicalSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)
```

### 13. ArithCoh.Archimedean.ComplexFibreAffinePoint.continuous_toComplexRationalPoint

```lean
@ArithCoh.Archimedean.ComplexFibreAffinePoint.continuous_toComplexRationalPoint : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (ArithCoh.Archimedean.complexFibre C σ).Opens),
  AlgebraicGeometry.IsAffineOpen U →
    Continuous (ArithCoh.Archimedean.ComplexFibreAffinePoint.toComplexRationalPoint C σ U)
```

