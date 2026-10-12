# Mumford/DRR: intrinsic original conormal determinant and adjunction bridge

**October 12, 2026, fourth source-only iteration.** All changes are on the
pre-existing `codex/mumford-branch`; no branch was created, and no Lean,
Lake, GitHub Actions or axiom audit was run by this iteration.

## Updated checked frontier from intervening branch commits

The repository now includes successful **separately executed** exact-source
producer/audit receipts for
`OriginalAffineConormalDifferentialFormula`,
`OriginalAffineKaehlerProjectionFormula`, and the original
`OriginalAffineConormalCokernel` /
`OriginalGlobalConormalCokernel`. See
`verification/original-conormal-formula-checked-20261012/STATUS.md`,
`verification/original-projection-formula-checked-20261012/STATUS.md`,
and `verification/original-conormal-cokernels-checked-20261012/STATUS.md`.
Thus the actual original sheaf sequence is now *checked right-exact*.
That fact is NOT left injectivity on singular fibres or derived adjunction.

## New original geometric producers (NOT checked)

1. **`RelativeCanonical/ArithmeticConormalIntrinsicExterior.lean`.**
   On a genuine rank-`c` locally free module sheaf `F` with
   derived finite free-frame atlas, define the intrinsic determinant
   `D(F)` by sheafifying the original presheaf `W ↦ ⋀^c Γ(F,W)`.
   The actual frames induce a canonical sheaf iso
   `D(F) ≅ determinantLine(U,frames)`.
   The coefficient morphism is `determinantFrame` of the **original**
   section basis. Restriction is proved via
   `topExteriorBasisCoordinate_naturality`; overlaps via the ACTUAL
   `frameTransitionMatrix` and its determinant. Specialization yields
   `arithmeticConormalIntrinsicExteriorIso C` for
   `F=immersionConormalSheaf C.embedding`. No abstract stand-in for
   `I/I²` is introduced.

2. **`RelativeCanonical/ArithmeticConormalIntrinsicAtlasCoherence.lean`.**
   Two independently chosen atlases of the *same* original conormal
   sheaf are compared through **one** intrinsic exterior sheaf. The
   inverse--forward maps satisfy literal identity, triple composition,
   and inverse equations in the actual category `C.X.Modules`.
   This is stronger than equality in a Picard group and eliminates the
   auxiliary regular-equation **atlas-choice** ambiguity (but does not
   compare different closed embeddings).

3. **`RelativeCanonical/ArithmeticConormalIntrinsicNormalization.lean`.**
   After the real sheafification unit, the global comparison's chart
   coefficient is the original determinant of the original top
   exterior section. The ordered wedge of the original conormal
   equation basis maps to **exactly 1**, not an unspecified unit.
   This fixes the conormal sign/scalar normalization at the map level.

4. **`RelativeCanonical/ArithmeticAdjunctionActualTopDifferentials.lean`.**
   Uses the already constructed
   `Projective.projectiveTopDifferentialsIsoTwist` (whose signed
   original projective-coordinate normalization is proved separately)
   to identify the ORIGINAL ambient top Kähler differential sheaf
   with `Projective.omegaPN`.
   Pulling that actual isomorphism along `C.embedding`, then tensoring
   with the existing global normal determinant, produces a sheaf iso

   ```
   sheafTensor (arithmeticNormalDeterminant C)
     ((pullback C.embedding).obj ((structureMap O_K N).topDifferentials N))
       ≅ omegaAdj C
   ```

   The same file connects the **intrinsic** conormal top-wedge sheaf
   to the existing two global evaluation maps against the normal
   determinant, in BOTH orders; the inverse determinant is not an
   independently chosen line.

5. **`Verification/ArithmeticIntrinsicConormalAdjunctionAudit.lean`.**
   Focused original-geometry `#check` and `#print axioms` endpoints,
   **staged but intentionally not executed**.

## Exact remaining mathematical gates

**(a)** The sheafified conormal top wedge is intrinsic to the *given*
closed embedding `i : X ↪ P^N`. Its normal inverse and actual
ambient top Kähler sheaf now supply a completely specified embedded
adjunction candidate. Still needed: identify this same line with the
**intrinsic Grothendieck relative dualizing sheaf** of the original
proper flat LCI curve, and prove independence of the chosen projective
embedding via the genuine relative fundamental class and trace.
In particular, do not infer this just from right exactness of Kähler
differentials: the derived cotangent complex is essential on nodes.

**(b)** Map that original globally identified dualizing line into the
original S4/S6 determinant-of-cohomology and the *native* finite-flat
norm/Deligne construction. Establish actual functoriality and
presentation independence, not just rank or Picard class.

**(c)** Construct ONE genuine canonical smooth generic Mumford section
of the original determinant/double Deligne ratio. Compute the local
orders of that same section at finite primes from the original nodal
and nonregular lci geometry; only then instantiate the already
available `MumfordIntegralNodeDescent` and the original Noether ledger.

**(d)** Prove the actual Serre trace/analytic oriented integral
comparison and Quillen/Deligne metric isometry for this very same
canonical generic map, including all constants. Only after the
infinite defect is proved zero is the arithmetic degree identity
unconditional.

**Proof-status boundary:** The new five source files above are
UNCOMPILED CANDIDATES. Their syntactic absence of `sorry`/`axiom`
is not kernel verification. The older original global conormal
right-exactness has its OWN separately archived successful receipts;
do not transfer that status to these new exterior/adjunction files.
