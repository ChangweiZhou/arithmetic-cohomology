import RequestProject.DRR.Divisor.OriginalTwoOrderConnectingTorsionReduction

/-!
# DRR Round 29 — unrun leaf-by-leaf bisection audit (no compilation)

All names below refer to ACTUAL original finite E/F and F/E Cartier
S6 insertion complexes and the genuine O_K-linear Snake connecting
homomorphism of the double-kernel exact sequence.

New source frontier:
- R29a strictify the R24 genuine two-order finite ambient-model
  comparison RELATIVE to its actual finite double-kernel source
  inclusion, in BOTH degrees, via its original homotopy;
- R29b descend the resulting strict degree-zero square through the
  TRUE R26 integral ExactRow surjection to an actual integral
  two-order quotient-linear map, with full degree-zero square;
- R29c prove genuine Snake connecting NATURALITY for strict maps
  of finite-projective ExactTwoTerm complexes, specializing it to
  the original E/F vs F/E finite double kernel without assuming
  H1=0 or suppressing any integer torsion;
- R29d show the discrepancy between that STRICT induced total
  quotient map and the R28 FORCED theta/geometric order transition
  vanishes exactly on ker(delta), i.e. im(H0 ambient -> H0 quotient);
- R29e construct its unique O_K-linear descent to
  H0(Q_EF)/ker(delta) ≅ im(delta) ⊆ H1(original double kernel),
  with exact pointwise formula and zero-iff full compatibility;
- R29f prove the target is torsion-free by the ORIGINAL geometric
  finite-flat H0 projectivity, so the discrepancy annihilates
  the torsion part of the genuine connecting image.
  Hence only its NON-TORSION image can obstruct equality.
  Global agreement is proved CONDITIONALLY if the entire image
  of delta is torsion; this condition is NOT imposed in DRR.

REMAINING OPEN after R29:
- calculate (or show zero) the specific non-torsion connecting-image
  discrepancy from the original upper-right extension blocks;
- prove the strict quotient transition is the exact geometric
  filtered quotient comparison on ALL supported factors;
- calculate its ACTUAL integral determinant relative to both real
  supported exact rows and the original graded/Koszul
  quotient-factor permutation;
- prove equality of both original PUBLISHED nonacyclic
  arithmeticTwoStageInsertion maps under genuine source/order swaps;
- D1 universal moving or vertical support, D3–D6 analytical/numerical
  inputs, D7 typechecking/CI and global canonical CUBE/VAR.

These probes are SOURCE TEXT ONLY. NONE WERE EXECUTED:
no Lean compile, no axiom printing, no CI.
-/

#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictAmbientFiniteComparison
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictAmbientFiniteComparison_homotopy
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictAmbientFiniteComparison_isQuasiIso
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictAmbientFiniteComparison_kernelSquare
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictSplitQuotientMap
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictFiniteQuotient_kernel_zero
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictSplitQuotientMap_square
#print axioms ArithCoh.DRR.InsertionMaps.ExactTwoTerm.connecting_natural_of_strict_squares
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictSplitQuotientChainMap
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictFiniteTotalConnecting_naturality
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictSplitQuotientChainSquare
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderTransitions_agree_on_ambient_H0
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderTransitionDifference_kills_connectingKernel
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderConnectingObstructionMap
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderConnectingObstructionEquiv
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderConnectingObstructionMap_projection
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderConnectingImageDefect
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderTransitionDifference_fromConnecting
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderConnectingImageDefect_zero_iff
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderConnectingImageDefect_torsion_zero
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderConnectingImageDefect_zero_of_torsion
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderFullQuotientAgreement_of_torsionConnectingImage
