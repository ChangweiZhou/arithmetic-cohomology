import RequestProject.DRR.Divisor.OriginalTwoOrderStrictForcedDeterminantLattice

/-!
# DRR Round 31 — UNEXECUTED square-zero integral determinant audit

The source path now contains actual Lean candidates for:
1. the PINNED FIELD linear algebra theorem
   det_K(id+s)=1 when s²=0, by factoring s through its
   IMAGE and using `Matrix.det_one_add_mul_comm`;
2. the exact R→K base-change of a square-zero map,
   retaining s_K²=0 without assuming M is free over R;
3. identification of Steinitz `baseChangeEquiv (id+s)`
   with the actual field-linear id+s_K;
4. the determinantScalar=1 theorem in the REAL
   `IntegralDeterminantData.basis` coordinates;
5. the canonical original concentrated
   H0_S6(Q_EF) to original H0_S6(Q_EF) equivalence,
   and its PULLED BACK exact original determinant lattice;
6. specialization to the concrete R30
   `originalTwoOrderIntegralQuotientShearEquiv`,
   source square-zero correction on H0(Q_EF);
7. literal identity of the actual induced original
   O_K-linear determinant LATTICE automorphism;
8. forced geometric quotient target basis transport by
   original `IntegralDeterminantData.pullback`,
   with no additional scalar or basis assumption;
9. equality of the strict and forced original E/F→F/E
   generic determinantScalar after choosing the SAME
   genuine forced-transported target basis;
10. both normalized scalar values equal ONE;
11. equality of the resulting actual original integral
    determinant-lattice maps, not only Picard classes.

**Remaining mathematical D2 work after R31:**
- transport this normalized equality to the separately
  chosen ORIGINAL F/E total quotient determinant datum
  and its geometric Q_EF↔Q_FE cokernel comparison, with
  explicit basis-rank casts, not an unproved basis equality;
- attach the common total quotient determinant line map
  to BOTH original supported E/F and F/E finite-flat
  short exact row determinant maps;
- calculate the exact GRADED quotient-factor/Koszul
  permutation with the original nonacyclic extension
  blocks and actual source/model homotopies;
- deduce equality of BOTH originally published
  arithmeticTwoStageInsertion maps, then integral
  CUBE/VAR, D1, D3–D6 and geometric base change.
- Typecheck/repair and kernel certification remain
  D7, which is DEFERRED by no-compilation instruction.

ALL #print commands below are intentionally UNEXECUTED.
These modules are uncompiled source candidates, not
accepted Lean proofs. No CI or full build was run.
-/

#print axioms ArithCoh.SerreLambda.squareZero_det_one_add
#print axioms ArithCoh.SerreLambda.baseChange_squareZero
#print axioms ArithCoh.SerreLambda.baseChangeEquiv_one_add_shear
#print axioms ArithCoh.SerreLambda.determinantScalar_one_add_squareZero
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedConcentratedH0Equiv
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedConcentratedDetData
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedConcentratedDetData_lattice
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderSquareZeroDeterminantScalar_one
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderSquareZeroDeterminantLatticeMap
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderSquareZeroDeterminantLatticeMap_refl
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderForcedTargetDetData
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderForcedTargetDetData_lattice
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictVsForcedDeterminantScalar
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictNormalizedDeterminantScalar_one
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictDeterminantLatticeEquiv
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderForcedDeterminantLatticeEquiv
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictForcedDeterminantLattice_agree
