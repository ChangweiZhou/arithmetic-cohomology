module

public import RequestProject.DRR.Divisor.OriginalTwoOrderStrictForcedDeterminantScalar
public import RequestProject.SerreLambda.IntegralDeterminantLineMaps

/-!
# DRR R31 — equality of ACTUAL original strict/forced integral quotient determinant maps

The forced geometric E/F↔F/E quotient equivalence and the independently
constructed strict finite-projective quotient equivalence are different
R-linear maps on H0_S6(Q_EF). The R30 difference is a square-zero shear
and may be nonzero on the non-torsion connecting image.

R31 has now proved in source that the GENERIC-FIBRE determinant
scalars of these two maps coincide in the SAME ACTUAL E/F source
`IntegralDeterminantData` basis and the same FORCED transported
F/E target basis. The scalar of each is exactly 1 after normalizing
the target basis by the actual forced original quotient equivalence.

Here we construct the two TRUE `O_K`-LINEAR determinant-lattice
equivalences, using the PREEXISTING
`integralDeterminantEquiv` and exactly the original
`canLattice_map_baseChangeEquiv` proof for each
independent integral quotient equivalence. They land in
the SAME LITERAL original target determinant lattice
`originalTwoOrderForcedTargetDetData.lattice`.

The generic scalar equality is promoted to an equality of these
ACTUAL integral determinant-lattice maps, pointwise on every
lattice element, not merely their Picard classes or degrees.

This resolves the strict-vs-forced QUOTIENT DETERMINANT defect
without proving the possibly nonzero non-torsion Snake obstruction
Omega vanishes. The independent original F/E determinant datum
and both original finite-flat supported quotient ROW determinant
comparisons, their graded/Koszul factor permutation and
published two-stage insertion equality remain separate D2 leaves.

Uncompiled Lean source only. No axioms/CI executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SerreLambda
open ArithCoh.DRR.InsertionMaps
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The genuine R-linear determinant-lattice map for the
STRICT finite quotient order transition: it uses the true
generic-fibre map and its actual lattice preservation,
not a made-up scalar. -/
def originalTwoOrderStrictDeterminantLatticeEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let p := originalDoubleSupportedConcentratedDetData C E F N hN
    let q := originalTwoOrderForcedTargetDetData C E F N hN
    p.lattice ≃ₗ[𝓞 K] q.lattice := by
  let P := TwoTermH0 (ExtensionModel.quotientDifferential
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N)))
  let Q := TwoTermH0 (ExtensionModel.quotientDifferential
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C F E N)))
  let p := originalDoubleSupportedConcentratedDetData C E F N hN
  let q := originalTwoOrderForcedTargetDetData C E F N hN
  let e := originalTwoOrderStrictFiniteQuotientEquiv C E F N hN
  haveI : Module.Finite (𝓞 K) P := by
    haveI := originalDoubleSupportedS6H0_finite C E F N hN
    exact Module.Finite.equiv
      (originalDoubleSupportedConcentratedH0Equiv C E F N).symm
  rw [p.lattice_eq, q.lattice_eq]
  exact integralDeterminantEquiv p.basis q.basis
    (baseChangeEquiv (K := K) e)
    (canLattice (𝓞 K) K P) (canLattice (𝓞 K) K Q)
    (canLattice_map_baseChangeEquiv (K := K) e)

/-- The corresponding genuine R-linear determinant-lattice map
for the FORCED theta/geometric cokernel order transition,
normalized with the SAME exact original source and target
integral determinant data as the strict one. -/
def originalTwoOrderForcedDeterminantLatticeEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let p := originalDoubleSupportedConcentratedDetData C E F N hN
    let q := originalTwoOrderForcedTargetDetData C E F N hN
    p.lattice ≃ₗ[𝓞 K] q.lattice := by
  let P := TwoTermH0 (ExtensionModel.quotientDifferential
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N)))
  let Q := TwoTermH0 (ExtensionModel.quotientDifferential
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C F E N)))
  let p := originalDoubleSupportedConcentratedDetData C E F N hN
  let q := originalTwoOrderForcedTargetDetData C E F N hN
  let e := originalTwoOrderForcedConcentratedH0Equiv C E F N hN
  haveI : Module.Finite (𝓞 K) P := by
    haveI := originalDoubleSupportedS6H0_finite C E F N hN
    exact Module.Finite.equiv
      (originalDoubleSupportedConcentratedH0Equiv C E F N).symm
  rw [p.lattice_eq, q.lattice_eq]
  exact integralDeterminantEquiv p.basis q.basis
    (baseChangeEquiv (K := K) e)
    (canLattice (𝓞 K) K P) (canLattice (𝓞 K) K Q)
    (canLattice_map_baseChangeEquiv (K := K) e)

/-- The ORIGINAL strict and FORCED quotient transitions induce
LITERALLY THE SAME integral determinant-lattice equivalence.

This is the actual finite-projective O_K determinant comparison
needed for the later true graded E/F-vs-F/E exchange:
  - it does NOT assume Omega=0;
  - it does NOT assert equality of the underlying quotient maps;
  - it does NOT assume global freeness of H0(Q_EF);
  - it is stronger than a Picard-class identity. -/
theorem originalTwoOrderStrictForcedDeterminantLattice_agree
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalTwoOrderStrictDeterminantLatticeEquiv C E F N hN =
      originalTwoOrderForcedDeterminantLatticeEquiv C E F N hN := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  let p := originalDoubleSupportedConcentratedDetData C E F N hN
  let q := originalTwoOrderForcedTargetDetData C E F N hN
  let a := originalTwoOrderStrictFiniteQuotientEquiv C E F N hN
  let b := originalTwoOrderForcedConcentratedH0Equiv C E F N hN
  have h := originalTwoOrderStrictVsForcedDeterminantScalar C E F N hN
  change determinantScalar p.basis q.basis (baseChangeEquiv (K := K) a) *
      (x : K) =
    determinantScalar p.basis q.basis (baseChangeEquiv (K := K) b) *
      (x : K)
  rw [h]

end ArithCoh.DRR.Divisor
