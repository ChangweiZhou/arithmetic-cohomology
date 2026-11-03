module

public import RequestProject.Mumford.DeterminantIdealScalarExtension
public import RequestProject.SerreLambda.IntegralDeterminantLineMaps
public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport

/-!
# EXACT scalar localization of the original S6 determinant data

This is the missing integral determinant-span calculation on the
ORIGINAL S6 generic vector space, with the SAME ORIGINAL reference
basis. It is not a Picard class or a new determinant line.

Let R be the original arithmetic base, K its original generic
field, S a scalar extension of R inside K (notably R_v at a height
one prime), and M the ORIGINAL finite Cartier-divisor H0 module.

The original S6 determinant data p contains a fixed K-basis
  p.basis : Basis (Fin p.rank) K (K tensor_R M)
and an invertible R-submodule p.lattice of K satisfying the
EXACT equality
  p.lattice = detIdeal p.basis (canLattice R K M).

This module proves that after extending the ORIGINAL canonical
lattice by S inside the SAME generic vector space, its determinant
ideal is exactly the S-span of the ORIGINAL p.lattice:

  detIdeal_(S) p.basis (span_S (canLattice_R M))
      = span_S p.lattice.

The proof is the pre-existing `detIdeal_scalarExtension`
specialized to the ACTUAL S6 `lattice_eq`; there is no supplied
fractional lattice comparison.

It also transports the local S-lattice along any ACTUAL K-linear
generic-module equivalence, with two distinct normalizations:

* if the ORIGINAL basis is transported with the module, the
  determinant ideal is LITERALLY unchanged;
* if the target uses a different fixed reference basis, the exact
  nonzero determinantScalar is retained as a principal factor
  instead of incorrectly declaring an identity.

This settles the SAME-GENERIC-SPACE determinant-span portion of
G1.8 at source level. Applying it to the true local
Frac(R_v) generic module still requires the field-semi-linear
base-change comparison and its reference-basis normalization.
The localized positive norm map must then be proved to agree
with the original Q2/Q1 ratio as an integral map.

Originally uncompiled source candidates; checked on 2026-10-14 after removing
the redundant `Module S (K ⊗[R] M)` / scalar-tower variables (they created an
instance diamond with the canonical left action) and fixing explicit
arguments of `originalS6MappedLocalCanonicalLattice`.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

open ArithCoh.DRR ArithCoh.SerreLambda

section CanonicalLatticeScalarExtension

variable {R S K M : Type*}
  [CommRing R] [CommRing S] [Field K]
  [Algebra R S] [Algebra R K] [Algebra S K]
  [IsScalarTower R S K]
  [AddCommGroup M] [Module R M]

/-- The actual scalar-extended ORIGINAL S6 H0 canonical lattice,
on its ORIGINAL K-generic module, rather than on a newly chosen
rank-equal free module. -/
def originalS6ScalarExtendedCanonicalLattice :
    Submodule S (K ⊗[R] M) :=
  Submodule.span S (canLattice R K M : Set (K ⊗[R] M))

/-- The original S6 fractional determinant ideal, localized by
extension of scalars to S *inside K*. This exact submodule is the
target of the local norm-lattice comparison. -/
def originalS6ScalarExtendedDeterminantLattice
    (p : IntegralDeterminantData R K M) : Submodule S K :=
  Submodule.span S ((p.lattice : Submodule R K) : Set K)

/-- **G1.8 exact determinant-span equality.** On the SAME original
K-generic H0 module and with the fixed ORIGINAL S6 basis, the
determinant ideal of the actual extended canonical lattice equals
precisely the scalar extension of the original S6 ideal.

No generic basis or scalar is chosen by this proof. -/
theorem originalS6DetIdeal_scalarExtended
    (p : IntegralDeterminantData R K M) :
    detIdeal p.basis
        (originalS6ScalarExtendedCanonicalLattice (R := R) (S := S) (K := K) (M := M)) =
      originalS6ScalarExtendedDeterminantLattice (S := S) p := by
  unfold originalS6ScalarExtendedCanonicalLattice
    originalS6ScalarExtendedDeterminantLattice
  rw [detIdeal_scalarExtension]
  rw [p.lattice_eq]

end CanonicalLatticeScalarExtension

section FixedGenericBasisTransport

variable {R S K M W : Type*}
  [CommRing R] [CommRing S] [Field K]
  [Algebra R S] [Algebra R K] [Algebra S K]
  [IsScalarTower R S K]
  [AddCommGroup M] [Module R M]
  [AddCommGroup W] [Module K W] [Module S W]
  [IsScalarTower S K W]

variable (p : IntegralDeterminantData R K M)
  (e : (K ⊗[R] M) ≃ₗ[K] W)

/-- The actual local lattice in the target generic module:
the original S6 canonical lattice is first extended to S and
then pushed along the given genuine K-linear equivalence. -/
def originalS6MappedLocalCanonicalLattice : Submodule S W :=
  (originalS6ScalarExtendedCanonicalLattice
    (R := R) (S := S) (K := K) (M := M)).map
      (e.toLinearMap.restrictScalars S)

/-- If the generic basis moves WITH the original H0 module, the
local determinant ideal is exactly the ORIGINAL S6 local lattice,
not merely principal-equivalent to it. -/
theorem originalS6MappedDetIdeal_transportedBasis :
    detIdeal (p.basis.map e)
      (originalS6MappedLocalCanonicalLattice (R := R) (S := S) (K := K) (M := M) e) =
        originalS6ScalarExtendedDeterminantLattice (S := S) p := by
  unfold originalS6MappedLocalCanonicalLattice
  rw [detIdeal_map_basis]
  exact originalS6DetIdeal_scalarExtended (S := S) p

/-- With a DIFFERENT fixed local reference basis c, the exact
normalizing determinant scalar is visible. This is the missing
coordinate factor that must not be suppressed when matching
the locally chosen B_v-frame and the original S6 global basis. -/
theorem originalS6MappedDetIdeal_normalized
    (c : Module.Basis (Fin p.rank) K W) :
    detIdeal c
      (originalS6MappedLocalCanonicalLattice (R := R) (S := S) (K := K) (M := M) e) =
      Submodule.span S {determinantScalar p.basis c e} *
        originalS6ScalarExtendedDeterminantLattice (S := S) p := by
  unfold originalS6MappedLocalCanonicalLattice
  rw [detIdeal_map_normalized]
  rw [originalS6DetIdeal_scalarExtended (S := S) p]

end FixedGenericBasisTransport

end ArithCoh.Mumford.OriginalS6Divisor
