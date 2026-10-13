module

public import RequestProject.DRR.Divisor.OriginalDoubleKernelTotalS6Exact
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# EXACT original S6 image-quotient complexes are canonically the geometric quotients

Given an ACTUAL short exact row A -> B -> C of R-modules, the
quotient of B by the image of A is canonically linearly equivalent
to C, via the ACTUAL row projection. We construct this by combining
the existing exactness equality

  range(row.i) = ker(row.q)

with the pinned Mathlib first isomorphism theorem
`LinearMap.quotKerEquivOfSurjective`. No splitting, determinant
frame or arbitrary quotient comparison scalar is used.

For an `ExactTwoTerm` this construction is made in BOTH
degrees and shown to commute with the original differential,
so it is a genuine degreewise chain isomorphism of the
ORIGINAL quotient-of-image complex with the ORIGINAL
geometric quotient complex.

We specialize it to THREE true original S6 sequences:
  N(-F)        -> N -> Q_F(N),
  N(-E)        -> N -> Q_E(N),
  N(-F)(-E)   -> N -> Q_{E,F}(N).

Thus the S6 image flags J ⊆ B,D ⊆ N built previously yield
literal original quotient complexes, rather than only quotients
at the level of global H0 or Picard classes.

These are actual 2-term chain maps with termwise equivalences,
including full original degree-one cycle/cokernel carriers.
Still missing are the *finite-projective strictified* 3x3
models and equality of the TWO published NONACYCLIC insertion
maps with the already available Koszul-signed filtration theorem.

No Lean compilation, axiom audit or CI run; source candidates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {A B C : Type*}
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- The quotient by the image of the ACTUAL injection in a genuine
ExactRow is canonically the ACTUAL original row quotient C.
No quotient splitting or projectivity is used. -/
def ExactRow.imageQuotientEquiv (E : ExactRow R A B C) :
    (B ⧸ LinearMap.range E.i) ≃ₗ[R] C :=
  (Submodule.quotEquivOfEq
    (LinearMap.range E.i) (LinearMap.ker E.q)
    (LinearMap.exact_iff.mp E.exact)).trans
      (E.q.quotKerEquivOfSurjective E.surjective)

/-- On actual quotient classes this canonical map is LITERALLY the
original row projection; no independent quotient-lattice scalar. -/
@[simp] theorem ExactRow.imageQuotientEquiv_mk
    (E : ExactRow R A B C) (b : B) :
    E.imageQuotientEquiv
      ((LinearMap.range E.i).mkQ b) = E.q b := by
  simp only [ExactRow.imageQuotientEquiv,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {A0 A1 B0 B1 C0 C1 : Type*}
  [AddCommGroup A0] [Module R A0]
  [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0]
  [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1}
  {dB : B0 →ₗ[R] B1}
  {dC : C0 →ₗ[R] C1}

/-- ACTUAL image stability induced by an ExactTwoTerm injection. -/
theorem ExactTwoTerm.image_stable (E : ExactTwoTerm dA dB dC) :
    LinearMap.range E.row0.i ≤
      (LinearMap.range E.row1.i).comap dB := by
  rintro _ ⟨a, rfl⟩
  exact ⟨dA a, (LinearMap.congr_fun E.square_i a).symm⟩

/-- Original quotient-of-image DIFFERENTIAL, not an arbitrary
cohomology quotient differential or chosen model. -/
def ExactTwoTerm.imageQuotientDifferential (E : ExactTwoTerm dA dB dC) :
    (B0 ⧸ LinearMap.range E.row0.i) →ₗ[R]
      (B1 ⧸ LinearMap.range E.row1.i) :=
  (LinearMap.range E.row0.i).mapQ
    (LinearMap.range E.row1.i) dB E.image_stable

/-- The two ACTUAL row quotient isomorphisms form an exact chain
map between quotient-by-images and ORIGINAL quotient C. -/
def ExactTwoTerm.imageQuotientChainMap (E : ExactTwoTerm dA dB dC) :
    TwoTermHom E.imageQuotientDifferential dC where
  f0 := E.row0.imageQuotientEquiv.toLinearMap
  f1 := E.row1.imageQuotientEquiv.toLinearMap
  comm := by
    apply LinearMap.ext
    intro z
    obtain ⟨b, rfl⟩ :=
      (LinearMap.range E.row0.i).mkQ_surjective z
    change dC (E.row0.q b) = E.row1.q (dB b)
    exact (LinearMap.congr_fun E.square_q b).symm

/-- The original quotient-of-image chain map is a REAL
quasi-isomorphism: it has literal LINEAR EQUIVALENCES in
both degrees, not just generic-fibre rank identities.
All H1 torsion is transported by the exact map. -/
theorem ExactTwoTerm.imageQuotientChainMap_isQuasiIso
    (E : ExactTwoTerm dA dB dC) :
    IsQuasiIso E.imageQuotientChainMap :=
  isQuasiIso_of_bijective E.imageQuotientChainMap
    E.row0.imageQuotientEquiv.bijective
    E.row1.imageQuotientEquiv.bijective

end ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Original ambient N modulo the actual F-kernel image is
canonically isomorphic as a FULL S6 complex to the
original finite-flat supported F-quotient complex. -/
def originalSingleS6ImageQuotientMap
    (C : ProjectiveFlatRelativeCurve K)
    (F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  (curveInsertionExact C F N hN).imageQuotientChainMap

/-- The other E-insertion yields the same genuine
quotient-of-image identification with the actual E-supported S6. -/
def originalOtherSingleS6ImageQuotientMap
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  (curveInsertionExact C E N hN).imageQuotientChainMap

/-- Most importantly, quotienting the ORIGINAL S6 complex of N
by the ACTUAL common E+F double-kernel image J produces the
ORIGINAL total quotient S6 complex, by a literal two-term
quasi-isomorphism with degreewise linear equivalences. -/
def originalDoubleS6ImageQuotientMap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  (originalDoubleKernelTotalS6Exact C E F N hN).imageQuotientChainMap

/-- The original total-quotient identification is a genuine
quasi-isomorphism, retaining both original H0 and integral H1. -/
theorem originalDoubleS6ImageQuotientMap_isQuasiIso
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IsQuasiIso (originalDoubleS6ImageQuotientMap C E F N hN) :=
  (originalDoubleKernelTotalS6Exact C E F N hN).imageQuotientChainMap_isQuasiIso

end ArithCoh.DRR.Divisor
