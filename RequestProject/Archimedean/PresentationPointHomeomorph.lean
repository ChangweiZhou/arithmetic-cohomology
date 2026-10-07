module

public import RequestProject.Archimedean.AffineComplexPoint
public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Presentation coordinates for actual affine complex points

The intrinsic evaluation topology on `AffineComplexPoint S` is homeomorphic
to the zero locus of the relations of an actual finite presentation of `S`.
The target carries the usual product topology on finitely many copies of `ℂ`
and the induced subspace topology. The inverse is constructed from the
quotient universal property and the presentation's actual quotient equivalence.
Its continuity follows by expressing each regular function using the
presentation's chosen polynomial representative.

The coordinate homeomorphism depends explicitly on the presentation. This
module does not construct charts, assert manifold or compactness properties,
or establish compatibility of charts on different affine scheme opens.
No smoothness hypothesis is needed for this topological-algebraic bridge.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace ArithCoh.Archimedean

variable {S ι σ : Type*} [CommRing S] [Algebra ℂ S]

/-- The relations' zero locus, with the standard product/subspace topology. -/
abbrev PresentationZeroLocus (P : Algebra.Presentation ℂ S ι σ) :=
  {z : ι → ℂ // ∀ j, eval z (P.relation j) = 0}

/-- Coordinates of an actual point, obtained by evaluating the generators. -/
def presentationCoordinates (P : Algebra.Presentation ℂ S ι σ)
    (x : AffineComplexPoint S) : ι → ℂ :=
  fun i => x (P.val i)

/-- Evaluating a polynomial in coordinates is evaluating its regular function. -/
theorem eval_presentationCoordinates (P : Algebra.Presentation ℂ S ι σ)
    (x : AffineComplexPoint S) (p : MvPolynomial ι ℂ) :
    eval (presentationCoordinates P x) p = x (aeval P.val p) := by
  exact (MvPolynomial.comp_aeval_apply P.val x.toAlgHom p).symm

/-- The actual presentation equations vanish at every actual algebra point. -/
theorem presentationCoordinates_relation (P : Algebra.Presentation ℂ S ι σ)
    (x : AffineComplexPoint S) (j : σ) :
    eval (presentationCoordinates P x) (P.relation j) = 0 := by
  rw [eval_presentationCoordinates, P.aeval_val_relation]
  exact map_zero x.toAlgHom

/-- The coordinate map into the actual presentation zero locus. -/
def presentationToZeroLocus (P : Algebra.Presentation ℂ S ι σ)
    (x : AffineComplexPoint S) : PresentationZeroLocus P :=
  ⟨presentationCoordinates P x, presentationCoordinates_relation P x⟩

@[simp]
theorem presentationToZeroLocus_apply (P : Algebra.Presentation ℂ S ι σ)
    (x : AffineComplexPoint S) (i : ι) :
    (presentationToZeroLocus P x).val i = x (P.val i) := rfl

/-- Vanishing on the defining relations implies vanishing on the actual kernel. -/
theorem presentationZeroLocus_ker (P : Algebra.Presentation ℂ S ι σ)
    (z : PresentationZeroLocus P) :
    P.ker ≤ RingHom.ker (aeval z.val : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) := by
  rw [← P.span_range_relation_eq_ker]
  refine Ideal.span_le.mpr ?_
  rintro p ⟨j, rfl⟩
  exact z.property j

/-- Polynomial evaluation descends through the actual presentation quotient. -/
def presentationQuotientEvaluation (P : Algebra.Presentation ℂ S ι σ)
    (z : PresentationZeroLocus P) : P.Quotient →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ P.ker (aeval z.val) (presentationZeroLocus_ker P z)

/-- Reconstruct an actual algebra point using the quotient universal property.
The scalar restriction is essential: `P.quotientEquiv` is over `P.Ring`. -/
def presentationFromZeroLocus (P : Algebra.Presentation ℂ S ι σ)
    (z : PresentationZeroLocus P) : AffineComplexPoint S where
  toAlgHom := (presentationQuotientEvaluation P z).comp
    (P.quotientEquiv.restrictScalars ℂ).symm.toAlgHom

/-- Every regular-function evaluation of the reconstructed point is an actual
polynomial evaluation, using the presentation's chosen representative. -/
@[simp]
theorem presentationFromZeroLocus_apply (P : Algebra.Presentation ℂ S ι σ)
    (z : PresentationZeroLocus P) (s : S) :
    presentationFromZeroLocus P z s = eval z.val (P.σ s) := by
  change presentationQuotientEvaluation P z (P.quotientEquiv.symm s) = _
  rw [P.quotientEquiv_symm]
  rfl

/-- The reconstructed point agrees with polynomial evaluation for any
polynomial representative, not merely the chosen section. -/
theorem presentationFromZeroLocus_aeval (P : Algebra.Presentation ℂ S ι σ)
    (z : PresentationZeroLocus P) (p : MvPolynomial ι ℂ) :
    presentationFromZeroLocus P z (aeval P.val p) = eval z.val p := by
  change presentationQuotientEvaluation P z
    (P.quotientEquiv.symm (aeval P.val p)) = _
  have hp : aeval P.val p = P.quotientEquiv (Ideal.Quotient.mk P.ker p) := by
    rw [P.quotientEquiv_mk, P.algebraMap_apply]
  rw [hp, AlgEquiv.symm_apply_apply]
  rfl

/-- Reconstruction recovers the original actual algebra point. -/
theorem presentationFromZeroLocus_toZeroLocus (P : Algebra.Presentation ℂ S ι σ)
    (x : AffineComplexPoint S) :
    presentationFromZeroLocus P (presentationToZeroLocus P x) = x := by
  apply AffineComplexPoint.ext
  intro s
  rw [presentationFromZeroLocus_apply]
  change eval (presentationCoordinates P x) (P.σ s) = x s
  rw [eval_presentationCoordinates, P.aeval_val_σ]

/-- The reconstructed point has exactly the prescribed coordinates. -/
theorem presentationToZeroLocus_fromZeroLocus (P : Algebra.Presentation ℂ S ι σ)
    (z : PresentationZeroLocus P) :
    presentationToZeroLocus P (presentationFromZeroLocus P z) = z := by
  apply Subtype.ext
  funext i
  change presentationFromZeroLocus P z (P.val i) = z.val i
  simpa only [aeval_X, eval_X] using
    presentationFromZeroLocus_aeval P z (X i)

/-- The coordinate map is continuous by regular-function evaluation. -/
theorem continuous_presentationToZeroLocus (P : Algebra.Presentation ℂ S ι σ) :
    Continuous (presentationToZeroLocus P) :=
  (continuous_pi fun i => AffineComplexPoint.continuous_eval (P.val i)).subtype_mk
    (presentationCoordinates_relation P)

/-- Inverse continuity follows from polynomial representatives of every
regular function and the intrinsic evaluation criterion. -/
theorem continuous_presentationFromZeroLocus (P : Algebra.Presentation ℂ S ι σ) :
    Continuous (presentationFromZeroLocus P) := by
  apply (AffineComplexPoint.continuous_iff _).mpr
  intro s
  have h : Continuous (fun z : PresentationZeroLocus P => eval z.val (P.σ s)) :=
    (MvPolynomial.continuous_eval (P.σ s)).comp continuous_subtype_val
  simpa only [presentationFromZeroLocus_apply] using h

/-- The presentation-dependent homeomorphism from actual affine complex
points to a finite polynomial zero locus in standard complex coordinate space.
Finiteness of both the generators and relations is explicit. -/
def presentationPointHomeomorph (P : Algebra.Presentation ℂ S ι σ)
    [Fintype ι] [Fintype σ] : AffineComplexPoint S ≃ₜ PresentationZeroLocus P where
  toFun := presentationToZeroLocus P
  invFun := presentationFromZeroLocus P
  left_inv := presentationFromZeroLocus_toZeroLocus P
  right_inv := presentationToZeroLocus_fromZeroLocus P
  continuous_toFun := continuous_presentationToZeroLocus P
  continuous_invFun := continuous_presentationFromZeroLocus P

/-- The homeomorphism uses evaluation of the actual presentation generators. -/
@[simp]
theorem presentationPointHomeomorph_apply (P : Algebra.Presentation ℂ S ι σ)
    [Fintype ι] [Fintype σ] (x : AffineComplexPoint S) (i : ι) :
    (presentationPointHomeomorph P x).val i = x (P.val i) := rfl

/-- The inverse homeomorphism evaluates actual regular functions through
their chosen polynomial representatives. -/
@[simp]
theorem presentationPointHomeomorph_symm_apply (P : Algebra.Presentation ℂ S ι σ)
    [Fintype ι] [Fintype σ] (z : PresentationZeroLocus P) (s : S) :
    (presentationPointHomeomorph P).symm z s = eval z.val (P.σ s) :=
  presentationFromZeroLocus_apply P z s

end ArithCoh.Archimedean
