module

public import RequestProject.Archimedean.PolynomialDerivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The analytic equation derivative and the algebraic Jacobian

For an actual finite pre-submersive presentation, this module constructs its
complex polynomial equation map and the derivative restricted to its designated
variable directions.  The equation-map matrix is the **transpose** of Mathlib's
Jacobian matrix: equation indices are rows, and variable indices are columns.

At an algebra-valued complex point, its determinant is the image of the actual
algebraic Jacobian.  Thus `SubmersivePresentation.jacobian_isUnit` proves that
this derivative minor is a continuous linear equivalence.  This is a local
implicit-function prerequisite, not an atlas or a proper-fibre construction.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open scoped BigOperators

namespace ArithCoh.Archimedean

variable {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra R ℂ]
variable [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

/-- Embed the selected coordinate directions in the full affine coordinate space. -/
def coordinateInclusion (m : σ → ι) : (σ → ℂ) →L[ℂ] (ι → ℂ) :=
  ∑ j, (ContinuousLinearMap.proj j : (σ → ℂ) →L[ℂ] ℂ).smulRight
    (Pi.single (m j) 1)

@[simp]
theorem coordinateInclusion_single (m : σ → ι) (j : σ) :
    coordinateInclusion m (Pi.single j 1) = Pi.single (m j) 1 := by
  simp [coordinateInclusion, Pi.single_apply, ite_smul]

/-- The actual presentation relations, after extending coefficients to ℂ. -/
def presentationPolynomials (P : Algebra.PreSubmersivePresentation R S ι σ) :
    σ → MvPolynomial ι ℂ :=
  fun j => MvPolynomial.map (algebraMap R ℂ) (P.relation j)

/-- The affine coordinates of an actual complex-valued algebra point. -/
def presentationPoint (P : Algebra.PreSubmersivePresentation R S ι σ)
    (x : S →ₐ[R] ℂ) : ι → ℂ :=
  fun i => x (P.val i)

/-- Evaluation commutes with the actual complex-valued point. -/
theorem eval_presentationPolynomial (P : Algebra.PreSubmersivePresentation R S ι σ)
    (x : S →ₐ[R] ℂ) (p : MvPolynomial ι R) :
    eval (presentationPoint P x) (MvPolynomial.map (algebraMap R ℂ) p) =
      x (aeval P.val p) := by
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact (MvPolynomial.comp_aeval_apply P.val x p).symm

/-- Every actual algebra point lies in the zero locus of the presentation relations. -/
theorem presentationPolynomials_vanish (P : Algebra.PreSubmersivePresentation R S ι σ)
    (x : S →ₐ[R] ℂ) (j : σ) :
    eval (presentationPoint P x) (presentationPolynomials P j) = 0 := by
  rw [presentationPolynomials, eval_presentationPolynomial,
    P.toPresentation.aeval_val_relation, map_zero]

/-- The designated square minor is the actual derivative composed with the
selected coordinate inclusion, rather than an independently supplied matrix. -/
def presentationDerivativeMinor (P : Algebra.PreSubmersivePresentation R S ι σ)
    (z : ι → ℂ) : (σ → ℂ) →L[ℂ] (σ → ℂ) :=
  (polynomialMapFDeriv (presentationPolynomials P) z).comp (coordinateInclusion P.map)

/-- The full equation map has the derivative constructed from its formal partials. -/
theorem hasFDerivAt_presentationEquations
    (P : Algebra.PreSubmersivePresentation R S ι σ) (z : ι → ℂ) :
    HasFDerivAt (fun w : ι → ℂ => fun j => eval w (presentationPolynomials P j))
      (polynomialMapFDeriv (presentationPolynomials P) z) z :=
  hasFDerivAt_polynomialMap (presentationPolynomials P) z

/-- Holding complementary coordinates fixed, the actual equation map on the
selected affine slice has this minor as its derivative at the origin. -/
theorem hasFDerivAt_presentationSlice
    (P : Algebra.PreSubmersivePresentation R S ι σ) (z : ι → ℂ) :
    HasFDerivAt
      (fun v : σ → ℂ => fun j =>
        eval (z + coordinateInclusion P.map v) (presentationPolynomials P j))
      (presentationDerivativeMinor P z) 0 := by
  have h := ((coordinateInclusion P.map).hasFDerivAt (x := (0 : σ → ℂ))).const_add z
  have hcomp := (hasFDerivAt_presentationEquations P
    (z + coordinateInclusion P.map (0 : σ → ℂ))).comp (0 : σ → ℂ) h
  simpa only [map_zero, add_zero, Function.comp_def, presentationDerivativeMinor] using hcomp

/-- The matrix of the restricted equation derivative is the transpose of the
coefficient-evaluated algebraic Jacobian matrix. -/
theorem presentationDerivativeMinor_matrix
    (P : Algebra.PreSubmersivePresentation R S ι σ) (z : ι → ℂ) :
    (presentationDerivativeMinor P z).toLinearMap.toMatrix' =
      (((eval z).comp (MvPolynomial.map (algebraMap R ℂ))).mapMatrix
        P.jacobiMatrix).transpose := by
  ext j i
  rw [LinearMap.toMatrix'_apply]
  change polynomialMapFDeriv (presentationPolynomials P) z
      (coordinateInclusion P.map (Pi.single i 1)) j =
    eval z (MvPolynomial.map (algebraMap R ℂ) (P.jacobiMatrix i j))
  rw [coordinateInclusion_single, polynomialMapFDeriv_single, P.jacobiMatrix_apply]
  exact congrArg (eval z) MvPolynomial.pderiv_map

/-- Transposing the Jacobian does not change its determinant.  At a genuine
algebra point, this determinant is the image of the presentation's Jacobian. -/
theorem presentationDerivativeMinor_det
    (P : Algebra.PreSubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    LinearMap.det (presentationDerivativeMinor P (presentationPoint P x)).toLinearMap =
      x P.jacobian := by
  rw [← LinearMap.det_toMatrix', presentationDerivativeMinor_matrix,
    Matrix.det_transpose, ← RingHom.map_det]
  change eval (presentationPoint P x)
      (MvPolynomial.map (algebraMap R ℂ) P.jacobiMatrix.det) = x P.jacobian
  rw [eval_presentationPolynomial, P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply]

/-- Submersivity supplies the unit determinant; there is no analytic
nondegeneracy assumption beyond the actual algebraic presentation. -/
theorem presentationDerivativeMinor_det_isUnit
    (P : Algebra.SubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    IsUnit (LinearMap.det
      (presentationDerivativeMinor P.toPreSubmersivePresentation
        (presentationPoint P.toPreSubmersivePresentation x)).toLinearMap) := by
  rw [presentationDerivativeMinor_det]
  exact P.jacobian_isUnit.map x

/-- The actual restricted derivative is bijective. -/
theorem presentationDerivativeMinor_bijective
    (P : Algebra.SubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    Function.Bijective (presentationDerivativeMinor P.toPreSubmersivePresentation
      (presentationPoint P.toPreSubmersivePresentation x)) := by
  have h := presentationDerivativeMinor_det_isUnit P x
  rw [← LinearMap.isUnit_iff_isUnit_det] at h
  exact (Module.End.isUnit_iff _).mp h

/-- A continuous linear equivalence constructed from the relation derivative's
proved nonzero determinant.  This is usable in an implicit-function theorem. -/
def presentationDerivativeMinorEquiv
    (P : Algebra.SubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    (σ → ℂ) ≃L[ℂ] (σ → ℂ) :=
  (presentationDerivativeMinor P.toPreSubmersivePresentation
    (presentationPoint P.toPreSubmersivePresentation x)).toContinuousLinearEquivOfDetNeZero
      (presentationDerivativeMinor_det_isUnit P x).ne_zero

/-- The equivalence retains exactly the derivative map that produced it. -/
@[simp]
theorem presentationDerivativeMinorEquiv_apply
    (P : Algebra.SubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) (v : σ → ℂ) :
    presentationDerivativeMinorEquiv P x v =
      presentationDerivativeMinor P.toPreSubmersivePresentation
        (presentationPoint P.toPreSubmersivePresentation x) v :=
  rfl

end ArithCoh.Archimedean
