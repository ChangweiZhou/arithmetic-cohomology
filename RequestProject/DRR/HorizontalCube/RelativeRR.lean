module

public import RequestProject.DRR.HorizontalCube.Word

/-!
# Relative DRR for arbitrary finite signed horizontal presentations

Horizontal CUBE is proved in `Word`, while Serre duality is consumed from the
existing geometric theorem. Their combination gives the full relative DRR
expression on every actually represented horizontal line, and on its tensor
product with any background line. The absolute normalization remains an
explicit, independent hypothesis in the final conditional corollary.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.HorizontalCube

variable {K : Type} [Field K] [NumberField K]

theorem lambda_serre_tensor (C : LCIProjectiveFlatRelativeCurve K)
    (L : CurveLine C.toProjectiveFlatRelativeCurve) :
    ((omegaLine C).tensor C.toProjectiveFlatRelativeCurve
      (L.inverse C.toProjectiveFlatRelativeCurve)).lambda C.toProjectiveFlatRelativeCurve =
      L.lambda C.toProjectiveFlatRelativeCurve :=
  curveLambda_arithmeticSerre C L.sheaf L.rankOne

/-- The cross-effect against the actual Serre target is computed without CUBE. -/
theorem cross_serre_tensor (C : LCIProjectiveFlatRelativeCurve K)
    (L : CurveLine C.toProjectiveFlatRelativeCurve) :
    L.cross C.toProjectiveFlatRelativeCurve
        ((omegaLine C).tensor C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve)) =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 2 *
        (L.lambda C.toProjectiveFlatRelativeCurve)⁻¹ ^ 2 := by
  unfold CurveLine.cross
  rw [lambda_congr C.toProjectiveFlatRelativeCurve (tensorSerreCancelIso C L),
    lambda_omega, lambda_serre_tensor]
  apply Additive.ofMul.injective
  simp only [pow_two, ofMul_mul, ofMul_inv]
  abel

theorem cross_inverse_of_horizontalPresentation (C : ProjectiveFlatRelativeCurve K)
    (L : CurveLine C) (hL : HorizontalPresentation C L) :
    L.cross C (L.inverse C) = (L.cross C L)⁻¹ := by
  have h := cube_of_horizontalPresentation C L hL L (L.inverse C)
  have hu : L.cross C (L.tensor C (L.inverse C)) = 1 := by
    rw [cross_congr C (Iso.refl L.sheaf) (tensorInverseIso C L), cross_unit_right]
  rw [hu] at h
  apply (eq_inv_iff_mul_eq_one).mpr
  rw [mul_comm]
  exact h.symm

/-!
## Bisection: exactly two CUBE instances suffice for a line

This geometric relative-RR reduction uses the actual determinant cross-effect
and actual Serre duality. Its only extra hypotheses are the two *specific*
cubicity identities whose production for a general (possibly vertical) line
remains the genuine DRR-internal geometric gap. Neither hypothesis is a
restatement of relative RR, and horizontal presentations discharge both.
-/

/-- A general original line satisfies relative RR once two particular CUBE
instances (the Serre-target instance and the inverse-cancellation instance)
have been established for that same line. -/
theorem relativeRR_of_two_cube_instances (C : LCIProjectiveFlatRelativeCurve K)
    (L : CurveLine C.toProjectiveFlatRelativeCurve)
    (hSerre : L.cross C.toProjectiveFlatRelativeCurve
        ((omegaLine C).tensor C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve)) =
      L.cross C.toProjectiveFlatRelativeCurve (omegaLine C) *
        L.cross C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve))
    (hInverse : L.cross C.toProjectiveFlatRelativeCurve
        (L.tensor C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve)) =
      L.cross C.toProjectiveFlatRelativeCurve L *
        L.cross C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve)) :
    L.lambda C.toProjectiveFlatRelativeCurve ^ 2 =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 2 *
        L.cross C.toProjectiveFlatRelativeCurve L *
        (L.cross C.toProjectiveFlatRelativeCurve (omegaLine C))⁻¹ := by
  let C' := C.toProjectiveFlatRelativeCurve
  have hu : L.cross C' (L.tensor C' (L.inverse C')) = 1 := by
    rw [cross_congr C' (Iso.refl L.sheaf) (tensorInverseIso C' L), cross_unit_right]
  have hinv : L.cross C' (L.inverse C') = (L.cross C' L)⁻¹ := by
    rw [hu] at hInverse
    apply (eq_inv_iff_mul_eq_one).mpr
    rw [mul_comm]
    exact hInverse.symm
  have h := hSerre
  rw [cross_serre_tensor C L, hinv] at h
  calc
    _ = (L.cross C' (omegaLine C) * (L.cross C' L)⁻¹) *
        L.lambda C' ^ 2 * L.cross C' L * (L.cross C' (omegaLine C))⁻¹ := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    _ = ((unitLine C').lambda C' ^ 2 * (L.lambda C')⁻¹ ^ 2) *
        L.lambda C' ^ 2 * L.cross C' L * (L.cross C' (omegaLine C))⁻¹ := by
      rw [← h]
    _ = _ := by
      apply Additive.ofMul.injective
      simp only [pow_two, ofMul_mul, ofMul_inv]
      abel

/-- The established horizontal theorem is now a direct geometric producer
for the *two* required CUBE equations; no new RR premise is introduced. -/
theorem relativeRR_of_horizontalPresentation (C : LCIProjectiveFlatRelativeCurve K)
    (L : CurveLine C.toProjectiveFlatRelativeCurve)
    (hL : HorizontalPresentation C.toProjectiveFlatRelativeCurve L) :
    L.lambda C.toProjectiveFlatRelativeCurve ^ 2 =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 2 *
        L.cross C.toProjectiveFlatRelativeCurve L *
        (L.cross C.toProjectiveFlatRelativeCurve (omegaLine C))⁻¹ := by
  apply relativeRR_of_two_cube_instances C L
  · exact cube_of_horizontalPresentation C.toProjectiveFlatRelativeCurve
      L hL (omegaLine C) (L.inverse C.toProjectiveFlatRelativeCurve)
  · exact cube_of_horizontalPresentation C.toProjectiveFlatRelativeCurve
      L hL L (L.inverse C.toProjectiveFlatRelativeCurve)

/-- The background line is completely arbitrary. For its tensor with L,
the two explicit CUBE instances for L alone are enough for relative RR. -/
theorem relativeRR_tensor_of_two_cube_instances (C : LCIProjectiveFlatRelativeCurve K)
    (N L : CurveLine C.toProjectiveFlatRelativeCurve)
    (hSerre : L.cross C.toProjectiveFlatRelativeCurve
        ((omegaLine C).tensor C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve)) =
      L.cross C.toProjectiveFlatRelativeCurve (omegaLine C) *
        L.cross C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve))
    (hInverse : L.cross C.toProjectiveFlatRelativeCurve
        (L.tensor C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve)) =
      L.cross C.toProjectiveFlatRelativeCurve L *
        L.cross C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve)) :
    (N.tensor C.toProjectiveFlatRelativeCurve L).lambda C.toProjectiveFlatRelativeCurve ^ 2 =
      N.lambda C.toProjectiveFlatRelativeCurve ^ 2 *
        (L.cross C.toProjectiveFlatRelativeCurve N) ^ 2 *
        L.cross C.toProjectiveFlatRelativeCurve L *
        (L.cross C.toProjectiveFlatRelativeCurve (omegaLine C))⁻¹ := by
  rw [lambda_tensor, cross_symm C.toProjectiveFlatRelativeCurve N L]
  simp only [mul_pow, inv_pow]
  rw [relativeRR_of_two_cube_instances C L hSerre hInverse]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The background line is arbitrary; only the twisting factor needs a presentation. -/
theorem relativeRR_tensor_of_horizontalPresentation (C : LCIProjectiveFlatRelativeCurve K)
    (N L : CurveLine C.toProjectiveFlatRelativeCurve)
    (hL : HorizontalPresentation C.toProjectiveFlatRelativeCurve L) :
    (N.tensor C.toProjectiveFlatRelativeCurve L).lambda C.toProjectiveFlatRelativeCurve ^ 2 =
      N.lambda C.toProjectiveFlatRelativeCurve ^ 2 *
        (L.cross C.toProjectiveFlatRelativeCurve N) ^ 2 *
        L.cross C.toProjectiveFlatRelativeCurve L *
        (L.cross C.toProjectiveFlatRelativeCurve (omegaLine C))⁻¹ := by
  exact relativeRR_tensor_of_two_cube_instances C N L
    (cube_of_horizontalPresentation C.toProjectiveFlatRelativeCurve
      L hL (omegaLine C) (L.inverse C.toProjectiveFlatRelativeCurve))
    (cube_of_horizontalPresentation C.toProjectiveFlatRelativeCurve
      L hL L (L.inverse C.toProjectiveFlatRelativeCurve))

/-- All finite words, with any signs and any horizontal divisors, satisfy relative DRR. -/
theorem relativeRR_word (C : LCIProjectiveFlatRelativeCurve K)
    (w : List (HorizontalStep C.toProjectiveFlatRelativeCurve)) :
    (wordLine C.toProjectiveFlatRelativeCurve w).lambda C.toProjectiveFlatRelativeCurve ^ 2 =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 2 *
        wordCost C.toProjectiveFlatRelativeCurve (wordLine C.toProjectiveFlatRelativeCurve w) w *
        (wordCost C.toProjectiveFlatRelativeCurve (omegaLine C) w)⁻¹ := by
  have h := relativeRR_of_horizontalPresentation C (wordLine C.toProjectiveFlatRelativeCurve w)
    ⟨w, Iso.refl _⟩
  simpa only [word_cross] using h

theorem relativeRR_word_background (C : LCIProjectiveFlatRelativeCurve K)
    (N : CurveLine C.toProjectiveFlatRelativeCurve)
    (w : List (HorizontalStep C.toProjectiveFlatRelativeCurve)) :
    (N.tensor C.toProjectiveFlatRelativeCurve (wordLine C.toProjectiveFlatRelativeCurve w)).lambda
        C.toProjectiveFlatRelativeCurve ^ 2 =
      N.lambda C.toProjectiveFlatRelativeCurve ^ 2 *
        wordCost C.toProjectiveFlatRelativeCurve N w ^ 2 *
        wordCost C.toProjectiveFlatRelativeCurve (wordLine C.toProjectiveFlatRelativeCurve w) w *
        (wordCost C.toProjectiveFlatRelativeCurve (omegaLine C) w)⁻¹ := by
  have h := relativeRR_tensor_of_horizontalPresentation C N
    (wordLine C.toProjectiveFlatRelativeCurve w) ⟨w, Iso.refl _⟩
  simpa only [word_cross] using h

/-!
## Exact absolute Picard-class consequence of the two CUBE instances

This is the class-valued DRR output with the independent structure-sheaf
Mumford normalization supplied by its own geometric branch. The only internal
variation inputs are the two restricted cubicity equations above; no arbitrary
line is assumed to admit a horizontal presentation. It is deliberately NOT a
canonical line isomorphism and makes no metric claim.
-/

/-- Full algebraic *class* formula for an arbitrary original locally rank-one
sheaf, reduced to the two exact determinant cross-effect identities. -/
theorem absoluteRR_of_two_cube_instances_of_mumford
    (C : LCIProjectiveFlatRelativeCurve K)
    (L : CurveLine C.toProjectiveFlatRelativeCurve)
    (hSerre : L.cross C.toProjectiveFlatRelativeCurve
        ((omegaLine C).tensor C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve)) =
      L.cross C.toProjectiveFlatRelativeCurve (omegaLine C) *
        L.cross C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve))
    (hInverse : L.cross C.toProjectiveFlatRelativeCurve
        (L.tensor C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve)) =
      L.cross C.toProjectiveFlatRelativeCurve L *
        L.cross C.toProjectiveFlatRelativeCurve
          (L.inverse C.toProjectiveFlatRelativeCurve))
    (kappa delta : CommRing.Pic (𝓞 K))
    (hmum : (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta) :
    L.lambda C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta *
      (L.cross C.toProjectiveFlatRelativeCurve L *
        (L.cross C.toProjectiveFlatRelativeCurve (omegaLine C))⁻¹) ^ 6 := by
  have h := relativeRR_of_two_cube_instances C L hSerre hInverse
  have h6 := congrArg (fun x : CommRing.Pic (𝓞 K) => x ^ 6) h
  simp only [mul_pow, ← pow_mul, show (2 : ℕ) * 6 = 12 from rfl] at h6
  rw [hmum] at h6
  simpa only [mul_pow, mul_assoc] using h6

/-- This remains conditional on the independent absolute Mumford normalization. -/
theorem absoluteRR_of_horizontalPresentation_of_mumford (C : LCIProjectiveFlatRelativeCurve K)
    (L : CurveLine C.toProjectiveFlatRelativeCurve)
    (hL : HorizontalPresentation C.toProjectiveFlatRelativeCurve L)
    (kappa delta : CommRing.Pic (𝓞 K))
    (hmum : (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 12 =
      kappa * delta) :
    L.lambda C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta *
      (L.cross C.toProjectiveFlatRelativeCurve L *
        (L.cross C.toProjectiveFlatRelativeCurve (omegaLine C))⁻¹) ^ 6 := by
  exact absoluteRR_of_two_cube_instances_of_mumford C L
    (cube_of_horizontalPresentation C.toProjectiveFlatRelativeCurve
      L hL (omegaLine C) (L.inverse C.toProjectiveFlatRelativeCurve))
    (cube_of_horizontalPresentation C.toProjectiveFlatRelativeCurve
      L hL L (L.inverse C.toProjectiveFlatRelativeCurve))
    kappa delta hmum

end ArithCoh.DRR.HorizontalCube
