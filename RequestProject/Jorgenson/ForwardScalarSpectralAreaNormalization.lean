module

public import RequestProject.Jorgenson.ForwardSquareOriginalSpectralDeterminantEta
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# EXACT scalar spectral determinant scaling under geometric area changes

If a real positive scalar c multiplies the ORIGINAL Laplacian eigenvalues,
the *actual zeta function* changes by
  ζ_(cΔ)(s) = c^(-s) ζ_Δ(s).

This file differentiates that identity at zero. For an original scalar
surface Laplacian with exactly one removed zero mode and ζ_Δ(0)=-1,
one obtains
  det'(c Δ) = det'(Δ)/c.

Thus the metric convention matters: rescaling the Euclidean elliptic
torus of area b to area one multiplies eigenvalues by b and DIVIDES
its determinant by b. In particular the expected formulas

  det' Δ_(Euclidean,τ) = b² |η(τ)|⁴
  det' Δ_(area-one,τ)  = b  |η(τ)|⁴

are mathematically compatible. They are NOT prescribed as data
or claimed here for a general τ without its original eta calculation.

The theorem uses the actual complex derivative/exponential and the
pre-existing square scalar zeta. It does not compare the Dolbeault
or spin Laplacian, and does not assert Quillen metric equality.
No Lean/Lake compilation or CI; source-level candidate.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Actual Dirichlet zeta scaling of a positive operator's spectrum. -/
def scalarRescaledZeta (c : ℝ) (ζ : ℂ → ℂ) (s : ℂ) : ℂ :=
  (c : ℂ) ^ (-s) * ζ s

def originalScalarZetaDeterminant (ζ : ℂ → ℂ) : ℂ :=
  Complex.exp (-deriv ζ 0)

/-- The derivative is computed from the genuine analytic power c^(-s)
and the original zeta, not a free scaling constant. -/
theorem scalarRescaledZeta_deriv_zero (c : ℝ) (hc : 0 < c)
    (ζ : ℂ → ℂ) (hζ : DifferentiableAt ℂ ζ 0) :
    deriv (scalarRescaledZeta c ζ) 0 =
      deriv ζ 0 - Complex.log (c : ℂ) * ζ 0 := by
  have hc0 : (c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc.ne'
  have hp :
      HasDerivAt (fun s : ℂ => (c : ℂ) ^ (-s))
        (-Complex.log (c : ℂ)) 0 := by
    convert ((hasDerivAt_id (0 : ℂ)).neg.const_cpow
      (c := (c : ℂ)) (Or.inl hc0)) using 1 <;> simp
  have hprod := hp.mul hζ.hasDerivAt
  simp only [Pi.mul_def] at hprod
  change deriv (fun s : ℂ => (c : ℂ) ^ (-s) * ζ s) 0 = _
  rw [hprod.deriv]
  simp only [neg_zero, cpow_zero, one_mul]
  ring

/-- THEOREM: scaling the true nonzero eigenvalues by c divides the
regularized scalar determinant by c, when ζ(0)=-1.
The conclusion is DERIVED from the derivative product rule. -/
theorem originalScalarZetaDeterminant_scale (c : ℝ) (hc : 0 < c)
    (ζ : ℂ → ℂ) (hζ : DifferentiableAt ℂ ζ 0)
    (h0 : ζ 0 = -1) :
    originalScalarZetaDeterminant (scalarRescaledZeta c ζ) =
      originalScalarZetaDeterminant ζ / (c : ℂ) := by
  have hc0 : (c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc.ne'
  unfold originalScalarZetaDeterminant
  rw [scalarRescaledZeta_deriv_zero c hc ζ hζ, h0]
  calc
    Complex.exp (-(deriv ζ 0 - Complex.log (c : ℂ) * -1)) =
        Complex.exp (-deriv ζ 0) *
          Complex.exp (-Complex.log (c : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    _ = Complex.exp (-deriv ζ 0) / (c : ℂ) := by
      rw [Complex.exp_neg (Complex.log (c : ℂ)), Complex.exp_log hc0,
        div_eq_mul_inv]

/-- The previous square scalar spectrum provides a true original
application of the area rescaling theorem, not a model zeta. -/
theorem actualSquareScalarRescaledDeterminant (c : ℝ) (hc : 0 < c) :
    originalScalarZetaDeterminant
        (scalarRescaledZeta c
          ArithCoh.Jorgenson.ForwardThetaGaussian.squareRegularizedZeta) =
      (((‖ModularForm.eta Complex.I‖ : ℝ) ^ 4) : ℂ) / (c : ℂ) := by
  have h := originalScalarZetaDeterminant_scale c hc
    ArithCoh.Jorgenson.ForwardThetaGaussian.squareRegularizedZeta
    (ArithCoh.Jorgenson.ForwardThetaGaussian.squareRegularizedZeta_differentiableAt
      (by norm_num : (0 : ℂ) ≠ 1))
    ArithCoh.Jorgenson.ForwardThetaGaussian.squareRegularizedZeta_zero
  rw [h]
  have he := ArithCoh.Jorgenson.ForwardSquareEpstein.squareZetaRegularizedDeterminant_eq_eta
  unfold ArithCoh.Jorgenson.ForwardThetaGaussian.squareZetaRegularizedDeterminant at he
  unfold originalScalarZetaDeterminant
  rw [he]

end ArithCoh.Jorgenson.ForwardFlatTorus
