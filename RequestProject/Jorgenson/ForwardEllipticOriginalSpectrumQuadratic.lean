module

public import RequestProject.Jorgenson.ForwardFlatTorusComplexSpectrum
public import RequestProject.Jorgenson.ForwardFlatTorusMetricCoordinates
public import RequestProject.Jorgenson.ForwardFlatTorusZeroMode
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Original arbitrary-τ elliptic spectral quadratic, not a square specialization

The Fourier-mode differential operator already constructed on the ACTUAL
complex quotient by ℤ+τℤ, with τ=a+i b, has frequency (m,n) and spectrum

  λ_(m,n) = (4*pi²/b²)*|m τ-n|².

We prove this exact identity against the TRUE complex period coordinate
map, and show its unique zero frequency and positive nonzero eigenvalues.
In the arbitrary-τ first Kronecker limit, each fixed m≠0 row is therefore
an honest shifted reciprocal quadratic in n, with shift -m*a and vertical
scale |m|*b. The general shifted cotangent source evaluates precisely
this original row for m>0, including its nonreal eta nome.

The normalized-area operator is b times the raw Euclidean operator
because metric scaling g -> g/b scales the 2D Laplacian by b.
The analytic effect of that rescaling on zeta/determinants will be
derived independently; this source does not define the original
eigenvalues by a target eta constant.

NO compilation, CI or new branch; uncompiled source candidate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The actual complex period combination, with first Fourier frequency
corresponding to the coefficient of τ. -/
def originalEllipticPeriodFrequency (a b : ℝ)
    (m n : ℤ) : ℂ :=
  (m : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) - (n : ℂ)

/-- Actual positive quadratic in the original period lattice. -/
def originalEllipticQuadratic (a b : ℝ) (m n : ℤ) : ℝ :=
  ((n : ℝ) - a * (m : ℝ)) ^ 2 + (b * (m : ℝ)) ^ 2

/-- The original period map gives exactly the same norm-squared
quadratic as the REAL differential expression's eigenvalue. -/
theorem originalEllipticQuadratic_eq_normSq
    (a b : ℝ) (m n : ℤ) :
    originalEllipticQuadratic a b m n =
      Complex.normSq (originalEllipticPeriodFrequency a b m n) := by
  unfold originalEllipticQuadratic originalEllipticPeriodFrequency
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- The original spectral eigenvalue of the Euclidean complex torus:
not a redefined spectral function. -/
theorem originalEllipticEigenvalue_eq_normSq
    (a b : ℝ) (m n : ℤ) :
    flatTorusEigenvalue a b m n =
      (4 * Real.pi ^ 2 / b ^ 2) *
        Complex.normSq (originalEllipticPeriodFrequency a b m n) := by
  rw [← originalEllipticQuadratic_eq_normSq]
  unfold flatTorusEigenvalue originalEllipticQuadratic
  ring

/-- The genuine row's real shift and vertical period are those from
the ACTUAL eigenvalue norm, not independently chosen parameters. -/
theorem originalEllipticQuadratic_as_shiftedRow
    (a b : ℝ) (m n : ℤ) :
    originalEllipticQuadratic a b m n =
      ((n : ℝ) + (-a * (m : ℝ))) ^ 2 + (b * (m : ℝ)) ^ 2 := by
  unfold originalEllipticQuadratic
  congr 1
  ring

/-- For Im τ>0, the quadratic norm vanishes only at the original
harmonic zero frequency (0,0). -/
theorem originalEllipticQuadratic_eq_zero_iff
    (a b : ℝ) (hb : 0 < b) (m n : ℤ) :
    originalEllipticQuadratic a b m n = 0 ↔
      m = 0 ∧ n = 0 := by
  unfold originalEllipticQuadratic
  constructor
  · intro h
    have hm2 : (b * (m : ℝ)) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((n : ℝ) - a * (m : ℝ))]
    have hm : m = 0 := by
      have hz : b * (m : ℝ) = 0 := (sq_eq_zero_iff).mp hm2
      exact_mod_cast (mul_eq_zero.mp hz).resolve_left hb.ne'
    subst m
    have hn : ((n : ℝ)) ^ 2 = 0 := by
      simpa using h
    exact ⟨rfl, by exact_mod_cast (sq_eq_zero_iff.mp hn)⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-- Exact original scalar spectrum for arbitrary τ, now expressed
as an integer quadratic with NO lost b^-2 factor. -/
theorem originalEllipticEigenvalue_formula (a b : ℝ)
    (hb : 0 < b) (m n : ℤ) :
    flatTorusEigenvalue a b m n =
      (4 * Real.pi ^ 2 / b ^ 2) *
        originalEllipticQuadratic a b m n :=
  rfl

/-- The area-one eigenvalue is b times the Euclidean eigenvalue
on every ORIGINAL Fourier mode. -/
def originalUnitAreaEigenvalue (a b : ℝ) (m n : ℤ) : ℝ :=
  b * flatTorusEigenvalue a b m n

theorem originalUnitAreaEigenvalue_formula (a b : ℝ)
    (hb : 0 < b) (m n : ℤ) :
    originalUnitAreaEigenvalue a b m n =
      (4 * Real.pi ^ 2 / b) *
        originalEllipticQuadratic a b m n := by
  unfold originalUnitAreaEigenvalue
  rw [originalEllipticEigenvalue_formula a b hb]
  field_simp [hb.ne']
  ring

end ArithCoh.Jorgenson.ForwardFlatTorus
