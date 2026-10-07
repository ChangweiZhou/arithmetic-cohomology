module
public import RequestProject.Parshin.PrymBoundaryAnalytic.WeightedProfiles
public import RequestProject.Parshin.PrymM3.Nonseparating
public import RequestProject.Parshin.PrymM3.CompactType
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexOrder
open Filter Topology

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

open PrymOneNodeMetric

section RingMinors

variable {R : Type*} [CommRing R]

/-- Three bounded regular columns, two bounded ramified simple-pole columns,
and one pure node column. Identifying these with actual products is external. -/
def fullDelta0LeadingMinor (u v : R) (a b : Fin 3 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  !![1,0,0,a 0,b 0,0;
     0,1,0,a 1,b 1,0;
     0,0,1,a 2,b 2,0;
     0,0,0,u,0,0;
     0,0,0,0,v,0;
     0,0,0,0,0,1]

theorem fullDelta0LeadingMinor_upperTriangular (u v : R) (a b : Fin 3 → R) :
    (fullDelta0LeadingMinor u v a b).BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [fullDelta0LeadingMinor]

theorem fullDelta0LeadingMinor_det (u v : R) (a b : Fin 3 → R) :
    (fullDelta0LeadingMinor u v a b).det = u*v := by
  rw [Matrix.det_of_upperTriangular (fullDelta0LeadingMinor_upperTriangular u v a b)]
  simp [fullDelta0LeadingMinor,Fin.prod_univ_succ]

theorem fullDelta0LeadingMinor_isUnit (u v : R) (a b : Fin 3 → R)
    (hu : IsUnit u) (hv : IsUnit v) : IsUnit (fullDelta0LeadingMinor u v a b) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [fullDelta0LeadingMinor_det]
  exact hu.mul hv

/-- Suppressing lower-weight entries leaves the opposite-gluing simple-pole
block and a pure double-pole column. -/
def ordinaryDelta0LeadingMinor (u v : R) : Matrix (Fin 6) (Fin 6) R :=
  PrymM3.nonseparatingProductMatrix u v 0 0 0 0 0

theorem ordinaryDelta0LeadingMinor_det (u v : R) :
    (ordinaryDelta0LeadingMinor u v).det = -2*u*v := by
  exact PrymM3.nonseparatingProductMatrix_det u v 0 0 0 0 0

theorem ordinaryDelta0LeadingMinor_isUnit (u v : R)
    (h2 : IsUnit (2 : R)) (hu : IsUnit u) (hv : IsUnit v) :
    IsUnit (ordinaryDelta0LeadingMinor u v) := by
  exact PrymM3.nonseparatingProductMatrix_isUnit u v 0 0 0 0 0 h2 hu hv

/-- Four bounded component coordinates, one simple-pole coordinate and
one shared double-pole coordinate. -/
def delta1LeadingMinor (t : R) : Matrix (Fin 6) (Fin 6) R :=
  PrymM3.compactProductMatrix t 0 0 0 0

theorem delta1LeadingMinor_det (t : R) : (delta1LeadingMinor t).det = t := by
  exact PrymM3.compactProductMatrix_det t 0 0 0 0

theorem delta1LeadingMinor_isUnit (t : R) (ht : IsUnit t) :
    IsUnit (delta1LeadingMinor t) := by
  exact PrymM3.compactProductMatrix_isUnit t 0 0 0 0 ht

end RingMinors

theorem full_delta0_selected_minor_isUnit {m : ℕ}
    (Z : Matrix (Fin 6) (Fin m) ℂ) (s : Fin 6 → Fin m)
    (u v : ℂ) (a b : Fin 3 → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hcolumns : Z.submatrix id s = fullDelta0LeadingMinor u v a b) :
    IsUnit (Z.submatrix id s) := by
  rw [hcolumns]
  exact fullDelta0LeadingMinor_isUnit u v a b
    (isUnit_iff_ne_zero.mpr hu) (isUnit_iff_ne_zero.mpr hv)

theorem ordinary_delta0_selected_minor_isUnit {m : ℕ}
    (Z : Matrix (Fin 6) (Fin m) ℂ) (s : Fin 6 → Fin m)
    (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hcolumns : Z.submatrix id s = ordinaryDelta0LeadingMinor u v) :
    IsUnit (Z.submatrix id s) := by
  rw [hcolumns]
  exact ordinaryDelta0LeadingMinor_isUnit u v
    (isUnit_iff_ne_zero.mpr (by norm_num))
    (isUnit_iff_ne_zero.mpr hu) (isUnit_iff_ne_zero.mpr hv)

theorem delta1_selected_minor_isUnit {m : ℕ}
    (Z : Matrix (Fin 6) (Fin m) ℂ) (s : Fin 6 → Fin m)
    (t : ℂ) (ht : t ≠ 0)
    (hcolumns : Z.submatrix id s = delta1LeadingMinor t) :
    IsUnit (Z.submatrix id s) := by
  rw [hcolumns]
  exact delta1LeadingMinor_isUnit t (isUnit_iff_ne_zero.mpr ht)

/-- Full Delta0 adapter with an actual specified six-column minor. No
surjectivity or determinant asymptotic is supplied as a hypothesis. -/
theorem full_delta0_selected_metric_asymptotics {X : Type*} {l : Filter X} {m : ℕ}
    (A : X → Matrix (Fin 6) (Fin m) ℂ) (G D : X → Matrix (Fin m) (Fin m) ℂ)
    (r : X → ℝ) (Z : Matrix (Fin 6) (Fin m) ℂ) (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hD : ∀ x, IsUnit (D x)) (hstar : ∀ x, (D x).conjTranspose = D x)
    (hr : ∀ᶠ x in l, 0 < r x)
    (hA : Tendsto (fun x => targetScale (fullDelta0Weights (r x)) * A x * D x) l (𝓝 Z))
    (hG : Tendsto (fun x => D x * G x * D x) l (𝓝 G₀))
    (hpositive : G₀.PosDef) (s : Fin 6 → Fin m)
    (u v : ℂ) (a b : Fin 3 → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hcolumns : Z.submatrix id s = fullDelta0LeadingMinor u v a b) :
    MetricProfileConclusion l A G r Z G₀ 2 :=
  full_delta0_metric_asymptotics A G D r Z G₀ hD hstar hr hA hG hpositive s
    (full_delta0_selected_minor_isUnit Z s u v a b hu hv hcolumns)

/-- Ordinary Delta0 adapter preserves the characteristic-zero opposite
gluing determinant; the determinant and norm exponents are conclusions. -/
theorem ordinary_delta0_selected_metric_asymptotics {X : Type*} {l : Filter X} {m : ℕ}
    (A : X → Matrix (Fin 6) (Fin m) ℂ) (G D : X → Matrix (Fin m) (Fin m) ℂ)
    (r : X → ℝ) (Z : Matrix (Fin 6) (Fin m) ℂ) (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hD : ∀ x, IsUnit (D x)) (hstar : ∀ x, (D x).conjTranspose = D x)
    (hr : ∀ᶠ x in l, 0 < r x)
    (hA : Tendsto (fun x => targetScale (ordinaryDelta0Weights (r x)) * A x * D x)
      l (𝓝 Z))
    (hG : Tendsto (fun x => D x * G x * D x) l (𝓝 G₀))
    (hpositive : G₀.PosDef) (s : Fin 6 → Fin m)
    (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hcolumns : Z.submatrix id s = ordinaryDelta0LeadingMinor u v) :
    MetricProfileConclusion l A G r Z G₀ 4 :=
  ordinary_delta0_metric_asymptotics A G D r Z G₀ hD hstar hr hA hG hpositive s
    (ordinary_delta0_selected_minor_isUnit Z s u v hu hv hcolumns)

/-- Delta1 adapter with specified component, simple-pole and double-pole
columns. Actual cover and separating-plumbing realization remains external. -/
theorem delta1_selected_metric_asymptotics {X : Type*} {l : Filter X} {m : ℕ}
    (A : X → Matrix (Fin 6) (Fin m) ℂ) (G D : X → Matrix (Fin m) (Fin m) ℂ)
    (r : X → ℝ) (Z : Matrix (Fin 6) (Fin m) ℂ) (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hD : ∀ x, IsUnit (D x)) (hstar : ∀ x, (D x).conjTranspose = D x)
    (hr : ∀ᶠ x in l, 0 < r x)
    (hA : Tendsto (fun x => targetScale (delta1Weights (r x)) * A x * D x) l (𝓝 Z))
    (hG : Tendsto (fun x => D x * G x * D x) l (𝓝 G₀))
    (hpositive : G₀.PosDef) (s : Fin 6 → Fin m) (t : ℂ) (ht : t ≠ 0)
    (hcolumns : Z.submatrix id s = delta1LeadingMinor t) :
    MetricProfileConclusion l A G r Z G₀ 3 :=
  delta1_metric_asymptotics A G D r Z G₀ hD hstar hr hA hG hpositive s
    (delta1_selected_minor_isUnit Z s t ht hcolumns)

end ArithCoh.Parshin.PrymBoundaryAnalytic
