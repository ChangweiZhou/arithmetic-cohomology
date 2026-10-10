import Mathlib.Tactic

/-!
# Faltings 2021, Lemma 4: exact two-edge subdivision

An annular marked point splits an old edge of length s into two edges
of lengths (1-r)s and r*s. The two-edge Laplacian is defined explicitly,
and its unit-source correction is *derived* by substitution, not taken
as an analytic or asymptotic hypothesis.

The model does not yet identify the finite path potential with the
continuous harmonic function of the degenerating semistable family.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degeneration

/-- Laplacian at the three vertices A=0, C=1, B=2 of a subdivided
edge with lengths (1-r)*s and r*s, respectively. -/
def subdividedLaplacian (s r : ℝ) (f : Fin 3 → ℝ) (v : Fin 3) : ℝ :=
  if v = 0 then (f 0 - f 1) / ((1 - r) * s)
  else if v = 1 then
    (f 1 - f 0) / ((1 - r) * s) + (f 1 - f 2) / (r * s)
  else (f 2 - f 1) / (r * s)

/-- Local zero-boundary correction; its negative midpoint value is
the precise r(1-r)*s term of Lemma 4. -/
def subdivisionBump (s r : ℝ) (v : Fin 3) : ℝ :=
  if v = 1 then -s * r * (1 - r) else 0

/-- A charge +r at A, +1-r at B, and -1 at the marked middle point. -/
def subdivisionCharge (r : ℝ) (v : Fin 3) : ℝ :=
  if v = 0 then r else if v = 1 then -1 else 1 - r

theorem subdivisionCharge_total (r : ℝ) :
    subdivisionCharge r 0 + subdivisionCharge r 1 +
      subdivisionCharge r 2 = 0 := by
  simp [subdivisionCharge]
  ring

theorem subdivisionBump_endpoints (s r : ℝ) :
    subdivisionBump s r 0 = 0 ∧ subdivisionBump s r 2 = 0 := by
  simp [subdivisionBump]

theorem subdivisionBump_midpoint (s r : ℝ) :
    subdivisionBump s r 1 = -s * r * (1 - r) := by
  simp [subdivisionBump]

/-- The exact local Poisson equation for the *constructed* subdivision
potential. Denominators are genuine positive split-edge lengths. -/
theorem subdivisionBump_poisson (s r : ℝ)
    (hs : 0 < s) (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ v : Fin 3, subdividedLaplacian s r (subdivisionBump s r) v =
      subdivisionCharge r v := by
  have hsn : s ≠ 0 := ne_of_gt hs
  have hrn : r ≠ 0 := ne_of_gt hr0
  have h1n : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
  have hl : (1 - r) * s ≠ 0 := mul_ne_zero h1n hsn
  have hr : r * s ≠ 0 := mul_ne_zero hrn hsn
  intro v
  fin_cases v <;>
    simp [subdividedLaplacian, subdivisionBump, subdivisionCharge] <;>
    field_simp [hl, hr, hsn, hrn, h1n] <;> ring

/-- The actual two-edge Dirichlet energy in the path, not a supplied
self-pairing. -/
def subdivisionEnergy (s r : ℝ) (f : Fin 3 → ℝ) : ℝ :=
  (f 0 - f 1) ^ 2 / ((1 - r) * s) +
    (f 1 - f 2) ^ 2 / (r * s)

/-- The bump energy equals its positive local correction magnitude.
Together with the Poisson equation, this provides the resistance
interpretation of the tent correction at the marked point. -/
theorem subdivisionBump_energy (s r : ℝ)
    (hs : 0 < s) (hr0 : 0 < r) (hr1 : r < 1) :
    subdivisionEnergy s r (subdivisionBump s r) =
      s * r * (1 - r) := by
  have hsn : s ≠ 0 := ne_of_gt hs
  have hrn : r ≠ 0 := ne_of_gt hr0
  have h1n : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
  have hl : (1 - r) * s ≠ 0 := mul_ne_zero h1n hsn
  have hr : r * s ≠ 0 := mul_ne_zero hrn hsn
  simp [subdivisionEnergy, subdivisionBump]
  field_simp [hl, hr, hsn, hrn, h1n]
  ring

/-- The unique affine interpolant at the middle vertex, before adding
the local Poisson correction. -/
def subdivisionAffine (a b r : ℝ) (v : Fin 3) : ℝ :=
  if v = 0 then a else if v = 1 then r * a + (1 - r) * b else b

/-- Affine interpolation is harmonic at the middle vertex even when
the two lengths are unequal. -/
theorem subdivisionAffine_harmonic_middle (s r a b : ℝ)
    (hs : 0 < s) (hr0 : 0 < r) (hr1 : r < 1) :
    subdividedLaplacian s r (subdivisionAffine a b r) 1 = 0 := by
  have hsn : s ≠ 0 := ne_of_gt hs
  have hrn : r ≠ 0 := ne_of_gt hr0
  have h1n : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
  have hl : (1 - r) * s ≠ 0 := mul_ne_zero h1n hsn
  have hr : r * s ≠ 0 := mul_ne_zero hrn hsn
  simp [subdividedLaplacian, subdivisionAffine]
  field_simp [hl, hr, hsn, hrn, h1n]
  ring

/-- The corrected value is the affine endpoint interpolation minus
exactly the rank-one Green resistance s*r*(1-r). -/
def subdivisionCorrected (s r a b : ℝ) (v : Fin 3) : ℝ :=
  subdivisionAffine a b r v + subdivisionBump s r v

theorem subdivisionCorrected_middle (s r a b : ℝ) :
    subdivisionCorrected s r a b 1 =
      r * a + (1 - r) * b - s * r * (1 - r) := by
  simp [subdivisionCorrected, subdivisionAffine, subdivisionBump]
  ring

/-- The old graph's affine part contributes no *middle* charge; the
marked point introduces charge -1 exactly. -/
theorem subdivisionCorrected_middle_poisson (s r a b : ℝ)
    (hs : 0 < s) (hr0 : 0 < r) (hr1 : r < 1) :
    subdividedLaplacian s r (subdivisionCorrected s r a b) 1 = -1 := by
  have hsn : s ≠ 0 := ne_of_gt hs
  have hrn : r ≠ 0 := ne_of_gt hr0
  have h1n : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
  have hl : (1 - r) * s ≠ 0 := mul_ne_zero h1n hsn
  have hr : r * s ≠ 0 := mul_ne_zero hrn hsn
  simp [subdividedLaplacian, subdivisionCorrected,
    subdivisionAffine, subdivisionBump]
  field_simp [hl, hr, hsn, hrn, h1n]
  ring

end ArithCoh.Faltings.Degeneration
