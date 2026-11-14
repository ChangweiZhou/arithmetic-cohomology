module

public import RequestProject.Jorgenson.Degeneration.SpinRadialPullback

/-! # The separated spin differential expression

The preceding actual Dolbeault pullback yields A v = v′−(k/f)v. Its formal
adjoint in radial Lebesgue measure is -d/dr−k/f. Their composition is the
Schrödinger expression with potential (k/f)²−k f′/f². All derivatives here
are actual derivatives. A closed operator and its spectral theory remain open.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

/-- Superpotential supplied by the actual angular spin mode. -/
def superpotential (ℓ k r : ℝ) : ℝ := k / warp ℓ r

theorem superpotential_deriv {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k r : ℝ) :
    HasDerivAt (superpotential ℓ k)
      (-(k * (ℓ * Real.sinh r)) / warp ℓ r ^ 2) r := by
  simpa [superpotential] using (hasDerivAt_const r k).div (warp_deriv ℓ r)
    (mul_ne_zero hℓ (Real.cosh_pos r).ne')

/-- The first-order factor, derived from the spin Dolbeault energy. -/
def radialFactor (ℓ k : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv v r - superpotential ℓ k r * v r

/-- The formal adjoint factor for Lebesgue radial measure. -/
def radialAdjoint (ℓ k : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv v r - superpotential ℓ k r * v r

/-- Spin potential; unlike the scalar potential this need not be pointwise positive. -/
def radialPotential (ℓ k r : ℝ) : ℝ :=
  (k / warp ℓ r) ^ 2 - k * (ℓ * Real.sinh r) / warp ℓ r ^ 2

theorem radialPotential_factor {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k r : ℝ) :
    radialPotential ℓ k r =
      superpotential ℓ k r ^ 2 + deriv (superpotential ℓ k) r := by
  rw [(superpotential_deriv hℓ k r).deriv]
  unfold radialPotential superpotential
  ring

/-- The genuine pulled-back spin energy is the square of this factor. -/
theorem fermiSpinEnergy_radialFactor {a : ℝ} (ha : 0 < a) (n : ℤ) (u : ℝ → ℝ)
    (r φ u' : ℝ) (hu : HasDerivAt u u' (orientedCoordinate a r)) :
    fermiSpinEnergy a n u r φ =
      radialFactor (2 * Real.pi * a) (frequency n (1 / 2)) (radialPullback a u) r ^ 2 := by
  exact fermiSpinEnergy_factor ha n u r φ u' hu

/-- Actual second-order differential expression from composition of the factors. -/
theorem radialFactor_composition {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k : ℝ)
    (v v₁ v₂ : ℝ → ℝ) (hv : ∀ r, HasDerivAt v (v₁ r) r)
    (hv₁ : ∀ r, HasDerivAt v₁ (v₂ r) r) (r : ℝ) :
    radialAdjoint ℓ k (radialFactor ℓ k v) r =
      -v₂ r + radialPotential ℓ k r * v r := by
  have hfirst : radialFactor ℓ k v =
      fun s => v₁ s - superpotential ℓ k s * v s := by
    funext s
    rw [radialFactor, (hv s).deriv]
  have hd := ((hv₁ r).sub ((superpotential_deriv hℓ k r).mul (hv r))).deriv
  change deriv (fun s => v₁ s - superpotential ℓ k s * v s) r = _ at hd
  rw [radialAdjoint, hfirst, hd]
  unfold radialPotential superpotential
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
