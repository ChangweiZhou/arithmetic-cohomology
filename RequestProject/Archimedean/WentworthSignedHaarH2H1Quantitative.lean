module

public import RequestProject.Archimedean.WentworthFourierH2ToH1Interpolation
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Quantitative signed-Haar H² + L² -> joint H¹ graph approximation

The earlier Wentworth Fourier interpolation theorem proves

  || |D|f - |D|g ||²
    <= ||f-g|| (|| |D|²f || + || |D|²g ||)

on the true two-sided probability-Haar maximal Fourier domain,
using the verified Fourier symmetry and Cauchy–Schwarz interface.

For the geometric quartic annulus producer it is useful to retain
an EXPLICIT bound depending only on a uniform H² budget M and the
squared L² error ε:

  || |D|f - |D|g ||²
    <= sqrt(ε) (sqrt(M) + || |D|²g ||).

Thus the original outer Dirichlet approximation rate O(δ) for
the squared L² error, combined with uniform H², implies a
quantitative O(δ^(1/2)) bound for the squared Fourier normal error.
The actual geometric normal is obtained later using the already
constructed bounded original Fourier correction Q_geom.

No Lean/lake compilation or kernel audit was run.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped Topology InnerProductSpace

/-- Quantitative, genuine two-sided Haar H¹ interpolation bound
without any externally assumed Sobolev trace or elliptic estimate. -/
theorem absD_difference_norm_sq_le_of_H2_and_L2_sq
    (f g : absDDomain)
    (hf2 : absD f ∈ absDDomain)
    (hg2 : absD g ∈ absDDomain)
    (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hF2 : ‖absD ⟨absD f, hf2⟩‖ ^ 2 ≤ M)
    (hL2 : ‖f.val - g.val‖ ^ 2 ≤ ε) :
    ‖absD f - absD g‖ ^ 2 ≤
      Real.sqrt ε * (Real.sqrt M +
        ‖absD ⟨absD g, hg2⟩‖) := by
  have hNormF2 :
      ‖absD ⟨absD f, hf2⟩‖ ≤ Real.sqrt M := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (Real.sqrt_nonneg _)).mpr
    rwa [Real.sq_sqrt hM]
  have hNormL2 : ‖f.val - g.val‖ ≤ Real.sqrt ε := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (Real.sqrt_nonneg _)).mpr
    rwa [Real.sq_sqrt hε]
  have hInterp :=
    absD_difference_norm_sq_le_second_norms f g hf2 hg2
  calc
    ‖absD f - absD g‖ ^ 2 ≤
        ‖f.val - g.val‖ *
        (‖absD ⟨absD f, hf2⟩‖ +
          ‖absD ⟨absD g, hg2⟩‖) := hInterp
    _ ≤ Real.sqrt ε *
        (‖absD ⟨absD f, hf2⟩‖ +
          ‖absD ⟨absD g, hg2⟩‖) :=
        mul_le_mul_of_nonneg_right hNormL2
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ Real.sqrt ε *
        (Real.sqrt M + ‖absD ⟨absD g, hg2⟩‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right hNormF2 _)
          (Real.sqrt_nonneg ε)

/-- The original real sine/cosine Fourier eigenvalue identity
forces TWO genuine maximal |D| derivatives to exist, rather than
assuming a mode is infinitely smooth in some external Sobolev
model. -/
theorem absD_real_eigenmode_second_mem
    (v : H) (hv : v ∈ absDDomain) (ω : ℝ)
    (hEig : absD ⟨v, hv⟩ = (ω : ℂ) • v) :
    absD ⟨v, hv⟩ ∈ absDDomain := by
  rw [hEig]
  exact absDDomain.smul_mem (ω : ℂ) hv

end ArithCoh.Archimedean.WentworthCircle
end
