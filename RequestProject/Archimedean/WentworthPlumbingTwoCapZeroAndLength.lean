module

public import RequestProject.Archimedean.WentworthPlumbingTwoCapClosedDtN
public import RequestProject.Archimedean.WentworthPlumbingBalancedRadiusNormal
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexZeroMode

set_option autoImplicit false

/-!
# The physical balanced seam: constant kernel, radius and length normalization

The two original compact-exterior complex DtN operators have exact
physical constant mode 0, derived upstream from ORIGINAL compact
harmonic constants and Stokes. The ACTUAL angular sewing isometry
fixes the very same Haar constant mode.

Consequently the sewn two-cap scaled normal has the correct
one-dimensional zero-frequency null vector. This is the kernel
that the later PRIMED zeta determinant must remove.

The common physical Euclidean radius of the balanced neck is
r=sqrt(|t|); its arclength measure is exactly
   (2*pi*r) * probability-Haar.
The original one-cap DtN symbols are RADIUS-SCALED normals.
Thus the unscaled two-cap LOCAL EUCLIDEAN normal is
   r^{-1} * N_sewn^scaled.
After multiplying back by r, its exact source-level principal
part is 2|D| and its deviation is controlled by the two original
geometric signed-rank-one mass budgets.

IMPORTANT: This is the local Euclidean coordinate-metric
normalization. It does NOT prove that the global smoothing
surface's actual Arakelov or smooth plumbing metric equals the
Euclidean model on the seam, nor identify the BFK gluing
determinant. Those remain separate geometric producers.

SOURCE ONLY; no Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean
open ArithCoh.Archimedean.WentworthCircle

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
local notation "HC" => WentworthCircle.H

/-- Every ACTUAL original compact exterior bounded DtN
correction kills the physical constant Haar vector exactly,
not merely its zeroth Fourier coefficient. -/
theorem OriginalCompactExteriorCap.Q_constant_zero
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a) :
    cap.Q (mode 0) = 0 := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  unfold OriginalCompactExteriorCap.Q
  exact complexFibreActualExteriorBoundedFourierDefectComplex_constant_zero
    cap.C σ cap.hSmooth cap.P cap.A cap.j
    a cap.b cap.hab cap.hA cap.hB

/-- The ORIGINAL closed unbounded geometric compact-exterior
scaled normal annihilates the same constant mode. -/
theorem OriginalCompactExteriorCap.scaledNormal_constant_zero
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a) :
    cap.scaledNormal ⟨mode 0, mode_mem_domain 0⟩ = 0 := by
  rw [cap.scaledNormal_eq_absD_add_Q,
      absD_mode, frequency_zero, Complex.ofReal_zero,
      zero_smul, zero_add, cap.Q_constant_zero]

/-- The sewing phase map fixes the original unit constant,
so both genuine geometric compact-exterior normals
annihilate one and the SAME sewn constant boundary datum. -/
theorem twoCapSewnScaledNormal_constant_zero
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) :
    twoCapSewnScaledNormal σ plus minus t
      ⟨mode 0, mode_mem_domain 0⟩ = 0 := by
  let phi : Angle := (t.arg : Angle)
  let f0 : absDDomain := ⟨mode 0, mode_mem_domain 0⟩
  have hU : sewingHaarCLM phi (mode 0) = mode 0 :=
    sewingHaarCLM_mode_zero phi
  have hRefl :
      (⟨sewingHaarCLM phi f0.val,
        sewingHaarCLM_mem_absDDomain phi f0⟩ : absDDomain) = f0 := by
    apply Subtype.ext
    exact hU
  change plus.scaledNormal f0 +
    sewingHaarCLM phi (minus.scaledNormal
      ⟨sewingHaarCLM phi f0.val,
        sewingHaarCLM_mem_absDDomain phi f0⟩) = 0
  rw [hRefl, plus.scaledNormal_constant_zero,
      minus.scaledNormal_constant_zero, map_zero]
  simp

/-- The balanced physical coordinate seam has exactly
the arclength measure (2*pi*r) times the ORIGINAL
probability Haar measure, with no suppressed length factor. -/
theorem balanced_seam_arcLength_probabilityHaar
    (t : ℂ) (ht : t ≠ 0) :
    arcLength (balancedRadius t) =
      ENNReal.ofReal (2*Real.pi*balancedRadius t) •
        AddCircle.haarAddCircle :=
  arcLength_eq (balancedRadius t)
    (balancedRadius_pos t ht).le

/-- From the already constructed TWO actual radius-SCALED
compact-exterior normals, form the physical LOCAL EUCLIDEAN
unscaled two-cap normal, with the SAME common balanced neck
radius for both sides. This is NOT a global Arakelov-metric
Dirichlet-to-Neumann operator. -/
noncomputable def twoCapEuclideanUnscaledNormal
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) (f : absDDomain) : HC :=
  ((balancedRadius t)⁻¹ : ℂ) •
    twoCapSewnScaledNormal σ plus minus t f

/-- On a genuinely BALANCED cut exp(a)=sqrt(|t|), the ORIGINAL
Euclidean unscaled normal's radius-scaled principal part is
2|D|, with exactly the original sewn geometric correction.
The factor 1/r is NOT hidden in the Fourier definition. -/
theorem twoCapEuclideanUnscaledNormal_balanced_identity
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) (ht : t ≠ 0)
    (hBalanced : Real.exp a = balancedRadius t)
    (f : absDDomain) :
    (balancedRadius t : ℂ) •
        twoCapEuclideanUnscaledNormal σ plus minus t f =
      (2 : ℂ) • absD f +
        (twoCapSewnQ σ plus minus t) f.val := by
  have hR : (balancedRadius t : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr
      (ne_of_gt (balancedRadius_pos t ht))
  unfold twoCapEuclideanUnscaledNormal
  rw [smul_smul, mul_inv_cancel₀ hR, one_smul]
  exact twoCapSewnScaledNormal_action σ plus minus t f

/-- The TRUE ORIGINAL pair of compact-exterior constants gives
zero unscaled Euclidean sewn normal, independent of radius,
phase and boundary chart cutoffs. -/
theorem twoCapEuclideanUnscaledNormal_constant_zero
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) :
    twoCapEuclideanUnscaledNormal σ plus minus t
      ⟨mode 0, mode_mem_domain 0⟩ = 0 := by
  unfold twoCapEuclideanUnscaledNormal
  rw [twoCapSewnScaledNormal_constant_zero]
  simp

/-- The actual source-level physical radius-scaled sewn normal
is quantitatively near 2|D|, with an explicit bound from the
two complete original rank-one geometric corrections. The
normalization is VALID on the original full H¹ domain,
not merely the bounded constant-free Fourier mode span. -/
theorem twoCapEuclideanUnscaledNormal_error_le
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) (ht : t ≠ 0)
    (hBalanced : Real.exp a = balancedRadius t)
    (f : absDDomain) :
    ‖(balancedRadius t : ℂ) •
        twoCapEuclideanUnscaledNormal σ plus minus t f -
        (2 : ℂ) • absD f‖ ≤
      (twoCapOneSideMassBound (Real.exp (a-plus.b)) +
       twoCapOneSideMassBound (Real.exp (a-minus.b))) *
        ‖f.val‖ := by
  have hAction :=
    twoCapEuclideanUnscaledNormal_balanced_identity
      σ plus minus t ht hBalanced f
  rw [hAction, add_sub_cancel_left]
  have hNorm :
      ‖(twoCapSewnQ σ plus minus t) f.val‖ ≤
        ‖twoCapSewnQ σ plus minus t‖ * ‖f.val‖ :=
    (twoCapSewnQ σ plus minus t).le_opNorm f.val
  have hMass := twoCapSewnQ_norm_le σ plus minus t
  exact hNorm.trans (mul_le_mul_of_nonneg_right hMass (norm_nonneg f.val))

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
