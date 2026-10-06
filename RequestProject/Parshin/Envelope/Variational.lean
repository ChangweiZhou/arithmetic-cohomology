module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Envelope
open RCLike
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable [FiniteDimensional 𝕜 F]

/-- Surjectivity makes AA* invertible on the target; this is derived,
not an assumed pseudoinverse or minimum-energy conclusion. -/
theorem gram_injective (A : E →L[𝕜] F) (hA : Function.Surjective A) :
    Function.Injective (A.comp A.adjoint) := by
  have hz (z : F) (h : (A.comp A.adjoint) z=0) : z=0 := by
    have hn := A.adjoint.apply_norm_sq_eq_inner_adjoint_left z
    simp only [ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_apply,h,
      inner_zero_left,map_zero] at hn
    have ha : A.adjoint z=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    obtain ⟨x,hx⟩ := hA z
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    calc inner 𝕜 z z = inner 𝕜 z (A x) := congrArg (inner 𝕜 z) hx.symm
      _ = inner 𝕜 (A.adjoint z) x := (A.adjoint_inner_left x z).symm
      _ = 0 := by rw [ha,inner_zero_left]
  intro z w h
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub,h,sub_self]

def gramEquiv (A : E →L[𝕜] F) (hA : Function.Surjective A) : F ≃ₗ[𝕜] F :=
  LinearEquiv.ofInjectiveEndo (A.comp A.adjoint).toLinearMap (gram_injective A hA)

/-- The canonical minimum-energy right inverse A*(AA*)^{-1}. -/
def minimumLift (A : E →L[𝕜] F) (hA : Function.Surjective A) : F →ₗ[𝕜] E :=
  A.adjoint.toLinearMap.comp (gramEquiv A hA).symm.toLinearMap

theorem minimumLift_right_inverse (A : E →L[𝕜] F) (hA : Function.Surjective A) (y : F) :
    A (minimumLift A hA y)=y := (gramEquiv A hA).apply_symm_apply y

theorem minimumLift_orthogonal (A : E →L[𝕜] F) (hA : Function.Surjective A)
    (y : F) (z : E) (hz : A z=0) : inner 𝕜 (minimumLift A hA y) z=0 := by
  change inner 𝕜 (A.adjoint ((gramEquiv A hA).symm y)) z=0
  rw [A.adjoint_inner_left,hz,inner_zero_right]

/-- Exact Pythagorean excess: every other lift has an additional kernel energy. -/
theorem lift_energy_decomposition (A : E →L[𝕜] F) (hA : Function.Surjective A)
    (y : F) (x : E) (hx : A x=y) :
    ‖x‖^2=‖minimumLift A hA y‖^2+‖x-minimumLift A hA y‖^2 := by
  have hz : A (x-minimumLift A hA y)=0 := by
    rw [map_sub,hx,minimumLift_right_inverse,sub_self]
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (minimumLift A hA y) (x-minimumLift A hA y) (minimumLift_orthogonal A hA y _ hz)
  simpa only [add_sub_cancel,pow_two] using hh

theorem minimumLift_minimal (A : E →L[𝕜] F) (hA : Function.Surjective A)
    (y : F) (x : E) (hx : A x=y) : ‖minimumLift A hA y‖ ≤ ‖x‖ := by
  have hh := lift_energy_decomposition A hA y x hx
  have h0 := norm_nonneg (minimumLift A hA y)
  have h1 := norm_nonneg x
  have h2 := sq_nonneg ‖x-minimumLift A hA y‖
  nlinarith

theorem minimumLift_unique (A : E →L[𝕜] F) (hA : Function.Surjective A)
    (y : F) (x : E) (hx : A x=y) (hn : ‖x‖=‖minimumLift A hA y‖) :
    x=minimumLift A hA y := by
  have hh := lift_energy_decomposition A hA y x hx
  rw [hn] at hh
  have hz : ‖x-minimumLift A hA y‖=0 := by nlinarith [norm_nonneg (x-minimumLift A hA y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

def quotientNorm (A : E →L[𝕜] F) (hA : Function.Surjective A) (y : F) : ℝ :=
  ‖minimumLift A hA y‖

/-- The quotient norm is the actual infimum over the entire nonempty fibre. -/
theorem quotientNorm_eq_iInf (A : E →L[𝕜] F) (hA : Function.Surjective A) (y : F) :
    quotientNorm A hA y = ⨅ x : {x : E // A x=y}, ‖x.val‖ := by
  letI : Nonempty {x : E // A x=y} := ⟨⟨minimumLift A hA y,minimumLift_right_inverse A hA y⟩⟩
  apply le_antisymm
  · apply le_ciInf
    intro x
    exact minimumLift_minimal A hA y x.val x.property
  · apply ciInf_le_of_le ⟨0,by rintro _ ⟨x,rfl⟩; exact norm_nonneg x.val⟩
      ⟨minimumLift A hA y,minimumLift_right_inverse A hA y⟩
    rfl

theorem quotientNorm_energy (A : E →L[𝕜] F) (hA : Function.Surjective A) (y : F) :
    (quotientNorm A hA y)^2=re (inner 𝕜 y ((gramEquiv A hA).symm y)) := by
  have hh := A.adjoint.apply_norm_sq_eq_inner_adjoint_left ((gramEquiv A hA).symm y)
  simpa only [quotientNorm,minimumLift,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe,ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_apply,
    show A (A.adjoint ((gramEquiv A hA).symm y))=y from minimumLift_right_inverse A hA y] using hh

theorem quotientNorm_triangle (A : E →L[𝕜] F) (hA : Function.Surjective A) (y z : F) :
    quotientNorm A hA (y+z) ≤ quotientNorm A hA y+quotientNorm A hA z := by
  unfold quotientNorm
  rw [map_add]
  exact norm_add_le _ _

theorem quotientNorm_smul (A : E →L[𝕜] F) (hA : Function.Surjective A) (c : 𝕜) (y : F) :
    quotientNorm A hA (c • y)=‖c‖*quotientNorm A hA y := by
  simp [quotientNorm,norm_smul]

theorem quotientNorm_eq_zero (A : E →L[𝕜] F) (hA : Function.Surjective A) (y : F) :
    quotientNorm A hA y=0 ↔ y=0 := by
  constructor
  · intro h
    have hz := norm_eq_zero.mp h
    rw [← minimumLift_right_inverse A hA y,hz,map_zero]
  · rintro rfl
    simp [quotientNorm]
/-- Redundancy lowers the actual quotient norm when the old source embeds
isometrically in the new source and the maps agree on it. -/
theorem quotientNorm_redundancy
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    (A : E →L[𝕜] F) (B : G →L[𝕜] F)
    (hA : Function.Surjective A) (hB : Function.Surjective B)
    (j : E →ₗᵢ[𝕜] G) (hj : ∀ x, B (j x)=A x) (y : F) :
    quotientNorm B hB y ≤ quotientNorm A hA y := by
  have hh := minimumLift_minimal B hB y (j (minimumLift A hA y))
    (by rw [hj,minimumLift_right_inverse])
  simpa only [quotientNorm,LinearIsometry.norm_map] using hh
end ArithCoh.Parshin.Envelope
