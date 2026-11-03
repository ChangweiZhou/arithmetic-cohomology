module

public import RequestProject.Theta.Surface.FaltingsDeltaGeneric

/-!
# The Bergman form of the A-normalised basis is `Σ_a |ω_a^{ON}(z)|²`

Linear algebra for the coefficient check of the D04 cut: if `v_j` (the A-normalised basis) has
Gram matrix `⟨v_j, v_l⟩ = Y_{jl}` (`Y = Im Ω`, real symmetric positive definite) and `b` is an
orthonormal basis, then for every linear functional `φ` (a point evaluation in a chart),

  `ᵗ(Re φ(v)) Y⁻¹ (Re φ(v)) + ᵗ(Im φ(v)) Y⁻¹ (Im φ(v)) = Σ_a |φ(b_a)|²`.

So the θ-curvature `−2π · bergmanForm` is `−2π Σ_a |ω_a^{ON}|² = −2π g μ_Ar`.
-/

@[expose] public noncomputable section

open Complex Matrix
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `Re(ψ^* Y⁻¹ ψ) = ᵗ(Re ψ) Y⁻¹ Re ψ + ᵗ(Im ψ) Y⁻¹ Im ψ` for real `Y⁻¹`. -/
theorem thetaBil_re_im (Ω : Matrix κ κ ℂ) (ψ : κ → ℂ) :
    thetaBil Ω (fun j => (ψ j).re) (fun j => (ψ j).re) +
        thetaBil Ω (fun j => (ψ j).im) (fun j => (ψ j).im) =
      (star ψ ⬝ᵥ (((imMat Ω)⁻¹).map ((↑) : ℝ → ℂ) *ᵥ ψ)).re := by
  simp only [thetaBil, dotProduct, mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

/-- **Bergman normalisation**: the `Y⁻¹`-form on the values of a basis with Gram matrix `Y` is the
sum of squares of the values of an orthonormal basis. -/
theorem thetaBil_eq_sum_normSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Ω : Matrix κ κ ℂ) (hY : (imMat Ω).PosDef) (b : OrthonormalBasis κ ℂ E) (v : κ → E)
    (hv : ∀ j l, ⟪v j, v l⟫_ℂ = ((Ω j l).im : ℂ)) (hsymm : ∀ j l, (Ω j l).im = (Ω l j).im)
    (φ : E →ₗ[ℂ] ℂ) :
    thetaBil Ω (fun j => (φ (v j)).re) (fun j => (φ (v j)).re) +
        thetaBil Ω (fun j => (φ (v j)).im) (fun j => (φ (v j)).im) =
      ∑ a, Complex.normSq (φ (b a)) := by
  set T : Matrix κ κ ℂ := Matrix.of fun j a => ⟪b a, v j⟫_ℂ
  set β : κ → ℂ := fun a => φ (b a)
  set Yc : Matrix κ κ ℂ := (imMat Ω).map ((↑) : ℝ → ℂ)
  have hψ : (fun j => φ (v j)) = T *ᵥ β := by
    funext j
    conv_lhs => rw [← b.sum_repr' (v j)]
    simp [map_sum, map_smul, mulVec, dotProduct, T, β]
  have hYc : Yc = T * Tᴴ := by
    ext j l
    have := b.sum_inner_mul_inner (v j) (v l)
    rw [hv] at this
    simp only [Yc, Matrix.map_apply, imMat, mul_apply, conjTranspose_apply, T, of_apply,
      Complex.star_def]
    rw [hsymm j l, ← hv l j, ← b.sum_inner_mul_inner (v l) (v j)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_conj_symm, mul_comm]
  have hdetY : Yc.det ≠ 0 := by
    rw [show Yc.det = ((imMat Ω).det : ℂ) from (RingHom.map_det Complex.ofRealHom _).symm]
    exact_mod_cast hY.det_pos.ne'
  have hdetT : IsUnit T.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hdetY ?_
    rw [hYc, det_mul, h0, zero_mul]
  have hdetTh : IsUnit Tᴴ.det := by
    rw [det_conjTranspose]; exact hdetT.star
  have hZ : ((imMat Ω)⁻¹).map ((↑) : ℝ → ℂ) = Tᴴ⁻¹ * T⁻¹ := by
    have h1 : Yc * ((imMat Ω)⁻¹).map ((↑) : ℝ → ℂ) = 1 := by
      change (imMat Ω).map Complex.ofRealHom * ((imMat Ω)⁻¹).map Complex.ofRealHom = 1
      rw [← Matrix.map_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hY.det_pos.ne')]
      simp
    rw [← Matrix.mul_inv_rev, ← hYc]
    exact (inv_eq_right_inv h1).symm
  have key : (Tᴴ⁻¹ * T⁻¹) *ᵥ (T *ᵥ β) = Tᴴ⁻¹ *ᵥ β := by
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hdetT, Matrix.mul_one]
  have key2 : star (T *ᵥ β) ⬝ᵥ (Tᴴ⁻¹ *ᵥ β) = star β ⬝ᵥ β := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ hdetTh, one_mulVec]
  rw [thetaBil_re_im, hψ, hZ, key, key2]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.normSq_apply]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, β]

end ArithCoh.Theta
