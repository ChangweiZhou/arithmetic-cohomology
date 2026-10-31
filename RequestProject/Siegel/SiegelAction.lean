import RequestProject.Siegel.SiegelSpace

/-! # Real symplectic matrices act on the Siegel upper half-space

* `siegelDen_det_ne_zero`: for `M ∈ Sp_{2g}(ℝ)` and `Z ∈ 𝔥_g`, `det (CZ + D) ≠ 0`.
* `siegelAct_mem`: `M · Z ∈ 𝔥_g`, with `Im (M · Z) = (CZ+D)⁻ᴴ (Im Z) (CZ+D)⁻¹`
  (`siegelAct_im_cast`).
-/

open Matrix Complex
open scoped ComplexOrder

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

theorem siegelCast_posDef_iff {Y : Matrix (Fin g) (Fin g) ℝ} :
    (siegelCast Y).PosDef ↔ Y.PosDef := by
  refine ⟨fun h => ?_, siegelCast_posDef⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    have := congrFun (congrFun h.1 i) j
    simp [Matrix.conjTranspose_apply] at this
    simpa [Matrix.conjTranspose_apply] using this
  · intro x hx
    have hxc : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0; apply hx; funext i; have := congrFun h0 i; simpa using this
    have hp := h.dotProduct_mulVec_pos hxc
    have : star (fun i => (x i : ℂ)) ⬝ᵥ (siegelCast Y *ᵥ fun i => (x i : ℂ)) =
        ((star x ⬝ᵥ (Y *ᵥ x) : ℝ) : ℂ) := by
      simp [dotProduct, mulVec]
    rw [this] at hp
    exact_mod_cast hp

/-- For symmetric `Z`, `Z - Zᴴ = 2i · Im Z`. -/
theorem siegel_sub_conjTranspose {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Zᵀ = Z) :
    Z - Zᴴ = (2 * Complex.I) • siegelCast (Z.map Complex.im) := by
  ext i j
  have hij : Z j i = Z i j := by simpa using congrFun (congrFun hZ i) j
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, hij, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  apply Complex.ext <;> simp; ring

theorem siegelDen_det_ne_zero {M : SiegelMat g} (hM : M ∈ symplecticGroup (Fin g) ℝ)
    {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z ∈ siegelSpace g) : (siegelDen M Z).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hQv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have key := congrArg (fun X : Matrix (Fin g) (Fin g) ℂ => star v ⬝ᵥ (X *ᵥ v))
    (siegel_num_den_conj hM Z)
  simp only [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, hQv,
    Matrix.mulVec_zero, sub_zero] at key
  rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hQv, star_zero, zero_dotProduct,
    ← dotProduct_sub, ← Matrix.sub_mulVec, siegel_sub_conjTranspose hZ.1, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul] at key
  have hp := (siegelCast_posDef hZ.2).dotProduct_mulVec_pos hv
  have h2 : (2 * Complex.I) ≠ 0 := by simp
  have := (mul_eq_zero.mp key.symm).resolve_left h2
  rw [this] at hp; exact lt_irrefl _ hp


theorem siegelAct_transpose {M : SiegelMat g} (hM : M ∈ symplecticGroup (Fin g) ℝ)
    {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z ∈ siegelSpace g) :
    (siegelAct M Z)ᵀ = siegelAct M Z := by
  have hu : IsUnit (siegelDen M Z).det := isUnit_iff_ne_zero.mpr (siegelDen_det_ne_zero hM hZ)
  have hut : IsUnit (siegelDen M Z)ᵀ.det := by rwa [Matrix.det_transpose]
  have e := siegel_num_den_transpose hM hZ.1
  simp only [siegelAct, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc ((siegelDen M Z)ᵀ)⁻¹ * (siegelNum M Z)ᵀ
      = ((siegelDen M Z)ᵀ)⁻¹ * ((siegelNum M Z)ᵀ * siegelDen M Z) * (siegelDen M Z)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = siegelNum M Z * (siegelDen M Z)⁻¹ := by
        rw [e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hut, Matrix.one_mul]

theorem siegelAct_im_cast {M : SiegelMat g} (hM : M ∈ symplecticGroup (Fin g) ℝ)
    {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z ∈ siegelSpace g) :
    siegelCast ((siegelAct M Z).map Complex.im) =
      ((siegelDen M Z)⁻¹)ᴴ * siegelCast (Z.map Complex.im) * (siegelDen M Z)⁻¹ := by
  have hu : IsUnit (siegelDen M Z).det := isUnit_iff_ne_zero.mpr (siegelDen_det_ne_zero hM hZ)
  have h2 : (2 * Complex.I) ≠ 0 := by simp
  apply smul_right_injective _ h2
  simp only
  rw [← siegel_sub_conjTranspose (siegelAct_transpose hM hZ), ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← siegel_sub_conjTranspose hZ.1, ← siegel_num_den_conj hM Z]
  have hQ : ((siegelDen M Z)⁻¹)ᴴ * (siegelDen M Z)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.conjTranspose_one]
  simp only [siegelAct, Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · rw [← Matrix.mul_assoc ((siegelDen M Z)⁻¹ᴴ), hQ, Matrix.one_mul]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- **Real symplectic matrices act on `𝔥_g`.** -/
theorem siegelAct_mem {M : SiegelMat g} (hM : M ∈ symplecticGroup (Fin g) ℝ)
    {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z ∈ siegelSpace g) :
    siegelAct M Z ∈ siegelSpace g := by
  refine ⟨siegelAct_transpose hM hZ, ?_⟩
  rw [← siegelCast_posDef_iff, siegelAct_im_cast hM hZ]
  apply PosDef.conjTranspose_mul_mul_same (siegelCast_posDef hZ.2)
  have hu : IsUnit (siegelDen M Z)⁻¹ := by
    rw [Matrix.isUnit_nonsing_inv_iff, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (siegelDen_det_ne_zero hM hZ)
  exact Matrix.mulVec_injective_iff_isUnit.mpr hu

end ArithCoh.Siegel
