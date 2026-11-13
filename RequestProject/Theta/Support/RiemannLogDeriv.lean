module

public import RequestProject.Theta.Analytic.ThetaDivisor
public import RequestProject.Theta.Analytic.ThetaMetric

/-!
# Riemann's theorem, layer R2: the single-valued corrected logarithmic derivative of `θ`

Plan step R2 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). This replaces the cut polygon: the
logarithmic derivative `∂_u log θ` jumps by `−2πi ⟨b, u⟩` under the period `a + Ωb`, and the
real-analytic correction `2πi ⟨Y⁻¹ Im z, u⟩` (`Y = Im Ω`) jumps by exactly `+2πi ⟨b, u⟩`
(`imMat_inv_mulVec_imVec_lattice`), so the sum `thetaLogDerivCorr` is periodic.

* `hasFDerivAt_intLin`, `hasFDerivAt_thetaAutFactor`: the automorphy factor
  `c(z) = exp(−πi bᵀΩb − 2πi bᵀz)` and its derivative `−2πi c(z) ⟨b, ·⟩`;
* **`fderiv_riemannTheta_add_lattice`**:
  `Dθ(z + a + Ωb) = c(z) (Dθ(z) − 2πi θ(z) ⟨b, ·⟩)`;
* **`thetaLogDeriv_add_lattice`**: `∂_u log θ(z + a + Ωb) = ∂_u log θ(z) − 2πi ⟨b, u⟩`;
* `imMat_inv_mulVec_imVec_lattice`: `Y⁻¹ Im(a + Ωb) = b`;
* **`thetaLogDerivCorr_add_lattice`**, `thetaLogDerivCorr_add_periodLattice`: the corrected
  logarithmic derivative is invariant under the period lattice.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter
open scoped Topology Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {κ : Type*} [Fintype κ]

/-- `z ↦ Σ nᵢ zᵢ` has derivative `intForm n`. -/
theorem hasFDerivAt_intLin (n : κ → ℤ) (z : κ → ℂ) :
    HasFDerivAt (fun w : κ → ℂ => thetaPair (intVec n) w) (intForm n) z := by
  have : (fun w : κ → ℂ => thetaPair (intVec n) w) = ⇑(intForm n) := by
    funext w
    simp [thetaPair, intForm, intVec]
  rw [this]
  exact (intForm n).hasFDerivAt

/-- The automorphy factor of the period `a + Ωb`. -/
def thetaAutFactor (Ω : Matrix κ κ ℂ) (b : κ → ℤ) (z : κ → ℂ) : ℂ :=
  cexp (-π * I * thetaQuad Ω (intVec b) - 2 * π * I * thetaPair (intVec b) z)

theorem thetaAutFactor_ne_zero (Ω : Matrix κ κ ℂ) (b : κ → ℤ) (z : κ → ℂ) :
    thetaAutFactor Ω b z ≠ 0 :=
  Complex.exp_ne_zero _

theorem hasFDerivAt_thetaAutFactor (Ω : Matrix κ κ ℂ) (b : κ → ℤ) (z : κ → ℂ) :
    HasFDerivAt (thetaAutFactor Ω b)
      (thetaAutFactor Ω b z • ((-(2 * π * I)) • intForm b)) z := by
  have h := (((hasFDerivAt_intLin b z).const_mul (2 * π * I)).const_sub
    (-π * I * thetaQuad Ω (intVec b))).cexp
  convert h using 1
  ext v
  simp [thetaAutFactor]

theorem riemannTheta_add_lattice' {Ω : Matrix κ κ ℂ} (hΩ : Ω.IsSymm) (a b : κ → ℤ)
    (z : κ → ℂ) :
    riemannTheta Ω (z + (intVec a + Ω *ᵥ intVec b)) = thetaAutFactor Ω b z * riemannTheta Ω z := by
  rw [← add_assoc, riemannTheta_add_lattice hΩ z a b]
  rfl

/-- **Quasi-periodicity of the derivative of `θ`.** -/
theorem fderiv_riemannTheta_add_lattice {Ω : Matrix κ κ ℂ} (hΩ : IsSiegel Ω) (a b : κ → ℤ)
    (z u : κ → ℂ) :
    fderiv ℂ (riemannTheta Ω) (z + (intVec a + Ω *ᵥ intVec b)) u =
      thetaAutFactor Ω b z *
        (fderiv ℂ (riemannTheta Ω) z u - 2 * π * I * riemannTheta Ω z * thetaPair (intVec b) u) := by
  set v := intVec a + Ω *ᵥ intVec b
  have hθ := fun x => (riemannTheta_differentiable hΩ.2 x).hasFDerivAt
  have hL : HasFDerivAt (fun w => riemannTheta Ω (w + v)) (fderiv ℂ (riemannTheta Ω) (z + v)) z :=
    by simpa using (hθ (z + v)).comp z ((hasFDerivAt_id z).add_const v)
  have hR : HasFDerivAt (fun w => thetaAutFactor Ω b w * riemannTheta Ω w)
      (thetaAutFactor Ω b z • fderiv ℂ (riemannTheta Ω) z +
        riemannTheta Ω z • (thetaAutFactor Ω b z • ((-(2 * π * I)) • intForm b))) z :=
    (hasFDerivAt_thetaAutFactor Ω b z).mul (hθ z)
  have heq : (fun w => riemannTheta Ω (w + v)) = fun w => thetaAutFactor Ω b w * riemannTheta Ω w :=
    funext fun w => riemannTheta_add_lattice' hΩ.1 a b w
  rw [heq] at hL
  rw [hL.unique hR]
  have hp : intForm b u = thetaPair (intVec b) u := by
    simp [thetaPair, intForm, intVec]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hp]
  ring

/-- The logarithmic derivative `∂_u log θ(z) = Dθ(z)u / θ(z)`. -/
def thetaLogDeriv (Ω : Matrix κ κ ℂ) (z u : κ → ℂ) : ℂ :=
  fderiv ℂ (riemannTheta Ω) z u / riemannTheta Ω z

/-- **The logarithmic derivative jumps by `−2πi ⟨b, u⟩`** under the period `a + Ωb`. -/
theorem thetaLogDeriv_add_lattice {Ω : Matrix κ κ ℂ} (hΩ : IsSiegel Ω) (a b : κ → ℤ)
    (z u : κ → ℂ) (hz : riemannTheta Ω z ≠ 0) :
    thetaLogDeriv Ω (z + (intVec a + Ω *ᵥ intVec b)) u =
      thetaLogDeriv Ω z u - 2 * π * I * thetaPair (intVec b) u := by
  unfold thetaLogDeriv
  rw [fderiv_riemannTheta_add_lattice hΩ, riemannTheta_add_lattice' hΩ.1]
  have hc := thetaAutFactor_ne_zero Ω b z
  field_simp

/-- `Y⁻¹ Im(a + Ωb) = b`. -/
theorem imMat_inv_mulVec_imVec_lattice [DecidableEq κ] {Ω : Matrix κ κ ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) (a b : κ → ℤ) :
    (imMat Ω)⁻¹ *ᵥ imVec (intVec a + Ω *ᵥ intVec b) = intRVec b := by
  rw [imVec_lattice, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_imMat hΩ),
    one_mulVec]

/-- The real-analytic correction `⟨Y⁻¹ Im z, u⟩` (complex bilinear in `u`). -/
def thetaImCorr [DecidableEq κ] (Ω : Matrix κ κ ℂ) (z u : κ → ℂ) : ℂ :=
  ∑ k, ((((imMat Ω)⁻¹ *ᵥ imVec z) k : ℝ) : ℂ) * u k

theorem thetaImCorr_add_lattice [DecidableEq κ] {Ω : Matrix κ κ ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) (a b : κ → ℤ) (z u : κ → ℂ) :
    thetaImCorr Ω (z + (intVec a + Ω *ᵥ intVec b)) u =
      thetaImCorr Ω z u + thetaPair (intVec b) u := by
  unfold thetaImCorr
  rw [imVec_add, mulVec_add, imMat_inv_mulVec_imVec_lattice hΩ]
  simp only [Pi.add_apply, ofReal_add, add_mul, Finset.sum_add_distrib, thetaPair, intVec,
    intRVec, ofReal_intCast]

/-- **The corrected logarithmic derivative** `∂_u log θ(z) + 2πi ⟨Y⁻¹ Im z, u⟩`. -/
def thetaLogDerivCorr [DecidableEq κ] (Ω : Matrix κ κ ℂ) (z u : κ → ℂ) : ℂ :=
  thetaLogDeriv Ω z u + 2 * π * I * thetaImCorr Ω z u

/-- **The corrected logarithmic derivative is periodic** (off the zeros of `θ`). -/
theorem thetaLogDerivCorr_add_lattice [DecidableEq κ] {Ω : Matrix κ κ ℂ} (hΩ : IsSiegel Ω)
    (a b : κ → ℤ) (z u : κ → ℂ) (hz : riemannTheta Ω z ≠ 0) :
    thetaLogDerivCorr Ω (z + (intVec a + Ω *ᵥ intVec b)) u = thetaLogDerivCorr Ω z u := by
  unfold thetaLogDerivCorr
  rw [thetaLogDeriv_add_lattice hΩ a b z u hz, thetaImCorr_add_lattice hΩ.2]
  ring

theorem thetaLogDerivCorr_add_periodLattice [DecidableEq κ] {Ω : Matrix κ κ ℂ}
    (hΩ : IsSiegel Ω) {v : κ → ℂ} (hv : v ∈ periodLattice Ω) (z u : κ → ℂ)
    (hz : riemannTheta Ω z ≠ 0) :
    thetaLogDerivCorr Ω (z + v) u = thetaLogDerivCorr Ω z u := by
  obtain ⟨a, b, rfl⟩ := (mem_periodLattice_iff Ω v).1 hv
  exact thetaLogDerivCorr_add_lattice hΩ a b z u hz

end ArithCoh.Theta
