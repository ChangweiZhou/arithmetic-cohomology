module

public import RequestProject.Jorgenson.JoLu.ScalarFourJacobi
public import RequestProject.Jorgenson.JoLu.ScalarPerpFrame
public import RequestProject.Jorgenson.JoLu.ScalarSchurGate

/-!
# R3e split with the 4-mode constant frame: `hsplit`, `hderiv` and the Krein core

The scalar trace spaces are realified complex spaces, so the constants on the two cut circles
span a 4-dimensional real space (real and imaginary `n = 0` modes on both circles). This file
replaces the `Fin 2` `ScalarSchurOpGate.ConstModeFrame` by frames `e : Fin 4 → B`:

* `frameSchurDet F e λ = det s(λ)` (the 4×4 Schur complement of `F.R λ` on `span e`),
  `frameLogDetDeriv F e λ = ∂_λ log det s(λ)`;
* **`kreinTrace_eq_frame`**: `kreinTrace F λ = frameTrace F e λ + frameLogDetDeriv F e λ`
  (`Tr(R⁻¹R′) = Tr(G R′) + ∂_λ log det s`) for `λ > 0`, any finite orthonormal frame, under
  `PoissonHS F`;
* **`ScalarSchurFrames4 D`**: orthonormal `Fin 4` frame families on the four scalar forms;
  `Ψ₄ = ScalarPerp.framePsi` (so `framePsi_fields_of_profile` applies verbatim) and
  `χ₄ = Σ± ∂_λ log det sᵢ`;
* **`ScalarSchurFrames4.hsplit`**: `D.Φ m λ = Ψ₄ m λ + χ₄ m λ` on `(0, ∞)` (R3b is discharged
  by `ScalarHS.scalarCutData_hHS*`, so no hypothesis remains);
* `ScalarSchurFrames4.hderiv` (the `hderiv` field of `SchurBlockData`, with `dᵢ = det sᵢ`),
  `hΨi_of`, `hχi_of`;
* **`ScalarSchurFrames4.toKreinCore`** and the spin-profile version
  **`ScalarSchurFrames4.toKreinCore_of_profile`** (`g = perpMajorant K₀ M₀ D₀`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarFour

open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarSchurOpGate
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.JoLu.ScalarSchurGate ArithCoh.Jorgenson.JoLu.ScalarPerp
open ArithCoh.Jorgenson.JoLu.ScalarHS
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair

section Form

variable {V B W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `det s(λ)`: the determinant of the Schur complement of `F.R λ` on `span e`. -/
def frameSchurDet (F : ClosedForm V B W) (e : ι → B) (lam : ℝ) : ℝ := (schurMat e F.R lam).det

/-- `∂_λ log det s(λ)`. -/
def frameLogDetDeriv (F : ClosedForm V B W) (e : ι → B) (lam : ℝ) : ℝ :=
  deriv (fun y => Real.log (frameSchurDet F e y)) lam

variable (F : ClosedForm V B W) {e : ι → B} (he : Orthonormal ℝ e)
include he

/-- **The Schur split of `Tr(R⁻¹R′)`, derivative form, any finite frame.** -/
theorem hasDerivAt_log_frameSchurDet {lam : ℝ} (hlam : 0 < lam)
    (hnuc : IsNuclear (deriv F.R lam)) :
    frameSchurDet F e lam ≠ 0 ∧
    HasDerivAt (fun y => Real.log (frameSchurDet F e y)) (kreinTrace F lam - frameTrace F e lam)
      lam := by
  have hR : HasDerivAt F.R (deriv F.R lam) lam :=
    (F.hasDerivAt_R hlam).differentiableAt.hasDerivAt
  have h1 : (F.toFormData lam hlam).dtnInv * F.R lam = 1 := by
    ext φ
    rw [ContinuousLinearMap.mul_apply, F.R_of_pos hlam, ContinuousLinearMap.one_apply]
    exact (F.toFormData lam hlam).dtnInv_dtn φ
  have h2 : F.R lam * (F.toFormData lam hlam).dtnInv = 1 := by
    ext φ
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
    exact F.R_dtnInv hlam φ
  rw [kreinTrace_of_pos F hlam]
  exact hasDerivAt_log_det_schurMat he hR hnuc h1 h2 (isUnit_bordered_of_pos F he hlam)

/-- **`Tr(R⁻¹R′) = Tr(G R′) + ∂_λ log det s`** under R3b, any finite orthonormal frame. -/
theorem kreinTrace_eq_frame (hP : PoissonHS F) {lam : ℝ} (hlam : 0 < lam) :
    kreinTrace F lam = frameTrace F e lam + frameLogDetDeriv F e lam := by
  rw [frameLogDetDeriv, (hasDerivAt_log_frameSchurDet F he hlam
    (ConstModeFrame.isNuclear_deriv_of_poissonHS hP hlam)).2.deriv]
  ring

theorem hasDerivAt_log_frameSchurDet_of_hs (hP : PoissonHS F) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun y => Real.log (frameSchurDet F e y)) (frameLogDetDeriv F e lam) lam := by
  have h := (hasDerivAt_log_frameSchurDet F he hlam
    (ConstModeFrame.isNuclear_deriv_of_poissonHS hP hlam)).2
  rwa [kreinTrace_eq_frame F he hP hlam, add_sub_cancel_left] at h

theorem frameSchurDet_ne_zero (hP : PoissonHS F) {lam : ℝ} (hlam : 0 < lam) :
    frameSchurDet F e lam ≠ 0 :=
  (hasDerivAt_log_frameSchurDet F he hlam
    (ConstModeFrame.isNuclear_deriv_of_poissonHS hP hlam)).1

end Form

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}

/-- **Four-mode constant frames on the four scalar forms of a pair**: orthonormal
`Fin 4`-frames (intended: real and imaginary constants on both cut circles). -/
structure ScalarSchurFrames4 (D : ScalarCutData p) where
  e₁ : ℕ → Fin 4 → TwoCircleTraceSpace
  e₀ : ℕ → Fin 4 → TwoCircleTraceSpace
  e₁' : ℕ → Fin 4 → TwoCircleTraceSpace
  e₀' : ℕ → Fin 4 → TwoCircleTraceSpace
  h₁ : ∀ m, Orthonormal ℝ (e₁ m)
  h₀ : ∀ m, Orthonormal ℝ (e₀ m)
  h₁' : ∀ m, Orthonormal ℝ (e₁' m)
  h₀' : ∀ m, Orthonormal ℝ (e₀' m)

namespace ScalarSchurFrames4

variable {D : ScalarCutData p} (Z : ScalarSchurFrames4 D)

/-- `Ψ₄ = Σ± Tr(G R′)`: the `C⊥` part, `C` the 4-dimensional constant space. -/
def Ψ₄ (m : ℕ) (lam : ℝ) : ℝ := framePsi D Z.e₁ Z.e₀ Z.e₁' Z.e₀' m lam

/-- The four Schur determinants `det sᵢ` (4×4 Schur complements). -/
def d₁ (m : ℕ) : ℝ → ℝ := frameSchurDet (D.F₁ m) (Z.e₁ m)
def d₀ (m : ℕ) : ℝ → ℝ := frameSchurDet (D.F₀ m) (Z.e₀ m)
def d₁' (m : ℕ) : ℝ → ℝ := frameSchurDet (D.C₁ m) (Z.e₁' m)
def d₀' (m : ℕ) : ℝ → ℝ := frameSchurDet (D.C₀ m) (Z.e₀' m)

/-- `χ₄ = Σ± ∂_λ log det sᵢ`: the 4×4 Schur-block part of the Krein integrand. -/
def χ₄ (m : ℕ) (lam : ℝ) : ℝ :=
  frameLogDetDeriv (D.F₁ m) (Z.e₁ m) lam - frameLogDetDeriv (D.F₀ m) (Z.e₀ m) lam -
    frameLogDetDeriv (D.C₁ m) (Z.e₁' m) lam + frameLogDetDeriv (D.C₀ m) (Z.e₀' m) lam

/-- **The `hsplit` field**: `Φ_m = Ψ₄ m + χ₄ m` on `(0, ∞)`. -/
theorem hsplit : ∀ m, ∀ lam ∈ Ioi (0 : ℝ), D.Φ m lam = Z.Ψ₄ m lam + Z.χ₄ m lam := by
  intro m lam hlam
  have a₁ := kreinTrace_eq_frame (D.F₁ m) (Z.h₁ m) (scalarCutData_hHSf₁ D m) hlam
  have a₀ := kreinTrace_eq_frame (D.F₀ m) (Z.h₀ m) (scalarCutData_hHSf₀ D m) hlam
  have a₁' := kreinTrace_eq_frame (D.C₁ m) (Z.h₁' m) (scalarCutData_hHSc₁ D m) hlam
  have a₀' := kreinTrace_eq_frame (D.C₀ m) (Z.h₀' m) (scalarCutData_hHSc₀ D m) hlam
  unfold ScalarCutData.Φ Ψ₄ χ₄ framePsi
  linear_combination a₁ - a₀ - a₁' + a₀'

/-- **The `hderiv` field of `SchurBlockData`** with `dᵢ = det sᵢ`. -/
theorem hderiv : ∀ m, ∀ x ∈ Ioi (0 : ℝ),
    HasDerivAt (altLog (Z.d₁ m) (Z.d₀ m) (Z.d₁' m) (Z.d₀' m)) (Z.χ₄ m x) x := by
  intro m x hx
  exact (((hasDerivAt_log_frameSchurDet_of_hs (D.F₁ m) (Z.h₁ m) (scalarCutData_hHSf₁ D m) hx).sub
    (hasDerivAt_log_frameSchurDet_of_hs (D.F₀ m) (Z.h₀ m) (scalarCutData_hHSf₀ D m) hx)).sub
    (hasDerivAt_log_frameSchurDet_of_hs (D.C₁ m) (Z.h₁' m) (scalarCutData_hHSc₁ D m) hx)).add
    (hasDerivAt_log_frameSchurDet_of_hs (D.C₀ m) (Z.h₀' m) (scalarCutData_hHSc₀ D m) hx)

/-- `Ψ₄` is integrable once `Φ` and `χ₄` are. -/
theorem hΨi_of (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0))
    (hχ : ∀ m, IntegrableOn (Z.χ₄ m) (Ioi 0)) : ∀ m, IntegrableOn (Z.Ψ₄ m) (Ioi 0) := fun m =>
  IntegrableOn.congr_fun ((hΦ m).sub (hχ m)) (fun lam hlam => by
    simp only [Pi.sub_apply]
    rw [Z.hsplit m lam hlam]
    ring) measurableSet_Ioi

/-- `χ₄` is integrable once `Φ` and `Ψ₄` are. -/
theorem hχi_of (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0))
    (hΨ : ∀ m, IntegrableOn (Z.Ψ₄ m) (Ioi 0)) : ∀ m, IntegrableOn (Z.χ₄ m) (Ioi 0) := fun m =>
  IntegrableOn.congr_fun ((hΦ m).sub (hΨ m)) (fun lam hlam => by
    simp only [Pi.sub_apply]
    rw [Z.hsplit m lam hlam]
    ring) measurableSet_Ioi

/-- **The Krein core with the 4-mode R3e split** (R3b discharged). -/
def toKreinCore
    (hδ : ∀ m lam (hlam : 0 < lam)
      (T₁ : Gluing.SpectralInputs.KreinSpectralInputs (D.F₁ m) lam hlam)
      (T₀ : Gluing.SpectralInputs.KreinSpectralInputs (D.F₀ m) lam hlam)
      (T₁' : Gluing.SpectralInputs.KreinSpectralInputs (D.C₁ m) lam hlam)
      (T₀' : Gluing.SpectralInputs.KreinSpectralInputs (D.C₀ m) lam hlam),
      ∀ t, 0 < t → Archimedean.HeatZetaBridge.spectralTrace T₁.m t -
        Archimedean.HeatZetaBridge.spectralTrace T₀.m t -
        Archimedean.HeatZetaBridge.spectralTrace T₁'.m t +
        Archimedean.HeatZetaBridge.spectralTrace T₀'.m t = 0)
    (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0)) (hχ : ∀ m, IntegrableOn (Z.χ₄ m) (Ioi 0))
    (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0))
    (hbound : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Z.Ψ₄ m lam| ≤ g lam)
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Z.Ψ₄ m lam) atTop (𝓝 0)) :
    ScalarKreinCore p :=
  ScalarKreinCore.ofCutData D hδ Z.Ψ₄ Z.χ₄ Z.hsplit (Z.hΨi_of hΦ hχ) hχ g hg hbound hlim

/-- **The Krein core from the spin profiles** (the four `C⊥` fields from
`ScalarPerp.framePsi_fields_of_profile`, majorant `perpMajorant K₀ M₀ D₀`). -/
def toKreinCore_of_profile
    (hδ : ∀ m lam (hlam : 0 < lam)
      (T₁ : Gluing.SpectralInputs.KreinSpectralInputs (D.F₁ m) lam hlam)
      (T₀ : Gluing.SpectralInputs.KreinSpectralInputs (D.F₀ m) lam hlam)
      (T₁' : Gluing.SpectralInputs.KreinSpectralInputs (D.C₁ m) lam hlam)
      (T₀' : Gluing.SpectralInputs.KreinSpectralInputs (D.C₀ m) lam hlam),
      ∀ t, 0 < t → Archimedean.HeatZetaBridge.spectralTrace T₁.m t -
        Archimedean.HeatZetaBridge.spectralTrace T₀.m t -
        Archimedean.HeatZetaBridge.spectralTrace T₁'.m t +
        Archimedean.HeatZetaBridge.spectralTrace T₀'.m t = 0)
    (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0)) (hχ : ∀ m, IntegrableOn (Z.χ₄ m) (Ioi 0))
    (ℓ T : ℕ → ℝ) {K₀ M₀ D₀ : ℝ}
    (hK : 0 ≤ K₀) (hM : 0 ≤ M₀) (hD : 0 ≤ D₀)
    (hℓ : ∀ m, 8 ≤ ℓ m) (hT : ∀ m, 4 ≤ T m)
    (hℓ' : Tendsto ℓ atTop atTop) (hT' : Tendsto T atTop atTop)
    (hcmp₁ : ∀ m lam, 0 < lam → FramePerpComparison (D.F₁ m) (D.C₁ m) (Z.e₁ m) (Z.e₁' m) lam
      K₀ M₀ (capPairA (ℓ m) (T m) lam) (derivDecay (ℓ m) (T m) D₀ lam))
    (hcmp₀ : ∀ m lam, 0 < lam → FramePerpComparison (D.F₀ m) (D.C₀ m) (Z.e₀ m) (Z.e₀' m) lam
      K₀ M₀ (capPairA (ℓ m) (T m) lam) (derivDecay (ℓ m) (T m) D₀ lam)) :
    ScalarKreinCore p :=
  have H := framePsi_fields_of_profile D Z.e₁ Z.e₀ Z.e₁' Z.e₀' Z.h₁ Z.h₀ Z.h₁' Z.h₀' ℓ T hK hM hD
    hℓ hT hℓ' hT' hcmp₁ hcmp₀
  Z.toKreinCore hδ hΦ hχ (perpMajorant K₀ M₀ D₀) H.1 H.2.1 H.2.2

@[simp] theorem toKreinCore_Ψ (hδ) (hΦ) (hχ) (g hg hbound hlim) :
    (Z.toKreinCore hδ hΦ hχ g hg hbound hlim).Ψ = Z.Ψ₄ := rfl

@[simp] theorem toKreinCore_χ (hδ) (hΦ) (hχ) (g hg hbound hlim) :
    (Z.toKreinCore hδ hΦ hχ g hg hbound hlim).χ = Z.χ₄ := rfl

end ScalarSchurFrames4

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarFour
