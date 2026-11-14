module

public import RequestProject.Jorgenson.JoLu.ScalarSchurOp
public import RequestProject.Jorgenson.JoLu.ScalarSchurGate

/-!
# R3e split wired into the scalar gate: `hsplit` from the Schur trace identity

`JoLu.ScalarSchurOp` proves the infinite-dimensional block identity
`Tr(R⁻¹R′) = Tr(R_⊥⁻¹R_⊥′) + ∂_λ log det s`. This file applies it to the DtN family
`R(λ) = F.R λ` of a closed form `F` and to the four scalar forms of a pair.

* **`ConstModeFrame F`**: an orthonormal pair `e : Fin 2 → B` in the trace space of `F`
  (the normalized constants on the two cut circles, which span `C`);
* `ConstModeFrame.isUnit_bordered`: for `λ > 0` the compression `R_⊥(λ)` is invertible
  (the DtN operator is coercive). No invertibility hypothesis is left;
* **`ConstModeFrame.kreinTrace_eq`**: for `λ > 0` with `R′(λ)` nuclear,
  `kreinTrace F λ = perpTrace λ + schurLogDetDeriv λ`, i.e.
  `Tr(R⁻¹R′) = Tr(G R′) + ∂_λ log det s(λ)`, and `det s(λ) ≠ 0`;
* **`ScalarSchurFrames D`**: frames on the four scalar forms of `D : ScalarCutData p`, with
  `Ψ m = Σ± perpTrace` (the `C⊥` part) and `χ m = Σ± ∂_λ log det sᵢ` (the 2×2 Schur block);
* **`ScalarSchurFrames.hsplit`**: the field `hsplit` of `ScalarKreinCore`, from `PoissonHS`
  (R3b) on the four forms;
* `ScalarSchurFrames.hderiv`: the field `hderiv` of `SchurBlockData` (with `dᵢ = det sᵢ`);
* `ScalarSchurFrames.hΨi_of`, `hχi_of`: either integrability field from the other and the
  integrability of `Φ`;
* `ScalarSchurFrames.toKreinCore`, `ScalarSchurFrames.toSchurBlockData`: the residual
  structures with `Ψ, χ, hsplit, hΨi` (resp. `d, hderiv`) supplied.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarSchurOpGate

open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarForms
open ArithCoh.Jorgenson.JoLu.ScalarAssembly ArithCoh.Jorgenson.JoLu.ScalarSchurGate
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair

section Form

variable {V B W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- **The constant-mode frame of a closed form**: an orthonormal pair in its trace space,
spanning the 2-dimensional space `C` (constants on the two cut circles). -/
structure ConstModeFrame (F : ClosedForm V B W) where
  e : Fin 2 → B
  orthonormal : Orthonormal ℝ e

namespace ConstModeFrame

variable {F : ClosedForm V B W} (E : ConstModeFrame F)

/-- The `C⊥` part `Tr(R_⊥⁻¹ R_⊥′) = Tr(G R′)` of the Krein integrand. -/
def perpTrace (lam : ℝ) : ℝ := trace (perpInv E.e (F.R lam) * deriv F.R lam)

/-- `det s(λ)`, the determinant of the 2×2 Schur complement on `C`. -/
def schurDet (lam : ℝ) : ℝ := (schurMat E.e F.R lam).det

/-- `∂_λ log det s(λ)`. -/
def schurLogDetDeriv (lam : ℝ) : ℝ := deriv (fun y => Real.log (E.schurDet y)) lam

/-- For `λ > 0` the compression `R_⊥(λ)` of the DtN operator is invertible. -/
theorem isUnit_bordered {lam : ℝ} (hlam : 0 < lam) : IsUnit (bordered E.e (F.R lam)) := by
  obtain ⟨C, hC, h⟩ := (F.toFormData lam hlam).dtn_lower_bound
  rw [F.R_of_pos hlam]
  exact ScalarSchurOp.isUnit_bordered E.orthonormal hC h

/-- **The Schur split of `Tr(R⁻¹R′)`, derivative form**: `det s(λ) ≠ 0` and
`(log det s)′(λ) = kreinTrace F λ − Tr(G R′)`. -/
theorem hasDerivAt_log_schurDet {lam : ℝ} (hlam : 0 < lam) (hnuc : IsNuclear (deriv F.R lam)) :
    E.schurDet lam ≠ 0 ∧
    HasDerivAt (fun y => Real.log (E.schurDet y)) (kreinTrace F lam - E.perpTrace lam) lam := by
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
  exact hasDerivAt_log_det_schurMat E.orthonormal hR hnuc h1 h2 (E.isUnit_bordered hlam)

/-- **`Tr(R⁻¹R′) = Tr(R_⊥⁻¹R_⊥′) + ∂_λ log det s`** for the DtN family of a closed form. -/
theorem kreinTrace_eq {lam : ℝ} (hlam : 0 < lam) (hnuc : IsNuclear (deriv F.R lam)) :
    kreinTrace F lam = E.perpTrace lam + E.schurLogDetDeriv lam := by
  rw [schurLogDetDeriv, (E.hasDerivAt_log_schurDet hlam hnuc).2.deriv]
  ring

theorem isNuclear_deriv_of_poissonHS (hP : PoissonHS F) {lam : ℝ} (hlam : 0 < lam) :
    IsNuclear (deriv F.R lam) :=
  (ClosedForm.trace_resolvent_sub_eq_trace_dtnInv_deriv_of_hs _ hlam (hP lam hlam)).2.1

/-- `kreinTrace_eq` under R3b (`PoissonHS`). -/
theorem kreinTrace_eq_of_hs (hP : PoissonHS F) {lam : ℝ} (hlam : 0 < lam) :
    kreinTrace F lam = E.perpTrace lam + E.schurLogDetDeriv lam :=
  E.kreinTrace_eq hlam (isNuclear_deriv_of_poissonHS hP hlam)

/-- `hasDerivAt_log_schurDet` under R3b (`PoissonHS`). -/
theorem hasDerivAt_log_schurDet_of_hs (hP : PoissonHS F) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun y => Real.log (E.schurDet y)) (E.schurLogDetDeriv lam) lam := by
  have h := (E.hasDerivAt_log_schurDet hlam (isNuclear_deriv_of_poissonHS hP hlam)).2
  rwa [E.kreinTrace_eq_of_hs hP hlam, add_sub_cancel_left] at h

end ConstModeFrame

end Form

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}

/-- **Constant-mode frames on the four scalar forms of a pair.** -/
structure ScalarSchurFrames (D : ScalarCutData p) where
  E₁ : ∀ m, ConstModeFrame (D.F₁ m)
  E₀ : ∀ m, ConstModeFrame (D.F₀ m)
  E₁' : ∀ m, ConstModeFrame (D.C₁ m)
  E₀' : ∀ m, ConstModeFrame (D.C₀ m)

namespace ScalarSchurFrames

variable {D : ScalarCutData p} (Z : ScalarSchurFrames D)

/-- `Ψ_m = Σ± Tr(R_⊥⁻¹R_⊥′)`: the `C⊥` part of the Krein integrand. -/
def Ψ (m : ℕ) (lam : ℝ) : ℝ :=
  (Z.E₁ m).perpTrace lam - (Z.E₀ m).perpTrace lam - (Z.E₁' m).perpTrace lam +
    (Z.E₀' m).perpTrace lam

/-- `χ_m = Σ± ∂_λ log det sᵢ`: the 2×2 Schur-block part of the Krein integrand. -/
def χ (m : ℕ) (lam : ℝ) : ℝ :=
  (Z.E₁ m).schurLogDetDeriv lam - (Z.E₀ m).schurLogDetDeriv lam -
    (Z.E₁' m).schurLogDetDeriv lam + (Z.E₀' m).schurLogDetDeriv lam

variable (hHSf₁ : ∀ m, PoissonHS (D.F₁ m)) (hHSf₀ : ∀ m, PoissonHS (D.F₀ m))
  (hHSc₁ : ∀ m, PoissonHS (D.C₁ m)) (hHSc₀ : ∀ m, PoissonHS (D.C₀ m))
include hHSf₁ hHSf₀ hHSc₁ hHSc₀

/-- **The `hsplit` field**: `Φ_m = Ψ_m + χ_m` on `(0, ∞)`. -/
theorem hsplit : ∀ m, ∀ lam ∈ Ioi (0 : ℝ), D.Φ m lam = Z.Ψ m lam + Z.χ m lam := by
  intro m lam hlam
  have a₁ := (Z.E₁ m).kreinTrace_eq_of_hs (hHSf₁ m) hlam
  have a₀ := (Z.E₀ m).kreinTrace_eq_of_hs (hHSf₀ m) hlam
  have a₁' := (Z.E₁' m).kreinTrace_eq_of_hs (hHSc₁ m) hlam
  have a₀' := (Z.E₀' m).kreinTrace_eq_of_hs (hHSc₀ m) hlam
  unfold ScalarCutData.Φ Ψ χ
  linear_combination a₁ - a₀ - a₁' + a₀'

/-- **The `hderiv` field of `SchurBlockData`**: `χ_m = ∂_λ Σ± log det sᵢ` on `(0, ∞)`. -/
theorem hderiv : ∀ m, ∀ x ∈ Ioi (0 : ℝ),
    HasDerivAt (altLog (Z.E₁ m).schurDet (Z.E₀ m).schurDet (Z.E₁' m).schurDet
      (Z.E₀' m).schurDet) (Z.χ m x) x := by
  intro m x hx
  exact ((((Z.E₁ m).hasDerivAt_log_schurDet_of_hs (hHSf₁ m) hx).sub
    ((Z.E₀ m).hasDerivAt_log_schurDet_of_hs (hHSf₀ m) hx)).sub
    ((Z.E₁' m).hasDerivAt_log_schurDet_of_hs (hHSc₁ m) hx)).add
    ((Z.E₀' m).hasDerivAt_log_schurDet_of_hs (hHSc₀ m) hx)

/-- `Ψ_m` is integrable once `Φ_m` and `χ_m` are. -/
theorem hΨi_of (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0)) (hχ : ∀ m, IntegrableOn (Z.χ m) (Ioi 0)) :
    ∀ m, IntegrableOn (Z.Ψ m) (Ioi 0) := fun m =>
  IntegrableOn.congr_fun ((hΦ m).sub (hχ m)) (fun lam hlam => by
    simp only [Pi.sub_apply]
    rw [Z.hsplit hHSf₁ hHSf₀ hHSc₁ hHSc₀ m lam hlam]
    ring) measurableSet_Ioi

/-- `χ_m` is integrable once `Φ_m` and `Ψ_m` are. -/
theorem hχi_of (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0)) (hΨ : ∀ m, IntegrableOn (Z.Ψ m) (Ioi 0)) :
    ∀ m, IntegrableOn (Z.χ m) (Ioi 0) := fun m =>
  IntegrableOn.congr_fun ((hΦ m).sub (hΨ m)) (fun lam hlam => by
    simp only [Pi.sub_apply]
    rw [Z.hsplit hHSf₁ hHSf₀ hHSc₁ hHSc₀ m lam hlam]
    ring) measurableSet_Ioi

/-- **The Krein core with the R3e split supplied by the Schur trace identity.** -/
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
    (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0)) (hχ : ∀ m, IntegrableOn (Z.χ m) (Ioi 0))
    (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0))
    (hbound : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Z.Ψ m lam| ≤ g lam)
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Z.Ψ m lam) atTop (𝓝 0)) :
    ScalarKreinCore p where
  toScalarCutData := D
  hHSf₁ := hHSf₁
  hHSf₀ := hHSf₀
  hHSc₁ := hHSc₁
  hHSc₀ := hHSc₀
  hδ := hδ
  Ψ := Z.Ψ
  χ := Z.χ
  hsplit := Z.hsplit hHSf₁ hHSf₀ hHSc₁ hHSc₀
  hΨi := Z.hΨi_of hHSf₁ hHSf₀ hHSc₁ hHSc₀ hΦ hχ
  hχi := hχ
  g := g
  hg := hg
  hbound := hbound
  hlim := hlim

/-- **`SchurBlockData` with `dᵢ = det sᵢ` and `hderiv` supplied by the Schur trace identity.** -/
def toSchurBlockData (hχ : ∀ m, IntegrableOn (Z.χ m) (Ioi 0))
    (c₁ c₀ c₁' c₀' ℓ : ℕ → ℝ)
    (hc₁ : ∀ m, 0 < c₁ m) (hc₀ : ∀ m, 0 < c₀ m) (hc₁' : ∀ m, 0 < c₁' m)
    (hc₀' : ∀ m, 0 < c₀' m)
    (h₁ : ∀ m, Tendsto (fun x => (Z.E₁ m).schurDet x / x) (𝓝[>] 0) (𝓝 (c₁ m)))
    (h₀ : ∀ m, Tendsto (fun x => (Z.E₀ m).schurDet x / x) (𝓝[>] 0) (𝓝 (c₀ m)))
    (h₁' : ∀ m, Tendsto (fun x => (Z.E₁' m).schurDet x / x) (𝓝[>] 0) (𝓝 (c₁' m)))
    (h₀' : ∀ m, Tendsto (fun x => (Z.E₀' m).schurDet x / x) (𝓝[>] 0) (𝓝 (c₀' m)))
    (hinf : ∀ m, Tendsto (altLog (Z.E₁ m).schurDet (Z.E₀ m).schurDet (Z.E₁' m).schurDet
      (Z.E₀' m).schurDet) atTop (𝓝 (ℓ m)))
    (hlim : Tendsto (fun m => (1 / 2) * (Real.log (c₁ m) - Real.log (c₀ m) - Real.log (c₁' m) +
      Real.log (c₀' m) - ℓ m) - scalarLogVolDD p D.Lcap m) atTop (𝓝 0)) :
    SchurBlockData p D.Lcap Z.χ where
  d₁ m := (Z.E₁ m).schurDet
  d₀ m := (Z.E₀ m).schurDet
  d₁' m := (Z.E₁' m).schurDet
  d₀' m := (Z.E₀' m).schurDet
  c₁ := c₁
  c₀ := c₀
  c₁' := c₁'
  c₀' := c₀'
  ℓ := ℓ
  hc₁ := hc₁
  hc₀ := hc₀
  hc₁' := hc₁'
  hc₀' := hc₀'
  hderiv := Z.hderiv hHSf₁ hHSf₀ hHSc₁ hHSc₀
  hint := hχ
  h₁ := h₁
  h₀ := h₀
  h₁' := h₁'
  h₀' := h₀'
  hinf := hinf
  hlim := hlim

end ScalarSchurFrames

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarSchurOpGate
