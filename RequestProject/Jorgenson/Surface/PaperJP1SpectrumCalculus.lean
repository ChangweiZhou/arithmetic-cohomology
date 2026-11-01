module

public import RequestProject.Jorgenson.ForwardSphereSpinL2
public import RequestProject.Archimedean.ChartWirtinger
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Wirtinger calculus on smooth functions `ℂ → ℂ`

* `SmoothFn`: the `ℂ`-algebra of smooth (`C^∞` over `ℝ`) functions `ℂ → ℂ`; `Dz`, `Dzb`: the
  Wirtinger derivations `∂_z = (∂₁ − I ∂_I)/2`, `∂_{z̄} = (∂₁ + I ∂_I)/2` (`Dzb f = localDbar f`).
* `Dz`, `Dzb` satisfy the hypotheses of `ForwardSphereSpinGeometric.Lop_spec` for
  `z = id`, `z̄ = conj`, `v = (1 + |z|²)⁻¹`; `lop_identity`: for `P ∈ R2`,
  `−w ∂_z (w ∂_{z̄} (P w^{-n})) = (Lop n P) w^{-n}` pointwise on `ℂ`.
* `localDbar_star`: `∂̄ (f̄) = (∂_z f)‾`.
* `dz_localDbar_ofReal`: for a smooth real `F`, `∂_z ∂_{z̄} F = (Δ F)/4`.
-/

@[expose] public noncomputable section

open MvPolynomial Filter Topology
open scoped ContDiff ComplexConjugate Laplacian

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.P1Spectrum

open ArithCoh.Jorgenson.ForwardSphere.SpinGeometric ArithCoh.Jorgenson.ForwardSphere.SpinL2

/-- The holomorphic Wirtinger coefficient `(L 1 − I L I)/2`. -/
def dzCoefficient : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • (realDerivativeEval 1 - Complex.I • realDerivativeEval Complex.I)

@[simp] theorem dzCoefficient_apply (L : ℂ →L[ℝ] ℂ) :
    dzCoefficient L = (2 : ℂ)⁻¹ * (L 1 - Complex.I * L Complex.I) := rfl

/-- `∂_z f`. -/
def localDz (f : ℂ → ℂ) (z : ℂ) : ℂ := dzCoefficient (fderiv ℝ f z)

/-! ### The algebra of smooth functions and its Wirtinger derivations -/

/-- Smooth functions `ℂ → ℂ`. -/
def SmoothFn : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :=
    (ha.mul hb : ContDiff ℝ ∞ fun x => a x * b x)
  add_mem' {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :=
    (ha.add hb : ContDiff ℝ ∞ fun x => a x + b x)
  algebraMap_mem' c := (contDiff_const : ContDiff ℝ ∞ fun _ : ℂ => c)

theorem mem_SmoothFn {f : ℂ → ℂ} : f ∈ SmoothFn ↔ ContDiff ℝ ∞ f := Iff.rfl

theorem smoothFn_smooth (f : SmoothFn) : ContDiff ℝ ∞ (f : ℂ → ℂ) := f.2

theorem contDiff_coeff_fderiv (Λ : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun z => Λ (fderiv ℝ f z) :=
  (Λ.restrictScalars ℝ).contDiff.comp (hf.fderiv_right (m := ∞) le_rfl)

/-- The linear map `f ↦ Λ ∘ df`. -/
def wirtLin (Λ : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ) : SmoothFn →ₗ[ℂ] SmoothFn where
  toFun f := ⟨fun z => Λ (fderiv ℝ (f : ℂ → ℂ) z), contDiff_coeff_fderiv Λ (smoothFn_smooth f)⟩
  map_add' f g := by
    apply Subtype.ext; funext z
    change Λ (fderiv ℝ (fun z => (f : ℂ → ℂ) z + (g : ℂ → ℂ) z) z) =
      Λ (fderiv ℝ (f : ℂ → ℂ) z) + Λ (fderiv ℝ (g : ℂ → ℂ) z)
    rw [fderiv_fun_add ((smoothFn_smooth f).differentiable (by simp) z) ((smoothFn_smooth g).differentiable (by simp) z),
      map_add]
  map_smul' c f := by
    apply Subtype.ext; funext z
    change Λ (fderiv ℝ (fun z => c • (f : ℂ → ℂ) z) z) = c • Λ (fderiv ℝ (f : ℂ → ℂ) z)
    rw [fderiv_fun_const_smul ((smoothFn_smooth f).differentiable (by simp) z), map_smul]

/-- The derivation `f ↦ Λ ∘ df` (for a `ℂ`-linear coefficient `Λ`). -/
def wirt (Λ : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ) : Derivation ℂ SmoothFn SmoothFn :=
  Derivation.mk' (wirtLin Λ) fun f g => by
    apply Subtype.ext; funext z
    change Λ (fderiv ℝ (fun z => (f : ℂ → ℂ) z * (g : ℂ → ℂ) z) z) =
      (f : ℂ → ℂ) z * Λ (fderiv ℝ (g : ℂ → ℂ) z) + (g : ℂ → ℂ) z * Λ (fderiv ℝ (f : ℂ → ℂ) z)
    rw [fderiv_fun_mul ((smoothFn_smooth f).differentiable (by simp) z) ((smoothFn_smooth g).differentiable (by simp) z),
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem wirt_apply (Λ : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ) (f : SmoothFn) (z : ℂ) :
    (wirt Λ f : ℂ → ℂ) z = Λ (fderiv ℝ (f : ℂ → ℂ) z) := rfl

/-- `∂_z`. -/
abbrev Dz : Derivation ℂ SmoothFn SmoothFn := wirt dzCoefficient
/-- `∂_{z̄}`. -/
abbrev Dzb : Derivation ℂ SmoothFn SmoothFn := wirt dbarCoefficient

/-- The coordinate `z`. -/
def zA : SmoothFn := ⟨id, mem_SmoothFn.mpr contDiff_id⟩
/-- The coordinate `z̄`. -/
def zbA : SmoothFn := ⟨fun z => conj z, mem_SmoothFn.mpr Complex.conjCLE.contDiff⟩

theorem fderiv_conj (z : ℂ) : fderiv ℝ (fun z : ℂ => conj z) z = Complex.conjCLE.toContinuousLinearMap :=
  Complex.conjCLE.toContinuousLinearMap.fderiv

theorem Dz_zA : Dz zA = 1 := by
  apply Subtype.ext; funext z
  change dzCoefficient (fderiv ℝ id z) = 1
  rw [fderiv_id]; simp [Complex.I_mul_I]; ring

theorem Dz_zbA : Dz zbA = 0 := by
  apply Subtype.ext; funext z
  change dzCoefficient (fderiv ℝ (fun z : ℂ => conj z) z) = 0
  rw [fderiv_conj]; simp

theorem Dzb_zA : Dzb zA = 0 := by
  apply Subtype.ext; funext z
  change dbarCoefficient (fderiv ℝ id z) = 0
  rw [fderiv_id]; simp [Complex.I_mul_I]

theorem Dzb_zbA : Dzb zbA = 1 := by
  apply Subtype.ext; funext z
  change dbarCoefficient (fderiv ℝ (fun z : ℂ => conj z) z) = 1
  rw [fderiv_conj]; simp; ring

/-- `w = 1 + |z|²` as a complex function. -/
def wc (z : ℂ) : ℂ := ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)

theorem wc_ne_zero (z : ℂ) : wc z ≠ 0 := by
  unfold wc; exact_mod_cast (show (0 : ℝ) < 1 + ‖z‖ ^ 2 by positivity).ne'

theorem contDiff_wc : ContDiff ℝ ∞ wc :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_norm_sq ℝ))

/-- `v = w⁻¹`. -/
def vA : SmoothFn := ⟨fun z => (wc z)⁻¹, mem_SmoothFn.mpr (contDiff_wc.inv wc_ne_zero)⟩

theorem one_add_mul_conj (z : ℂ) : 1 + z * conj z = wc z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, wc]; push_cast; ring

theorem coe_one_add_zA_zbA : ((1 + zA * zbA : SmoothFn) : ℂ → ℂ) = wc := by
  funext z; exact one_add_mul_conj z

theorem hv : (1 + zA * zbA) * vA = 1 := by
  apply Subtype.ext; funext z
  change (1 + z * conj z) * (wc z)⁻¹ = 1
  rw [one_add_mul_conj, mul_inv_cancel₀ (wc_ne_zero z)]

theorem coe_ev (P : R2) : ((ev zA zbA P : SmoothFn) : ℂ → ℂ) = ev2 P := by
  induction P using MvPolynomial.induction_on with
  | C a => funext z; simp [ev, ev2]
  | add p q hp hq => rw [map_add, Subalgebra.coe_add, hp, hq]; funext z; simp [ev2]
  | mul_X p i hp =>
    rw [map_mul, Subalgebra.coe_mul, hp]
    funext z
    fin_cases i
    · simp [ev, ev2]; left; rfl
    · simp [ev, ev2]; left; rfl

theorem coe_vA_pow (n : ℕ) : ((vA ^ n : SmoothFn) : ℂ → ℂ) = fun z => (wc z)⁻¹ ^ n := by
  funext z; rw [SubmonoidClass.coe_pow]; rfl

/-- **Lop as a differential operator**: `−w ∂_z (w ∂_{z̄} (P w^{-n})) = (Lop n P) w^{-n}`
(in `SmoothFn`). -/
theorem lop_identity (n : ℕ) (P : R2) :
    -((1 + zA * zbA) * Dz ((1 + zA * zbA) * Dzb (ev zA zbA P * vA ^ n))) =
      ev zA zbA (Lop n P) * vA ^ n :=
  Lop_spec Dz Dzb Dz_zA Dz_zbA Dzb_zA Dzb_zbA vA hv n P

theorem coe_ev_mul_vA_pow (n : ℕ) (P : R2) :
    ((ev zA zbA P * vA ^ n : SmoothFn) : ℂ → ℂ) = fun z => ev2 P z / wc z ^ n := by
  funext z
  rw [Subalgebra.coe_mul, coe_ev, coe_vA_pow]
  simp [div_eq_mul_inv, inv_pow]

/-! ### Conjugation -/

theorem fderiv_star_comp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun z => star (f z)) z = Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp z hf.hasFDerivAt
  have e : (fun z => star (f z)) = Complex.conjCLE.toContinuousLinearMap ∘ f := by
    funext w; simp
  rw [e, h.fderiv]

/-- `∂̄ (f̄) = (∂_z f)‾`. -/
theorem localDbar_star {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    localDbar (fun z => star (f z)) z = star (localDz f z) := by
  simp only [localDbar, localDz, fderiv_star_comp hf, dbarCoefficient_apply, dzCoefficient_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
  simp only [Complex.star_def, map_mul, map_sub, map_inv₀, Complex.conj_I, map_ofNat]
  ring

/-! ### `∂_z ∂_{z̄} = Δ/4` on real functions -/

theorem localDbar_ofReal {F : ℂ → ℝ} (hF : Differentiable ℝ F) (w : ℂ) :
    localDbar (fun w => (F w : ℂ)) w =
      (2 : ℂ)⁻¹ * ((fderiv ℝ F w 1 : ℂ) + Complex.I * (fderiv ℝ F w Complex.I : ℂ)) := by
  have h : HasFDerivAt (fun w => (F w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ F w)) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w (hF w).hasFDerivAt
  simp only [localDbar, h.fderiv, dbarCoefficient_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply]

/-- `∂_z ∂_{z̄} F = (Δ F)/4` for smooth real `F`. -/
theorem dz_localDbar_ofReal {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) (z : ℂ) :
    localDz (fun z => localDbar (fun w => (F w : ℂ)) z) z = ((Δ F z : ℝ) : ℂ) / 4 := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have hF2 : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((hF.fderiv_right (m := ∞) le_rfl).differentiable (by simp)) z
  set F2 := fderiv ℝ (fderiv ℝ F) z
  have d1 : ∀ v : ℂ, HasFDerivAt (fun w => fderiv ℝ F w v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp F2) z := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hF2.hasFDerivAt
  have e : ∀ v : ℂ, HasFDerivAt (fun w => ((fderiv ℝ F w v : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ v).comp F2)) z := fun v =>
    Complex.ofRealCLM.hasFDerivAt.comp z (d1 v)
  have hh : HasFDerivAt (fun w : ℂ => (2 : ℂ)⁻¹ *
      (((fderiv ℝ F w 1 : ℝ) : ℂ) + Complex.I * ((fderiv ℝ F w Complex.I : ℝ) : ℂ)))
      ((2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ 1).comp F2) +
        Complex.I • Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp F2))) z :=
    ((e 1).add ((e Complex.I).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
  have hfun : (fun z => localDbar (fun w => (F w : ℂ)) z) = fun w =>
      (2 : ℂ)⁻¹ * (((fderiv ℝ F w 1 : ℝ) : ℂ) + Complex.I * ((fderiv ℝ F w Complex.I : ℝ) : ℂ)) := by
    funext w; exact localDbar_ofReal hd w
  have hsymm := (hF.contDiffAt (x := z)).isSymmSndFDerivAt (by simp; exact ENat.LEInfty.out)
  rw [localDz, hfun, hh.fderiv, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, dzCoefficient_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  have hs : F2 Complex.I 1 = F2 1 Complex.I := hsymm Complex.I 1
  rw [hs]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end ArithCoh.Archimedean.AtlasPort.PaperJ.P1Spectrum
