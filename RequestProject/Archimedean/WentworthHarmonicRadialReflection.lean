module

public import RequestProject.Archimedean.WentworthLogPolarLaplacian

set_option autoImplicit false

/-! Radial reflection preserves the literal two-dimensional harmonic equation.
This constructs harmonic decaying annular tests by reflecting the original
smooth Cartesian disk-mode functions; no abstract PDE is supplied. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar

def radialReflect (b : ℝ) (p : Plane) : Plane :=
  (2 * b - p.1, p.2)

def radialReflectField (b : ℝ) (u : Plane → ℝ) (p : Plane) : ℝ :=
  u (radialReflect b p)

theorem radialReflect_contDiff (b : ℝ) : ContDiff ℝ 2 (radialReflect b) := by
  exact (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

theorem radialReflectField_contDiff (b : ℝ) {u : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 2 (radialReflectField b u) :=
  hu.comp (radialReflect_contDiff b)

theorem dx_radialReflectField (b : ℝ) {u : Plane → ℝ}
    (hu : Differentiable ℝ u) (t θ : ℝ) :
    dx (radialReflectField b u) (t, θ) = -dx u (2 * b - t, θ) := by
  have hDiff : Differentiable ℝ (radialReflectField b u) :=
    hu.comp ((radialReflect_contDiff b).differentiable (by norm_num))
  rw [dx_eq_deriv_slice hDiff]
  have hs : HasDerivAt (fun x : ℝ => ((2 * b - x), θ)) ((-1 : ℝ), 0) t :=
    by simpa only [zero_sub] using
      (((hasDerivAt_const t (2 * b)).sub (hasDerivAt_id t)).prodMk
        (hasDerivAt_const t θ))
  have hc := (hu (2 * b - t, θ)).hasFDerivAt.comp_hasDerivAt t hs
  change deriv (u ∘ (fun x : ℝ => (2 * b - x, θ))) t = _
  rw [hc.deriv]
  have he : ((-1 : ℝ), (0 : ℝ)) = (-1 : ℝ) • ((1, 0) : Plane) := by
    ext <;> simp
  rw [he, map_smul]
  change (-1 : ℝ) * dx u (2 * b - t, θ) = -dx u (2 * b - t, θ)
  ring

theorem dy_radialReflectField (b : ℝ) {u : Plane → ℝ}
    (hu : Differentiable ℝ u) (t θ : ℝ) :
    dy (radialReflectField b u) (t, θ) = dy u (2 * b - t, θ) := by
  have hDiff : Differentiable ℝ (radialReflectField b u) :=
    hu.comp ((radialReflect_contDiff b).differentiable (by norm_num))
  rw [dy_eq_deriv_slice hDiff]
  have hs : HasDerivAt (fun x : ℝ => ((2 * b - t), x)) (0, 1) θ :=
    (hasDerivAt_const θ (2 * b - t)).prodMk (hasDerivAt_id θ)
  have hc := (hu (2 * b - t, θ)).hasFDerivAt.comp_hasDerivAt θ hs
  change deriv (u ∘ (fun x : ℝ => (2 * b - t, x))) θ = _
  rw [hc.deriv]
  rfl

private theorem dx_neg_field (u : Plane → ℝ) (p : Plane) :
    dx (-u) p = -dx u p := by
  change (fderiv ℝ (fun q => -u q) p) (1, 0) =
    -(fderiv ℝ u p) (1, 0)
  rw [fderiv_fun_neg, ContinuousLinearMap.neg_apply]

theorem laplace_radialReflectField (b : ℝ) {u : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (p : Plane) :
    laplace (radialReflectField b u) p =
      laplace u (radialReflect b p) := by
  have hdx : dx (radialReflectField b u) =
      -(radialReflectField b (dx u)) := by
    funext ⟨t, θ⟩
    exact dx_radialReflectField b (hu.differentiable (by norm_num)) t θ
  have hdy : dy (radialReflectField b u) =
      radialReflectField b (dy u) := by
    funext ⟨t, θ⟩
    exact dy_radialReflectField b (hu.differentiable (by norm_num)) t θ
  change dx (dx (radialReflectField b u)) p +
      dy (dy (radialReflectField b u)) p = _
  rw [hdx, hdy, dx_neg_field,
    dx_radialReflectField b ((contDiff_dx hu).differentiable (by norm_num)),
    dy_radialReflectField b ((contDiff_dy hu).differentiable (by norm_num))]
  simp only [neg_neg, laplace, radialReflect]

end ArithCoh.Archimedean.WentworthCollar
end
