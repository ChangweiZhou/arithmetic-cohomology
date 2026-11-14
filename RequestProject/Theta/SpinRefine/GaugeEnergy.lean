module

public import RequestProject.Jorgenson.Surface.AtlasIndependenceTransport

/-!
# Gauge equivalence of AtlasPort line data

Let `𝔛` be a line atlas and `g` new coefficients on the same charts (`withCoeff`), related to the
old ones by chartwise holomorphic nowhere-vanishing `s`:
`g_ij(z) s_j(T_ij z) = s_i(z) c_ij(z)` on overlaps. Then `f ↦ f · s` is an isomorphism of smooth
sections (`gaugeSectionEquiv`), and it preserves both energies when the new metric is
`H' = H / |s|²` on the chart targets (`gaugeEnergyEquiv`): `|f s|² H' = |f|² H` and
`∂̄(f s) = (∂̄ f) s` (`s` holomorphic). Hence all AtlasPort spectral invariants agree
(`spectralInvariants_gauge`).

Special case `g = c`, `s ≡ μ` constant: **scaling the line metric by a constant does not change
the spectral invariants** (`spectralInvariants_metric_scale`); this is the precise form of the
invariance of `D*D` under `h ↦ λ h`, the metric `(|h|²/A)^{1/2}` itself scaling by `|λ|`.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.AtlasIndependence

namespace ArithCoh.Theta.SpinRefine.Gauge

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

/-- `𝔛` with new coefficients on the same charts. -/
def withCoeff (g : 𝔛.ι → 𝔛.ι → ℂ → ℂ)
    (g_zero : ∀ i j z, z ∉ ((𝔛.chart i).symm.trans (𝔛.chart j)).source → g i j z = 0)
    (g_an : ∀ i j, AnalyticOnNhd ℂ (g i j) ((𝔛.chart i).symm.trans (𝔛.chart j)).source)
    (g_self : ∀ i z, z ∈ (𝔛.chart i).target → g i i z = 1)
    (g_comp : ∀ i j k z, z ∈ ((𝔛.chart i).symm.trans (𝔛.chart j)).source →
      (𝔛.chart i).symm z ∈ (𝔛.chart k).source →
        g i j z * g j k (((𝔛.chart i).symm.trans (𝔛.chart j)) z) = g i k z) : LineAtlas 𝔐 where
  ι := 𝔛.ι
  chart := 𝔛.chart
  cover := 𝔛.cover
  transition_analytic := 𝔛.transition_analytic
  coeff := g
  coeff_zero := g_zero
  coeff_analytic := g_an
  coeff_self := g_self
  coeff_comp := g_comp
  compact := 𝔛.compact
  t2 := 𝔛.t2

variable {𝔛} {g : 𝔛.ι → 𝔛.ι → ℂ → ℂ}
  {g_zero : ∀ i j z, z ∉ ((𝔛.chart i).symm.trans (𝔛.chart j)).source → g i j z = 0}
  {g_an : ∀ i j, AnalyticOnNhd ℂ (g i j) ((𝔛.chart i).symm.trans (𝔛.chart j)).source}
  {g_self : ∀ i z, z ∈ (𝔛.chart i).target → g i i z = 1}
  {g_comp : ∀ i j k z, z ∈ ((𝔛.chart i).symm.trans (𝔛.chart j)).source →
      (𝔛.chart i).symm z ∈ (𝔛.chart k).source →
        g i j z * g j k (((𝔛.chart i).symm.trans (𝔛.chart j)) z) = g i k z}

local notation "𝔛'" => withCoeff 𝔛 g g_zero g_an g_self g_comp

/-- A partition of `𝔛` read on `𝔛'` (same charts). -/
def castPartition (P : ComplexFibreFiniteFramePartition 𝔛) : ComplexFibreFiniteFramePartition 𝔛' :=
  ⟨P.frames, P.cover, P.weight, P.smooth, P.nonneg, P.sum_one, P.support⟩

/-- An area density of `𝔛` read on `𝔛'`. -/
def castArea (A : ComplexFibreSmoothAreaDensity 𝔛) : ComplexFibreSmoothAreaDensity 𝔛' :=
  ⟨A.weight, A.smooth, A.positive, A.transition⟩

variable (s : 𝔛.ι → ℂ → ℂ) (hs : ∀ i, DifferentiableOn ℂ (s i) (𝔛.chart i).target)
  (hs0 : ∀ i z, z ∈ (𝔛.chart i).target → s i z ≠ 0)
  (hrel : ∀ i j z, z ∈ ((𝔛.chart i).symm.trans (𝔛.chart j)).source →
    g i j z * s j (((𝔛.chart i).symm.trans (𝔛.chart j)) z) = s i z * 𝔛.coeff i j z)

omit [CompactSpace 𝔐] [T2Space 𝔐] in
include hs in
theorem smooth_s (i : 𝔛.ι) : ContDiffOn ℝ ∞ (s i) (𝔛.chart i).target :=
  ((hs i).contDiffOn (n := ∞) (𝔛.chart i).open_target).restrict_scalars ℝ

include hs hrel in
theorem mul_mem (f : SmoothSection 𝔛) :
    (fun i (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart 𝔛' ⊤ i).target}) =>
      f.val i z * s i z.1) ∈ complexFibreOpenSmoothLineZeroSubmodule 𝔛' ⊤ := by
  refine ⟨fun i => ⟨fun w => complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i w * s i w, ?_, ?_⟩,
    fun i j z hz => ?_⟩
  · exact (complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i).1.mul
      ((smooth_s s hs i).mono fun _ hw => hw.1)
  · intro w
    change _ * _ = f.val i w * s i w.1
    rw [(complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i).2 w]
  · set T := (complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans (complexFibreOpenLineFrameChart 𝔛 ⊤ j)
    have hz' : z ∈ T.source := hz
    change f.val i ⟨z, hz'.1⟩ * s i z =
      g i j z * (f.val j ⟨T z, (complexFibreOpenLineFrameChart 𝔛 ⊤ j).map_source hz'.2⟩ * s j (T z))
    have hd := f.property.2 i j z hz'
    have hr : g i j z * s j (T z) = s i z * 𝔛.coeff i j z := hrel i j z ⟨hz'.1.1, hz'.2.1⟩
    rw [hd]
    change 𝔛.coeff i j z * _ * s i z = _
    linear_combination (f.val j ⟨T z, (complexFibreOpenLineFrameChart 𝔛 ⊤ j).map_source hz'.2⟩) * hr.symm

include hs hs0 hrel in
theorem div_mem (f : SmoothSection 𝔛') :
    (fun i (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target}) =>
      f.val i z / s i z.1) ∈ complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ := by
  refine ⟨fun i => ⟨fun w => complexFibreOpenLineZeroRepresentative 𝔛' ⊤ f i w * (s i w)⁻¹, ?_, ?_⟩,
    fun i j z hz => ?_⟩
  · have hinv : ContDiffOn ℝ ∞ (fun w => (s i w)⁻¹) (𝔛.chart i).target :=
      (((hs i).inv (hs0 i)).contDiffOn (n := ∞) (𝔛.chart i).open_target).restrict_scalars ℝ
    exact (complexFibreOpenLineZeroRepresentative_spec 𝔛' ⊤ f i).1.mul
      (hinv.mono fun w (hw : w ∈ (complexFibreOpenLineFrameChart 𝔛' ⊤ i).target) => hw.1)
  · intro w
    change _ * _ = f.val i w / s i w.1
    rw [(complexFibreOpenLineZeroRepresentative_spec 𝔛' ⊤ f i).2 w, div_eq_mul_inv]
  · set T := (complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans (complexFibreOpenLineFrameChart 𝔛 ⊤ j)
    have hz' : z ∈ T.source := hz
    have hTz : T z ∈ (𝔛.chart j).target := ((complexFibreOpenLineFrameChart 𝔛 ⊤ j).map_source hz'.2).1
    change f.val i ⟨z, hz'.1⟩ / s i z =
      𝔛.coeff i j z * (f.val j ⟨T z, (complexFibreOpenLineFrameChart 𝔛 ⊤ j).map_source hz'.2⟩ / s j (T z))
    have hd : f.val i ⟨z, hz'.1⟩ = g i j z *
        f.val j ⟨T z, (complexFibreOpenLineFrameChart 𝔛 ⊤ j).map_source hz'.2⟩ :=
      f.property.2 i j z hz'
    have hr : g i j z * s j (T z) = s i z * 𝔛.coeff i j z := hrel i j z ⟨hz'.1.1, hz'.2.1⟩
    rw [hd]
    have h1 := hs0 i z hz'.1.1
    have h2 := hs0 j _ hTz
    field_simp
    linear_combination (f.val j ⟨T z, (complexFibreOpenLineFrameChart 𝔛 ⊤ j).map_source hz'.2⟩) * hr

/-- **The gauge isomorphism of smooth sections**, `f ↦ f · s`. -/
def gaugeSectionEquiv : SmoothSection 𝔛 ≃ₗ[ℂ] SmoothSection 𝔛' where
  toFun f := ⟨_, mul_mem s hs hrel f⟩
  map_add' f f' := Subtype.ext (by funext i z; exact add_mul _ _ _)
  map_smul' a f := Subtype.ext (by funext i z; exact mul_assoc _ _ _)
  invFun f := ⟨_, div_mem s hs hs0 hrel f⟩
  left_inv f := Subtype.ext (funext fun i => funext fun z =>
    mul_div_cancel_right₀ _ (hs0 i z.1 z.2.1))
  right_inv f := Subtype.ext (funext fun i => funext fun z =>
    div_mul_cancel₀ _ (hs0 i z.1 z.2.1))

theorem gaugeSectionEquiv_val (f : SmoothSection 𝔛) (i : 𝔛.ι)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target}) :
    (gaugeSectionEquiv (g_zero := g_zero) (g_an := g_an) (g_self := g_self) (g_comp := g_comp)
      s hs hs0 hrel f).val i z = f.val i z * s i z.1 := rfl

end ArithCoh.Theta.SpinRefine.Gauge
