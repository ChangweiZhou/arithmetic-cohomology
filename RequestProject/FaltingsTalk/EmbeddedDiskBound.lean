import RequestProject.FaltingsTalk.EmbeddedDisk

/-! # Faltings talk §3, M4(b): the embedded-disk lower bound for `log ‖dz‖_Ar`

**Derivation (repo conventions).** Here `μ = μ_A/V` is a probability density, and
`g_μ = −log G_A = Re u_A`, with `dd^c g_μ(x,·)/(πi) = δ_x − μ` and `∫ g_μ(x,·) μ = 0`.
The residue metric is `log ‖dz‖(x) = lim (g_μ(x,q) + log |z(q)|)` (`diskResidue_tendsto`).
Fix an embedded disk `z : D ≅ {|z| < 1}` with `z(x) = 0`, and let `0 < r < 1`.

1. *Rotation average* (`DiskGreenRotationBound`). Take `ν_r`, the normalized arc measure on
   `|z| = r`, which is the rotation average of a point mass. Then
     `log ‖dz‖(x) = log r − 2 I_r + E_μ(ν_r)`,
   with `I_r = ∫_{|z|<r} log(r/|z|) dμ` and energy `E_μ(ν_r) = ∬ g_μ dν_r dν_r ≥ 0`. This
   is the Riesz formula for the subharmonic `g_μ(x,·) + log|z|` on `|z| < r`, together with
   `g_μ`-energy positivity of `ν_r − μ`. Hence `log ‖dz‖(x) ≥ log r − 2 I_r`.
2. *Bergman/Fourier step* (`DiskBergmanBound`). Take `μ = μ_can = (1/g) Σ|ω_j|² dx dy`, with
   `(ω_j)` orthonormal for `(i/2)∫ω∧ω̄`. Expand `ω_j|_D = Σ_n a_{jn} zⁿ dz`. The `L²(D)`
   norm is at most the `L²(X)` norm, so `Σ_j |a_{jn}|² ≤ (n+1)/π`. Mode `n` contributes
   `(n+1)/π · 2π r^{2n+2}/(2n+2)²`, so
     `I_r ≤ (1/g) Σ_n r^{2n+2}/(2(n+1)) = −log(1−r²)/(2g)`   (`hasSum_diskModes`).
   The pointwise Bergman comparison `Σ|ω_j|² ≤ 1/(π(1−|z|²)²)` gives the same constant
   (`integral_diskBergmanKernel`).
3. Combining: `log ‖dz‖(x) ≥ log r + (1/g) log(1−r²)` for every `r`. The optimum is at
   `r² = g/(g+2)`:
     `log ‖dz‖_Ar(x) ≥ ½ log(g/(g+2)) + (1/g) log(2/(g+2)) = diskBoundConst g`.
   This is strictly stronger than the talk's `−2(1+log g)/g` (`talk_lt_diskBoundConst`).
   For large `g` it is `−(1 + log g − log 2)/g + O(1/g²)`.

Steps 1 and 2 are the named Props below, stated on actual objects of `X_σ`. Steps 3 and the
comparison are proved: `embeddedDisk_logNorm_ge` and `embeddedDisk_logNorm_gt_talk`.
Both Props are now PROVED (M4b): step 2 is `diskBergmanBound` (`DiskBergmanProof.lean`), via the
pointwise Bergman comparison and the chart-to-disk transport `diskTransport`; step 1 is
`diskGreenRotationBound` (`DiskRotationProof.lean`, every density `A`), via the weak Green
identity and Dirichlet positivity for the smooth test function `g_μ(x,·) − τ(z)`, `τ` a smooth
subharmonic radial profile (this replaces the arc measure and needs no symmetry of `g_μ`).
The unconditional bounds are `embeddedDisk_logNorm_ge'` and `embeddedDisk_logNorm_gt_talk'`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology ENNReal

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  {C : LCIProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)}

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance diskBoundTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ
local instance diskBoundMeasurable : MeasurableSpace Pt := borel Pt

/-- The weight `log(r/|z|)` on `{|z| < r}`, extended by `0`, on actual points of `X_σ`. -/
def diskLogWeight {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (r : ℝ) (q : Pt) : ℝ≥0∞ :=
  (ψ.chart.source ∩ {q | ‖ψ.chart q‖ < r}).indicator
    (fun q => ENNReal.ofReal (Real.log (r / ‖ψ.chart q‖))) q

/-- `I_r = ∫_{|z|<r} log(r/|z|) dμ`, with `μ = μ_A/V` the probability measure of `A`. -/
def diskLogIntegral (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) {x : Pt}
    (ψ : EmbeddedUnitDisk C σ hSmooth x) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Measure.real (complexFibreGlobalAreaMeasure C0 σ hSmooth O P A) univ)⁻¹ *
    ∫⁻ q, diskLogWeight ψ r q ∂(complexFibreGlobalAreaMeasure C0 σ hSmooth O P A)

/-- **Named Prop (talk §3, rotation-averaging step; PROVED for every `A` as
`diskGreenRotationBound` in `DiskRotationProof.lean`, M4b).** For the Green function of
the density `A`, every embedded unit disk `z` at `x` and every `0 < r < 1`:
  `log r − log ‖dz‖_A(x) ≤ 2 ∫_{|z|<r} log(r/|z|) dμ`     (`μ = μ_A/V`).
Source: the talk §3 ("after averaging over rotations"). The proof is reconstructed in the
module docstring, step 1. It is the Riesz formula on `|z| < r` plus positivity of the
`g_μ`-energy of `ν_r − μ`, with `ν_r` the arc measure on `|z| = r`.
Proof (M4b): test the weak Green identity and Dirichlet positivity against the smooth function
`f = g_μ(x,·) − τ(z)`, where `τ = Φ_λ(log r − log|z|)` is a smooth subharmonic radial profile with
`τ = c − log|z|` near `x`, `0 ≤ τ ≤ log⁺(r/|z|)`; this gives `c − log‖dz‖ ≤ 2∫τ dμ`, and
`λ → 0` gives the Prop (`DiskGreenTest`, `DiskGreenSign`, `DiskRotationProof`).
Anti-vacuity: the inequality is between actual quantities (the repo's `R_A(x,x)` and `μ_A`)
and it is TRUE for every `A` (the derivation). It is not trivially true: the right side is a
finite real for each `r` (an integrable log singularity), and the statement fails if `μ` is
replaced by a measure with too little mass near `x`. Its hypotheses are satisfiable:
`exists_embeddedUnitDisk`. -/
def DiskGreenRotationBound (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt) :
    Prop :=
  ∀ (x : Pt) (ψ : EmbeddedUnitDisk C σ hSmooth x) (r : ℝ), 0 < r → r < 1 →
    ENNReal.ofReal (Real.log r - diskLogNorm P A hConnected ψ) ≤
      2 * diskLogIntegral P A ψ r

/-- The canonical Arakelov density `μ_can = (i/2g) Σ ω_j ∧ ω̄_j` of the repo. -/
abbrev canonDensity (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth) :
    ComplexFibreSmoothAreaDensity C0 σ hSmooth O :=
  complexFibreArakelovAreaDensity C0 σ hSmooth hbpf

/-- **Named Prop (talk §3, Bergman/Fourier step; PROVED as `diskBergmanBound` in
`DiskBergmanProof.lean`, M4b).** For the repo's `μ_can`, genus
`g = complexFibreAnalyticGenus`, every embedded unit disk and every `0 < r < 1`:
  `∫_{|z|<r} log(r/|z|) dμ_can ≤ −log(1 − r²)/(2g)`.
Source: the talk §3 ("Fourier decomposition in the disk"). The proof is reconstructed in the
module docstring, step 2: restrict an orthonormal basis of holomorphic forms to the disk and
expand in powers of `z`. Equivalently, it is the pointwise Bergman comparison
`μ_can ≤ (1/(πg))(1−|z|²)⁻² dx dy`, integrated with `integral_diskBergmanKernel`.
Proof (M4b, `DiskBergmanProof.lean`): the forms in the disk coordinate (`DiskChartForm`), the
change of variables from `μ_can` on `X_σ` to Lebesgue measure on the disk (`DiskChartMeasure`),
and the pointwise Bergman inequality by sub-mean value plus a disk automorphism
(`DiskBergmanPoint`).
Anti-vacuity: stated on the actual `μ_can` and actual disks (which exist,
`exists_embeddedUnitDisk`). It is not trivially true: it fails for a probability density
concentrated near `x`. It is sharp: equality holds in the limit for the Bergman density of
the disk itself (`integral_diskBergmanKernel`, `hasSum_diskModes`). -/
def DiskBergmanBound (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth) : Prop :=
  ∀ (x : Pt) (ψ : EmbeddedUnitDisk C σ hSmooth x) (r : ℝ), 0 < r → r < 1 →
    diskLogIntegral P (canonDensity hbpf) ψ r ≤
      ENNReal.ofReal (-Real.log (1 - r ^ 2) / (2 * (complexFibreAnalyticGenus C0 σ hSmooth : ℝ)))

/-- **Step 3 (proved, given the two Props)**: for every radius,
`log ‖dz‖_Ar(x) ≥ log r + (1/g) log(1 − r²)`. -/
theorem embeddedDisk_logNorm_ge_radius (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth)
    (hConnected : PreconnectedSpace Pt)
    (hRot : DiskGreenRotationBound P (canonDensity hbpf) hConnected)
    (hBerg : DiskBergmanBound P hbpf) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log r + (1 / (complexFibreAnalyticGenus C0 σ hSmooth : ℝ)) * Real.log (1 - r ^ 2) ≤
      diskLogNorm P (canonDensity hbpf) hConnected ψ := by
  haveI : Nonempty Pt := ⟨x⟩
  have hg : (0 : ℝ) < complexFibreAnalyticGenus C0 σ hSmooth := by
    exact_mod_cast complexFibreAnalyticGenus_pos_of_basePointFree C0 σ hSmooth hbpf
  set g : ℝ := (complexFibreAnalyticGenus C0 σ hSmooth : ℝ)
  have hlog : Real.log (1 - r ^ 2) ≤ 0 :=
    Real.log_nonpos (by nlinarith) (by nlinarith)
  have hc : 0 ≤ -Real.log (1 - r ^ 2) / (2 * g) := div_nonneg (by linarith) (by positivity)
  have h := (hRot x ψ r hr0 hr1).trans (mul_le_mul_right (hBerg x ψ r hr0 hr1) 2)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have : 2 * (-Real.log (1 - r ^ 2) / (2 * g)) = -((1 / g) * Real.log (1 - r ^ 2)) := by
    field_simp
  linarith

/-- **The embedded-disk bound (conditional on `DiskGreenRotationBound`, `DiskBergmanBound`)**:
`log ‖dz‖_Ar(x) ≥ ½ log(g/(g+2)) + (1/g) log(2/(g+2))`. -/
theorem embeddedDisk_logNorm_ge (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth)
    (hConnected : PreconnectedSpace Pt)
    (hRot : DiskGreenRotationBound P (canonDensity hbpf) hConnected)
    (hBerg : DiskBergmanBound P hbpf) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) :
    diskBoundConst (complexFibreAnalyticGenus C0 σ hSmooth : ℝ) ≤
      diskLogNorm P (canonDensity hbpf) hConnected ψ := by
  haveI : Nonempty Pt := ⟨x⟩
  have hg : (0 : ℝ) < complexFibreAnalyticGenus C0 σ hSmooth := by
    exact_mod_cast complexFibreAnalyticGenus_pos_of_basePointFree C0 σ hSmooth hbpf
  obtain ⟨h0, h1⟩ := sqrt_ratio_mem hg
  rw [← diskBoundConst_eq hg]
  exact embeddedDisk_logNorm_ge_radius P hbpf hConnected hRot hBerg ψ h0 h1

/-- **The talk's inequality** `log ‖dz‖(x) > −2(1 + log g)/g` (conditional on the same Props). -/
theorem embeddedDisk_logNorm_gt_talk (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth)
    (hConnected : PreconnectedSpace Pt)
    (hRot : DiskGreenRotationBound P (canonDensity hbpf) hConnected)
    (hBerg : DiskBergmanBound P hbpf) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) :
    -2 * (1 + Real.log (complexFibreAnalyticGenus C0 σ hSmooth : ℝ)) /
        (complexFibreAnalyticGenus C0 σ hSmooth : ℝ) <
      diskLogNorm P (canonDensity hbpf) hConnected ψ := by
  haveI : Nonempty Pt := ⟨x⟩
  have hg : (1 : ℝ) ≤ complexFibreAnalyticGenus C0 σ hSmooth := by
    exact_mod_cast complexFibreAnalyticGenus_pos_of_basePointFree C0 σ hSmooth hbpf
  exact (talk_lt_diskBoundConst hg).trans_le
    (embeddedDisk_logNorm_ge P hbpf hConnected hRot hBerg ψ)

/-- **Named Prop (talk §3 remark: a maximal embedded disk exists; NOT proved).** At every
point some embedded unit disk minimizes `log ‖dz‖_A(x)`. Equivalently it maximizes `|f'(0)|`
for `f = z⁻¹ : 𝔻 → X_σ` measured in a fixed coordinate at `x`, since
`diskLogNorm = log ‖dz_x‖(x) + log |dz/dz_x|`. Being minimal does not depend on `A`.
Source: the talk §3. Classical route: the infimum is finite (`embeddedDisk_logNorm_ge`). Then
take a minimizing sequence, use normal families (Montel on the compact `X_σ`), and use Hurwitz:
a locally uniform limit of injective maps with `|f'(0)|` bounded below is injective.
Why not proved: needs Montel/Hurwitz for maps into `X_σ`; neither is in the repo or Mathlib in
that form. Anti-vacuity: disks exist (`exists_embeddedUnitDisk`). The Prop is not trivially
true: its analogue fails in genus 0 (`z ↦ Rz` on `ℙ¹`, `R → ∞`, has no minimizer). That is
why `hbpf` (which forces `g ≥ 1`) is part of the statement. "Essentially unique (up to
rotation)" is NOT stated. For nested disks it is the Schwarz lemma. For two maximal disks whose
images are not nested, no argument in the talk or known to us makes it precise, so the
uniqueness claim is recorded as unverified. -/
def MaximalEmbeddedDiskExists (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth)
    (hConnected : PreconnectedSpace Pt) : Prop :=
  ∀ x : Pt, ∃ ψ : EmbeddedUnitDisk C σ hSmooth x, ∀ ψ' : EmbeddedUnitDisk C σ hSmooth x,
    diskLogNorm P (canonDensity hbpf) hConnected ψ ≤
      diskLogNorm P (canonDensity hbpf) hConnected ψ'

/-- Under the two Props the bound holds for the maximal disk too (in particular the
infimum over disks is `≥ diskBoundConst g`, so it is finite). -/
theorem maximalDisk_logNorm_ge (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth)
    (hConnected : PreconnectedSpace Pt)
    (hRot : DiskGreenRotationBound P (canonDensity hbpf) hConnected)
    (hBerg : DiskBergmanBound P hbpf) (hMax : MaximalEmbeddedDiskExists P hbpf hConnected)
    (x : Pt) : ∃ ψ : EmbeddedUnitDisk C σ hSmooth x,
      (∀ ψ' : EmbeddedUnitDisk C σ hSmooth x, diskLogNorm P (canonDensity hbpf) hConnected ψ ≤
        diskLogNorm P (canonDensity hbpf) hConnected ψ') ∧
      diskBoundConst (complexFibreAnalyticGenus C0 σ hSmooth : ℝ) ≤
        diskLogNorm P (canonDensity hbpf) hConnected ψ := by
  obtain ⟨ψ, hψ⟩ := hMax x
  exact ⟨ψ, hψ, embeddedDisk_logNorm_ge P hbpf hConnected hRot hBerg ψ⟩

end ArithCoh.FaltingsTalk
