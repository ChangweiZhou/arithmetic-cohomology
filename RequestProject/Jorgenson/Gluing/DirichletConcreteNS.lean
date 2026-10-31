module

public import RequestProject.Jorgenson.Gluing.DirichletConcreteIso
public import RequestProject.Jorgenson.Gluing.CollarDtNDensityMod
public import RequestProject.Jorgenson.Gluing.SpectralResidualFibre

/-!
# Concrete Dirichlet splittings, part 4: the flat-neck NS fibre, and `hδ` on supplied data (T5)

On the flat-neck NS fibre (`plumbingSpinTwoCircleClosedForm … (flatFibreSpinArea …)
(flatFibreSpinMetric …)`, cut circles `|z| = ρ₁, ρ₂` of the neck chart):

* **`nsKerSplitting`**: the `KerClosedSplitting` of the fibre form into the outside piece
  `nsOutside` (`X°_fib`) and the flat annulus `nsAnn = annulusKerClosedForm ½ (log (ρ₂/ρ₁))`,
  with **no hypotheses**: `glue_ann` from the annulus density `nsAnn_hDa`, `glue_out` from the
  trace-small modification property `nsOut_hMod` (`nsOut_hDo_of_mod`) — the same data as
  `nsTwoCircle_R_eq_add_annulus''`, now packaged as a splitting.
* **`nsDirichletSplit`**: the Dirichlet form of the fibre splits as `X°_fib ⊔ Ann` (pieces
  `nsExtPiece`, `nsAnnPiece`; `DirichletDense` from `twoCircle_dirichletDense`).
* **`nsAnnIso`**: the annulus pieces of **any two** flat-neck NS fibres with the same cut radii
  `ρ₁ < ρ₂` (any bases `X₁, X₀`, any parameters `τ₁, τ₀`) are isometric — the inner `Ker`-piece is
  literally the same flat annulus of modulus `log (ρ₂/ρ₁)`, so `KerIso.refl` transports.
* **`hδ_nsFibres`**: `hδ` for two flat-neck NS fibres and two capped bases, with the fibre side
  fully discharged (splitting, density, annulus isometry); the capped side and the exterior
  isometries enter as the residual data listed in its docstring.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ContDiff
open Filter Topology Set

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.DirichletConcrete

open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Gluing.DirichletCancel ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm.KerClosedSplitting
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open scoped Manifold

section NS

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

set_option maxHeartbeats 4000000 in
/-- **The splitting of the flat-neck NS fibre form along the two cut circles** into the outside
piece `nsOutside` (`X°_fib`) and the flat annulus `nsAnn`, unconditionally. -/
def nsKerSplitting :
    KerClosedSplitting (KerClosedForm.ofClosedForm (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt
      h₁ h₁₂ h₂)) (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂) (nsAnn τ h₁ h₁₂ h₂) :=
  let F := nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
  let Fa := nsAnn τ h₁ h₁₂ h₂
  let ρa := annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
  let hq := annRestr_q_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
  let hm := annRestr_m_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
  have qs := outRestr_q_split F Fa ρa hq hm
  have ms := outRestr_ι_split F Fa ρa hq hm
  have hDa : ∀ w, Fa.γ w = 0 → w ∈ closure (ρa '' {u | outRestr F Fa ρa hq hm u = 0}) :=
    fun w hw => by
      refine closure_mono ?_ (nsAnn_hDa B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ w hw)
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f,
        nsOutRestr_eq_zero_of_supp B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f hf,
        annRestr_graph B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f⟩
  have hDo : ∀ w, (outsideKerClosedForm F Fa ρa hq hm).γ w = 0 →
      w ∈ closure (outRestr F Fa ρa hq hm '' {u | ρa u = 0}) := fun w hw => by
    obtain ⟨C, hC, hMod⟩ := nsOut_hMod B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    refine closure_mono ?_
      (nsOut_hDo_of_mod B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ hC hMod w hw)
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f,
      annRestr_eq_zero_of_vanish B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f hf, rfl⟩
  KerClosedSplitting.ofClosedForm (Fo := outsideKerClosedForm F Fa ρa hq hm)
    (outRestr F Fa ρa hq hm) ρa (outRestr_γ F Fa ρa hq hm)
    (annRestr_γ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂) qs ms
    (glue_out_of_dense (Fo := outsideKerClosedForm F Fa ρa hq hm) (Fa := Fa) qs ms hDo)
    (glue_ann_of_dense (Fo := outsideKerClosedForm F Fa ρa hq hm) (Fa := Fa) qs ms hDa)

/-- `ι(ker γ)` is dense in `L²` of the NS fibre. -/
theorem nsDirichletDense {s : ℝ} (hs : 0 < s) :
    DirichletDense ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).toFormData s hs) :=
  twoCircle_dirichletDense Pt _ _ _ hs

/-- **The exterior Dirichlet piece `X°_fib`** of the NS fibre. -/
abbrev nsExtPiece {s : ℝ} (hs : 0 < s) :=
  outPiece (nsKerSplitting B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂) hs

/-- **The annulus Dirichlet piece** of the NS fibre. -/
abbrev nsAnnPiece {s : ℝ} (hs : 0 < s) :=
  annPiece (nsKerSplitting B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂) hs

/-- **The Dirichlet form of the NS fibre splits as `X°_fib ⊔ Ann`.** -/
def nsDirichletSplit {s : ℝ} (hs : 0 < s) :
    CoerciveForm.Split ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).toFormData s
      hs).dirichletForm (nsExtPiece B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ hs)
      (nsAnnPiece B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ hs) :=
  dirichletSplit _ hs (nsDirichletDense B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ hs)

end NS

/-! ### Two fibres -/

section TwoFibres

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  (B₁ : BaseCharts X₁) (τ₁ : Parameter) (S₁ : FiniteHolAtlas X₁) (P₁ : SpinAtlas S₁)
  (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first) (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (Pt₁ : ComplexFibreFiniteFramePartition
    (plumbingSpinLineAtlas B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁))
variable {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₀ : BaseCharts X₀) (τ₀ : Parameter) (S₀ : FiniteHolAtlas X₀) (P₀ : SpinAtlas S₀)
  (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first) (he₂₀ : S₀.chart e₂₀ = B₀.second)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
  (Pt₀ : ComplexFibreFiniteFramePartition
    (plumbingSpinLineAtlas B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀))
variable {ρ₁ ρ₂ : ℝ} (h₁₁ : 4 * ‖τ₁.value‖ < ρ₁) (h₁₀ : 4 * ‖τ₀.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂)
  (h₂ : ρ₂ < 1 / 4)

/-- **The annulus pieces of two NS fibres with the same cut radii are isometric** (bases and
parameters arbitrary): the inner `Ker`-piece of both splittings is the same flat annulus. -/
def nsAnnIso {s : ℝ} (hs : 0 < s) :
    CoerciveForm.Iso (nsAnnPiece B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂ hs)
      (nsAnnPiece B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂ hs) :=
  annPieceIso (nsKerSplitting B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂) hs
    (nsKerSplitting B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂)
    (KerIso.refl (nsAnn τ₁ h₁₁ h₁₂ h₂))

/-- **`hδ` for two flat-neck NS fibres and two capped bases** (target T5).

The fibre side is discharged: splittings `nsKerSplitting` (no hypotheses), `DirichletDense`
(`twoCircle_dirichletDense`), the annulus isometry (`nsAnnIso`, same `ρ₁ < ρ₂`). The fibres'
Dirichlet eigenbases are the `c`, `m` of any `KreinSpectralInputs` (e.g.
`nsFibre_kreinSpectralInputs_uncond`). **Residual data** (capped side and `X°`):

* `Xc₁, Xc₀`: splittings of the two capped-base forms `Fc₁, Fc₀` into an outside piece
  `Go₁, Go₀` (`X°_cap`) and a cap-pair piece `Gc₁, Gc₀`;
* `hdc₁, hdc₀`: `DirichletDense` for the capped bases;
* `ICap : KerIso Gc₁ Gc₀`: the cap pairs of the two members are isometric;
* `IX₁ : KerIso (nsOutside …₁) Go₁`, `IX₀ : KerIso (nsOutside …₀) Go₀`: the outside piece of
  each fibre is isometric to the outside piece of the corresponding capped base (risk R2: `X°`
  in the fibre and in the matched capped base is the same region, metric and spin line);
* `Sc₁, Sc₀`: the capped bases' spectral inputs (Dirichlet eigenbasis and finite heat trace). -/
theorem hδ_nsFibres {s : ℝ} (hs : 0 < s)
    (Sf₁ : KreinSpectralInputs (nsForm B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂)
      s hs)
    (Sf₀ : KreinSpectralInputs (nsForm B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂)
      s hs)
    {U₁ C₁ K₁ U₀ C₀ K₀ Wo₁ Wc₁ Wo₀ Wc₀ : Type*}
    [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁] [CompleteSpace U₁]
    [NormedAddCommGroup C₁] [InnerProductSpace ℝ C₁] [CompleteSpace C₁]
    [NormedAddCommGroup K₁] [InnerProductSpace ℝ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [CompleteSpace U₀]
    [NormedAddCommGroup C₀] [InnerProductSpace ℝ C₀] [CompleteSpace C₀]
    [NormedAddCommGroup K₀] [InnerProductSpace ℝ K₀] [CompleteSpace K₀]
    [NormedAddCommGroup Wo₁] [InnerProductSpace ℝ Wo₁] [CompleteSpace Wo₁]
    [NormedAddCommGroup Wc₁] [InnerProductSpace ℝ Wc₁] [CompleteSpace Wc₁]
    [NormedAddCommGroup Wo₀] [InnerProductSpace ℝ Wo₀] [CompleteSpace Wo₀]
    [NormedAddCommGroup Wc₀] [InnerProductSpace ℝ Wc₀] [CompleteSpace Wc₀]
    {Fc₁ : ClosedForm U₁ C₁ K₁} {Fc₀ : ClosedForm U₀ C₀ K₀}
    {Go₁ : KerClosedForm Wo₁ C₁} {Gc₁ : KerClosedForm Wc₁ C₁}
    {Go₀ : KerClosedForm Wo₀ C₀} {Gc₀ : KerClosedForm Wc₀ C₀}
    (Xc₁ : KerClosedSplitting (KerClosedForm.ofClosedForm Fc₁) Go₁ Gc₁)
    (Xc₀ : KerClosedSplitting (KerClosedForm.ofClosedForm Fc₀) Go₀ Gc₀)
    (hdc₁ : DirichletDense (Fc₁.toFormData s hs)) (hdc₀ : DirichletDense (Fc₀.toFormData s hs))
    (Sc₁ : KreinSpectralInputs Fc₁ s hs) (Sc₀ : KreinSpectralInputs Fc₀ s hs)
    (ICap : KerIso Gc₁ Gc₀)
    (IX₁ : KerIso (nsOutside B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂) Go₁)
    (IX₀ : KerIso (nsOutside B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂) Go₀) :
    ∀ t, 0 < t → spectralTrace Sf₁.m t - spectralTrace Sf₀.m t - spectralTrace Sc₁.m t +
      spectralTrace Sc₀.m t = 0 :=
  hδ_of_kerSplittings hs
    (nsKerSplitting B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂)
    (nsKerSplitting B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂) Xc₁ Xc₀
    (nsDirichletDense B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂ hs)
    (nsDirichletDense B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂ hs) hdc₁ hdc₀
    Sf₁.c Sf₀.c Sc₁.c Sc₀.c Sf₁.m Sf₀.m Sc₁.m Sc₀.m Sf₁.hGD Sf₀.hGD Sc₁.hGD Sc₀.hGD
    (KerIso.refl (nsAnn τ₁ h₁₁ h₁₂ h₂)) ICap IX₁ IX₀ Sf₁.hθD Sf₀.hθD Sc₁.hθD Sc₀.hθD

end TwoFibres

end ArithCoh.Jorgenson.Gluing.DirichletConcrete
