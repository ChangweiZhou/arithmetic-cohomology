module

public import RequestProject.Archimedean.ComplexFibreSmoothLineDescent

/-!
# The complex-linear Dolbeault map for actual smooth line descent

The input consists of target-restricted smooth coefficient families satisfying
the genuine algebraic frame relation. Differentiation is performed on local
representatives. Equality on the open target gives equality of their actual
Fréchet derivatives, so the resulting form is independent of every choice.

The output is an actual smooth anti-complex continuous real-linear one-form
family. Its frame-weighted pullback relation follows by differentiating the
input coefficient relation, using proved analyticity of the actual frame
coefficient and coordinate change. Neither that derivative law nor an
independent analytic cocycle is input to this construction.

This establishes degree zero to degree one as an algebraic complex-linear
map. Higher differentials, section-space topology, continuity, cohomology
comparison, and arithmetic Riemann--Roch are not asserted here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Filter
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

/-- Equality on an open domain determines the literal dbar one-form there.
This uses locality of the actual Fréchet derivative, with no regularity premise. -/
theorem localDbarForm_eq_of_eqOn_open {U : Set ℂ} (hU : IsOpen U)
    {f g : ℂ → ℂ} (heq : Set.EqOn f g U) {z : ℂ} (hz : z ∈ U) :
    localDbarForm f z = localDbarForm g z := by
  have hfg : f =ᶠ[𝓝 z] g := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact heq hw
  unfold localDbarForm localDbar
  rw [hfg.fderiv_eq]

/-- The actual local form is additive at differentiable inputs. -/
theorem localDbarForm_add_of_differentiableAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    localDbarForm (f + g) z = localDbarForm f z + localDbarForm g z := by
  unfold localDbarForm localDbar
  rw [fderiv_add hf hg, map_add]
  exact add_smul _ _ dbarz

/-- The derivative is complex-linear in its scalar output even though its
tangent maps and differentiability are over the real field. -/
theorem localDbarForm_const_smul_of_differentiableAt (a : ℂ)
    {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    localDbarForm (a • f) z = a • localDbarForm f z := by
  unfold localDbarForm localDbar
  rw [fderiv_const_smul hf a, map_smul]
  exact mul_smul a _ dbarz

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

/-- The chosen representative is actually smooth at every target point. -/
theorem complexFibreLineZeroRepresentative_contDiffAt
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      ContDiffAt ℝ ∞ (complexFibreLineZeroRepresentative C σ hSmooth L f i) z := by
  letI := complexRationalPointTopology C σ
  intro hz
  exact (complexFibreLineZeroRepresentative_spec C σ hSmooth L f i).1.contDiffAt
    ((complexFibreLineFrameChart C σ hSmooth L i).open_target.mem_nhds hz)

/-- Every representative with the specified target values yields exactly the
same derivative form. Ambient values outside the target have no effect. -/
theorem complexFibreLineZeroRepresentative_localDbarForm_eq
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (F : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    (∀ w : {w : ℂ // w ∈ (complexFibreLineFrameChart C σ hSmooth L i).target},
      F w.val = f.val i w) →
    z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L f i) z =
        localDbarForm F z := by
  letI := complexRationalPointTopology C σ
  intro hF hz
  apply localDbarForm_eq_of_eqOn_open
    (complexFibreLineFrameChart C σ hSmooth L i).open_target (z := z) (hz := hz)
  intro w hw
  exact ((complexFibreLineZeroRepresentative_spec C σ hSmooth L f i).2 ⟨w, hw⟩).trans
    (hF ⟨w, hw⟩).symm

/-- Differentiating a smooth representative produces a smooth actual one-form
on the open chart target, without requiring smooth extension across its boundary. -/
theorem complexFibreLineZeroRepresentative_localDbarForm_contDiffOn
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    ContDiffOn ℝ ∞
      (localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L f i))
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  letI := complexRationalPointTopology C σ
  intro z hz
  have hD : ContDiffAt ℝ ∞
      (fderiv ℝ (complexFibreLineZeroRepresentative C σ hSmooth L f i)) z :=
    (complexFibreLineZeroRepresentative_contDiffAt C σ hSmooth L f i z hz).fderiv_right
      (m := ∞) (by simp)
  have hcoeff : ContDiffAt ℝ ∞
      (localDbar (complexFibreLineZeroRepresentative C σ hSmooth L f i)) z :=
    (dbarCoefficient.restrictScalars ℝ).contDiff.contDiffAt.comp z hD
  exact (hcoeff.smul_const dbarz).contDiffWithinAt

/-- The degree-zero descent equality differentiates into the actual weighted
pullback equality on every point of the complete overlap. -/
theorem complexFibreLineZeroRepresentative_localDbarForm_overlap
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let φ := complexFibreLineFrameChart C σ hSmooth L
    let T := (φ i).symm.trans (φ j)
    z ∈ T.source →
      localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L f i) z =
        complexFibreLineFrameCoefficient C σ hSmooth L i j z •
          (localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L f j) (T z)).comp
            (fderiv ℝ T z) := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let T := (φ i).symm.trans (φ j)
  intro hz
  have ht : DifferentiableAt ℝ (complexFibreLineZeroRepresentative C σ hSmooth L f j)
      (T z) :=
    (complexFibreLineZeroRepresentative_contDiffAt C σ hSmooth L f j (T z)
      ((φ j).map_source hz.2)).differentiableAt (by simp)
  have hT : HasDerivAt (T : ℂ → ℂ) (deriv T z) z :=
    ((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j)
      z hz).differentiableAt.hasDerivAt
  have hg : HasDerivAt (complexFibreLineFrameCoefficient C σ hSmooth L i j)
      (deriv (complexFibreLineFrameCoefficient C σ hSmooth L i j) z) z :=
    ((complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i j)
      z hz).differentiableAt.hasDerivAt
  apply localDbarForm_frame_covariance (ht := ht) (hT := hT) (hg := hg)
  filter_upwards [T.open_source.mem_nhds hz] with w hw
  rw [(complexFibreLineZeroRepresentative_spec C σ hSmooth L f i).2 ⟨w, hw.1⟩,
    (complexFibreLineZeroRepresentative_spec C σ hSmooth L f j).2
      ⟨T w, (φ j).map_source hw.2⟩]
  exact f.property.2 i j w hw

/-- Local form additivity survives the arbitrary choice of representatives. -/
theorem complexFibreLineZeroRepresentative_localDbarForm_add
    (f other : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L (f + other) i) z =
        localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L f i) z +
          localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L other i) z := by
  letI := complexRationalPointTopology C σ
  intro hz
  let F := complexFibreLineZeroRepresentative C σ hSmooth L f i
  let G := complexFibreLineZeroRepresentative C σ hSmooth L other i
  have heq : localDbarForm
      (complexFibreLineZeroRepresentative C σ hSmooth L (f + other) i) z =
        localDbarForm (F + G) z := by
    refine complexFibreLineZeroRepresentative_localDbarForm_eq C σ hSmooth L
      (f + other) i (F + G) z ?_ hz
    intro w
    change F w.val + G w.val = f.val i w + other.val i w
    dsimp only [F, G]
    rw [(complexFibreLineZeroRepresentative_spec C σ hSmooth L f i).2 w,
      (complexFibreLineZeroRepresentative_spec C σ hSmooth L other i).2 w]
  rw [heq]
  exact localDbarForm_add_of_differentiableAt
    ((complexFibreLineZeroRepresentative_contDiffAt C σ hSmooth L f i z hz).differentiableAt
      (by simp))
    ((complexFibreLineZeroRepresentative_contDiffAt C σ hSmooth L other i z hz).differentiableAt
      (by simp))

/-- Complex scalar linearity likewise holds after taking representatives. -/
theorem complexFibreLineZeroRepresentative_localDbarForm_const_smul
    (a : ℂ) (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L (a • f) i) z =
        a • localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L f i) z := by
  letI := complexRationalPointTopology C σ
  intro hz
  let F := complexFibreLineZeroRepresentative C σ hSmooth L f i
  have heq : localDbarForm
      (complexFibreLineZeroRepresentative C σ hSmooth L (a • f) i) z =
        localDbarForm (a • F) z := by
    refine complexFibreLineZeroRepresentative_localDbarForm_eq C σ hSmooth L
      (a • f) i (a • F) z ?_ hz
    intro w
    change a * F w.val = a * f.val i w
    dsimp only [F]
    rw [(complexFibreLineZeroRepresentative_spec C σ hSmooth L f i).2 w]
  rw [heq]
  exact localDbarForm_const_smul_of_differentiableAt a
    ((complexFibreLineZeroRepresentative_contDiffAt C σ hSmooth L f i z hz).differentiableAt
      (by simp))

/-- The derived complex-linear global dbar map between actual smooth line
descent spaces, with target-valued forms and no representative data retained. -/
def complexFibreGlobalLineDbar :
    (complexFibreSmoothLineZeroSubmodule C σ hSmooth L) →ₗ[ℂ]
      (complexFibreSmoothLineOneSubmodule C σ hSmooth L) := by
  letI := complexRationalPointTopology C σ
  refine
    { toFun := fun f => by
        refine ⟨fun i z => localDbarForm
          (complexFibreLineZeroRepresentative C σ hSmooth L f i) z.val, ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i
          exact ⟨localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L f i),
            complexFibreLineZeroRepresentative_localDbarForm_contDiffOn C σ hSmooth L f i,
            fun _ => rfl⟩
        · intro i z a v
          change localDbar (complexFibreLineZeroRepresentative C σ hSmooth L f i) z.val *
            star (a * v) = star a *
              (localDbar (complexFibreLineZeroRepresentative C σ hSmooth L f i) z.val * star v)
          rw [star_mul']
          exact mul_left_comm _ _ _
        · intro i j z hz
          exact complexFibreLineZeroRepresentative_localDbarForm_overlap C σ hSmooth L f i j z hz
      map_add' := by
        intro f other
        apply Subtype.ext
        funext i z
        exact complexFibreLineZeroRepresentative_localDbarForm_add C σ hSmooth L
          f other i z.val z.property
      map_smul' := by
        intro a f
        apply Subtype.ext
        funext i z
        exact complexFibreLineZeroRepresentative_localDbarForm_const_smul C σ hSmooth L
          a f i z.val z.property }

/-- Evaluation is literal differentiation of the input's local representative. -/
theorem complexFibreGlobalLineDbar_apply
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    ∀ hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target,
      (complexFibreGlobalLineDbar C σ hSmooth L f).val i ⟨z, hz⟩ =
        localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L f i) z := by
  letI := complexRationalPointTopology C σ
  intro hz
  rfl

/-- The bundled map agrees with differentiation of any representative of the
same actual target coefficient, so all auxiliary choices disappear. -/
theorem complexFibreGlobalLineDbar_apply_of_representative
    (f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (F : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    (∀ w : {w : ℂ // w ∈ (complexFibreLineFrameChart C σ hSmooth L i).target},
      F w.val = f.val i w) →
    ∀ hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target,
      (complexFibreGlobalLineDbar C σ hSmooth L f).val i ⟨z, hz⟩ = localDbarForm F z := by
  letI := complexRationalPointTopology C σ
  intro hF hz
  exact complexFibreLineZeroRepresentative_localDbarForm_eq C σ hSmooth L f i F z hF hz

end ArithCoh.Archimedean
