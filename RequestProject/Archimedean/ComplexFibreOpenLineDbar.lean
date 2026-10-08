module

public import RequestProject.Archimedean.ComplexFibreOpenLineDescent
public import RequestProject.Archimedean.ComplexFibreGlobalLineDbar

/-!
# The genuine line dbar natural transformation on analytic opens

Smooth local representatives on the literal restricted chart targets determine
choice-independent anti-complex derivative forms. Holomorphicity of the actual
frame weights and coordinate maps is inherited from the previously proved
geometric transitions. The differential commutes with restriction and becomes
the existing global differential under the proved top-section identifications.

This module supplies a natural transformation between the actual complex-module
presheaves. Sheaf gluing, local exactness, and cohomology comparison are separate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Filter TopologicalSpace Opposite
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance openLineDbarPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (Ω : ComplexFibreAnalyticOpen C σ)

/-- Restricted coordinate holomorphicity is inherited from the actual charts. -/
theorem complexFibreOpenLineFrameChart_transition_analyticOnNhd
    (i j : ComplexFibreLineFrameChartIndex C σ L) :
    let T := (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).symm.trans
      (complexFibreOpenLineFrameChart C σ hSmooth L Ω j)
    AnalyticOnNhd ℂ T T.source := by
  exact (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j).mono
    (fun _ hz => ⟨hz.1.1, hz.2.1⟩)

/-- The original evaluated frame weight is holomorphic on the smaller overlap. -/
theorem complexFibreOpenLineFrameCoefficient_analyticOnNhd
    (i j : ComplexFibreLineFrameChartIndex C σ L) :
    AnalyticOnNhd ℂ (complexFibreLineFrameCoefficient C σ hSmooth L i j)
      ((complexFibreOpenLineFrameChart C σ hSmooth L Ω i).symm.trans
        (complexFibreOpenLineFrameChart C σ hSmooth L Ω j)).source := by
  exact (complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i j).mono
    (fun _ hz => ⟨hz.1.1, hz.2.1⟩)

/-- A chosen representative belongs to the input section and is only required
to be smooth on its actual target. No linearity of this choice is assumed. -/
def complexFibreOpenLineZeroRepresentative
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) : ℂ → ℂ :=
  Classical.choose (f.property.1 i)

/-- Exact smoothness and restriction specification of the chosen representative. -/
theorem complexFibreOpenLineZeroRepresentative_spec
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    ContDiffOn ℝ ∞ (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i)
        (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target ∧
      ∀ z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target},
        complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i z.val = f.val i z := by
  letI := complexRationalPointTopology C σ
  exact Classical.choose_spec (f.property.1 i)

/-- The chosen representative is actually smooth at every target point. -/
theorem complexFibreOpenLineZeroRepresentative_contDiffAt
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target →
      ContDiffAt ℝ ∞ (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z := by
  letI := complexRationalPointTopology C σ
  intro hz
  exact (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω f i).1.contDiffAt
    ((complexFibreOpenLineFrameChart C σ hSmooth L Ω i).open_target.mem_nhds hz)

/-- Every representative with the specified target values yields exactly the
same derivative form. Ambient values outside the target have no effect. -/
theorem complexFibreOpenLineZeroRepresentative_localDbarForm_eq
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) (F : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    (∀ w : {w : ℂ // w ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target},
      F w.val = f.val i w) →
    z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target →
      localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z =
        localDbarForm F z := by
  letI := complexRationalPointTopology C σ
  intro hF hz
  apply localDbarForm_eq_of_eqOn_open
    (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).open_target (z := z) (hz := hz)
  intro w hw
  exact ((complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω f i).2 ⟨w, hw⟩).trans
    (hF ⟨w, hw⟩).symm

/-- Differentiating a smooth representative produces a smooth actual one-form
on the open chart target, without requiring smooth extension across its boundary. -/
theorem complexFibreOpenLineZeroRepresentative_localDbarForm_contDiffOn
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    ContDiffOn ℝ ∞
      (localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i))
      (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target := by
  letI := complexRationalPointTopology C σ
  intro z hz
  have hD : ContDiffAt ℝ ∞
      (fderiv ℝ (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i)) z :=
    (complexFibreOpenLineZeroRepresentative_contDiffAt C σ hSmooth L Ω f i z hz).fderiv_right
      (m := ∞) (by simp)
  have hcoeff : ContDiffAt ℝ ∞
      (localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i)) z :=
    (dbarCoefficient.restrictScalars ℝ).contDiff.contDiffAt.comp z hD
  exact (hcoeff.smul_const dbarz).contDiffWithinAt

/-- The degree-zero descent equality differentiates into the actual weighted
pullback equality on every point of the complete overlap. -/
theorem complexFibreOpenLineZeroRepresentative_localDbarForm_overlap
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let φ := complexFibreOpenLineFrameChart C σ hSmooth L Ω
    let T := (φ i).symm.trans (φ j)
    z ∈ T.source →
      localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z =
        complexFibreLineFrameCoefficient C σ hSmooth L i j z •
          (localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f j) (T z)).comp
            (fderiv ℝ T z) := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let φ := complexFibreOpenLineFrameChart C σ hSmooth L Ω
  let T := (φ i).symm.trans (φ j)
  intro hz
  have ht : DifferentiableAt ℝ (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f j)
      (T z) :=
    (complexFibreOpenLineZeroRepresentative_contDiffAt C σ hSmooth L Ω f j (T z)
      ((φ j).map_source hz.2)).differentiableAt (by simp)
  have hT : HasDerivAt (T : ℂ → ℂ) (deriv T z) z :=
    ((complexFibreOpenLineFrameChart_transition_analyticOnNhd C σ hSmooth L Ω i j)
      z hz).differentiableAt.hasDerivAt
  have hg : HasDerivAt (complexFibreLineFrameCoefficient C σ hSmooth L i j)
      (deriv (complexFibreLineFrameCoefficient C σ hSmooth L i j) z) z :=
    ((complexFibreOpenLineFrameCoefficient_analyticOnNhd C σ hSmooth L Ω i j)
      z hz).differentiableAt.hasDerivAt
  apply localDbarForm_frame_covariance (ht := ht) (hT := hT) (hg := hg)
  filter_upwards [T.open_source.mem_nhds hz] with w hw
  rw [(complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω f i).2 ⟨w, hw.1⟩,
    (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω f j).2
      ⟨T w, (φ j).map_source hw.2⟩]
  exact f.property.2 i j w hw

/-- Local form additivity survives the arbitrary choice of representatives. -/
theorem complexFibreOpenLineZeroRepresentative_localDbarForm_add
    (f other : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target →
      localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω (f + other) i) z =
        localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z +
          localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω other i) z := by
  letI := complexRationalPointTopology C σ
  intro hz
  let F := complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i
  let G := complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω other i
  have heq : localDbarForm
      (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω (f + other) i) z =
        localDbarForm (F + G) z := by
    refine complexFibreOpenLineZeroRepresentative_localDbarForm_eq C σ hSmooth L Ω
      (f + other) i (F + G) z ?_ hz
    intro w
    change F w.val + G w.val = f.val i w + other.val i w
    dsimp only [F, G]
    rw [(complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω f i).2 w,
      (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω other i).2 w]
  rw [heq]
  exact localDbarForm_add_of_differentiableAt
    ((complexFibreOpenLineZeroRepresentative_contDiffAt C σ hSmooth L Ω f i z hz).differentiableAt
      (by simp))
    ((complexFibreOpenLineZeroRepresentative_contDiffAt C σ hSmooth L Ω other i z hz).differentiableAt
      (by simp))

/-- Complex scalar linearity likewise holds after taking representatives. -/
theorem complexFibreOpenLineZeroRepresentative_localDbarForm_const_smul
    (a : ℂ) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target →
      localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω (a • f) i) z =
        a • localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z := by
  letI := complexRationalPointTopology C σ
  intro hz
  let F := complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i
  have heq : localDbarForm
      (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω (a • f) i) z =
        localDbarForm (a • F) z := by
    refine complexFibreOpenLineZeroRepresentative_localDbarForm_eq C σ hSmooth L Ω
      (a • f) i (a • F) z ?_ hz
    intro w
    change a * F w.val = a * f.val i w
    dsimp only [F]
    rw [(complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω f i).2 w]
  rw [heq]
  exact localDbarForm_const_smul_of_differentiableAt a
    ((complexFibreOpenLineZeroRepresentative_contDiffAt C σ hSmooth L Ω f i z hz).differentiableAt
      (by simp))

/-- The derived complex-linear dbar map on an arbitrary analytic open between actual smooth line
descent spaces, with target-valued forms and no representative data retained. -/
def complexFibreOpenLineDbar :
    (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω) →ₗ[ℂ]
      (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L Ω) := by
  letI := complexRationalPointTopology C σ
  refine
    { toFun := fun f => by
        refine ⟨fun i z => localDbarForm
          (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z.val, ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i
          exact ⟨localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i),
            complexFibreOpenLineZeroRepresentative_localDbarForm_contDiffOn C σ hSmooth L Ω f i,
            fun _ => rfl⟩
        · intro i z a v
          change localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z.val *
            star (a * v) = star a *
              (localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z.val * star v)
          rw [star_mul']
          exact mul_left_comm _ _ _
        · intro i j z hz
          exact complexFibreOpenLineZeroRepresentative_localDbarForm_overlap C σ hSmooth L Ω f i j z hz
      map_add' := by
        intro f other
        apply Subtype.ext
        funext i z
        exact complexFibreOpenLineZeroRepresentative_localDbarForm_add C σ hSmooth L Ω
          f other i z.val z.property
      map_smul' := by
        intro a f
        apply Subtype.ext
        funext i z
        exact complexFibreOpenLineZeroRepresentative_localDbarForm_const_smul C σ hSmooth L Ω
          a f i z.val z.property }

/-- Evaluation is literal differentiation of the input's local representative. -/
theorem complexFibreOpenLineDbar_apply
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    ∀ hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target,
      (complexFibreOpenLineDbar C σ hSmooth L Ω f).val i ⟨z, hz⟩ =
        localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z := by
  letI := complexRationalPointTopology C σ
  intro hz
  rfl

/-- The bundled map agrees with differentiation of any representative of the
same actual target coefficient, so all auxiliary choices disappear. -/
theorem complexFibreOpenLineDbar_apply_of_representative
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) (F : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    (∀ w : {w : ℂ // w ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target},
      F w.val = f.val i w) →
    ∀ hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target,
      (complexFibreOpenLineDbar C σ hSmooth L Ω f).val i ⟨z, hz⟩ = localDbarForm F z := by
  letI := complexRationalPointTopology C σ
  intro hF hz
  exact complexFibreOpenLineZeroRepresentative_localDbarForm_eq C σ hSmooth L Ω f i F z hF hz

/-- Differentiation commutes with every analytic-open restriction. The proof
uses equality of representatives near each point of the smaller open target. -/
theorem complexFibreOpenLineDbar_restrict
    {Ω' : ComplexFibreAnalyticOpen C σ} (h : Ω' ≤ Ω) :
    (complexFibreOpenLineOneRestrict C σ hSmooth L h).comp
        (complexFibreOpenLineDbar C σ hSmooth L Ω) =
      (complexFibreOpenLineDbar C σ hSmooth L Ω').comp
        (complexFibreOpenLineZeroRestrict C σ hSmooth L h) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext i z
  change localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z.val =
    localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω'
      (complexFibreOpenLineZeroRestrict C σ hSmooth L h f) i) z.val
  symm
  apply complexFibreOpenLineZeroRepresentative_localDbarForm_eq C σ hSmooth L Ω'
    (complexFibreOpenLineZeroRestrict C σ hSmooth L h f) i
    (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z.val
  · intro w
    exact (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω f i).2
      ⟨w.val, complexFibreOpenLineFrameChart_target_mono C σ hSmooth L h i w.property⟩
  · exact z.property

/-- The actual dbar maps form a natural transformation of complex-module
presheaves, rather than merely a family of unrelated linear maps. -/
def complexFibreLineDbarPresheafHom :
    complexFibreSmoothLineZeroPresheaf C σ hSmooth L ⟶
      complexFibreSmoothLineOnePresheaf C σ hSmooth L where
  app Ω := ModuleCat.ofHom (complexFibreOpenLineDbar C σ hSmooth L Ω.unop)
  naturality := by
    intro U V h
    apply ModuleCat.hom_ext
    exact (complexFibreOpenLineDbar_restrict C σ hSmooth L _ (leOfHom h.unop)).symm

/-- The top-section comparisons identify the new differential with the
previously checked global line-valued differential, as an equality of linear maps. -/
theorem complexFibreOpenLineDbar_top :
    (complexFibreOpenLineOneTopEquiv C σ hSmooth L).toLinearMap.comp
        (complexFibreOpenLineDbar C σ hSmooth L ⊤) =
      (complexFibreGlobalLineDbar C σ hSmooth L).comp
        (complexFibreOpenLineZeroTopEquiv C σ hSmooth L).toLinearMap := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext i z
  change localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i) z.val =
    localDbarForm (complexFibreLineZeroRepresentative C σ hSmooth L
      (complexFibreOpenLineZeroTopEquiv C σ hSmooth L f) i) z.val
  symm
  apply complexFibreLineZeroRepresentative_localDbarForm_eq C σ hSmooth L
    (complexFibreOpenLineZeroTopEquiv C σ hSmooth L f) i
    (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i) z.val
  · intro w
    exact (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f i).2
      ⟨w.val, w.property, Set.mem_univ _⟩
  · exact z.property

end ArithCoh.Archimedean
