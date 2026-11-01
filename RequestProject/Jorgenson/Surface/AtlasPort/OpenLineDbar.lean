module

public import RequestProject.Jorgenson.Surface.AtlasPort.OpenLineDescent
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalLineDbar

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

open CategoryTheory Filter TopologicalSpace Opposite

open scoped Topology ContDiff

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (Ω : (TopologicalSpace.Opens 𝔐))

/-- Restricted coordinate holomorphicity is inherited from the actual charts. -/
theorem complexFibreOpenLineFrameChart_transition_analyticOnNhd
    (i j : 𝔛.ι) :
    let T := (complexFibreOpenLineFrameChart 𝔛 Ω i).symm.trans
      (complexFibreOpenLineFrameChart 𝔛 Ω j)
    AnalyticOnNhd ℂ T T.source := by
  exact (complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i j).mono
    (fun _ hz => ⟨hz.1.1, hz.2.1⟩)

/-- The original evaluated frame weight is holomorphic on the smaller overlap. -/
theorem complexFibreOpenLineFrameCoefficient_analyticOnNhd
    (i j : 𝔛.ι) :
    AnalyticOnNhd ℂ (complexFibreLineFrameCoefficient 𝔛 i j)
      ((complexFibreOpenLineFrameChart 𝔛 Ω i).symm.trans
        (complexFibreOpenLineFrameChart 𝔛 Ω j)).source := by
  exact (complexFibreLineFrameCoefficient_analyticOnNhd 𝔛 i j).mono
    (fun _ hz => ⟨hz.1.1, hz.2.1⟩)

/-- A chosen representative belongs to the input section and is only required
to be smooth on its actual target. No linearity of this choice is assumed. -/
def complexFibreOpenLineZeroRepresentative
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 Ω)
    (i : 𝔛.ι) : ℂ → ℂ :=
  Classical.choose (f.property.1 i)

/-- Exact smoothness and restriction specification of the chosen representative. -/
theorem complexFibreOpenLineZeroRepresentative_spec
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 Ω)
    (i : 𝔛.ι) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ContDiffOn ℝ ∞ (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i)
        (complexFibreOpenLineFrameChart 𝔛 Ω i).target ∧
      ∀ z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart 𝔛 Ω i).target},
        complexFibreOpenLineZeroRepresentative 𝔛 Ω f i z.val = f.val i z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  exact Classical.choose_spec (f.property.1 i)

/-- The chosen representative is actually smooth at every target point. -/
theorem complexFibreOpenLineZeroRepresentative_contDiffAt
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 Ω)
    (i : 𝔛.ι) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    z ∈ (complexFibreOpenLineFrameChart 𝔛 Ω i).target →
      ContDiffAt ℝ ∞ (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i) z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro hz
  exact (complexFibreOpenLineZeroRepresentative_spec 𝔛 Ω f i).1.contDiffAt
    ((complexFibreOpenLineFrameChart 𝔛 Ω i).open_target.mem_nhds hz)

/-- Every representative with the specified target values yields exactly the
same derivative form. Ambient values outside the target have no effect. -/
theorem complexFibreOpenLineZeroRepresentative_localDbarForm_eq
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 Ω)
    (i : 𝔛.ι) (F : ℂ → ℂ) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    (∀ w : {w : ℂ // w ∈ (complexFibreOpenLineFrameChart 𝔛 Ω i).target},
      F w.val = f.val i w) →
    z ∈ (complexFibreOpenLineFrameChart 𝔛 Ω i).target →
      localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i) z =
        localDbarForm F z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro hF hz
  apply localDbarForm_eq_of_eqOn_open
    (complexFibreOpenLineFrameChart 𝔛 Ω i).open_target (z := z) (hz := hz)
  intro w hw
  exact ((complexFibreOpenLineZeroRepresentative_spec 𝔛 Ω f i).2 ⟨w, hw⟩).trans
    (hF ⟨w, hw⟩).symm

/-- Differentiating a smooth representative produces a smooth actual one-form
on the open chart target, without requiring smooth extension across its boundary. -/
theorem complexFibreOpenLineZeroRepresentative_localDbarForm_contDiffOn
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 Ω)
    (i : 𝔛.ι) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ContDiffOn ℝ ∞
      (localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i))
      (complexFibreOpenLineFrameChart 𝔛 Ω i).target := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro z hz
  have hD : ContDiffAt ℝ ∞
      (fderiv ℝ (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i)) z :=
    (complexFibreOpenLineZeroRepresentative_contDiffAt 𝔛 Ω f i z hz).fderiv_right
      (m := ∞) (by simp)
  have hcoeff : ContDiffAt ℝ ∞
      (localDbar (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i)) z :=
    (dbarCoefficient.restrictScalars ℝ).contDiff.contDiffAt.comp z hD
  exact (hcoeff.smul_const dbarz).contDiffWithinAt

/-- The degree-zero descent equality differentiates into the actual weighted
pullback equality on every point of the complete overlap. -/
theorem complexFibreOpenLineZeroRepresentative_localDbarForm_overlap
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 Ω)
    (i j : 𝔛.ι) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    let φ := complexFibreOpenLineFrameChart 𝔛 Ω
    let T := (φ i).symm.trans (φ j)
    z ∈ T.source →
      localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i) z =
        complexFibreLineFrameCoefficient 𝔛 i j z •
          (localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω f j) (T z)).comp
            (fderiv ℝ T z) := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  dsimp only
  let φ := complexFibreOpenLineFrameChart 𝔛 Ω
  let T := (φ i).symm.trans (φ j)
  intro hz
  have ht : DifferentiableAt ℝ (complexFibreOpenLineZeroRepresentative 𝔛 Ω f j)
      (T z) :=
    (complexFibreOpenLineZeroRepresentative_contDiffAt 𝔛 Ω f j (T z)
      ((φ j).map_source hz.2)).differentiableAt (by simp)
  have hT : HasDerivAt (T : ℂ → ℂ) (deriv T z) z :=
    ((complexFibreOpenLineFrameChart_transition_analyticOnNhd 𝔛 Ω i j)
      z hz).differentiableAt.hasDerivAt
  have hg : HasDerivAt (complexFibreLineFrameCoefficient 𝔛 i j)
      (deriv (complexFibreLineFrameCoefficient 𝔛 i j) z) z :=
    ((complexFibreOpenLineFrameCoefficient_analyticOnNhd 𝔛 Ω i j)
      z hz).differentiableAt.hasDerivAt
  apply localDbarForm_frame_covariance (ht := ht) (hT := hT) (hg := hg)
  filter_upwards [T.open_source.mem_nhds hz] with w hw
  rw [(complexFibreOpenLineZeroRepresentative_spec 𝔛 Ω f i).2 ⟨w, hw.1⟩,
    (complexFibreOpenLineZeroRepresentative_spec 𝔛 Ω f j).2
      ⟨T w, (φ j).map_source hw.2⟩]
  exact f.property.2 i j w hw

/-- Local form additivity survives the arbitrary choice of representatives. -/
theorem complexFibreOpenLineZeroRepresentative_localDbarForm_add
    (f other : complexFibreOpenSmoothLineZeroSubmodule 𝔛 Ω)
    (i : 𝔛.ι) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    z ∈ (complexFibreOpenLineFrameChart 𝔛 Ω i).target →
      localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω (f + other) i) z =
        localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i) z +
          localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω other i) z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro hz
  let F := complexFibreOpenLineZeroRepresentative 𝔛 Ω f i
  let G := complexFibreOpenLineZeroRepresentative 𝔛 Ω other i
  have heq : localDbarForm
      (complexFibreOpenLineZeroRepresentative 𝔛 Ω (f + other) i) z =
        localDbarForm (F + G) z := by
    refine complexFibreOpenLineZeroRepresentative_localDbarForm_eq 𝔛 Ω
      (f + other) i (F + G) z ?_ hz
    intro w
    change F w.val + G w.val = f.val i w + other.val i w
    dsimp only [F, G]
    rw [(complexFibreOpenLineZeroRepresentative_spec 𝔛 Ω f i).2 w,
      (complexFibreOpenLineZeroRepresentative_spec 𝔛 Ω other i).2 w]
  rw [heq]
  exact localDbarForm_add_of_differentiableAt
    ((complexFibreOpenLineZeroRepresentative_contDiffAt 𝔛 Ω f i z hz).differentiableAt
      (by simp))
    ((complexFibreOpenLineZeroRepresentative_contDiffAt 𝔛 Ω other i z hz).differentiableAt
      (by simp))

/-- Complex scalar linearity likewise holds after taking representatives. -/
theorem complexFibreOpenLineZeroRepresentative_localDbarForm_const_smul
    (a : ℂ) (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 Ω)
    (i : 𝔛.ι) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    z ∈ (complexFibreOpenLineFrameChart 𝔛 Ω i).target →
      localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω (a • f) i) z =
        a • localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i) z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro hz
  let F := complexFibreOpenLineZeroRepresentative 𝔛 Ω f i
  have heq : localDbarForm
      (complexFibreOpenLineZeroRepresentative 𝔛 Ω (a • f) i) z =
        localDbarForm (a • F) z := by
    refine complexFibreOpenLineZeroRepresentative_localDbarForm_eq 𝔛 Ω
      (a • f) i (a • F) z ?_ hz
    intro w
    change a * F w.val = a * f.val i w
    dsimp only [F]
    rw [(complexFibreOpenLineZeroRepresentative_spec 𝔛 Ω f i).2 w]
  rw [heq]
  exact localDbarForm_const_smul_of_differentiableAt a
    ((complexFibreOpenLineZeroRepresentative_contDiffAt 𝔛 Ω f i z hz).differentiableAt
      (by simp))

/-- The derived complex-linear dbar map on an arbitrary analytic open between actual smooth line
descent spaces, with target-valued forms and no representative data retained. -/
def complexFibreOpenLineDbar :
    (complexFibreOpenSmoothLineZeroSubmodule 𝔛 Ω) →ₗ[ℂ]
      (complexFibreOpenSmoothLineOneSubmodule 𝔛 Ω) := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  refine
    { toFun := fun f => by
        refine ⟨fun i z => localDbarForm
          (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i) z.val, ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i
          exact ⟨localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i),
            complexFibreOpenLineZeroRepresentative_localDbarForm_contDiffOn 𝔛 Ω f i,
            fun _ => rfl⟩
        · intro i z a v
          change localDbar (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i) z.val *
            star (a * v) = star a *
              (localDbar (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i) z.val * star v)
          rw [star_mul']
          exact mul_left_comm _ _ _
        · intro i j z hz
          exact complexFibreOpenLineZeroRepresentative_localDbarForm_overlap 𝔛 Ω f i j z hz
      map_add' := by
        intro f other
        apply Subtype.ext
        funext i z
        exact complexFibreOpenLineZeroRepresentative_localDbarForm_add 𝔛 Ω
          f other i z.val z.property
      map_smul' := by
        intro a f
        apply Subtype.ext
        funext i z
        exact complexFibreOpenLineZeroRepresentative_localDbarForm_const_smul 𝔛 Ω
          a f i z.val z.property }

/-- Evaluation is literal differentiation of the input's local representative. -/
theorem complexFibreOpenLineDbar_apply
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 Ω)
    (i : 𝔛.ι) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ∀ hz : z ∈ (complexFibreOpenLineFrameChart 𝔛 Ω i).target,
      (complexFibreOpenLineDbar 𝔛 Ω f).val i ⟨z, hz⟩ =
        localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i) z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro hz
  rfl

/-- The bundled map agrees with differentiation of any representative of the
same actual target coefficient, so all auxiliary choices disappear. -/
theorem complexFibreOpenLineDbar_apply_of_representative
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 Ω)
    (i : 𝔛.ι) (F : ℂ → ℂ) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    (∀ w : {w : ℂ // w ∈ (complexFibreOpenLineFrameChart 𝔛 Ω i).target},
      F w.val = f.val i w) →
    ∀ hz : z ∈ (complexFibreOpenLineFrameChart 𝔛 Ω i).target,
      (complexFibreOpenLineDbar 𝔛 Ω f).val i ⟨z, hz⟩ = localDbarForm F z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro hF hz
  exact complexFibreOpenLineZeroRepresentative_localDbarForm_eq 𝔛 Ω f i F z hF hz

/-- Differentiation commutes with every analytic-open restriction. The proof
uses equality of representatives near each point of the smaller open target. -/
theorem complexFibreOpenLineDbar_restrict
    {Ω' : (TopologicalSpace.Opens 𝔐)} (h : Ω' ≤ Ω) :
    (complexFibreOpenLineOneRestrict 𝔛 h).comp
        (complexFibreOpenLineDbar 𝔛 Ω) =
      (complexFibreOpenLineDbar 𝔛 Ω').comp
        (complexFibreOpenLineZeroRestrict 𝔛 h) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext i z
  change localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i) z.val =
    localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 Ω'
      (complexFibreOpenLineZeroRestrict 𝔛 h f) i) z.val
  symm
  apply complexFibreOpenLineZeroRepresentative_localDbarForm_eq 𝔛 Ω'
    (complexFibreOpenLineZeroRestrict 𝔛 h f) i
    (complexFibreOpenLineZeroRepresentative 𝔛 Ω f i) z.val
  · intro w
    exact (complexFibreOpenLineZeroRepresentative_spec 𝔛 Ω f i).2
      ⟨w.val, complexFibreOpenLineFrameChart_target_mono 𝔛 h i w.property⟩
  · exact z.property

/-- The actual dbar maps form a natural transformation of complex-module
presheaves, rather than merely a family of unrelated linear maps. -/
def complexFibreLineDbarPresheafHom :
    complexFibreSmoothLineZeroPresheaf 𝔛 ⟶
      complexFibreSmoothLineOnePresheaf 𝔛 where
  app Ω := ModuleCat.ofHom (complexFibreOpenLineDbar 𝔛 Ω.unop)
  naturality := by
    intro U V h
    apply ModuleCat.hom_ext
    exact (complexFibreOpenLineDbar_restrict 𝔛 _ (leOfHom h.unop)).symm

/-- The top-section comparisons identify the new differential with the
previously checked global line-valued differential, as an equality of linear maps. -/
theorem complexFibreOpenLineDbar_top :
    (complexFibreOpenLineOneTopEquiv 𝔛).toLinearMap.comp
        (complexFibreOpenLineDbar 𝔛 ⊤) =
      (complexFibreGlobalLineDbar 𝔛).comp
        (complexFibreOpenLineZeroTopEquiv 𝔛).toLinearMap := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext i z
  change localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i) z.val =
    localDbarForm (complexFibreLineZeroRepresentative 𝔛
      (complexFibreOpenLineZeroTopEquiv 𝔛 f) i) z.val
  symm
  apply complexFibreLineZeroRepresentative_localDbarForm_eq 𝔛
    (complexFibreOpenLineZeroTopEquiv 𝔛 f) i
    (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i) z.val
  · intro w
    exact (complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i).2
      ⟨w.val, w.property, Set.mem_univ _⟩
  · exact z.property

end ArithCoh.Archimedean.AtlasPort