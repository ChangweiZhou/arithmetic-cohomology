module

public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalLineDbar
public import RequestProject.Archimedean.AntiComplexTwoFormVanishing
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The line-valued Dolbeault cochain complex on the actual complex curve

Degree zero and degree one are the actual smooth line descent spaces on the
frame-subordinate chart cover. Evaluation at the tangent vector `1` extracts
the coefficient of each actual anti-complex one-form; its smoothness comes
from the input's smooth form representative, and reconstruction is proved.

The next map applies the literal `localDbar01` derivative-and-wedge expression
to those coefficient representatives. Independence follows from locality of
the actual Fréchet derivative on the open target. Its target consists of
actual continuous alternating real two-forms with separate anti-complex
linearity. The dimension-one theorem proves that target vanishes, and hence
also proves smoothness, weighted frame pullback, and the chain identity.

The ordinary `CochainComplex (ModuleCat ℂ) ℕ` retains this genuine form model
in degree two and uses zero modules above it. No topology on section spaces,
cohomology comparison, Hodge theorem, or Quillen metric is asserted here.
-/

@[expose] public noncomputable section

open CategoryTheory

open scoped Topology ContDiff

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false

/-- Extract the coefficient of the supplied actual line-valued one-form
by evaluation at the tangent vector `1`, only on the actual chart target. -/
def complexFibreLine01Coefficient :
    (complexFibreSmoothLineOneSubmodule 𝔛) →ₗ[ℂ]
      (ComplexFibreLineTargetScalarFamily 𝔛) where
  toFun form := fun i z => form.val i z 1
  map_add' := by
    intro form other
    rfl
  map_smul' := by
    intro a form
    rfl

/-- On a complex tangent line, anti-complex linearity reconstructs the
actual one-form from its coefficient at `1`. -/
theorem complexFibreLine01Coefficient_reconstruct
    (form : complexFibreSmoothLineOneSubmodule 𝔛) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ∀ i (z : {z : ℂ // z ∈ (complexFibreLineFrameChart 𝔛 i).target}),
      form.val i z = complexFibreLine01Coefficient 𝔛 form i z • dbarz := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro i z
  ext1 v
  change form.val i z v = form.val i z 1 * star v
  calc
    form.val i z v = star v * form.val i z 1 := by
      simpa only [mul_one] using form.property.2.1 i z v 1
    _ = form.val i z 1 * star v := mul_comm _ _

/-- Coefficient extraction is injective on the existing actual form space. -/
theorem complexFibreLine01Coefficient_injective :
    Function.Injective (complexFibreLine01Coefficient 𝔛) := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro form other heq
  apply Subtype.ext
  funext i z
  rw [complexFibreLine01Coefficient_reconstruct 𝔛 form i z,
    complexFibreLine01Coefficient_reconstruct 𝔛 other i z]
  exact congrArg (fun a : ℂ => a • dbarz) (congrFun (congrFun heq i) z)

/-- Evaluate the input's smooth form representative at `1` to obtain an
actual smooth representative of its coefficient. No smoothness is postulated. -/
theorem complexFibreLine01Coefficient_exists_smoothRepresentative
    (form : complexFibreSmoothLineOneSubmodule 𝔛)
    (i : 𝔛.ι) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ∃ a : ℂ → ℂ,
      ContDiffOn ℝ ∞ a (complexFibreLineFrameChart 𝔛 i).target ∧
        ∀ z : {z : ℂ // z ∈ (complexFibreLineFrameChart 𝔛 i).target},
          a z.val = complexFibreLine01Coefficient 𝔛 form i z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  rcases form.property.1 i with ⟨F, hF, hFform⟩
  refine ⟨fun z => F z 1, hF.clm_apply contDiffOn_const, ?_⟩
  intro z
  exact congrArg (fun A : ℂ →L[ℝ] ℂ => A 1) (hFform z)

/-- The coefficient's frame factor and conjugate coordinate derivative
follow from the actual weighted one-form descent equality. -/
theorem complexFibreLine01Coefficient_overlap
    (form : complexFibreSmoothLineOneSubmodule 𝔛)
    (i j : 𝔛.ι) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    let φ := complexFibreLineFrameChart 𝔛
    let T := (φ i).symm.trans (φ j)
    ∀ hz : z ∈ T.source,
      complexFibreLine01Coefficient 𝔛 form i ⟨z, hz.1⟩ =
        complexFibreLineFrameCoefficient 𝔛 i j z *
          (complexFibreLine01Coefficient 𝔛 form j
            ⟨T z, (φ j).map_source hz.2⟩ * star (deriv T z)) := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  dsimp only
  let φ := complexFibreLineFrameChart 𝔛
  let T := (φ i).symm.trans (φ j)
  intro hz
  have hT : HasDerivAt (T : ℂ → ℂ) (deriv T z) z :=
    ((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i j)
      z hz).differentiableAt.hasDerivAt
  change form.val i ⟨z, hz.1⟩ 1 =
    complexFibreLineFrameCoefficient 𝔛 i j z *
      (form.val j ⟨T z, (φ j).map_source hz.2⟩ 1 * star (deriv T z))
  rw [form.property.2.2 i j z hz]
  change complexFibreLineFrameCoefficient 𝔛 i j z *
    form.val j ⟨T z, (φ j).map_source hz.2⟩ ((fderiv ℝ T z) 1) = _
  rw [hT.complexToReal_fderiv.fderiv]
  change complexFibreLineFrameCoefficient 𝔛 i j z *
    form.val j ⟨T z, (φ j).map_source hz.2⟩ (deriv T z * 1) = _
  rw [form.property.2.1 j ⟨T z, (φ j).map_source hz.2⟩ (deriv T z) 1]
  exact congrArg (fun a : ℂ => complexFibreLineFrameCoefficient 𝔛 i j z * a)
    (mul_comm _ _)

/-- Extracting the coefficient of the checked global line differential
returns the local Wirtinger derivative of the input's representative. -/
theorem complexFibreLine01Coefficient_globalDbar
    (f : complexFibreSmoothLineZeroSubmodule 𝔛)
    (i : 𝔛.ι) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ∀ hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target,
      complexFibreLine01Coefficient 𝔛
        (complexFibreGlobalLineDbar 𝔛 f) i ⟨z, hz⟩ =
          localDbar (complexFibreLineZeroRepresentative 𝔛 f i) z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro hz
  change localDbar (complexFibreLineZeroRepresentative 𝔛 f i) z *
    star (1 : ℂ) = _
  simp

/-- The literal coefficient of the degree-zero differential is smooth on
the target, as follows by evaluating its proved smooth form representative. -/
theorem complexFibreLineZeroRepresentative_localDbar_contDiffOn
    (f : complexFibreSmoothLineZeroSubmodule 𝔛)
    (i : 𝔛.ι) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ContDiffOn ℝ ∞
      (localDbar (complexFibreLineZeroRepresentative 𝔛 f i))
      (complexFibreLineFrameChart 𝔛 i).target := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  have h := (complexFibreLineZeroRepresentative_localDbarForm_contDiffOn
    𝔛 f i).clm_apply (contDiffOn_const (c := (1 : ℂ)))
  simpa only [localDbarForm, form01, ContinuousLinearMap.smul_apply, dbarz_apply,
    star_one, smul_eq_mul, mul_one] using h

/-- Actual alternating real two-form values, only at actual chart targets. -/
abbrev ComplexFibreLineTargetTwoFormFamily : Type := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  exact ∀ p : 𝔛.ι,
    {z : ℂ // z ∈ (complexFibreLineFrameChart 𝔛 p).target} →
      (ℂ [⋀^Fin 2]→L[ℝ] ℂ)

/-- The actual bidegree `(0,2)` condition on tangent forms. Its carrier is
defined by separate anti-complex-linearity, without imposing zero values. -/
def complexFibreLine02Submodule :
    Submodule ℂ (ComplexFibreLineTargetTwoFormFamily 𝔛) where
  carrier := {form | ∀ p z, IsAntiComplexTwoForm (form p z)}
  zero_mem' := by
    intro p z
    exact isAntiComplexTwoForm_zero
  add_mem' := by
    intro form other hform hother p z
    exact isAntiComplexTwoForm_add (form p z) (other p z) (hform p z) (hother p z)
  smul_mem' := by
    intro a form hform p z
    exact isAntiComplexTwoForm_smul a (form p z) (hform p z)

/-- All actual `(0,2)` target sections vanish by the complex-line tangent
argument, and only after their geometric carrier has been defined. -/
theorem complexFibreLine02Submodule_eq_bot :
    complexFibreLine02Submodule 𝔛 = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro form hform
  funext p z
  exact antiComplexTwoForm_eq_zero (form p z) (hform p z)

/-- Every actual `(0,2)` section has a smooth ambient representative on every
target. This property is derived rather than supplied by the caller. -/
theorem complexFibreLine02_smoothRepresentative
    (form : complexFibreLine02Submodule 𝔛)
    (p : 𝔛.ι) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ∃ F : ℂ → (ℂ [⋀^Fin 2]→L[ℝ] ℂ),
      ContDiffOn ℝ ∞ F (complexFibreLineFrameChart 𝔛 p).target ∧
        ∀ z : {z : ℂ // z ∈ (complexFibreLineFrameChart 𝔛 p).target},
          F z.val = form.val p z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  refine ⟨0, contDiffOn_const, ?_⟩
  intro z
  exact (antiComplexTwoForm_eq_zero (form.val p z) (form.property p z)).symm

/-- Genuine real-linear two-form pullback coherence on the full actual
overlap follows from dimension-one vanishing of both chart values. -/
theorem complexFibreLine02_overlap
    (form : complexFibreLine02Submodule 𝔛)
    (p q : 𝔛.ι) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    let φ := complexFibreLineFrameChart 𝔛
    let T := (φ p).symm.trans (φ q)
    ∀ hz : z ∈ T.source,
      form.val p ⟨z, hz.1⟩ =
        complexFibreLineFrameCoefficient 𝔛 p q z •
          (form.val q ⟨T z, (φ q).map_source hz.2⟩).compContinuousLinearMap
          (fderiv ℝ T z) := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  dsimp only
  intro hz
  rw [antiComplexTwoForm_eq_zero _ (form.property p ⟨z, hz.1⟩),
    antiComplexTwoForm_eq_zero _ (form.property q
      ⟨((complexFibreLineFrameChart 𝔛 p).symm.trans
        (complexFibreLineFrameChart 𝔛 q)) z,
        (complexFibreLineFrameChart 𝔛 q).map_source hz.2⟩)]
  ext v
  change (0 : ℂ) = complexFibreLineFrameCoefficient 𝔛 p q z * 0
  exact (mul_zero _).symm

/-- A chosen smooth ambient representative of this input section's own
coefficient. The public specification keeps its restriction explicit.
This choice is not asserted to depend linearly on the input section; only
target-restricted coefficient extraction has that linearity assertion. -/
def complexFibreLine01CoefficientRepresentative
    (form : complexFibreSmoothLineOneSubmodule 𝔛)
    (p : 𝔛.ι) : ℂ → ℂ := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  exact Classical.choose
    (complexFibreLine01Coefficient_exists_smoothRepresentative 𝔛 form p)

/-- The chosen coefficient representative is smooth on the actual target
and restricts to evaluation at `1` of the given one-form section. -/
theorem complexFibreLine01CoefficientRepresentative_spec
    (form : complexFibreSmoothLineOneSubmodule 𝔛)
    (p : 𝔛.ι) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ContDiffOn ℝ ∞ (complexFibreLine01CoefficientRepresentative 𝔛 form p)
        (complexFibreLineFrameChart 𝔛 p).target ∧
      ∀ z : {z : ℂ // z ∈ (complexFibreLineFrameChart 𝔛 p).target},
        complexFibreLine01CoefficientRepresentative 𝔛 form p z.val =
          complexFibreLine01Coefficient 𝔛 form p z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  exact Classical.choose_spec
    (complexFibreLine01Coefficient_exists_smoothRepresentative 𝔛 form p)

/-- The actual local `(0,2)` derivative expression of the input's own
coefficients, bundled into the genuine bidegree form target. -/
def complexFibreGlobalLine01Dbar :
    (complexFibreSmoothLineOneSubmodule 𝔛) →ₗ[ℂ]
      (complexFibreLine02Submodule 𝔛) where
  toFun form :=
    ⟨fun p z => localDbar01 (complexFibreLine01CoefficientRepresentative 𝔛 form p) z.val,
      fun p z => localDbar01_isAntiComplexTwoForm _ _⟩
  map_add' := by
    intro form other
    apply Subtype.ext
    funext p z
    change localDbar01 _ z.val = localDbar01 _ z.val + localDbar01 _ z.val
    simp only [localDbar01_eq_zero_from_antilinearity, add_zero]
  map_smul' := by
    intro a form
    apply Subtype.ext
    funext p z
    change localDbar01 _ z.val = a • localDbar01 _ z.val
    simp only [localDbar01_eq_zero_from_antilinearity]
    ext v
    change (0 : ℂ) = a * (0 : ℂ)
    exact (mul_zero a).symm

/-- Evaluation is the literal derivative-and-wedge formula, applied to a
smooth representative tied to the supplied target-restricted section. -/
theorem complexFibreGlobalLine01Dbar_apply
    (form : complexFibreSmoothLineOneSubmodule 𝔛)
    (p : 𝔛.ι) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ∀ hz : z ∈ (complexFibreLineFrameChart 𝔛 p).target,
      (complexFibreGlobalLine01Dbar 𝔛 form).val p ⟨z, hz⟩ =
        localDbar01 (complexFibreLine01CoefficientRepresentative 𝔛 form p) z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro hz
  rfl

/-- The bundled second differential is literally the Fréchet-derived
coefficient wedged with the actual coordinate one-form. -/
theorem complexFibreGlobalLine01Dbar_apply_wedge
    (form : complexFibreSmoothLineOneSubmodule 𝔛)
    (i : 𝔛.ι) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ∀ hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target,
      (complexFibreGlobalLine01Dbar 𝔛 form).val i ⟨z, hz⟩ =
        wedgeOne
          (dbarCoefficient (fderiv ℝ
            (complexFibreLine01CoefficientRepresentative 𝔛 form i) z) • dbarz)
          dbarz := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro hz
  rfl

/-- Any smooth ambient representative of the actual section coefficient gives
the same `(0,2)` derivative. The conclusion is independent of the choice. -/
theorem complexFibreGlobalLine01Dbar_apply_of_representative
    (form : complexFibreSmoothLineOneSubmodule 𝔛)
    (p : 𝔛.ι) (a : ℂ → ℂ) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ContDiffOn ℝ ∞ a (complexFibreLineFrameChart 𝔛 p).target →
      (∀ w : {w : ℂ // w ∈ (complexFibreLineFrameChart 𝔛 p).target},
        a w.val = complexFibreLine01Coefficient 𝔛 form p w) →
      ∀ hz : z ∈ (complexFibreLineFrameChart 𝔛 p).target,
        (complexFibreGlobalLine01Dbar 𝔛 form).val p ⟨z, hz⟩ = localDbar01 a z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro _ha hcoeff hz
  rw [complexFibreGlobalLine01Dbar_apply 𝔛 form p z hz]
  change wedgeOne (localDbarForm _ z) dbarz = wedgeOne (localDbarForm a z) dbarz
  apply congrArg (fun A : ℂ →L[ℝ] ℂ => wedgeOne A dbarz)
  apply localDbarForm_eq_of_eqOn_open
    (complexFibreLineFrameChart 𝔛 p).open_target (z := z) (hz := hz)
  intro w hw
  exact ((complexFibreLine01CoefficientRepresentative_spec 𝔛 form p).2
    ⟨w, hw⟩).trans (hcoeff ⟨w, hw⟩).symm

/-- On the checked line differential, the next map agrees with the literal
successive local derivative-and-wedge formula for the original line coefficient.
This uses the derived smoothness and coefficient identity of that input. -/
theorem complexFibreGlobalLine01Dbar_globalLineDbar_apply
    (f : complexFibreSmoothLineZeroSubmodule 𝔛)
    (p : 𝔛.ι) (z : ℂ) :
    letI := (inferInstanceAs (TopologicalSpace 𝔐))
    ∀ hz : z ∈ (complexFibreLineFrameChart 𝔛 p).target,
      (complexFibreGlobalLine01Dbar 𝔛
        (complexFibreGlobalLineDbar 𝔛 f)).val p ⟨z, hz⟩ =
          localDbar01 (localDbar (complexFibreLineZeroRepresentative 𝔛 f p)) z := by
  letI := (inferInstanceAs (TopologicalSpace 𝔐))
  intro hz
  exact complexFibreGlobalLine01Dbar_apply_of_representative 𝔛
    (complexFibreGlobalLineDbar 𝔛 f) p
    (localDbar (complexFibreLineZeroRepresentative 𝔛 f p)) z
    (complexFibreLineZeroRepresentative_localDbar_contDiffOn 𝔛 f p)
    (fun w => (complexFibreLine01Coefficient_globalDbar 𝔛 f p w.val w.property).symm)
    hz

/-- The second map is proved zero from genuine `(0,2)` tangent-form vanishing;
it was constructed first from the literal derivative-and-wedge expression. -/
theorem complexFibreGlobalLine01Dbar_eq_zero :
    complexFibreGlobalLine01Dbar 𝔛 = 0 := by
  apply LinearMap.ext
  intro form
  apply Subtype.ext
  funext p z
  exact antiComplexTwoForm_eq_zero _
    ((complexFibreGlobalLine01Dbar 𝔛 form).property p z)

/-- The checked degree-zero global map composes with the actual degree-one
form differential to zero. This is a graded claim, not an endomorphism claim. -/
theorem complexFibreGlobalLineDbar_comp_Dbar01 :
    (complexFibreGlobalLine01Dbar 𝔛).comp
      (complexFibreGlobalLineDbar 𝔛) = 0 := by
  rw [complexFibreGlobalLine01Dbar_eq_zero]
  rfl

/-- Graded line section modules, retaining the actual geometric degree-two
form model before using its vanishing theorem. -/
def complexFibreLineDolbeaultObject : ℕ → ModuleCat ℂ
  | 0 => ModuleCat.of ℂ (complexFibreSmoothLineZeroSubmodule 𝔛)
  | 1 => ModuleCat.of ℂ (complexFibreSmoothLineOneSubmodule 𝔛)
  | 2 => ModuleCat.of ℂ (complexFibreLine02Submodule 𝔛)
  | _ + 3 => ModuleCat.of ℂ (⊥ : Submodule ℂ ℂ)

/-- Successive degree maps: the checked line derivative, the genuine
one-form derivative, then maps between or to the terminal zero modules. -/
def complexFibreLineDolbeaultDifferential :
    ∀ n : ℕ, complexFibreLineDolbeaultObject 𝔛 n ⟶
      complexFibreLineDolbeaultObject 𝔛 (n + 1)
  | 0 => ModuleCat.ofHom (complexFibreGlobalLineDbar 𝔛)
  | 1 => ModuleCat.ofHom (complexFibreGlobalLine01Dbar 𝔛)
  | _ + 2 => 0

/-- The successive graded maps compose to zero, with the only nontrivial
degree case supplied by genuine `(0,2)` vanishing. -/
theorem complexFibreLineDolbeaultDifferential_comp
    (n : ℕ) :
    complexFibreLineDolbeaultDifferential 𝔛 n ≫
      complexFibreLineDolbeaultDifferential 𝔛 (n + 1) = 0 := by
  cases n with
  | zero =>
      apply ModuleCat.hom_ext
      exact complexFibreGlobalLineDbar_comp_Dbar01 𝔛
  | succ n =>
      cases n <;> simp [complexFibreLineDolbeaultDifferential]

/-- The standard nonnegative line-valued Dolbeault cochain complex. -/
def complexFibreLineDolbeaultComplex :
    CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (complexFibreLineDolbeaultObject 𝔛)
    (complexFibreLineDolbeaultDifferential 𝔛)
    (complexFibreLineDolbeaultDifferential_comp 𝔛)

/-- Degree zero to degree one is exactly the already checked global map. -/
theorem complexFibreLineDolbeaultComplex_d_zero_one :
    (complexFibreLineDolbeaultComplex 𝔛).d 0 1 =
      ModuleCat.ofHom (complexFibreGlobalLineDbar 𝔛) := by
  exact CochainComplex.of_d _ _ _ 0

/-- Degree one to degree two is the constructed derivative-and-wedge map. -/
theorem complexFibreLineDolbeaultComplex_d_one_two :
    (complexFibreLineDolbeaultComplex 𝔛).d 1 2 =
      ModuleCat.ofHom (complexFibreGlobalLine01Dbar 𝔛) := by
  exact CochainComplex.of_d _ _ _ 1

/-- All degrees at least two are zero objects. At degree two this follows
from the genuine bidegree condition; thus the complex is two-term. -/
theorem complexFibreLineDolbeaultComplex_isZero
    (n : ℕ) :
    CategoryTheory.Limits.IsZero
      ((complexFibreLineDolbeaultComplex 𝔛).X (n + 2)) := by
  cases n with
  | zero =>
      change CategoryTheory.Limits.IsZero
        (ModuleCat.of ℂ (complexFibreLine02Submodule 𝔛))
      rw [complexFibreLine02Submodule_eq_bot]
      exact ModuleCat.isZero_of_iff_subsingleton.mpr inferInstance
  | succ n =>
      change CategoryTheory.Limits.IsZero (ModuleCat.of ℂ (⊥ : Submodule ℂ ℂ))
      exact ModuleCat.isZero_of_iff_subsingleton.mpr inferInstance

end ArithCoh.Archimedean.AtlasPort