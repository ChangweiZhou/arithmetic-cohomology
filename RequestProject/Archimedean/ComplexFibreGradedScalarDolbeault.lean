module

public import RequestProject.Archimedean.ComplexFibre01Coefficients
public import RequestProject.Archimedean.AntiComplexTwoFormVanishing
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The scalar Dolbeault cochain complex on the actual complex curve

SOURCE-ONLY CANDIDATE. This file has not been elaborated or audited.

The degree-zero map is the already checked global scalar Dolbeault map.
The degree-one map is the actual local expression `localDbar01` applied to
smooth representatives of the input section's own extracted coefficients.
Its target consists of actual continuous alternating real two-forms that are
anti-complex-linear in both tangent arguments. Such forms vanish because the
complex tangent line has dimension one, not because the target was defined
as zero. Smoothness and transition coherence of these degree-two sections
are then consequences of this geometric vanishing.

The resulting standard `CochainComplex (ModuleCat ℂ) ℕ` has potentially
nonzero terms in degrees zero and one only. Degree two retains its genuine
form model; degrees at least three are zero modules. This is an algebraic
scalar section complex. It asserts no topology on section spaces, continuity
of the global differentials, current complex, line-bundle coefficients,
cohomology comparison, torsion theorem, or determinant theorem.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Actual alternating real two-form values, only at actual chart targets. -/
abbrev ComplexFibreChartTargetTwoFormFamily
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) : Type := by
  letI := complexRationalPointTopology C σ
  exact ∀ p : ComplexRationalPoint C σ,
    {z : ℂ // z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target} →
      (ℂ [⋀^Fin 2]→L[ℝ] ℂ)

/-- The actual bidegree `(0,2)` condition on tangent forms. Its carrier is
defined by separate anti-complex-linearity, without imposing zero values. -/
def complexFibre02Submodule
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    Submodule ℂ (ComplexFibreChartTargetTwoFormFamily C σ hSmooth) where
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
theorem complexFibre02Submodule_eq_bot
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    complexFibre02Submodule C σ hSmooth = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro form hform
  funext p z
  exact antiComplexTwoForm_eq_zero (form p z) (hform p z)

/-- Every actual `(0,2)` section has a smooth ambient representative on every
target. This property is derived rather than supplied by the caller. -/
theorem complexFibre02_smoothRepresentative
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (form : complexFibre02Submodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    ∃ F : ℂ → (ℂ [⋀^Fin 2]→L[ℝ] ℂ),
      ContDiffOn ℝ ∞ F (complexFibreGlobalChartAt C σ hSmooth p).target ∧
        ∀ z : {z : ℂ // z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target},
          F z.val = form.val p z := by
  letI := complexRationalPointTopology C σ
  refine ⟨0, contDiffOn_const, ?_⟩
  intro z
  exact (antiComplexTwoForm_eq_zero (form.val p z) (form.property p z)).symm

/-- Genuine real-linear two-form pullback coherence on the full actual
overlap follows from dimension-one vanishing of both chart values. -/
theorem complexFibre02_overlap
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (form : complexFibre02Submodule C σ hSmooth)
    (p q : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let φ := complexFibreGlobalChartAt C σ hSmooth
    let T := (φ p).symm.trans (φ q)
    ∀ hz : z ∈ T.source,
      form.val p ⟨z, hz.1⟩ =
        (form.val q ⟨T z, (φ q).map_source hz.2⟩).compContinuousLinearMap
          (fderiv ℝ T z) := by
  letI := complexRationalPointTopology C σ
  dsimp only
  intro hz
  rw [antiComplexTwoForm_eq_zero _ (form.property p ⟨z, hz.1⟩),
    antiComplexTwoForm_eq_zero _ (form.property q
      ⟨((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth q)) z,
        (complexFibreGlobalChartAt C σ hSmooth q).map_source hz.2⟩)]
  ext v
  rfl

/-- A chosen smooth ambient representative of this input section's own
coefficient. The public specification keeps its restriction explicit.
This choice is not asserted to depend linearly on the input section; only
target-restricted coefficient extraction has that linearity assertion. -/
def complexFibre01CoefficientRepresentative
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) : ℂ → ℂ := by
  letI := complexRationalPointTopology C σ
  exact Classical.choose
    (complexFibre01Coefficient_exists_smoothRepresentative C σ hSmooth form p)

/-- The chosen coefficient representative is smooth on the actual target
and restricts to evaluation at `1` of the given one-form section. -/
theorem complexFibre01CoefficientRepresentative_spec
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    ContDiffOn ℝ ∞ (complexFibre01CoefficientRepresentative C σ hSmooth form p)
        (complexFibreGlobalChartAt C σ hSmooth p).target ∧
      ∀ z : {z : ℂ // z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target},
        complexFibre01CoefficientRepresentative C σ hSmooth form p z.val =
          complexFibre01Coefficient C σ hSmooth form p z := by
  letI := complexRationalPointTopology C σ
  exact Classical.choose_spec
    (complexFibre01Coefficient_exists_smoothRepresentative C σ hSmooth form p)

/-- The actual local `(0,2)` derivative expression of the input's own
coefficients, bundled into the genuine bidegree form target. -/
def complexFibreGlobal01Dbar
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreCoherentSmooth01Submodule C σ hSmooth) →ₗ[ℂ]
      (complexFibre02Submodule C σ hSmooth) where
  toFun form :=
    ⟨fun p z => localDbar01 (complexFibre01CoefficientRepresentative C σ hSmooth form p) z.val,
      fun p z => localDbar01_isAntiComplexTwoForm _ _⟩
  map_add' := by
    intro form other
    apply Subtype.ext
    funext p z
    change localDbar01 _ z.val = localDbar01 _ z.val + localDbar01 _ z.val
    simp only [localDbar01_eq_zero, add_zero]
  map_smul' := by
    intro a form
    apply Subtype.ext
    funext p z
    change localDbar01 _ z.val = a • localDbar01 _ z.val
    simp only [localDbar01_eq_zero]
    ext v
    change (0 : ℂ) = a * (0 : ℂ)
    exact (mul_zero a).symm

/-- Evaluation is the literal derivative-and-wedge formula, applied to a
smooth representative tied to the supplied target-restricted section. -/
theorem complexFibreGlobal01Dbar_apply
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    ∀ hz : z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target,
      (complexFibreGlobal01Dbar C σ hSmooth form).val p ⟨z, hz⟩ =
        localDbar01 (complexFibre01CoefficientRepresentative C σ hSmooth form p) z := by
  letI := complexRationalPointTopology C σ
  intro hz
  rfl

/-- Any smooth ambient representative of the actual section coefficient gives
the same `(0,2)` derivative. The conclusion is independent of the choice. -/
theorem complexFibreGlobal01Dbar_apply_of_representative
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) (a : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    ContDiffOn ℝ ∞ a (complexFibreGlobalChartAt C σ hSmooth p).target →
      (∀ w : {w : ℂ // w ∈ (complexFibreGlobalChartAt C σ hSmooth p).target},
        a w.val = complexFibre01Coefficient C σ hSmooth form p w) →
      ∀ hz : z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target,
        (complexFibreGlobal01Dbar C σ hSmooth form).val p ⟨z, hz⟩ = localDbar01 a z := by
  letI := complexRationalPointTopology C σ
  intro _ha _hcoeff hz
  rw [complexFibreGlobal01Dbar_apply C σ hSmooth form p z hz]
  rw [localDbar01_eq_zero, localDbar01_eq_zero]

/-- On the checked scalar differential, the next map agrees with the literal
successive local derivative-and-wedge formula for the original scalar.
This uses the derived smoothness and coefficient identity of that input. -/
theorem complexFibreGlobal01Dbar_globalScalarDbar_apply
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    ∀ hz : z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target,
      (complexFibreGlobal01Dbar C σ hSmooth
        (complexFibreGlobalScalarDbar C σ hSmooth f)).val p ⟨z, hz⟩ =
          localDbar01 (localDbar (complexFibreScalarInChart C σ hSmooth f.val p)) z := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  intro hz
  exact complexFibreGlobal01Dbar_apply_of_representative C σ hSmooth
    (complexFibreGlobalScalarDbar C σ hSmooth f) p
    (localDbar (complexFibreScalarInChart C σ hSmooth f.val p)) z
    (complexFibreScalarInChart_localDbar_contDiffOn C σ hSmooth f.val p f.property)
    (fun w => (complexFibre01Coefficient_globalDbar C σ hSmooth f p w.val w.property).symm)
    hz

/-- The second map is proved zero from genuine `(0,2)` tangent-form vanishing;
it was constructed first from the literal derivative-and-wedge expression. -/
theorem complexFibreGlobal01Dbar_eq_zero
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    complexFibreGlobal01Dbar C σ hSmooth = 0 := by
  apply LinearMap.ext
  intro form
  apply Subtype.ext
  funext p z
  exact antiComplexTwoForm_eq_zero _
    ((complexFibreGlobal01Dbar C σ hSmooth form).property p z)

/-- The checked degree-zero global map composes with the actual degree-one
form differential to zero. This is a graded claim, not an endomorphism claim. -/
theorem complexFibreGlobalScalarDbar_comp_Dbar01
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreGlobal01Dbar C σ hSmooth).comp
      (complexFibreGlobalScalarDbar C σ hSmooth) = 0 := by
  rw [complexFibreGlobal01Dbar_eq_zero]
  rfl

/-- Graded scalar section modules, retaining the actual geometric degree-two
form model before using its vanishing theorem. -/
def complexFibreScalarDolbeaultObject
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) : ℕ → ModuleCat ℂ
  | 0 => ModuleCat.of ℂ (complexFibreSmoothScalarSubmodule C σ hSmooth)
  | 1 => ModuleCat.of ℂ (complexFibreCoherentSmooth01Submodule C σ hSmooth)
  | 2 => ModuleCat.of ℂ (complexFibre02Submodule C σ hSmooth)
  | _ + 3 => ModuleCat.of ℂ (⊥ : Submodule ℂ ℂ)

/-- Successive degree maps: the checked scalar derivative, the genuine
one-form derivative, then maps between or to the terminal zero modules. -/
def complexFibreScalarDolbeaultDifferential
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    ∀ n : ℕ, complexFibreScalarDolbeaultObject C σ hSmooth n ⟶
      complexFibreScalarDolbeaultObject C σ hSmooth (n + 1)
  | 0 => ModuleCat.ofHom (complexFibreGlobalScalarDbar C σ hSmooth)
  | 1 => ModuleCat.ofHom (complexFibreGlobal01Dbar C σ hSmooth)
  | _ + 2 => 0

/-- The successive graded maps compose to zero, with the only nontrivial
degree case supplied by genuine `(0,2)` vanishing. -/
theorem complexFibreScalarDolbeaultDifferential_comp
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (n : ℕ) :
    complexFibreScalarDolbeaultDifferential C σ hSmooth n ≫
      complexFibreScalarDolbeaultDifferential C σ hSmooth (n + 1) = 0 := by
  cases n with
  | zero =>
      apply ModuleCat.hom_ext
      exact complexFibreGlobalScalarDbar_comp_Dbar01 C σ hSmooth
  | succ n =>
      cases n <;> simp [complexFibreScalarDolbeaultDifferential]

/-- The standard nonnegative scalar Dolbeault cochain complex. -/
def complexFibreScalarDolbeaultComplex
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (complexFibreScalarDolbeaultObject C σ hSmooth)
    (complexFibreScalarDolbeaultDifferential C σ hSmooth)
    (complexFibreScalarDolbeaultDifferential_comp C σ hSmooth)

/-- Degree zero to degree one is exactly the already checked global map. -/
theorem complexFibreScalarDolbeaultComplex_d_zero_one
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreScalarDolbeaultComplex C σ hSmooth).d 0 1 =
      ModuleCat.ofHom (complexFibreGlobalScalarDbar C σ hSmooth) := by
  exact CochainComplex.of_d _ _ _ 0

/-- Degree one to degree two is the constructed derivative-and-wedge map. -/
theorem complexFibreScalarDolbeaultComplex_d_one_two
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreScalarDolbeaultComplex C σ hSmooth).d 1 2 =
      ModuleCat.ofHom (complexFibreGlobal01Dbar C σ hSmooth) := by
  exact CochainComplex.of_d _ _ _ 1

/-- All degrees at least two are zero objects. At degree two this follows
from the genuine bidegree condition; thus the complex is two-term. -/
theorem complexFibreScalarDolbeaultComplex_isZero
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (n : ℕ) :
    CategoryTheory.Limits.IsZero
      ((complexFibreScalarDolbeaultComplex C σ hSmooth).X (n + 2)) := by
  cases n with
  | zero =>
      change CategoryTheory.Limits.IsZero
        (ModuleCat.of ℂ (complexFibre02Submodule C σ hSmooth))
      rw [complexFibre02Submodule_eq_bot]
      exact ModuleCat.isZero_of_iff_subsingleton.mpr inferInstance
  | succ n =>
      change CategoryTheory.Limits.IsZero (ModuleCat.of ℂ (⊥ : Submodule ℂ ℂ))
      exact ModuleCat.isZero_of_iff_subsingleton.mpr inferInstance

end ArithCoh.Archimedean
