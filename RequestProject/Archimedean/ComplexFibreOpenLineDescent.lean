module

public import RequestProject.Archimedean.ComplexFibreSmoothLineDescent
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.Sheaves.Presheaf

/-!
# Actual smooth line descent on arbitrary analytic opens

Every frame chart is restricted to the given analytic open of genuine complex
points. Coefficients and forms are defined only on its resulting open target.
All frame weights and coordinate functions are the original constructed ones.
No analytic transition, cocycle, smooth extension, or gluing axiom is assumed.

Restriction makes the degree-zero and degree-one spaces genuine complex-module
presheaves. Their sections at the top open are linearly equivalent to the
previously checked global smooth line descent spaces. Sheaf gluing, the local
differential, exactness, and cohomology comparison are separate later steps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance openLineDescentPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Analytic opens in the proved topology on actual complex rational points. -/
abbrev ComplexFibreAnalyticOpen := Opens (ComplexRationalPoint C σ)

/-- The original actual frame chart, restricted to the analytic open. -/
def complexFibreOpenLineFrameChart (Ω : ComplexFibreAnalyticOpen C σ)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    OpenPartialHomeomorph (ComplexRationalPoint C σ) ℂ :=
  (complexFibreLineFrameChart C σ hSmooth L i).restrOpen Ω Ω.isOpen

/-- The source really is the original source intersected with the open. -/
theorem complexFibreOpenLineFrameChart_source (Ω : ComplexFibreAnalyticOpen C σ)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).source =
      (complexFibreLineFrameChart C σ hSmooth L i).source ∩ Ω := rfl

/-- Target membership means actual inverse-image membership in the open. -/
theorem complexFibreOpenLineFrameChart_target (Ω : ComplexFibreAnalyticOpen C σ)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target =
      (complexFibreLineFrameChart C σ hSmooth L i).target ∩
        (complexFibreLineFrameChart C σ hSmooth L i).symm ⁻¹' (Ω : Set _) := rfl

/-- No new coordinate transition is introduced by analytic-open restriction. -/
theorem complexFibreOpenLineFrameChart_transition_coe
    (Ω : ComplexFibreAnalyticOpen C σ) (i j : ComplexFibreLineFrameChartIndex C σ L) :
    ⇑((complexFibreOpenLineFrameChart C σ hSmooth L Ω i).symm.trans
        (complexFibreOpenLineFrameChart C σ hSmooth L Ω j)) =
      ⇑((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) := rfl

/-- Restricted actual chart sources cover precisely the requested analytic open. -/
theorem complexFibreOpenLineFrameChart_sources_cover
    (hL : LocallyRankOne L) (Ω : ComplexFibreAnalyticOpen C σ) :
    (⋃ i : ComplexFibreLineFrameChartIndex C σ L,
      (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).source) = (Ω : Set _) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact hi.2
  · intro hp
    obtain ⟨i, _, hi⟩ := complexFibreLineFrameChart_exists_at C σ hSmooth L hL p
    exact Set.mem_iUnion.mpr ⟨i, hi, hp⟩

variable (Ω : ComplexFibreAnalyticOpen C σ)

/-- Degree-zero coefficient data only on the actual frame-chart targets. -/
abbrev ComplexFibreOpenLineTargetScalarFamily : Type := by
  letI := complexRationalPointTopology C σ
  exact ∀ i : ComplexFibreLineFrameChartIndex C σ L,
    {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target} → ℂ

/-- Actual continuous real-linear one-form data on the same chart targets. -/
abbrev ComplexFibreOpenLineTargetFormFamily : Type := by
  letI := complexRationalPointTopology C σ
  exact ∀ i : ComplexFibreLineFrameChartIndex C σ L,
    {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target} → (ℂ →L[ℝ] ℂ)

/-- Smooth degree-zero line coefficients with the genuine frame descent law. -/
def complexFibreOpenSmoothLineZeroSubmodule :
    Submodule ℂ (ComplexFibreOpenLineTargetScalarFamily C σ hSmooth L Ω) := by
  letI := complexRationalPointTopology C σ
  let φ := complexFibreOpenLineFrameChart C σ hSmooth L Ω
  let g := complexFibreLineFrameCoefficient C σ hSmooth L
  refine
    { carrier := {f |
        (∀ i, ∃ F : ℂ → ℂ,
          ContDiffOn ℝ ∞ F (φ i).target ∧
            ∀ z : {z : ℂ // z ∈ (φ i).target}, F z.val = f i z) ∧
        (∀ i j z (hz : z ∈ ((φ i).symm.trans (φ j)).source),
          f i ⟨z, hz.1⟩ =
            g i j z * f j ⟨((φ i).symm.trans (φ j)) z, (φ j).map_source hz.2⟩)}
      zero_mem' := by
        refine ⟨?_, ?_⟩
        · intro i
          exact ⟨0, contDiffOn_const, fun _ => rfl⟩
        · intro i j z hz
          exact (mul_zero _).symm
      add_mem' := by
        intro f other hf hother
        refine ⟨?_, ?_⟩
        · intro i
          rcases hf.1 i with ⟨F, hF, hFf⟩
          rcases hother.1 i with ⟨G, hG, hGother⟩
          refine ⟨F + G, hF.add hG, ?_⟩
          intro z
          change F z.val + G z.val = f i z + other i z
          rw [hFf z, hGother z]
        · intro i j z hz
          change f i ⟨z, hz.1⟩ + other i ⟨z, hz.1⟩ = _
          rw [hf.2 i j z hz, hother.2 i j z hz]
          exact (mul_add _ _ _).symm
      smul_mem' := by
        intro a f hf
        refine ⟨?_, ?_⟩
        · intro i
          rcases hf.1 i with ⟨F, hF, hFf⟩
          refine ⟨a • F, hF.const_smul a, ?_⟩
          intro z
          change a * F z.val = a * f i z
          rw [hFf z]
        · intro i j z hz
          change a * f i ⟨z, hz.1⟩ = g i j z *
            (a * f j ⟨((φ i).symm.trans (φ j)) z, (φ j).map_source hz.2⟩)
          rw [hf.2 i j z hz]
          exact mul_left_comm _ _ _ }

/-- Smooth anti-complex one-forms with actual frame-weighted pullback descent. -/
def complexFibreOpenSmoothLineOneSubmodule :
    Submodule ℂ (ComplexFibreOpenLineTargetFormFamily C σ hSmooth L Ω) := by
  letI := complexRationalPointTopology C σ
  let φ := complexFibreOpenLineFrameChart C σ hSmooth L Ω
  let g := complexFibreLineFrameCoefficient C σ hSmooth L
  refine
    { carrier := {form |
        (∀ i, ∃ F : ℂ → (ℂ →L[ℝ] ℂ),
          ContDiffOn ℝ ∞ F (φ i).target ∧
            ∀ z : {z : ℂ // z ∈ (φ i).target}, F z.val = form i z) ∧
        (∀ i z a v, form i z (a * v) = star a * form i z v) ∧
        (∀ i j z (hz : z ∈ ((φ i).symm.trans (φ j)).source),
          form i ⟨z, hz.1⟩ = g i j z •
            (form j ⟨((φ i).symm.trans (φ j)) z, (φ j).map_source hz.2⟩).comp
              (fderiv ℝ ((φ i).symm.trans (φ j)) z))}
      zero_mem' := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          exact ⟨0, contDiffOn_const, fun _ => rfl⟩
        · intro i z a v
          simp
        · intro i j z hz
          ext1 v
          change (0 : ℂ) = g i j z * 0
          exact (mul_zero _).symm
      add_mem' := by
        intro form other hform hother
        rcases hform with ⟨hforms, hforma, hformc⟩
        rcases hother with ⟨hothers, hothera, hotherc⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i
          rcases hforms i with ⟨F, hF, hFform⟩
          rcases hothers i with ⟨G, hG, hGother⟩
          refine ⟨F + G, hF.add hG, ?_⟩
          intro z
          change F z.val + G z.val = form i z + other i z
          rw [hFform z, hGother z]
        · intro i z a v
          change form i z (a * v) + other i z (a * v) =
            star a * (form i z v + other i z v)
          rw [hforma i z a v, hothera i z a v, mul_add]
        · intro i j z hz
          simpa only [Pi.add_apply, ContinuousLinearMap.add_comp, smul_add] using
            congrArg₂ (fun (A B : ℂ →L[ℝ] ℂ) => A + B)
              (hformc i j z hz) (hotherc i j z hz)
      smul_mem' := by
        intro a form hform
        rcases hform with ⟨hforms, hforma, hformc⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i
          rcases hforms i with ⟨F, hF, hFform⟩
          refine ⟨a • F, hF.const_smul a, ?_⟩
          intro z
          change a • F z.val = a • form i z
          rw [hFform z]
        · intro i z b v
          change a * form i z (b * v) = star b * (a * form i z v)
          rw [hforma i z b v]
          exact mul_left_comm a (star b) (form i z v)
        · intro i j z hz
          change a • form i ⟨z, hz.1⟩ = _
          rw [hformc i j z hz]
          simp only [Pi.smul_apply, ContinuousLinearMap.smul_comp]
          exact smul_comm _ _ _ }

variable {Ω}

/-- Genuine target membership is monotone in the analytic open. -/
theorem complexFibreOpenLineFrameChart_target_mono
    {Ω' : ComplexFibreAnalyticOpen C σ} (h : Ω' ≤ Ω)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    (complexFibreOpenLineFrameChart C σ hSmooth L Ω' i).target ⊆
      (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target :=
  fun _ hz => ⟨hz.1, h hz.2⟩

/-- Genuine overlap membership is monotone in the analytic open. -/
theorem complexFibreOpenLineFrameChart_transition_source_mono
    {Ω' : ComplexFibreAnalyticOpen C σ} (h : Ω' ≤ Ω)
    (i j : ComplexFibreLineFrameChartIndex C σ L) :
    ((complexFibreOpenLineFrameChart C σ hSmooth L Ω' i).symm.trans
      (complexFibreOpenLineFrameChart C σ hSmooth L Ω' j)).source ⊆
        ((complexFibreOpenLineFrameChart C σ hSmooth L Ω i).symm.trans
          (complexFibreOpenLineFrameChart C σ hSmooth L Ω j)).source :=
  fun _ hz => ⟨⟨hz.1.1, h hz.1.2⟩, ⟨hz.2.1, h hz.2.2⟩⟩

/-- Restrict a degree-zero section by restricting its actual target values. -/
def complexFibreOpenLineZeroRestrict
    {Ω' : ComplexFibreAnalyticOpen C σ} (h : Ω' ≤ Ω) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω →ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω' := by
  let e := complexFibreOpenLineFrameChart_target_mono C σ hSmooth L h
  refine
    { toFun := fun f => ⟨fun i z => f.val i ⟨z.val, e i z.property⟩, ?_⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨?_, ?_⟩
  · intro i
    rcases f.property.1 i with ⟨F, hF, hFf⟩
    exact ⟨F, hF.mono (e i), fun z => hFf ⟨z.val, e i z.property⟩⟩
  · intro i j z hz
    exact f.property.2 i j z
      (complexFibreOpenLineFrameChart_transition_source_mono C σ hSmooth L h i j hz)

/-- Restrict a degree-one section with the same original pullback derivative. -/
def complexFibreOpenLineOneRestrict
    {Ω' : ComplexFibreAnalyticOpen C σ} (h : Ω' ≤ Ω) :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L Ω →ₗ[ℂ]
      complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L Ω' := by
  let e := complexFibreOpenLineFrameChart_target_mono C σ hSmooth L h
  refine
    { toFun := fun f => ⟨fun i z => f.val i ⟨z.val, e i z.property⟩, ?_⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases f.property.1 i with ⟨F, hF, hFf⟩
    exact ⟨F, hF.mono (e i), fun z => hFf ⟨z.val, e i z.property⟩⟩
  · intro i z a v
    exact f.property.2.1 i ⟨z.val, e i z.property⟩ a v
  · intro i j z hz
    exact f.property.2.2 i j z
      (complexFibreOpenLineFrameChart_transition_source_mono C σ hSmooth L h i j hz)

/-- Restriction to the same open is the identity. -/
@[simp] theorem complexFibreOpenLineZeroRestrict_id :
    complexFibreOpenLineZeroRestrict C σ hSmooth L (le_refl Ω) = LinearMap.id := by
  ext f i z
  rfl

/-- Restriction composes in the required contravariant order. -/
theorem complexFibreOpenLineZeroRestrict_comp
    {Ω' Ω'' : ComplexFibreAnalyticOpen C σ} (h : Ω' ≤ Ω) (h' : Ω'' ≤ Ω') :
    (complexFibreOpenLineZeroRestrict C σ hSmooth L h').comp
        (complexFibreOpenLineZeroRestrict C σ hSmooth L h) =
      complexFibreOpenLineZeroRestrict C σ hSmooth L (h'.trans h) := by
  ext f i z
  rfl

/-- Restriction to the same open is the identity in degree one. -/
@[simp] theorem complexFibreOpenLineOneRestrict_id :
    complexFibreOpenLineOneRestrict C σ hSmooth L (le_refl Ω) = LinearMap.id := by
  ext f i z v
  rfl

/-- Degree-one restriction composes without modifying the form data. -/
theorem complexFibreOpenLineOneRestrict_comp
    {Ω' Ω'' : ComplexFibreAnalyticOpen C σ} (h : Ω' ≤ Ω) (h' : Ω'' ≤ Ω') :
    (complexFibreOpenLineOneRestrict C σ hSmooth L h').comp
        (complexFibreOpenLineOneRestrict C σ hSmooth L h) =
      complexFibreOpenLineOneRestrict C σ hSmooth L (h'.trans h) := by
  ext f i z v
  rfl

/-- The degree-zero presheaf on all genuine analytic opens. -/
def complexFibreSmoothLineZeroPresheaf :
    TopCat.Presheaf (ModuleCat ℂ) (TopCat.of (ComplexRationalPoint C σ)) where
  obj Ω := ModuleCat.of ℂ (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω.unop)
  map h := ModuleCat.ofHom
    (complexFibreOpenLineZeroRestrict C σ hSmooth L (leOfHom h.unop))
  map_id Ω := by
    apply ModuleCat.hom_ext
    exact complexFibreOpenLineZeroRestrict_id C σ hSmooth L
  map_comp h h' := by
    apply ModuleCat.hom_ext
    exact (complexFibreOpenLineZeroRestrict_comp C σ hSmooth L
      (leOfHom h.unop) (leOfHom h'.unop)).symm

/-- The degree-one presheaf of actual smooth anti-complex one-forms. -/
def complexFibreSmoothLineOnePresheaf :
    TopCat.Presheaf (ModuleCat ℂ) (TopCat.of (ComplexRationalPoint C σ)) where
  obj Ω := ModuleCat.of ℂ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L Ω.unop)
  map h := ModuleCat.ofHom
    (complexFibreOpenLineOneRestrict C σ hSmooth L (leOfHom h.unop))
  map_id Ω := by
    apply ModuleCat.hom_ext
    exact complexFibreOpenLineOneRestrict_id C σ hSmooth L
  map_comp h h' := by
    apply ModuleCat.hom_ext
    exact (complexFibreOpenLineOneRestrict_comp C σ hSmooth L
      (leOfHom h.unop) (leOfHom h'.unop)).symm

/-- At the top open, degree zero is exactly the existing global descent space,
up to the harmless target-membership proof in the subtype. -/
def complexFibreOpenLineZeroTopEquiv :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ ≃ₗ[ℂ]
      complexFibreSmoothLineZeroSubmodule C σ hSmooth L := by
  refine
    { toFun := fun f => ⟨fun i z => f.val i ⟨z.val, z.property, Set.mem_univ _⟩, ?_⟩
      invFun := fun f => ⟨fun i z => f.val i ⟨z.val, z.property.1⟩, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · refine ⟨?_, ?_⟩
    · intro i
      rcases f.property.1 i with ⟨F, hF, hFf⟩
      exact ⟨F, hF.mono (fun _ hz => ⟨hz, Set.mem_univ _⟩),
        fun z => hFf ⟨z.val, z.property, Set.mem_univ _⟩⟩
    · intro i j z hz
      exact f.property.2 i j z
        ⟨⟨hz.1, Set.mem_univ _⟩, ⟨hz.2, Set.mem_univ _⟩⟩
  · refine ⟨?_, ?_⟩
    · intro i
      rcases f.property.1 i with ⟨F, hF, hFf⟩
      exact ⟨F, hF.mono (fun _ hz => hz.1), fun z => hFf ⟨z.val, z.property.1⟩⟩
    · intro i j z hz
      exact f.property.2 i j z ⟨hz.1.1, hz.2.1⟩

/-- At the top open, degree one is the existing global actual-form space. -/
def complexFibreOpenLineOneTopEquiv :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ ≃ₗ[ℂ]
      complexFibreSmoothLineOneSubmodule C σ hSmooth L := by
  refine
    { toFun := fun f => ⟨fun i z => f.val i ⟨z.val, z.property, Set.mem_univ _⟩, ?_⟩
      invFun := fun f => ⟨fun i z => f.val i ⟨z.val, z.property.1⟩, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      rcases f.property.1 i with ⟨F, hF, hFf⟩
      exact ⟨F, hF.mono (fun _ hz => ⟨hz, Set.mem_univ _⟩),
        fun z => hFf ⟨z.val, z.property, Set.mem_univ _⟩⟩
    · intro i z a v
      exact f.property.2.1 i ⟨z.val, z.property, Set.mem_univ _⟩ a v
    · intro i j z hz
      exact f.property.2.2 i j z
        ⟨⟨hz.1, Set.mem_univ _⟩, ⟨hz.2, Set.mem_univ _⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      rcases f.property.1 i with ⟨F, hF, hFf⟩
      exact ⟨F, hF.mono (fun _ hz => hz.1), fun z => hFf ⟨z.val, z.property.1⟩⟩
    · intro i z a v
      exact f.property.2.1 i ⟨z.val, z.property.1⟩ a v
    · intro i j z hz
      exact f.property.2.2 i j z ⟨hz.1.1, hz.2.1⟩

end ArithCoh.Archimedean
